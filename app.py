from flask import Flask, render_template, request, redirect, url_for, session, flash, jsonify
from pymongo import MongoClient
import os
from datetime import datetime
import networkx as nx
import hashlib
from functools import lru_cache
import json
import heapq
from urllib.parse import quote_plus

app = Flask(__name__)
app.secret_key = os.urandom(24)

# Verify MongoDB connection
def verify_mongodb_connection():
    try:
        # The ismaster command is cheap and does not require auth.
        client.admin.command('ismaster')
        print("MongoDB connection successful")
        return True
    except Exception as e:
        print(f"MongoDB connection failed: {str(e)}")
        return False

# MongoDB connection
password = quote_plus("abith6296999")

# Updated URI with authSource=admin
MONGO_URI = f"mongodb+srv://Abith:{password}@cluster0.6rsdkzj.mongodb.net/?authSource=admin"

# Connect to MongoDB
client = MongoClient(MONGO_URI)
db = client['Elective']
verify_mongodb_connection()

# Collections based on provided structure
courses_collection = db['courses']
e_course_collection = db['e_course']
enrollment_collection = db['enrollment']
semester_details_collection = db['semester_details']
student_collection = db['student']
prerequisite_collection = db['prerequisite']

# Hash table for course lookup (with collision handling)
class CourseHashTable:
    def __init__(self, size=100):
        self.size = size
        self.table = [[] for _ in range(size)]
    
    def _hash(self, key):
        return int(hashlib.md5(key.encode()).hexdigest(), 16) % self.size
    
    def insert(self, course_code, course_data):
        index = self._hash(course_code)
        for i, (code, data) in enumerate(self.table[index]):
            if code == course_code:
                self.table[index][i] = (course_code, course_data)
                return
        self.table[index].append((course_code, course_data))
    
    def get(self, course_code):
        index = self._hash(course_code)
        for code, data in self.table[index]:
            if code == course_code:
                return data
        return None

# Initialize course hash table
course_hash_table = CourseHashTable()

# Build course dependency graph
def build_course_graph():
    G = nx.DiGraph()
    
    # Add all courses as nodes
    all_courses = list(courses_collection.find()) + list(e_course_collection.find())
    for course in all_courses:
        G.add_node(course['course_code'], data=course)
    
    # Add prerequisite relationships as edges
    prerequisites = prerequisite_collection.find()
    for prereq in prerequisites:
        if 'course_id' in prereq and 'prerequisite_course_id' in prereq:
            G.add_edge(prereq['prerequisite_course_id'], prereq['course_id'])
    
    return G

# Cache the course graph for performance
@lru_cache(maxsize=1)
def get_course_graph():
    return build_course_graph()

# Build semester-based tree visualization
def build_semester_tree(student_id, branch):
    # Get all semesters from the database
    all_semesters = set()
    for course in courses_collection.find({}, {'semester': 1}):
        if 'semester' in course and course['semester']:
            all_semesters.add(course['semester'])
    
    # Get enrolled courses
    enrollments = list(enrollment_collection.find({'student_id': student_id}))
    enrolled_course_codes = [e['course_code'] for e in enrollments]
    
    # Create tree data
    graph_data = {
        'nodes': [],
        'links': []
    }
    
    # Level 1: Add root node (Semester)
    root_id = "semester_root"
    graph_data['nodes'].append({
        'id': root_id,
        'name': "Semester",
        'level': 1,
        'type': 'root'
    })
    
    # Level 2: Add semester nodes
    for semester in sorted(all_semesters):
        semester_id = f"semester_{semester}"
        semester_name = f"Semester {semester}"
        
        graph_data['nodes'].append({
            'id': semester_id,
            'name': semester_name,
            'level': 2,
            'type': 'semester'
        })
        
        # Link from root to semester
        graph_data['links'].append({
            'source': root_id,
            'target': semester_id
        })
        
        # Level 3: Add course nodes for this semester
        semester_courses = list(courses_collection.find({'semester': semester, 'branch': branch}))
        semester_electives = list(e_course_collection.find({'semester': semester, 'branch': branch}))
        
        # Add core courses
        for course in semester_courses:
            course_id = course['course_code']
            course_name = course['course_name']
            is_enrolled = course_id in enrolled_course_codes
            
            graph_data['nodes'].append({
                'id': course_id,
                'name': course_name,
                'level': 3,
                'type': 'core',
                'credits': course.get('credits', 3),
                'enrolled': is_enrolled
            })
            
            # Link from semester to course
            graph_data['links'].append({
                'source': semester_id,
                'target': course_id
            })
        
        # Add elective courses
        for elective in semester_electives:
            elective_id = elective['course_code']
            elective_name = elective['course_name']
            is_enrolled = elective_id in enrolled_course_codes
            
            graph_data['nodes'].append({
                'id': elective_id,
                'name': elective_name,
                'level': 3,
                'type': 'elective',
                'credits': elective.get('credits', 3),
                'enrolled': is_enrolled
            })
            
            # Link from semester to elective
            graph_data['links'].append({
                'source': semester_id,
                'target': elective_id
            })
    
    return graph_data

# Greedy approach for course prioritization
def prioritize_courses(available_courses, student_id):
    # Get student's program and semester
    student = student_collection.find_one({'student_id': student_id})
    if not student:
        return []
    
    # Priority order: core courses > prerequisites for future courses > electives
    core_courses = []
    prerequisite_courses = []
    elective_courses = []
    
    G = get_course_graph()
    
    for course_code in available_courses:
        course = course_hash_table.get(course_code)
        if not course:
            continue
            
        # Check if it's a prerequisite for many other courses
        if course_code in G.nodes and len(list(G.successors(course_code))) > 0:
            prerequisite_courses.append((course_code, len(list(G.successors(course_code)))))
        elif course.get('is_core', True):  # Assume all courses in 'courses' collection are core
            core_courses.append(course_code)
        else:
            elective_courses.append(course_code)
    
    # Sort prerequisite courses by number of dependent courses
    prerequisite_courses.sort(key=lambda x: x[1], reverse=True)
    
    # Combine in priority order
    prioritized_courses = core_courses + [p[0] for p in prerequisite_courses] + elective_courses
    return prioritized_courses

# Enhanced get_top_electives function using both dynamic programming and greedy approach
def get_top_electives(student_id, branch):
    print(f"Getting top electives for student {student_id} in branch {branch}")
    
    # Get student's completed courses and their grades
    enrollments = list(enrollment_collection.find({'student_id': student_id}))
    completed_courses = {}
    for enrollment in enrollments:
        completed_courses[enrollment['course_code']] = enrollment.get('grade', 'N/A')
    
    print(f"Student has completed {len(completed_courses)} courses")
    
    # Get all elective courses for the student's branch
    electives = list(e_course_collection.find({'branch': branch}))
    print(f"Found {len(electives)} elective courses for branch {branch}")
    
    # Filter out already completed electives
    available_electives = [e for e in electives if e['course_code'] not in completed_courses]
    print(f"After filtering, {len(available_electives)} electives are available")
    
    if not available_electives:
        print("No available electives found")
        return []
    
    # Get the course dependency graph
    G = get_course_graph()
    
    # Calculate a score for each elective using multiple factors
    elective_scores = []
    
    for elective in available_electives:
        course_code = elective['course_code']
        
        # Factor 1: Number of courses this elective is a prerequisite for (from greedy approach)
        prerequisite_score = len(list(G.successors(course_code))) if course_code in G.nodes else 0
        
        # Factor 2: Student's performance in related subjects (dynamic programming aspect)
        # Find courses in the same subject area (first 5 chars of course code often indicate subject)
        subject_area = course_code[:5] if len(course_code) >= 5 else course_code
        related_courses = [code for code in completed_courses.keys() if code.startswith(subject_area)]
        
        # Calculate average grade in related courses
        # Updated grade map to include 'O' grade
        grade_map = {'O': 10, 'S': 10, 'A': 9, 'B': 8, 'C': 7, 'D': 6, 'E': 5, 'F': 0, 'I': 0, 'N/A': 0}
        if related_courses:
            avg_grade = sum(grade_map.get(completed_courses[code].upper(), 0) for code in related_courses) / len(related_courses)
        else:
            avg_grade = 5  # Neutral score if no related courses
        
        # Factor 3: Credit value (prefer higher credit courses)
        credit_score = elective.get('credits', 3)
        
        # Combine scores with weights
        total_score = (prerequisite_score * 3) + (avg_grade * 2) + credit_score
        
        # Add to list with negative score for max-heap behavior and course_code as tie-breaker
        elective_scores.append((-total_score, course_code, elective))
    
    # Sort the list manually instead of using heapq
    elective_scores.sort()
    
    # Get top 3 electives
    top_electives = []
    for i in range(min(3, len(elective_scores))):
        if i < len(elective_scores):
            _, _, elective = elective_scores[i]
            top_electives.append(elective)
    
    print(f"Recommended {len(top_electives)} electives")
    for e in top_electives:
        print(f"  - {e['course_code']}: {e['course_name']}")
    
    return top_electives

# Revised backtracking algorithm for credit optimization
def revised_backtrack_credits(student_id, branch):
    # Get student's current semester
    student = student_collection.find_one({'student_id': student_id})
    if not student:
        return []
    
    # Get all semesters from courses collection
    all_semesters = set()
    for course in courses_collection.find({}, {'semester': 1}):
        if 'semester' in course and course['semester']:
            all_semesters.add(course['semester'])
    
    max_semester = max(all_semesters) if all_semesters else 8
    
    # Get enrolled courses and their semesters
    enrollments = list(enrollment_collection.find({'student_id': student_id}))
    enrolled_courses = {}
    
    for enrollment in enrollments:
        course_code = enrollment.get('course_code')
        course = courses_collection.find_one({'course_code': course_code})
        if not course:
            course = e_course_collection.find_one({'course_code': course_code})
        
        if course:
            semester = course.get('semester', 1)
            if semester not in enrolled_courses:
                enrolled_courses[semester] = []
            
            enrolled_courses[semester].append({
                'course_code': course_code,
                'course_name': course.get('course_name', ''),
                'credits': course.get('credits', 3),
                'grade': enrollment.get('grade', 'N/A'),
                'is_elective': course.get('is_elective', False) or course_code in [e['course_code'] for e in e_course_collection.find()]
            })
    
    # Calculate credits for enrolled semesters
    enrolled_semester_credits = {}
    for semester, courses in enrolled_courses.items():
        enrolled_semester_credits[semester] = sum(c.get('credits', 3) for c in courses)
    
    # Find target credit value (use the average of enrolled semesters or default to 18)
    target_credits = 18
    if enrolled_semester_credits:
        target_credits = sum(enrolled_semester_credits.values()) // len(enrolled_semester_credits)
    
    # Get all remaining courses for the student's branch
    all_courses = list(courses_collection.find({'branch': branch}))
    all_electives = list(e_course_collection.find({'branch': branch}))
    
    # Filter out already enrolled courses
    enrolled_course_codes = [e['course_code'] for e in enrollments]
    remaining_courses = [c for c in all_courses if c['course_code'] not in enrolled_course_codes]
    remaining_electives = [e for e in all_electives if e['course_code'] not in enrolled_course_codes]
    
    # Group remaining courses by semester
    remaining_by_semester = {}
    for course in remaining_courses:
        semester = course.get('semester', 1)
        if semester not in remaining_by_semester:
            remaining_by_semester[semester] = []
        remaining_by_semester[semester].append(course)
    
    # Group remaining electives by semester
    remaining_electives_by_semester = {}
    for elective in remaining_electives:
        semester = elective.get('semester', 1)
        if semester not in remaining_electives_by_semester:
            remaining_electives_by_semester[semester] = []
        remaining_electives_by_semester[semester].append(elective)
    
    # Build the optimized plan
    optimized_plan = []
    
    # Process all semesters up to max_semester
    for sem in range(1, max_semester + 1):
        if sem in enrolled_courses:
            # For enrolled semesters, show actual courses and credits
            semester_data = {
                'semester': sem,
                'courses': enrolled_courses[sem],
                'total_credits': enrolled_semester_credits[sem],
                'status': 'enrolled',
                'elective_credits_needed': 0
            }
            optimized_plan.append(semester_data)
        else:
            # For non-enrolled semesters, calculate what elective credits are needed
            core_courses = remaining_by_semester.get(sem, [])
            core_credits = sum(c.get('credits', 3) for c in core_courses)
            
            # Calculate how many elective credits are needed to reach target
            elective_credits_needed = max(0, target_credits - core_credits)
            
            # Get available electives for this semester
            available_electives = remaining_electives_by_semester.get(sem, [])
            
            # Sort electives by credits (descending)
            available_electives.sort(key=lambda e: e.get('credits', 3), reverse=True)
            
            # Select electives to meet the target credits
            selected_electives = []
            current_elective_credits = 0
            
            for elective in available_electives:
                elective_credit = elective.get('credits', 3)
                if current_elective_credits + elective_credit <= elective_credits_needed:
                    selected_electives.append(elective)
                    current_elective_credits += elective_credit
            
            # Combine core courses and selected electives
            semester_courses = []
            for course in core_courses:
                semester_courses.append({
                    'course_code': course['course_code'],
                    'course_name': course.get('course_name', ''),
                    'credits': course.get('credits', 3),
                    'is_elective': False
                })
            
            for elective in selected_electives:
                semester_courses.append({
                    'course_code': elective['course_code'],
                    'course_name': elective.get('course_name', ''),
                    'credits': elective.get('credits', 3),
                    'is_elective': True
                })
            
            semester_data = {
                'semester': sem,
                'courses': semester_courses,
                'total_credits': core_credits + current_elective_credits,
                'status': 'planned',
                'elective_credits_needed': elective_credits_needed,
                'elective_credits_selected': current_elective_credits,
                'target_credits': target_credits
            }
            
            optimized_plan.append(semester_data)
    
    # Sort plan by semester
    optimized_plan.sort(key=lambda x: x['semester'])
    
    return optimized_plan

# Routes
@app.route('/')
def index():
    return redirect(url_for('login'))

@app.route('/login', methods=['GET', 'POST'])
def login():
    if request.method == 'POST':
        student_id = request.form.get('student_id')
        password = request.form.get('password')
        
        student = student_collection.find_one({'student_id': student_id})
        
        if student and student.get('password') == password:
            session['student_id'] = student_id
            session['name'] = student.get('student_name', 'Student')
            session['branch'] = student.get('branch', '')
            session['semester'] = student.get('semester', 1)
            return redirect(url_for('dashboard'))
        else:
            flash('Invalid credentials. Please try again.', 'error')
    
    return render_template('login.html')

@app.route('/register', methods=['GET', 'POST'])
def register():
    if request.method == 'POST':
        student_name = request.form.get('student_name')
        student_id = request.form.get('student_id')
        password = request.form.get('password')
        branch = request.form.get('branch')
        semester = int(request.form.get('semester'))
        
        # Check if user already exists
        existing_user = student_collection.find_one({'student_id': student_id})
        if existing_user:
            flash('Student ID already exists. Please login.', 'error')
            return redirect(url_for('login'))
        
        # Create new student
        new_student = {
            'student_name': student_name,
            'student_id': student_id,
            'password': password,
            'branch': branch,
            'semester': semester
        }
        
        student_collection.insert_one(new_student)
        session['student_id'] = student_id
        session['name'] = student_name
        session['branch'] = branch
        session['semester'] = semester
        
        return redirect(url_for('course_selection'))
    
    # Get unique branches from the database
    branches = set()
    for course in courses_collection.find({}, {'branch': 1}):
        if 'branch' in course and course['branch']:
            branches.add(course['branch'])
    
    return render_template('register.html', branches=sorted(list(branches)))

@app.route('/course_selection')
def course_selection():
    if 'student_id' not in session:
        return redirect(url_for('login'))
    
    student_id = session['student_id']
    branch = session.get('branch', '')
    selected_semester = session.get('semester', 1)
    
    # Get courses from semester 1 up to the selected semester for the branch
    semester_courses = {}
    for sem in range(1, selected_semester + 1):
        courses = list(courses_collection.find({
            'semester': sem,
            'branch': branch
        }))
        semester_courses[sem] = courses
    
    return render_template('course_selection.html', 
                          student_id=student_id,
                          student_name=session.get('name', ''),
                          branch=branch,
                          selected_semester=selected_semester,
                          semester_courses=semester_courses)

@app.route('/enroll', methods=['POST'])
def enroll():
    if 'student_id' not in session:
        return redirect(url_for('login'))
    
    student_id = session['student_id']
    
    # Debug: Print all form data to see what's being submitted
    print("Form data:", request.form)
    
    # Track processed courses for debugging
    processed_courses = []
    
    # MODIFIED APPROACH: Process all grade fields directly
    for key, value in request.form.items():
        if key.startswith('grade_'):
            # Extract course code from the grade field name
            course_code = key.replace('grade_', '').strip()
            grade = value
            
            if grade != 'N/A':  # Only process if a valid grade is selected
                print(f"Processing course: {course_code} with grade: {grade}")
                
                try:
                    # Check if already enrolled
                    existing_enrollment = enrollment_collection.find_one({
                        'student_id': student_id,
                        'course_code': course_code
                    })
                    
                    if existing_enrollment:
                        # Update grade if already enrolled
                        print(f"Updating existing enrollment for {course_code}")
                        result = enrollment_collection.update_one(
                            {'student_id': student_id, 'course_code': course_code},
                            {'$set': {'grade': grade}}
                        )
                        print(f"Update result: {result.modified_count} document(s) modified")
                    else:
                        # Enroll in course with grade
                        print(f"Creating new enrollment for {course_code}")
                        enrollment_data = {
                            'student_id': student_id,
                            'course_code': course_code,
                            'grade': grade,
                            'enrollment_date': datetime.now()
                        }
                        result = enrollment_collection.insert_one(enrollment_data)
                        print(f"Insert result: {result.inserted_id}")
                        
                        # Verify the insertion
                        verification = enrollment_collection.find_one({'_id': result.inserted_id})
                        if verification:
                            print(f"Verified insertion: {verification}")
                            processed_courses.append(course_code)
                        else:
                            print("Failed to verify insertion")
                except Exception as e:
                    print(f"Error processing enrollment for {course_code}: {str(e)}")
                    flash(f"Error enrolling in course {course_code}: {str(e)}", 'error')
    
    if processed_courses:
        flash(f'Successfully enrolled in {len(processed_courses)} courses.', 'success')
    else:
        flash('No courses were enrolled. Please select grades for courses.', 'warning')
    
    return redirect(url_for('dashboard'))

@app.route('/dashboard')
def dashboard():
    if 'student_id' not in session:
        return redirect(url_for('login'))
    
    student_id = session['student_id']
    student = student_collection.find_one({'student_id': student_id})
    
    if not student:
        session.clear()
        return redirect(url_for('login'))
    
    branch = student.get('branch', '')
    
    # Get enrolled courses
    enrollments = list(enrollment_collection.find({'student_id': student_id}))
    enrolled_courses = []
    
    for enrollment in enrollments:
        course_code = enrollment.get('course_code')
        course = courses_collection.find_one({'course_code': course_code})
        if not course:
            course = e_course_collection.find_one({'course_code': course_code})
        
        if course:
            enrolled_courses.append({
                'course_code': course_code,
                'course_name': course.get('course_name'),
                'credits': course.get('credits'),
                'grade': enrollment.get('grade', 'N/A')
            })
    
    # Get elective courses for the student's branch and sort by credits (descending)
    elective_courses = list(e_course_collection.find({'branch': branch}))
    elective_courses.sort(key=lambda x: x.get('credits', 3), reverse=True)
    
    # Get top 3 recommended electives
    top_electives = get_top_electives(student_id, branch)
    
    # Prepare graph data for visualization
    G = get_course_graph()
    
    # Get completed courses
    completed_courses = [e['course_code'] for e in enrollments if e.get('grade', 'F') not in ['F', 'I', 'N/A']]
    
    # Prepare graph data for D3.js
    nodes = []
    links = []
    
    # Add nodes (courses)
    for node in G.nodes:
        course_data = G.nodes[node].get('data', {})
        nodes.append({
            'id': node,
            'name': course_data.get('course_name', node),
            'credits': course_data.get('credits', 3),
            'completed': node in completed_courses
        })
    
    # Add links (prerequisites)
    for edge in G.edges:
        links.append({
            'source': edge[0],
            'target': edge[1]
        })
    
    graph_data = {
        'nodes': nodes,
        'links': links
    }

    # Ensure proper JSON encoding for JavaScript
    graph_data_json = json.dumps(graph_data)
    
    return render_template('dashboard.html', 
                          student=student, 
                          enrolled_courses=enrolled_courses,
                          elective_courses=elective_courses,
                          top_electives=top_electives,
                          graph_data=graph_data_json)

@app.route('/visualization')
def visualization():
    if 'student_id' not in session:
        return redirect(url_for('login'))
    
    student_id = session['student_id']
    branch = session.get('branch', '')
    
    # Build semester tree
    semester_tree = build_semester_tree(student_id, branch)
    
    # Ensure proper JSON encoding for JavaScript
    graph_data_json = json.dumps(semester_tree)
    
    return render_template('visualization.html', graph_data=graph_data_json)

@app.route('/credit_plan')
def credit_plan():
    if 'student_id' not in session:
        return redirect(url_for('login'))
    
    student_id = session['student_id']
    student = student_collection.find_one({'student_id': student_id})
    
    if not student:
        return redirect(url_for('login'))
    
    branch = student.get('branch', '')
    
    # Use revised backtracking to get optimized plan
    optimized_plan = revised_backtrack_credits(student_id, branch)
    
    return render_template('credit_plan.html', 
                          student=student,
                          plan=optimized_plan)

@app.route('/debug_enrollments')
def debug_enrollments():
    if 'student_id' not in session:
        return redirect(url_for('login'))
    
    student_id = session['student_id']
    
    try:
        # Get all enrollments for the student
        enrollments = list(enrollment_collection.find({'student_id': student_id}))
        
        # Format for display
        formatted_enrollments = []
        for enrollment in enrollments:
            course_code = enrollment.get('course_code')
            course = courses_collection.find_one({'course_code': course_code})
            if not course:
                course = e_course_collection.find_one({'course_code': course_code})
            
            course_name = course.get('course_name', 'Unknown') if course else 'Unknown'
            
            formatted_enrollments.append({
                'course_code': course_code,
                'course_name': course_name,
                'grade': enrollment.get('grade', 'N/A'),
                'enrollment_date': enrollment.get('enrollment_date', 'Unknown')
            })
        
        return render_template('debug_enrollments.html', 
                              enrollments=formatted_enrollments,
                              student_id=student_id)
    except Exception as e:
        return f"Error: {str(e)}"

@app.route('/logout')
def logout():
    session.clear()
    return redirect(url_for('login'))

if __name__ == '__main__':
    app.run(debug=True)
