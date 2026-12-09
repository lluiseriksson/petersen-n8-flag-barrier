#!/usr/bin/env python3
"""Strict AST zero-float & zero-scientific-import auditor for verify_petersen_n8_barrier_exact_q.py."""
import ast
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "cvxpy", "torch", "jax", "pandas", "decimal"}
FORBIDDEN_CALLS = {"float", "complex"}

path = sys.argv[1] if len(sys.argv) > 1 else "verify_petersen_n8_barrier_exact_q.py"
with open(path, "r", encoding="utf-8") as fp:
    tree = ast.parse(fp.read(), filename=path)

float_lits = 0
float_calls = 0
div_ops = 0
bad_imports = 0

for node in ast.walk(tree):
    if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
        float_lits += 1
        print(f"  FLOAT LITERAL line {node.lineno}: {node.value!r}")
    elif isinstance(node, ast.Call):
        if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
            float_calls += 1
            print(f"  FLOAT CALL line {node.lineno}: {node.func.id}")
    elif isinstance(node, ast.Div):
        div_ops += 1
        print(f"  TRUE-DIV `/` line {node.lineno}")
    elif isinstance(node, ast.Import):
        for alias in node.names:
            if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
                print(f"  FORBIDDEN IMPORT line {node.lineno}: {alias.name}")
    elif isinstance(node, ast.ImportFrom):
        if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
            bad_imports += 1
            print(f"  FORBIDDEN FROM-IMPORT line {node.lineno}: {node.module}")

print(f"AST AUDIT ({path}): float_lits={float_lits}, float_calls={float_calls}, true_div={div_ops}, bad_imports={bad_imports}")
assert float_lits == 0 and float_calls == 0 and div_ops == 0 and bad_imports == 0, "AST ZERO-FLOAT AUDIT FAILED!"
print("AST AUDIT RESULT: (0, 0, 0) + 0 true-div PASS!")
