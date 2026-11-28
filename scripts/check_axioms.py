"""Check the kernel-reported axioms of the main theorem and five companion results."""
import re
import subprocess
import sys

prefix = "SpaceTimeOptimality.Optimality."
theorems = [
    "planeNVB_instanceOptimality_of_spatialEstimates",
    "planeNVB_discreteQuasiInterpolation",
    "planeNVB_shape_uniform_augmented_infSup",
    "planeNVB_shape_uniform_quasiBest",
    "planeNVB_shape_uniform_reliability_efficiency",
    "planeNVB_spatial_stability_reduction_of_shapeBound",
]
names = [prefix + theorem for theorem in theorems]
commands = ["import SpaceTimeOptimality.Optimality.PlanarInstanceOptimalityOfSpatialEstimates"]
commands.extend("#print axioms " + name for name in names)
result = subprocess.run(
    ["lake", "env", "lean", "--stdin"], input="\n".join(commands) + "\n",
    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
)
print(result.stdout, end="")
if result.returncode:
    sys.exit(result.returncode)
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
if [name for name, _ in reports] != names:
    sys.exit("Missing or unexpected axiom report")
for name, axioms in reports:
    if {axiom.strip() for axiom in axioms.split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit("Unexpected axioms for " + name)
