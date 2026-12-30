"""Checks in a second that the faults for the journeys of the Specter board and for hostile input still fit the
sources: each old text must occur exactly once. Only the full gate runs these faults."""
import ast
from pathlib import Path

SIGNER = Path(__file__).resolve().parent.parent
# The script, and how many fields come before the triples of file, old text and new text.
LISTS = [("journeys/disco/signer_faults.py", 3), ("scripts/hostile_faults.py", 2)]

bad = count = 0
for script, first in LISTS:
    tree = ast.parse((SIGNER / script).read_text())
    [faults] = [ast.literal_eval(node.value) for node in tree.body
                if isinstance(node, ast.Assign) and node.targets[0].id == "FAULTS"]
    for fault in faults:
        count += 1
        texts = {}
        # Hostile input has one file for each fault, and then only pairs.
        edits = fault[first:]
        step = 3 if script.startswith("journeys") else 2
        for i in range(0 if step == 3 else 1, len(edits), step):
            file, old, new = edits[i:i + 3] if step == 3 else (edits[0], *edits[i:i + 2])
            text = texts.setdefault(file, (SIGNER / file).read_text())
            if text.count(old) != 1:
                print(f"FAIL {script}: {fault[0]} {fault[1]}: a text occurs {text.count(old)} times in {file}")
                bad += 1
            texts[file] = text.replace(old, new)
print(f"{count} more faults, {bad} texts that do not fit")
raise SystemExit(bool(bad))
