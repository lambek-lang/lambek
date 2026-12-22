#!/usr/bin/env python3
"""Strip external x86-model dependencies for standalone container builds."""

import json
import pathlib
import re

lakefile = pathlib.Path("lakefile.toml")
text = lakefile.read_text()
text = re.sub(
    r'\n\[\[require\]\]\nname = "x86(?:-user|-demo)?"[\s\S]*?(?=\n\[\[|\Z)',
    "\n",
    text,
)
text = re.sub(
    r'\n\[\[lean_lib\]\]\nname = "LambekX86(?:Proof|Check)"[\s\S]*?(?=\n\[\[|\Z)',
    "\n",
    text,
)
lakefile.write_text(text)

# LambekFixtureTests.X86 imports LambekX86Proof; drop it so standalone builds
# without x86-model can still build LambekFixtureTests.{Spec,Backend}.
pathlib.Path("lean/LambekFixtureTests/X86.lean").unlink(missing_ok=True)

manifest = pathlib.Path("lake-manifest.json")
data = json.loads(manifest.read_text())
data["packages"] = []
manifest.write_text(json.dumps(data, indent=1) + "\n")
