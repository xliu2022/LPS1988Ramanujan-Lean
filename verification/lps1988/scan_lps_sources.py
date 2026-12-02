"""Count proof placeholders or axiom declarations in Lean sources outside comments/strings."""
import json
import os
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile
rx = re.compile(r'(?<![\w\x27])(?:sorry|admit|axiom)(?![\w\x27])')
def lean_code(text):
    i = 0
    chunk = 0
    output = []
    length = len(text)
    markers = re.compile(r'--|/-|"')
    while m := markers.search(text, i):
        i = m.start()
        output.append(text[chunk:i])
        if text.startswith("--", i):
            j = text.find("\n", i+2)
            i = length if j < 0 else j
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while depth and i < length:
                a, b = text.find("/-",i), text.find("-/",i)
                if b<0:
                    i=length
                elif a>=0 and a<b:
                    depth+=1; i=a+2
                else:
                    depth-=1; i=b+2
        else:
            i += 1
            while i < length:
                if text[i] == '"':
                    i += 1
                    break
                i += 2 if text[i]=='\\' else 1
        output.append(" ")
        chunk = i
    output.append(text[chunk:])
    return "".join(output)
def project_sources(path):
    excluded = {".git", ".lake", "verification"}
    if path.is_dir():
        for parent, directories, files in os.walk(path):
            ignored = excluded | {"old"} if Path(parent) == path else excluded
            directories[:] = sorted(name for name in directories if name not in ignored)
            for name in sorted(files):
                if name.endswith(".lean"):
                    file = Path(parent, name)
                    yield file.relative_to(path).as_posix(), file.read_text(encoding="utf-8")
        return
    with zipfile.ZipFile(path) as archive:
        # Releases can be zipped with or without an enclosing project directory.
        names = {PurePosixPath(name) for name in archive.namelist()}
        roots = [name.parent for name in names if name.name == "lean-toolchain"
                 and ((name.parent / "lakefile.toml") in names or
                      (name.parent / "lakefile.lean") in names)]
        root = min(roots, key=lambda name: len(name.parts))
        for name in sorted(names):
            if name.suffix != ".lean" or not name.is_relative_to(root):
                continue
            relative = name.relative_to(root)
            if relative.parts[0] != "old" and excluded.isdisjoint(relative.parts):
                yield relative.as_posix(), archive.read(name.as_posix()).decode("utf-8")


if __name__ == "__main__":
    project = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    count = 0
    proof_hits = {}
    challenge_hits = []
    for name, source in project_sources(project):
        count += 1
        hits = rx.findall(lean_code(source))
        if name == "Challenge.lean":
            challenge_hits = hits
        elif hits:
            proof_hits[name] = hits
    print(json.dumps({
        "project_lean_sources": count,
        "matched_sorry_admit_axiom_tokens": len(challenge_hits) + sum(map(len, proof_hits.values())),
        "proof_source_hits": proof_hits,
        "challenge_tokens": challenge_hits,
        "scope": "Project sources outside .git, .lake, verification and the top-level local old/ archive. Counts sorry, admit and axiom outside comments and strings."
    }, indent=2))
    sys.exit(bool(proof_hits))
