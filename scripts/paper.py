#!/usr/bin/env python3
"""Build a source-only archive and typeset a fresh extraction."""
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
paper = root / "paper"
output = root / "output"
stem = "gsqg-singular"
pdf = output / "pdf" / (stem + ".pdf")
archive = output / (stem + "-tex.zip")
submission = output / (stem + "-hexagon.zip")
pdf.parent.mkdir(parents=True, exist_ok=True)


def require(condition, explanation):
    if not condition:
        raise RuntimeError(explanation)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    files, parts = {}, []

    def visit(name):
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name), name)
        require(name not in files, "Repeated input " + name)
        path = paper / (name + ".tex")
        files[name] = path
        content = re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf8"))
        parts.append(content)
        for child in re.findall(r"\\input\{([^}]+)\}", content):
            visit(child)

    visit("main")
    text = "\n".join(parts)
    labels = Counter(re.findall(r"\\label\{([^}]+)\}", text))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", text))
    bib = Counter(re.findall(r"\\bibitem\{([^}]+)\}", text))
    cited = {k.strip() for items in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", text)
             for k in items.split(",")}
    for key, count in (labels + bib).items():
        require(count == 1, "Repeated key " + key)
    require(refs <= labels.keys(), f"Missing labels {refs - labels.keys()}")
    require(bib.keys() == cited, f"Citation mismatch {bib.keys() ^ cited}")
    print(f"{len(files)} sources, {len(labels)} labels, {len(bib)} references")
    return [*files.values(), paper / "README.md", root / "LICENSE"]


def build():
    files = inputs()
    with tempfile.TemporaryDirectory(dir=output) as directory:
        work = Path(directory)
        for target in (archive, submission):
            package = work / target.name
            with ZipFile(package, "w") as bundle:
                for path in files:
                    if target == submission and path.suffix != ".tex":
                        continue
                    info = ZipInfo(path.name, date_time=(2026, 12, 26, 0, 0, 0))
                    info.external_attr = 0o100644 << 16
                    bundle.writestr(info, path.read_bytes(), compress_type=ZIP_DEFLATED)
            with ZipFile(package, "r") as bundle:
                require(bundle.testzip() is None, "Archive integrity check failed")
                for path in files:
                    if path.suffix == ".tex":
                        require(bundle.read(path.name) == path.read_bytes(), path.name)
        with ZipFile(work / submission.name) as bundle:
            bundle.extractall(work)
        env = dict(os.environ, SOURCE_DATE_EPOCH="1798243200", FORCE_SOURCE_DATE="1",
                   TZ="UTC")
        for _ in range(3):
            run = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                                  "-halt-on-error", "main.tex"], cwd=work, env=env,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                print(run.stdout.decode(errors="replace")[-1700:])
                run.check_returncode()
        log = (work / "main.log").read_text(errors="replace")
        issues = re.findall(r"^(?:!|LaTeX Warning|Overfull|Package (?!epstopdf )\S+ Warning).*",
                            log, re.M)
        require(not issues, "\n".join(issues))
        print(re.search(r"Output written on main\.pdf [^)]*\)", log).group(0))
        shutil.copy2(work / "main.log", output / "paper.log")
        (work / "main.pdf").replace(pdf)
        for target in (archive, submission):
            (work / target.name).replace(target)
    for path in (archive, submission, pdf):
        print(sha256(path), path.relative_to(root))


if __name__ == "__main__":
    build()
