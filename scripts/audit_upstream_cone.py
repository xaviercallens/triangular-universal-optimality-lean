#!/usr/bin/env python3
"""Audit du cone de dependances de OAI.AtomicTriangular.universal_energy_minimum.
Usage: python3 -I scripts/audit_upstream_cone.py [racine_lean_amont]
Stdlib uniquement. Lecture seule."""
import os, re, sys
from collections import defaultdict, Counter

ROOT = sys.argv[1] if len(sys.argv) > 1 else "/mnt/data/xdev-cache/openai-math-src/repo/lean"
TRI = os.path.join(ROOT, "OAI", "Analysis", "Triangular")
THEOREM = "universal_energy_minimum"

def mod_of(path):
    return os.path.relpath(path, ROOT)[:-5].replace(os.sep, ".")

def path_of(mod):
    return os.path.join(ROOT, *mod.split(".")) + ".lean"

IMPORT_RE = re.compile(r"^import\s+(\S+)", re.M)
DECL_RE = re.compile(r"^(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|structure|abbrev)\s+([^\s:({\[]+)", re.M)

def strip_comments(s):
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)

def parse(mod):
    p = path_of(mod)
    raw = open(p, encoding="utf-8").read()
    s = strip_comments(raw)
    imps = IMPORT_RE.findall(s)
    decls = Counter(k for k, _ in DECL_RE.findall(s))
    return imps, decls, raw

# 1. racine : module qui declare universal_energy_minimum dans OAI.Analysis.Triangular
roots = []
for dp, _, fs in os.walk(TRI):
    for f in fs:
        if f.endswith(".lean"):
            t = open(os.path.join(dp, f), encoding="utf-8").read()
            if re.search(r"theorem\s+" + THEOREM + r"\b", t):
                roots.append(mod_of(os.path.join(dp, f)))
roots.sort()
print("Modules declarant", THEOREM, "sous OAI/Analysis/Triangular:", roots)
root = "OAI.Analysis.Triangular.Energy.Universal"
assert root in roots, "racine attendue absente"

# 2. cone (imports OAI.* uniquement ; Mathlib ignore)
graph, info, ext = {}, {}, set()
stack = [root]
while stack:
    m = stack.pop()
    if m in graph:
        continue
    imps, decls, raw = parse(m)
    oai = [i for i in imps if i.startswith("OAI.")]
    ext.update(i for i in imps if not i.startswith("OAI."))
    graph[m] = oai
    info[m] = (decls, raw)
    stack.extend(oai)

def classify(m, raw):
    parts = m.split(".")
    sub = parts[3] if len(parts) > 3 and parts[:3] == ["OAI", "Analysis", "Triangular"] else "(hors Triangular)"
    if sub in ("Certificate", "Signs", "Taylor", "Envelope"):
        return "numerical-certificate"
    if sub in ("Schwartz", "Energy") or re.search(r"Poisson|Fourier|Schwartz|Spectral|Theta", m):
        return "Fourier-Poisson"
    if re.search(r"decide \+kernel|native_decide|interval_cases", raw):
        return "numerical-certificate"
    return "structural"

cls = {m: classify(m, info[m][1]) for m in graph}
print("\nRacine:", root, "| modules dans le cone:", len(graph), "| imports externes distincts:", sorted(ext))
print("\n== Comptes par classe ==")
cc = Counter(cls.values())
for k in sorted(cc):
    print(f"  {k:24s} {cc[k]}")
print("\n== Comptes par sous-repertoire de Triangular ==")
sc = Counter()
for m in graph:
    parts = m.split(".")
    sc[parts[3] if len(parts) > 4 else "(racine)" if len(parts) == 4 else "(hors)"] += 1
for k in sorted(sc):
    print(f"  {k:14s} {sc[k]}")
tot = Counter()
for m in graph:
    tot.update(info[m][0])
print("\n== Declarations de haut niveau dans le cone ==")
for k in sorted(tot):
    print(f"  {k:10s} {tot[k]}")
print("\n== Marqueurs de confiance dans le cone ==")
for pat in (r"\bsorry\b", r"^\s*axiom\s", r"native_decide", r"decide \+kernel", r"Lean\.ofReduceBool"):
    n = sum(len(re.findall(pat, strip_comments(info[m][1]), re.M)) for m in graph)
    print(f"  {pat:22s} {n}")

# 3. arbre (DFS, chaque module developpe une seule fois)
print("\n== Arbre des modules (imports OAI, premiere occurrence developpee; * = deja vu) ==")
seen = set()
def show(m, depth):
    mark = "" if m not in seen else " *"
    print("  " * depth + m.replace("OAI.Analysis.Triangular.", "T.") + f" [{cls[m]}]" + mark)
    if m in seen:
        return
    seen.add(m)
    for c in sorted(graph[m]):
        show(c, depth + 1)
show(root, 0)

# 4. liste par classe
print("\n== Modules par classe ==")
for k in sorted(cc):
    print(f"-- {k} ({cc[k]})")
    for m in sorted(x for x in graph if cls[x] == k):
        d = info[m][0]
        print(f"   {m}  thm/lem={d['theorem']+d['lemma']} def/struct/abbrev={d['def']+d['structure']+d['abbrev']}")

# 5. modules Triangular hors cone
allmods = set()
for dp, _, fs in os.walk(TRI):
    for f in fs:
        if f.endswith(".lean"):
            allmods.add(mod_of(os.path.join(dp, f)))
out = sorted(allmods - set(graph))
print(f"\n== Modules de OAI/Analysis/Triangular hors du cone: {len(out)} / {len(allmods)} ==")
for m in out:
    print("  ", m)
