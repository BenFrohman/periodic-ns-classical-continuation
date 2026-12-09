#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# Truth Gate static checks (see TRUTH_GATE.md). Exit code 0 only if every check passes.
#  0. A lock marked `"certifying": false` (re-audit) fails.
#  1. TRUTH_GATE.lock parses and names existing files.
#  2. Semantics.lean declares formal_claim, paper_claim, intended_correspondence (inside the lock region).
#  3. The paper file hash equals the recorded hash, and the quoted paper text occurs verbatim
#     (whitespace-normalised) in the paper file.
#  4. The sha256 of the lock region of Semantics.lean equals the recorded hash (the claim is fixed).
#  5. No sorry / admit / native_decide / `axiom` declaration in any .lean file outside a draft directory
#     (comments and string literals excluded).
#  6. Every additional lock (`additional_locks`) is certifying, covers the whole paper
#     (`"whole_paper": true`), has an empty `still_outside_any_lock`, records the author's sign-off,
#     and its paper hash, lock-region hash, verbatim quotes and per-claim declarations match.
#     A partial lock therefore fails the gate.
#  6b. `explicit_non_claims`: a remark the paper marks "not formalized" is recorded verbatim as a
#     non-claim (never as a result), and every such remark of the paper must be recorded.
import hashlib, json, os, re, sys

import defeq_allowed
import non_claims

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FAIL = []

def fail(msg):
    FAIL.append(msg)
    print("TRUTH GATE FAIL: " + msg)

def sha256_file(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()

def norm(s):
    return re.sub(r"\s+", " ", s).strip()

def strip_comments_strings(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth > 0:
            if src.startswith("/-", i): depth += 1; i += 2; continue
            if src.startswith("-/", i): depth -= 1; i += 2; continue
            i += 1; continue
        if src.startswith("/-", i): depth = 1; i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)

lock_path = os.path.join(ROOT, "TRUTH_GATE.lock")
if not os.path.isfile(lock_path):
    fail("TRUTH_GATE.lock missing"); sys.exit(1)
lock = json.load(open(lock_path))
for k in ["semantics_file", "semantics_module", "paper_path", "paper_sha256",
          "main_theorems", "lock_region_sha256", "draft_dirs", "lean_roots"]:
    if k not in lock: fail(f"TRUTH_GATE.lock lacks key {k}")
if FAIL: sys.exit(1)

# Closed defeq-exception list (author decision, 2026-12-02 3:35 AM CT):
# only these 12 lemmas may have a paper transcription definitionally equal to
# formal_claim. Any other name, a duplicate, or a longer list fails the gate.
for msg in defeq_allowed.validate_defeq_allowed_lists(ROOT):
    fail(msg)

# 0. Re-audit status: a lock marked non-certifying keeps the gate red (see TRUTH_GATE.md).
if lock.get("certifying", True) is not True:
    fail("this lock is NOT certifying (reopened by the re-audit of 2026-11-16): "
         + str(lock.get("reopened_reason", "see TRUTH_GATE.md")))

sem = os.path.join(ROOT, lock["semantics_file"])
if not os.path.isfile(sem):
    fail(f"{lock['semantics_file']} missing"); sys.exit(1)
src = open(sem, encoding="utf-8").read()

# 2. lock region and required declarations
m = re.search(r"^-- TRUTH-GATE LOCK BEGIN\n(.*?)^-- TRUTH-GATE LOCK END\n", src, re.S | re.M)
if not m:
    fail("lock region markers missing in Semantics.lean")
else:
    region = m.group(1)
    for decl in [r"def\s+formal_claim\s*:\s*Prop", r"def\s+paper_claim\s*:\s*Prop",
                 r"theorem\s+intended_correspondence\s*:\s*formal_claim\s*↔\s*paper_claim"]:
        if not re.search(decl, strip_comments_strings(region)):
            fail(f"lock region lacks `{decl}`")
    code_region = strip_comments_strings(region)
    # 2b. paper_claim must not mention formal_claim (no aliasing).
    pm = re.search(r"def\s+paper_claim\s*:\s*Prop\s*:=(.*?)(?=^\s*(?:/--|theorem|def|lemma)\b|\Z)", code_region, re.S | re.M)
    if not pm:
        fail("cannot parse the body of paper_claim")
    elif re.search(r"(?<![\w.'])(TruthGate\.)?formal_claim(?![\w'])", pm.group(1)):
        fail("paper_claim's definition mentions formal_claim (vacuous alias)")
    # 2c. intended_correspondence must have a substantive proof, not rfl / Iff.rfl.
    cm = re.search(r"theorem\s+intended_correspondence\s*:\s*formal_claim\s*↔\s*paper_claim\s*:=(.*)", code_region, re.S)
    if cm:
        body = re.sub(r"\s+", " ", cm.group(1)).strip()
        trivial = {"Iff.rfl", "rfl", "by rfl", "by exact Iff.rfl", "by exact rfl", "by apply Iff.rfl",
                   "by constructor <;> exact id", "⟨id, id⟩", "Iff.intro id id", "by exact ⟨id, id⟩",
                   "by simp", "by simp only [formal_claim, paper_claim]", "by unfold formal_claim paper_claim; rfl",
                   "by unfold formal_claim paper_claim; exact Iff.rfl", "by decide", "by trivial", "by tauto"}
        if body in trivial or re.fullmatch(r"(by\s+)?(exact\s+)?(Iff\.)?rfl", body):
            fail(f"intended_correspondence is proved trivially (`{body}`); a substantive proof is required")
        if re.search(r"(?<![\w.'])(Iff\.rfl|rfl)(?![\w'])", body) and len(body) < 40:
            fail(f"intended_correspondence proof `{body}` is (essentially) rfl")
    got = hashlib.sha256(region.encode("utf-8")).hexdigest()
    if got != lock["lock_region_sha256"]:
        fail(f"lock region sha256 {got} != locked {lock['lock_region_sha256']} "
             "(the locked claim was edited; changing it needs the owner's explicit sign-off and a new lock)")

# 3. paper hash and verbatim quote
pp = os.path.join(ROOT, lock["paper_path"])
if not os.path.isfile(pp):
    fail(f"paper file {lock['paper_path']} missing")
else:
    h = sha256_file(pp)
    if h != lock["paper_sha256"]:
        fail(f"paper sha256 {h} != locked {lock['paper_sha256']}")
    if f"PAPER_SHA256: {lock['paper_sha256']}" not in src:
        fail("Semantics.lean docstring does not record the locked PAPER_SHA256")
    if f"PAPER_PATH: {lock['paper_path']}" not in src:
        fail("Semantics.lean docstring does not record PAPER_PATH")
    if not re.search(r"^PAPER_SECTION: \S", src, re.M):
        fail("Semantics.lean docstring lacks a PAPER_SECTION: field")
    tg = open(os.path.join(ROOT, "TRUTH_GATE.md"), encoding="utf-8").read() if os.path.isfile(os.path.join(ROOT, "TRUTH_GATE.md")) else ""
    if not tg:
        fail("TRUTH_GATE.md missing")
    elif lock["paper_sha256"] not in tg or lock["paper_path"] not in tg:
        fail("TRUTH_GATE.md does not record the locked paper path and sha256")
    quotes = re.findall(r"PAPER_QUOTE_BEGIN\n(.*?)\nPAPER_QUOTE_END", src, re.S)
    if not quotes:
        fail("no PAPER_QUOTE_BEGIN/END block in Semantics.lean")
    paper = norm(open(pp, encoding="utf-8", errors="replace").read())
    for q in quotes:
        if norm(q) not in paper:
            fail("quoted paper text not found verbatim in the paper file: " + norm(q)[:120])
        if tg and norm(q) not in norm(tg):
            fail("TRUTH_GATE.md does not carry the verbatim paper quote")

# 6. additional locks: no partial lock passes
for ex in lock.get("additional_locks", []):
    name = ex.get("name", "?")
    missing = [k for k in ["semantics_file", "semantics_module", "audit_file", "paper_path", "paper_sha256",
                           "claims", "main_theorems", "lock_region_sha256"] if k not in ex]
    for k in missing:
        fail(f"additional lock {name}: lacks key {k}")
    if missing:
        continue
    outside = ex.get("still_outside_any_lock", [])
    if ex.get("certifying") is not True:
        fail(f"additional lock {name}: NOT certifying (partial lock): " + str(ex.get("reopened_reason", "")))
    if ex.get("whole_paper") is not True:
        fail(f"additional lock {name}: whole_paper is not true (the locks do not yet cover the whole paper)")
    if outside:
        fail(f"additional lock {name}: {len(outside)} paper statement group(s) still outside any lock: "
             + "; ".join(str(o)[:90] for o in outside))
    if ex.get("certifying") is True and not (isinstance(ex.get("signoff"), dict) and ex["signoff"].get("words")):
        fail(f"additional lock {name}: certifying without a recorded author sign-off (signoff.words)")
    if not os.path.isfile(os.path.join(ROOT, ex["audit_file"])):
        fail(f"additional lock {name}: audit file {ex['audit_file']} missing")
    esem = os.path.join(ROOT, ex["semantics_file"])
    if not os.path.isfile(esem):
        fail(f"additional lock {name}: {ex['semantics_file']} missing"); continue
    esrc = open(esem, encoding="utf-8").read()
    em = re.search(r"^-- TRUTH-GATE LOCK BEGIN\n(.*?)^-- TRUTH-GATE LOCK END\n", esrc, re.S | re.M)
    if not em:
        fail(f"additional lock {name}: lock region markers missing in {ex['semantics_file']}")
    else:
        eregion = em.group(1)
        egot = hashlib.sha256(eregion.encode("utf-8")).hexdigest()
        if egot != ex["lock_region_sha256"]:
            fail(f"additional lock {name}: lock region sha256 {egot} != locked {ex['lock_region_sha256']}")
        ecode = strip_comments_strings(eregion)
        for cid in ex["claims"]:
            c = re.escape(cid)
            for decl in [rf"def\s+formal_claim_{c}\s*:\s*Prop", rf"def\s+paper_claim_{c}\s*:\s*Prop",
                         rf"theorem\s+intended_correspondence_{c}\s*:\s*formal_claim_{c}\s*↔\s*paper_claim_{c}"]:
                if not re.search(decl, ecode):
                    fail(f"additional lock {name}: lock region lacks `{decl}`")
            if cid not in ex["main_theorems"] or not ex["main_theorems"][cid]:
                fail(f"additional lock {name}: no main theorem recorded for claim {cid}")
    epp = os.path.join(ROOT, ex["paper_path"])
    if not os.path.isfile(epp):
        fail(f"additional lock {name}: paper file {ex['paper_path']} missing"); continue
    if sha256_file(epp) != ex["paper_sha256"]:
        fail(f"additional lock {name}: paper sha256 {sha256_file(epp)} != locked {ex['paper_sha256']}")
    if f"PAPER_SHA256: {ex['paper_sha256']}" not in esrc:
        fail(f"additional lock {name}: {ex['semantics_file']} does not record the locked PAPER_SHA256")
    equotes = re.findall(r"PAPER_QUOTE_BEGIN\n(.*?)\nPAPER_QUOTE_END", esrc, re.S)
    if not equotes:
        fail(f"additional lock {name}: no PAPER_QUOTE_BEGIN/END block")
    epaper = norm(open(epp, encoding="utf-8", errors="replace").read())
    for q in equotes:
        if norm(q) not in epaper:
            fail(f"additional lock {name}: quoted paper text not found verbatim in the paper: " + norm(q)[:120])

# 6b. explicit non-claims: remarks the paper itself marks "not formalized" are recorded, not locked.
_nc = [("main lock", lock.get("explicit_non_claims"))] + \
      [(ex.get("name", "?"), ex.get("explicit_non_claims")) for ex in lock.get("additional_locks", [])]
_pp = os.path.join(ROOT, lock["paper_path"])
if os.path.isfile(_pp):
    for msg in non_claims.validate_explicit_non_claims(_nc, open(_pp, encoding="utf-8", errors="replace").read()):
        fail(msg)

# 5. forbidden tokens outside draft directories
drafts = [d.strip("/") for d in lock["draft_dirs"]]
tok = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|public\s+)*axiom\s", re.M)
bad = 0
for r in lock["lean_roots"]:
    base = os.path.join(ROOT, r)
    paths = [base] if os.path.isfile(base) else [
        os.path.join(dp, f) for dp, dn, fs in os.walk(base) if ".lake" not in dp for f in fs if f.endswith(".lean")]
    for p in sorted(paths):
        rel = os.path.relpath(p, ROOT)
        if any(rel == d or rel.startswith(d + "/") for d in drafts):
            continue
        code = strip_comments_strings(open(p, encoding="utf-8").read())
        for mm in tok.finditer(code):
            line = code.count("\n", 0, mm.start()) + 1
            fail(f"forbidden token `{(mm.group(1) or 'axiom')}` at {rel}:{line}"); bad += 1
print(f"TRUTH GATE STATIC: scanned roots {lock['lean_roots']} (draft dirs exempt: {drafts}); {bad} forbidden tokens")

if FAIL:
    print(f"TRUTH GATE STATIC FAIL ({len(FAIL)} problems)"); sys.exit(1)
print("TRUTH GATE STATIC PASS")
