#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# Closed Truth Gate defeq-exception list (see TRUTH_GATE.md and
# scripts/defeq_allowed_lemmas.txt).
#
# Benjamin Stanley Frohman, Dec 2, 2026, 3:35 AM CT (America/Chicago):
# "Relax the gate rule for these 12 lemmas"
#
# This module is the mechanical authority for that closed list. CI fails
# if scripts/defeq_allowed_lemmas.txt or PeriodicNSContinuation/TruthGateDefeqAllowed.lean
# contains any other name, a duplicate, or more than these 12.
import os, re

# Canonical closed set. Do not add a name here without a new author decision.
CANONICAL_DEFEQ_ALLOWED = frozenset([
    "PeriodicNSContinuation.eq_zero_of_deriv_le_mul",
    "PeriodicNSContinuation.riccati_barrier_Ioo",
    "PeriodicNSContinuation.cubic_riccati_barrier",
    "PeriodicNSContinuation.exp_gronwall_Ioo",
    "PeriodicNSContinuation.gronwall_integrating_factor",
    "PeriodicNSContinuation.uniform_cubic_rate_false_of_scaling",
    "PeriodicNSContinuation.inner_perpPart",
    "PeriodicNSContinuation.abs_cfDepletion_le",
    "PeriodicNSContinuation.cfDepletion_le_of_holder",
    "PeriodicNSContinuation.tetherForm_zero",
    "PeriodicNSContinuation.tetherGeometricControl_zero",
    "PeriodicNSContinuation.hasDerivAt_vortDir_lagrangian",
])

TXT_REL = "scripts/defeq_allowed_lemmas.txt"
LEAN_REL = "PeriodicNSContinuation/TruthGateDefeqAllowed.lean"
NAME_RE = re.compile(r"^PeriodicNSContinuation\.[A-Za-z][A-Za-z0-9_]*$")
LEAN_STRING_RE = re.compile(r'"((?:PeriodicNSContinuation\.)?[^"]+)"')


def _fail_if_not_canonical(label, names, errors):
    if not isinstance(names, list):
        errors.append(f"{label}: internal error (expected a list)")
        return
    if len(names) != len(set(names)):
        dup = sorted({n for n in names if names.count(n) > 1})
        errors.append(f"{label}: duplicate name(s): " + ", ".join(dup))
    bad = [n for n in names if not NAME_RE.match(n)]
    if bad:
        errors.append(f"{label}: name(s) not of the form PeriodicNSContinuation.<ident>: "
                      + ", ".join(bad))
    got = set(names)
    extra = sorted(got - CANONICAL_DEFEQ_ALLOWED)
    missing = sorted(CANONICAL_DEFEQ_ALLOWED - got)
    if extra:
        errors.append(f"{label}: contains name(s) outside the author's closed list of 12: "
                      + ", ".join(extra))
    if missing:
        errors.append(f"{label}: missing name(s) from the author's closed list of 12: "
                      + ", ".join(missing))
    if len(got) > 12 or len(names) > 12:
        errors.append(f"{label}: has {max(len(got), len(names))} names (more than the closed list of 12)")


def parse_txt(text):
    names = []
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if line:
            names.append(line)
    return names


def parse_lean(text):
    """Names quoted in `defeqAllowedLemmaStrings`. Fails closed: any quoted
    name in that definition is collected, including names that are not in
    PeriodicNSContinuation.* so the canonical-set check can reject them."""
    m = re.search(
        r"def\s+defeqAllowedLemmaStrings\s*:\s*List\s+String\s*:=(.*?)(?=\nend\b|\ndef\s|\ntheorem\s|\nlemma\s|\Z)",
        text, re.S)
    if not m:
        return None
    return [q for q in LEAN_STRING_RE.findall(m.group(1))]


def validate_defeq_allowed_lists(root):
    """Return a list of error strings. Empty means the lists match the closed set of 12."""
    errors = []
    if len(CANONICAL_DEFEQ_ALLOWED) != 12:
        errors.append("internal CANONICAL_DEFEQ_ALLOWED does not have exactly 12 names")
    txt_path = os.path.join(root, TXT_REL)
    lean_path = os.path.join(root, LEAN_REL)
    if not os.path.isfile(txt_path):
        errors.append(f"{TXT_REL} missing")
    else:
        with open(txt_path, encoding="utf-8") as f:
            _fail_if_not_canonical(TXT_REL, parse_txt(f.read()), errors)
    if not os.path.isfile(lean_path):
        errors.append(f"{LEAN_REL} missing")
    else:
        with open(lean_path, encoding="utf-8") as f:
            parsed = parse_lean(f.read())
        if parsed is None:
            errors.append(f"{LEAN_REL}: cannot parse defeqAllowedLemmaStrings")
        else:
            _fail_if_not_canonical(LEAN_REL, parsed, errors)
    return errors


def is_defeq_allowed(name):
    return name in CANONICAL_DEFEQ_ALLOWED
