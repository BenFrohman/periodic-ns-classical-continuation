#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# Explicit non-claims of a lock (see TRUTH_GATE.md, section "Explicit non-claims").
#
# A lock may record, in `explicit_non_claims`, a remark of the paper that the paper itself marks
# "not formalized". Such a remark is not a result and is not locked. This check keeps the record
# honest in both directions:
#   * every recorded non-claim has an id, a reason and a verbatim `paper_quote` that occurs in the
#     paper, says "not formalized" itself, and names no Lean declaration (no \lean{...});
#   * every `remark` environment of the paper whose title says "not formalized" is covered by a
#     recorded non-claim (so a remark cannot be left out of the lock silently).
# Nothing here lets a result or a Lean statement be left outside the locks: the list
# `still_outside_any_lock` must still be empty (truth_gate_check.py, rule 6).
import re


def _norm(s):
    return re.sub(r"\s+", " ", s).strip()


REMARK_RE = re.compile(r"\\begin\{remark\}\[([^\]]*)\](.*?)\\end\{remark\}", re.S)


def not_formalized_remarks(paper_text):
    """The normalised bodies of the paper's remarks whose title says 'not formalized'."""
    return [_norm(body) for title, body in REMARK_RE.findall(paper_text)
            if "not formalized" in title.lower()]


def validate_explicit_non_claims(lock_names_entries, paper_text):
    """lock_names_entries: list of (lock name, explicit_non_claims list or None).
    Returns a list of error strings (empty if everything is in order)."""
    errors, quotes = [], []
    paper = _norm(paper_text)
    seen_ids = set()
    for lock, entries in lock_names_entries:
        if entries is None:
            continue
        if not isinstance(entries, list):
            errors.append(f"{lock}: explicit_non_claims must be a list")
            continue
        for e in entries:
            eid = e.get("id") if isinstance(e, dict) else None
            if not eid or not isinstance(eid, str):
                errors.append(f"{lock}: an explicit non-claim has no id"); continue
            if eid in seen_ids:
                errors.append(f"{lock}: duplicate explicit non-claim id {eid}")
            seen_ids.add(eid)
            q = _norm(e.get("paper_quote", ""))
            if not q:
                errors.append(f"{lock}: explicit non-claim {eid} has no paper_quote"); continue
            if not str(e.get("reason", "")).strip():
                errors.append(f"{lock}: explicit non-claim {eid} has no reason")
            if q not in paper:
                errors.append(f"{lock}: explicit non-claim {eid}: paper_quote not found verbatim in the paper")
                continue
            if "not formalized" not in q.lower():
                errors.append(f"{lock}: explicit non-claim {eid}: the quoted paper text does not say "
                              "'not formalized'; only remarks the paper itself marks as not formalized "
                              "can be recorded as non-claims")
            if "\\lean{" in q:
                errors.append(f"{lock}: explicit non-claim {eid}: the quoted paper text names a Lean "
                              "declaration (\\lean{...}); a statement about a Lean declaration is a claim "
                              "and must be locked")
            quotes.append(q)
    for body in not_formalized_remarks(paper_text):
        if not any(q in body for q in quotes):
            errors.append("a remark of the paper marked 'not formalized' is not recorded as an explicit "
                          "non-claim in any lock: " + body[:100])
    return errors
