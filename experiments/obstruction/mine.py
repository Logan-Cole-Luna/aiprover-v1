"""Residual goals of the final files ("unsolved goals" errors), clustered by target shape.

    python3 -I -c 'import sys;sys.path.insert(0,"experiments/obstruction");import mine;mine.main()'
"""

import collections
import difflib
import json
import re

try:
    from common import failures
except ModuleNotFoundError:
    from experiments.obstruction.common import failures

DIAG = re.compile(r"(?m)^\S+\.lean:\d+:\d+: (?:error|warning|info)(?:\([^)]*\))?:")
TOKEN = re.compile(r"[^\W\d][\w'.₀-₉]*|\d+|\S", re.U)


def goals(check):
    """(hypothesis names, target) of every goal listed by an unsolved-goals error."""
    text = (check or {}).get("diagnostics") or "" if isinstance(check, dict) else ""
    marks = list(DIAG.finditer(text))
    for i, m in enumerate(marks):
        chunk = text[m.end(): marks[i + 1].start() if i + 1 < len(marks) else len(text)]
        if not chunk.lstrip().startswith("unsolved goals"):
            continue
        for block in re.split(r"\n\s*\n", chunk.lstrip()[len("unsolved goals"):]):
            if "⊢" not in block:
                continue
            context, target = block.split("⊢", 1)
            names = set()
            for line in context.split("\n"):
                found = re.match(r"^([^\s:][^:]*?) :", line)
                if found and not line.startswith("case "):
                    names |= set(found[1].split())
            yield names, " ".join(target.split())


def shape(names, target, own):
    """Locals become v, the problem's own declarations F, numerals n."""
    bound = set(names)
    for group in re.findall(r"(?:∀|∃|∑|∏|fun|λ)\s*\(?([^,:=↦∈()]+)", target):
        bound |= set(group.split())
    out = []
    for t in TOKEN.findall(target):
        head = t.split(".")[0]
        if head in bound:
            out.append("v" + t[len(head):])
        elif t in own or t.split(".")[-1] in own or head in own:
            out.append("F")
        elif t.isdigit():
            out.append(t if t in ("0", "1") else "n")
        else:
            out.append(t)
    return tuple(out)


def own_names(F):
    own = collections.defaultdict(set)
    for (uuid, _), r in F.items():
        for x in r["samples"]:
            setting = re.search(r"```lean\n(.*?)```", x["prompt"], re.S)
            if setting:
                own[uuid] |= {n.split(".")[-1] for n in re.findall(r"(?m)^\s*(?:def|abbrev|inductive|structure|class)\s+([^\s({\[:]+)", setting[1])}
                own[uuid] |= set(re.findall(r"(?m)^namespace\s+(\S+)", setting[1]))
    return own


def collect():
    F = failures()
    own = own_names(F)
    items, covered = {}, set()
    for key, r in F.items():
        for x in r["samples"]:
            for names, target in goals(x.get("check")):
                covered.add(key)
                s = shape(names, target, own[key[0]])
                # Too small to say anything: fewer than 5 tokens.
                if len(s) < 5:
                    continue
                items.setdefault((key, s), {"lemma": key[1], "problem": key[0], "run": x["run"], "target": target, "shape": s})
    return F, list(items.values()), covered


def cluster(items, threshold):
    """Greedy: a goal joins the first cluster whose first shape is similar enough."""
    clusters = []
    for it in sorted(items, key=lambda i: (len(i["shape"]), i["shape"])):
        for c in reversed(clusters):
            a = c[0]["shape"]
            if len(it["shape"]) > len(a) / threshold * 1.0 + 3:
                continue
            m = difflib.SequenceMatcher(None, a, it["shape"], autojunk=False)
            if m.real_quick_ratio() >= threshold and m.quick_ratio() >= threshold and m.ratio() >= threshold:
                c.append(it)
                break
        else:
            clusters.append([it])
    return clusters


def support(c):
    return len({(i["problem"], i["lemma"]) for i in c}), len({i["problem"] for i in c}), len({i["run"] for i in c})


def main():
    F, items, covered = collect()
    print(f"failed lemmas {len(F)}; with an unsolved goal in a final file {len(covered)} ({len(covered)/len(F):.0%}); "
          f"problems {len({k[0] for k in covered})}; distinct goals {len(items)}")
    for threshold in (1.0, 0.85):
        cs = cluster(items, threshold)
        three = [c for c in cs if support(c)[0] >= 3]
        print(f"\nsimilarity {threshold}: clusters with >=3 lemmas {len(three)}; spanning >=2 problems "
              f"{sum(support(c)[1] >= 2 for c in three)}; spanning >=2 runs {sum(support(c)[2] >= 2 for c in three)}")
        three.sort(key=lambda c: (-support(c)[0], -support(c)[1]))
        json.dump([{"support": support(c), "goals": c} for c in three],
                  open(f"experiments/obstruction/clusters_{int(threshold*100)}.json", "w"), indent=1, ensure_ascii=False)
        for n, c in enumerate(three[:30], 1):
            print(f"C{n} lemmas/problems/runs={support(c)} :: {c[0]['target'][:170]}")
