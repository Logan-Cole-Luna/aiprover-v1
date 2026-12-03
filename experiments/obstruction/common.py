"""Failed AIProver lemmas (by provenance) and their failed samples."""

import collections
import glob
import json

REAL = ("sorry", "error", "empty", "rejected")


def failures(root="aiprover-results/results"):
    rows = json.load(open("experiments/cti/premise_out/rows.json"))
    own = {(r["uuid"], r["name"]) for i, r in enumerate(rows, 1) if r["provenance"] == "aiprover" or i in (1, 6, 9, 10, 11, 92)}
    lemmas = collections.defaultdict(lambda: {"ok": 0, "samples": []})
    for f in sorted(glob.glob(f"{root}/*/trace.json")):
        d = json.load(open(f))
        uuid = (d.get("problem") or {}).get("uuid")
        toolchain = (d.get("lean_environment") or {}).get("toolchain", "")
        for s in d["steps"]:
            if s.get("backend") != "aiprover" or not isinstance(s.get("samples"), list):
                continue
            r = lemmas[uuid, s.get("lemma")]
            for x in s["samples"]:
                r["ok"] += x.get("status") == "verified"
                if x.get("status") in REAL:
                    r["samples"].append({**x, "run": f.split("/")[-2], "toolchain": toolchain, "prompt": s.get("prompt") or ""})
    return {k: r for k, r in lemmas.items() if not r["ok"] and r["samples"] and k not in own}
