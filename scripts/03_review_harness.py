#!/usr/bin/env python3
"""Stage 3: Automated Community Review & Zenodo Readiness Harness for mo-423475.

Synthesizes best practices from:
  - K-Dense-AI/scientific-agent-skills (claim-evidence numerical audit, anti-overclaim check)
  - aradar46/zenodo-publish (4-dimension 100-point Zenodo readiness scoring: Metadata 40%, Structure 25%, Reproducibility 20%, Content 15%)
  - SakanaAI/AI-Scientist-v2 (LaTeX compilation log audit: zero Overfull >10pt, zero Undefined refs/cites)
  - PatrickMassot/leanblueprint (Lean declaration traceability verification against actual .lean source)
"""
import json
import os
import re
import sys


def audit_claim_evidence(tex_path: str, verif_json: str, lean_path: str) -> list[dict]:
    tex = open(tex_path, encoding="utf-8").read()
    v = json.load(open(verif_json, encoding="utf-8"))
    lean_src = open(lean_path, encoding="utf-8").read()

    checks = []
    # 1. Exact numeric claim checks against Stage 1 verification report
    expected_nums = [
        ("Proof SHA-256 digest", v["proof_sha256"]),
        ("Statement SHA-256 digest", v["statement_sha256"]),
        ("Lean lines", f"{v['static_hygiene']['lines']:,}".replace(",", "{,}")),
        ("Lean bytes", f"{v['static_hygiene']['bytes']:,}".replace(",", "{,}")),
        ("Statement lines", str(v["static_hygiene"]["statement_lines"])),
        ("Statement bytes", f"{v['static_hygiene']['statement_bytes']:,}".replace(",", "{,}")),
        ("Theorem/lemma count", str(v["static_hygiene"]["theorem_and_lemma_count"])),
        ("Definition/structure count", str(v["static_hygiene"]["definition_and_structure_count"])),
        ("Instance count", str(v["static_hygiene"]["instance_count"])),
        ("Pigeonhole configs verified", str(v["pigeonhole_verification"]["configs_verified"])),
        ("Manifolds tested", str(v["manifold_constructions_verification"]["manifolds_tested"])),
        ("Total charts glued", str(v["manifold_constructions_verification"]["total_charts_glued"])),
        ("Total grid points checked", f"{v['manifold_constructions_verification']['total_grid_points_checked']:,}".replace(",", "{,}")),
    ]
    for label, val in expected_nums:
        ok = (val in tex) or (val.replace("{,}", ",") in tex) or (val.replace("{,}", "") in tex)
        checks.append({"check": f"Claim-Evidence: {label} ({val})", "pass": ok})

    # 2. Lean declaration traceability check (all 9 top-level declarations)
    decls = [
        "euclidean_norm_le_card_mul_of_forall_abs_le",
        "matToCLM",
        "matToCLM_apply_single",
        "matToCLM_norm_le",
        "exists_small_avoid_lipschitz_closedBall",
        "mfderiv_ne_zero_iff_fderiv_comp_symm",
        "step_perturb",
        "IndState",
        "OMA.solution",
    ]
    missing_decls = [d for d in decls if d not in lean_src]
    missing_in_tex = [d for d in decls if d not in tex]
    checks.append({
        "check": f"Lean declaration traceability ({len(decls)} declarations in .lean & main.tex)",
        "pass": len(missing_decls) == 0 and len(missing_in_tex) == 0,
        "missing_lean": missing_decls,
        "missing_tex": missing_in_tex,
    })

    # 3. Zero spaces inside \code{...} or \tcode{...}
    spaced_code = re.findall(r"\\t?code\{[^}]*\s[^}]*\}", tex)
    checks.append({
        "check": "Zero spaces inside \\code{} / \\tcode{} macros",
        "pass": len(spaced_code) == 0,
        "hits": spaced_code,
    })

    # 4. Attribution & scope honesty check + locked 8-author roster check
    honest_scope = (
        ("pureorapplied" in tex)
        and ("Igor Belegradek" in tex)
        and ("Moishe Kohan" in tex)
        and ("Sudharsan Rajendiran" in tex)
        and ("Hairy Ball" in tex)
    )
    checks.append({
        "check": "Attribution & scope honesty: credits pureorapplied, Belegradek, Kohan, Rajendiran, and notes codomain/rank scope",
        "pass": honest_scope,
    })

    expected_orcids = [
        "0009-0004-8721-354X", "0009-0002-6149-1264", "0009-0002-3372-995X",
        "0009-0004-0913-7297", "0009-0001-2046-7703", "0009-0001-8935-8572",
        "0009-0003-8860-3972", "0009-0003-7762-847X",
    ]
    missing_orcids = [o for o in expected_orcids if o not in tex]
    checks.append({
        "check": "Locked 8-author ORCID roster present in main.tex (including zorda)",
        "pass": len(missing_orcids) == 0 and ("zorda" in tex),
        "missing": missing_orcids,
    })

    # 5. LaTeX typography audit (zero severe overfull hbox > 10pt, zero undefined refs/citations)
    log_path = os.path.splitext(tex_path)[0] + ".log"
    severe_overfull = []
    undef_refs = []
    if os.path.isfile(log_path):
        for line in open(log_path, encoding="utf-8", errors="replace"):
            m = re.search(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", line)
            if m and float(m.group(1)) > 10.0:
                severe_overfull.append(line.strip())
            if "Undefined" in line or "Multiply defined" in line or "LaTeX Error" in line:
                undef_refs.append(line.strip())
    checks.append({"check": "LaTeX zero severe Overfull hbox (>10pt)", "pass": len(severe_overfull) == 0, "hits": severe_overfull})
    checks.append({"check": "LaTeX zero Undefined refs/citations", "pass": len(undef_refs) == 0, "hits": undef_refs})
    return checks


def audit_zenodo_readiness(repo_dir: str) -> dict:
    def exists(rel: str) -> bool:
        return os.path.isfile(os.path.join(repo_dir, rel))

    # 1. Metadata (40%)
    meta_checks = {
        ".zenodo.json exists": exists(".zenodo.json"),
        ".zenodo.json valid schema": False,
        "CITATION.cff exists": exists("CITATION.cff"),
        "LICENSE exists": exists("LICENSE"),
        "README.md exists": exists("README.md"),
    }
    if meta_checks[".zenodo.json exists"]:
        try:
            z = json.load(open(os.path.join(repo_dir, ".zenodo.json"), encoding="utf-8"))
            meta_checks[".zenodo.json valid schema"] = all(
                k in z for k in ("title", "upload_type", "creators", "description", "license")
            )
        except Exception:
            pass

    # 2. Structure (25%)
    junk = []
    abs_paths = []
    secrets_hits = []
    total_bytes = 0
    for root, dirs, files in os.walk(repo_dir):
        if ".git" in dirs:
            dirs.remove(".git")
        for fn in files:
            fp = os.path.join(root, fn)
            total_bytes += os.path.getsize(fp)
            if fn in (".DS_Store", "Thumbs.db") or "__pycache__" in fp:
                junk.append(fp)
            if fn.endswith((".py", ".sh", ".tex", ".md", ".toml", ".yml", ".yaml", ".json")) and fn not in (
                "verification_report.json", "03_review_harness.py", "review_harness_report.json"
            ):
                txt = open(fp, encoding="utf-8", errors="replace").read()
                if re.search(r"/(home|Users)/[A-Za-z0-9_.-]+/", txt):
                    abs_paths.append(os.path.relpath(fp, repo_dir))
                if re.search(r"ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-[A-Za-z0-9]{20,}", txt):
                    secrets_hits.append(os.path.relpath(fp, repo_dir))

    struct_checks = {
        "README entry point clear": exists("README.md"),
        "Ordered scripts/ present": os.path.isdir(os.path.join(repo_dir, "scripts")),
        "Separated lean/ & paper/ & reports/": all(
            os.path.isdir(os.path.join(repo_dir, d)) for d in ("lean", "paper", "reports")
        ),
        "No junk files": len(junk) == 0,
        ".gitignore present": exists(".gitignore"),
    }

    # 3. Reproducibility (20%)
    repro_checks = {
        "lean-toolchain pinned": exists("lean/lean-toolchain"),
        "lakefile.toml present": exists("lean/lakefile.toml"),
        "No hardcoded absolute paths": len(abs_paths) == 0,
        "Makefile / workflow present": exists("Makefile"),
    }

    # 4. Content Policy (15%)
    content_checks = {
        "Repo size < 100MB": total_bytes < 100 * 1024 * 1024,
        "Zero secrets/tokens detected": len(secrets_hits) == 0,
    }

    def pct(d: dict) -> float:
        return 100.0 * sum(1 for v in d.values() if v) / max(1, len(d))

    s_meta, s_struct, s_repro, s_content = pct(meta_checks), pct(struct_checks), pct(repro_checks), pct(content_checks)
    weighted = round(0.40 * s_meta + 0.25 * s_struct + 0.20 * s_repro + 0.15 * s_content, 1)
    return {
        "score": weighted,
        "badge": "READY" if weighted >= 90 else ("NEEDS_WORK" if weighted >= 50 else "NOT_READY"),
        "dimensions": {
            "metadata_40pct": {"score": s_meta, "checks": meta_checks},
            "structure_25pct": {"score": s_struct, "checks": struct_checks},
            "reproducibility_20pct": {"score": s_repro, "checks": repro_checks, "abs_path_files": abs_paths},
            "content_15pct": {"score": s_content, "checks": content_checks, "secret_hits": secrets_hits, "total_bytes": total_bytes},
        },
    }


def main():
    repo_dir = sys.argv[1] if len(sys.argv) > 1 else "."
    tex_path = os.path.join(repo_dir, "paper", "main.tex")
    verif_json = os.path.join(repo_dir, "reports", "verification_report.json")
    lean_path = os.path.join(repo_dir, "lean", "mo-423475.lean")
    out = {
        "paper_review_checks": audit_claim_evidence(tex_path, verif_json, lean_path),
        "zenodo_readiness_audit": audit_zenodo_readiness(repo_dir),
    }
    print(json.dumps(out, indent=2))
    out_path = os.path.join(repo_dir, "reports", "review_harness_report.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    all_paper_ok = all(c["pass"] for c in out["paper_review_checks"])
    assert all_paper_ok, "Paper review checks failed!"
    assert out["zenodo_readiness_audit"]["score"] >= 90.0, (
        f"Zenodo readiness score too low: {out['zenodo_readiness_audit']['score']}"
    )


if __name__ == "__main__":
    main()
