# Geometric Rigidity of Fundamental Physical Parameters (GRFP)

Research programme investigating whether joint quantum admissibility and integrable cosmological geometry constrain fundamental physical parameters. The initial Lean module proves conditional algebraic consequences, not physical selection. Python enumerates triangular-level weak-angle candidates using exact rational arithmetic; the illustrative benchmark is not a precision electroweak fit.

## Verification
Upload the root files, then create `.github/workflows/verification.yml` using the supplied YAML. One sequential GitHub Actions job runs Lean, Python and the consolidated report. Download the `GRFP-research-report` artifact, including the generated Lake manifest; commit that manifest for reproducibility. Nanoda is an explicit blocked milestone until a compatible pinned exporter and independent checker are integrated. Requesting it before integration fails the overall report. No local Lean runs required.

The initial project uses Mathlib v4.36.0. No core cache split yet: the seed is small. Explicit `#print axioms` registrations are required for every new research theorem; the report dynamically audits these registrations. Add a cache split when the core grows. The report distinguishes conditional algebra, numerical checks and open physical hypotheses.
