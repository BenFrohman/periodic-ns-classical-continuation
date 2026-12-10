# Official CI kernel certificate: run 48286157934 on commit f2efd937

`kernel-certificate-run48286157934.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 16278676243) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/periodic-ns-classical-continuation/actions/runs/48286157934 (conclusion: success)
- Commit: f2efd9370ce77e599426b11b63ba8b06779989b6 (main, "Merge pull request #22 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-09 04:55 CT (10:55 UTC)
- Artifact expires on GitHub: 2027-03-09
- Zip SHA-256: ad69a0acb7b90e36452d5d857d9da7559bed1dc672a8016927b7b426e96e3b12

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at f2efd937 are identical to those on `main` when this file was added.

Contents (9 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, all-built.txt, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8383 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 1370 theorems in 90 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 92 of 92 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 46532404788) are unchanged and kept as history.
