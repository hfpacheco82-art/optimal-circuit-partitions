# Structure and Geometry of Optimal Circuit Partitions in Opened Cubic Networks

Lean 4 formalization companion to the article by Hélio Pacheco.

- Article and formalization package on Zenodo: https://doi.org/10.5281/zenodo.25380897
- Earlier preprint: https://doi.org/10.5281/zenodo.25022681

The package contains the complete Lean 4 sources formalizing the 33 numbered
statements of the article (Sections 2.1–11.3), an article-to-Lean map
(`ARTICLE_LEAN_MAP.tsv`), and replay and audit scripts.

Requirements: Lean 4.19.0 (6caaee842e94) and Mathlib at commit
c44e0c8ee63ca166450922a373c7409c5d26b00b, with the dependency revisions in
`mathlib-lake-manifest.json`. A clean replay compiles 488 modules and audits
6,606 theorem declarations; the transitive axioms are exactly `propext`,
`Classical.choice` and `Quot.sound`.

## Reproduce

1. Extract the archive to a clean directory and run `sha256sum -c SHA256SUMS.txt`.
2. Set `TIR3_TOOLCHAIN` and `TIR3_MATHLIB` to the absolute locations of the
   pinned Lean distribution and built Mathlib checkout.
3. Run `bash replay.sh 3` to build the local sources and check transitive axioms.
4. Run `bash verify_article.sh` for the statement types and per-statement
   transitive axioms.

## Licence

Apache License 2.0. See `LICENSE`.

## AI assistance

AI tools were used to assist with translation, writing and Lean 4 formalization. The author takes full responsibility for the scientific content.
