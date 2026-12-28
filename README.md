# A cubic gap for minimal four-point double covers

For every integer k ≥ 3, exclude precisely the family consisting of two disjoint k-sets. Over all other nonempty finite k-uniform families, the maximum M of the number of inclusion-minimal four-point double covers satisfies

    choose(k,3) ≤ choose(k,2)² − M ≤ (k−1)³.

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Bowen Zuo supplied the ideas, decisions and methods. AI assisted with code and related tasks.

The setting and the intersecting two-edge construction are from [Bai et al., v1](https://arxiv.org/abs/2612.27071v1), especially Proposition 2.2 and Theorem 1.5. The deficit bound here concerns the restricted maximum.

## Reproduction

Run the following in [Lean](Lean/) with the pinned Lean toolchain. Mathlib and its transitive Git dependencies are pinned in the manifest.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit94.lean
```

The entry point [P94.cubicGap](Lean/Contract94.lean) has type P94.Claim. [Labels94](Lean/Labels94.lean) transports counts on arbitrary finite ground sets and [Main94](Lean/Main94.lean) closes both induction steps. The numerical inequalities use natural numbers, with the upper bound on the count stated additively to prevent truncation from concealing an error. The proof needs no external enumeration certificate.

The [Apache 2.0 license](LICENSE) applies to the original Lean code. Third-party dependencies retain their own licenses.
