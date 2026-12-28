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

## Paper and verification

The [paper](paper/cubic-gap.pdf) and its [LaTeX source](paper/cubic-gap.tex) accompany the [verification record](verification/run.json), [build and declaration audit](verification/build.log) and [module replays](verification/kernel.log). To replay individual modules after building, use `lake env leanchecker --verbose Contract94` and repeat for each name in the record. The third-party Mathlib cache was reused. All project modules were built from source.

The paper is copyright Bowen Zuo and Xiaojuan Luo. The code license applies only to software.

### Reading the proof

The section and equation numbers in Lean comments refer to the longer working proof. In the article, the common-point argument (working section 4) is Section 3. The budget in working equation (5) is the final equation in the extension-bound discussion in Section 4 of the article, expressed there inline as m² + 2mR = m³. Working sections 5.2 and 5.3 correspond to Lemma 2 and the paragraph after it in Section 4. Case A counts covers with at least two points in the intersection first, so the mixed part counts each remaining triple once.

The article cites the author spelling on the title page of the v1 PDF. The arXiv abstract metadata spells the second author's surname differently. The paper studies a restricted maximum introduced here and makes no priority claim.

### Verification details

The [run record](verification/run.json) binds the source revision and all nine dependency commits. Local modules were built in an empty project build directory, using compiled dependencies from the pinned checkouts. The log starts with the dependency revisions. Each build and replay success marker was emitted only after the associated command returned zero. The delivery archive was tested independently with the same external cache. The Lean data files in this edition are byte-identical to the source revision. The two verification logs are included as ordinary files.

Verify the release files with `sha256sum -c SHA256SUMS` from the repository root.
The working numbering refers to the proof draft of 27 December 2026. The auxiliary arithmetic lemma savingA describes a fractional weighting. The proof of the article uses mixed_saving in Mixed94 instead.
