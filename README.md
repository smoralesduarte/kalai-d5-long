# Kalai's $3^d$ conjecture in dimension five: long proof

A complete Lean 4 and Mathlib proof of the following theorem.

> **Theorem.** Every centrally symmetric convex polytope $P \subseteq \mathbb{R}^5$ has at least
> $3^5 = 243$ nonempty faces, counting $P$ itself. Equality holds if and only if $P$, translated to
> its center, is a Hanner polytope.

A Hanner polytope is the image, under an invertible linear map, of a polytope built from the
segment $[-1, 1]$ by products and free sums.

Kalai conjectured in 1989 that every centrally symmetric $d$-polytope has at least $3^d$ nonempty
faces. The conjecture was known in dimensions at most three, and Sanyal, Werner and Ziegler (2009)
proved it in dimension four. This repository proves the conjecture and its equality case in
dimension five.

The proof has no `sorry` and uses only the three standard axioms of Lean (`propext`,
`Classical.choice` and `Quot.sound`).

This is the first of our two formalizations of the theorem. It formalizes a long proof, of more
than a hundred pages, found by an AI harness. [The second formalization](https://github.com/smoralesduarte/kalai-d5-short) proves the same
statements with the short proof of our paper and reuses the polytope library of this one.

By Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu, Santiago Morales, Yuan Yao, and
Hailun Zheng. AI agents wrote the Lean proof while we supervised them.

## The statements

The definitions and three main theorems are restated, with Mathlib as the only import, in
[`Challenge.lean`](Challenge.lean).

```lean
theorem KalaiD5.kalai_d5_bound (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : 243 ≤ faceCount P

theorem KalaiD5.kalai_d5_equality (P : Set E5) (c : E5) (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt c P) : faceCount P = 243 ↔ Hanner ((fun x => x - c) '' P)

theorem KalaiD5.kalai_d5_equality_std (P : Set E5) (c : E5) (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt c P) :
    faceCount P = 243 ↔ ∃ (e : (Fin 5 → ℝ) ≃ₗ[ℝ] E5) (H : Set (Fin 5 → ℝ)),
      StdHanner 5 H ∧ (fun x => x - c) '' P = e '' H
```

What the definitions mean:

| Lean | Meaning |
|---|---|
| `E5` | The space $\mathbb{R}^5$ (`EuclideanSpace ℝ (Fin 5)`). |
| `PolytopeSet P` | $P$ is the convex hull of a finite set of points. |
| `FullDim P` | $P$ is five-dimensional: its affine span is all of $\mathbb{R}^5$. |
| `CentralAt c P` | $P$ is centrally symmetric about $c$: the reflection $x \mapsto 2c - x$ maps $P$ into itself. |
| `IsFaceOf F P`, `Face P` | $F$ is a face of $P$: a convex subset of $P$ such that, whenever an open segment with endpoints in $P$ meets $F$, both endpoints lie in $F$. For polytopes these are the usual faces, including $\emptyset$ and $P$. Faces are sets, so each face is counted once. |
| `faceCount P` | The number $s(P)$ of nonempty faces of $P$, counting $P$ itself. The library proves that this number is finite (`PolytopeSet.finite_face`). |
| `HannerIn V A`, `Hanner P` | Hanner polytopes without coordinates: built from the point $\{0\}$ and segments $[-v, v]$ by products $A + B$ and free sums $\mathrm{conv}(A \cup B)$ in complementary subspaces. |
| `StdHanner n H` | Hanner polytopes in coordinates: built in $\mathbb{R}^n$ from $[-1, 1]$ by products and free sums. |

## Repository layout

| Path | Contents |
|---|---|
| `Challenge.lean` | The definitions and the three main theorems, using only Mathlib. |
| `Solution.lean` | Proves the theorems of `Challenge.lean` by importing the library. |
| `comparator.json` | The theorems that `lake comparator` checks, and the allowed axioms. |
| `formalization.yaml` | Information for the Palomar registry. |
| `KalaiD5/Basic.lean`, `KalaiD5/Targets.lean` | The space $\mathbb{R}^5$ and the proofs of the three main theorems. |
| `KalaiD5/Geometry/` | Polytope theory: faces, polarity, products and free sums, Balinski's theorem. |
| `KalaiD5/Hanner/` | Hanner polytopes and the proof that the two definitions agree. |
| `KalaiD5/Counting/` | Face and flag numbers, Euler's relation, and counts that use central symmetry. |
| `KalaiD5/Rigidity/` | Stresses and rigidity. |
| `KalaiD5/Recognition/` | Proofs that certain polytopes are Hanner. |
| `KalaiD5/LocalGeometry/` | How facets and ridges meet. |
| `KalaiD5/Endpoints/` | The final case analysis and the proofs of the main theorems. |
| `KalaiD5/Examples/` | The 3-cube, and the 5-cube, which attains the bound. |
| `blueprint/` | The blueprint, in LaTeX. |
| `docbuild/` | Builds the API documentation. |

The library has about 480 files and 125,000 lines. Lean `v4.35.0`, Mathlib `v4.35.0`.

## Authorship and provenance

**Authors.** Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu, Santiago Morales, Yuan Yao,
and Hailun Zheng. Santiago Morales maintains the repository.

**Source.** The proof formalized here was found by an AI harness and is more than a hundred pages
long. It is not published elsewhere. Our paper *A Short Certified Proof of Kalai's $3^d$ Conjecture
in Dimension Five* gives a short, human readable proof.

**Production.** AI agents wrote the Lean proof while we supervised them. This formalization took
three weeks and 530 tasks, and built the polytope library that the second formalization reused. We
planned the work with GPT-6 Astra. The agents were Claude Opus 5.5, running in Claude Code on one
computer: some agents write proofs, and Lean and other agents check them. A single seat of the
Claude team plan for scientists did most of the work; both formalizations together cost less than
15 US dollars.

**Review.** Self-assessed. We wrote the definitions and statements in `Challenge.lean` (191 lines).
The comparator checked the proofs with Lean's kernel and two independent kernels, nanoda and
con-ron. Critic agents reviewed every change.

This formalization was submitted to the Palomar registry (https://submit.palomar-registry.org/).

## References

- G. Kalai, The number of faces of centrally-symmetric polytopes, *Graphs Combin.* 5 (1989),
  389–391.
- R. Sanyal, A. Werner, G. M. Ziegler, On Kalai's conjectures concerning centrally symmetric
  polytopes, *Discrete Comput. Geom.* 41 (2009), 183–198.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). Cited works keep their own licenses.
