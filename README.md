# Hochster's theorem

A Lean 4 / Mathlib formalization of the main result of

> M. Hochster, *Prime ideal structure in commutative rings*,
> Transactions of the American Mathematical Society **142** (1969), 43–60.

This repository contains an autoformalised proof of Hochster's theorem. The folder `Hochster/` contains the `.lean` files whilst `tex/` contains the original informal source corresponding to each section. The informal text was written by Fangming Li, whilst the "enhanced" versions in `tex-enhanced/` were written by the agent.

Sections 1-6 contain the proof for the inverse map on objects. Section 7 goes beyond the content of `tex/` and proves the inverse on morphisms.

As an experiment, the `HalfHumanCode` directory contains a version which utilises the original human written code in order to prove the morphism inversion statement.

## Graphs

Interactive dependency graphs for each section are available in the [html/](html/) folder. The links below render them live via htmlpreview.github.io:


The fully autoformlalised run:
- [§1 SectionOne](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionOne.html)
- [§2 SectionTwo](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionTwo.html)
- [§3 SectionThree](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionThree.html)
- [§4 SectionFour](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionFour.html)
- [§5 SectionFive](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionFive.html)
- [§6 SectionSix](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionSix.html)
- [§7 SectionSeven](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionSeven.html)
- [§8 SectionSeven'](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/SectionSeven%27.html)


The human-bootstraped run:
- [§9 HalfHumanCode](https://htmlpreview.github.io/?https://github.com/archiebrowne/hochster/blob/html-grpah/html/HalfHumanCode.html)


## Statistics

| Section | Wall | Active | Total | Orig | Aux | Defs | Lems | Thms | LoC | LoC (no comments) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| §1 SectionOne | 1h 17m | 1h 17m | 15 | 3 | 12 | 3 | 10 | 2 | 1206 | 720 |
| §2 SectionTwo | 1h 12m | 1h 12m | 24 | 7 | 17 | 3 | 21 | 0 | 1010 | 611 |
| §3 SectionThree | 26h 31m | 1h 38m | 29 | 12 | 17 | 15 | 12 | 2 | 1385 | 798 |
| §4 SectionFour | 3h 34m | 3h 34m | 33 | 9 | 24 | 14 | 18 | 1 | 3110 | 2127 |
| §5 SectionFive | 8h 15m | 7h 08m | 89 | 8 | 81 | 21 | 63 | 5 | 4671 | 2983 |
| §6 SectionSix | 3h 42m | 3h 42m | 47 | 11 | 36 | 17 | 29 | 1 | 3000 | 1917 |
| §7 SectionSeven | 3h 50m | 3h 50m | 48 | 13 | 35 | 15 | 31 | 2 | 2273 | 1311 |
| **Total** | **48h 21m** | **22h 21m** | **285** | **63** | **222** | **88** | **184** | **13** | **16655** | **10467** |

## Overview

Here we give a list of the key theorems and definitions made in each file and their relation to the original paper by Hochster.

### `SectionOne`

This section introduces the patch topology and proves that it is both compact and Hausdorff.

- `patchTopology`: definition of the patch topology - the smallest topology on a space containing all compact open sets and their complements.
- `patch_topology_hausdorff` + `patch_topology_compact`: Theorem 1 of the original paper. The patch topology on a spectral space is Hausdorff and compact.

This section contains some general results about spectral spaces and the patch topology.

- `SpecMapIff`: A map `f` is spectral if and only if it is continuous in both the original and patch topologies.
- `SpecImPat`: If `f` is a spectral map, then its image is a patch.
- `isPatch_isSpectralSpace`: patches of spectral spaecs are themselves spectral spaces.
- `spectral_subspace_isCompact_isOpen_iff_trace`: the first corollary in the original paper stating that.
- `PatTopEqInd`: If `X` is a spectral subspace of `Y`, then the patch topology on `X` is the same as that induced on `X` by the patch topology on `Y`.
- `MemPatCl`: For `X` a spectral space with a patch `Y`, a point `x` lies in the closure of `Y` if and only if there is come `y` in `Y` which has `x` in its closure.

### `Sectionthree`

Here springs, affine springs and Theorem 2 of the original paper are introcuced.

- `Spring`: The definition of a spring. In the original text, no inclusion map of `X` into `Spec A` is explicitely stated. Here however, `Spring.toFun` encodes this and asserts `IsEmbedding` for this map.
- `zOfA`, `dOfA`: these are the `z(a)`, `d(a)` of the original paper.
- `SpringTriple`: An alternative formulation of a spring as a triple `(A, {A_x}_x, X)`.
- `TripleOfSpring`: Go from a `Spring` to a `SpringTriple`.
- `springConditions_Phi`: Given a `SpringTriple`, this is the embedding of `X` into `Spec A`, in order that we can get a `Spring`...
- `SpringOfTriple`: given a `SpringTriple`, the corresponding `Spring`.
- `AffineSpring`: propositoin that a `Spring` is affine - the embedding is surjective.
- `AffineCondition`: This is theorem 2 of the original paper and gives an equivalence condition for a spring being affine.

### `SectionFour`

This section introduces indexed springs, extensions, the hash mmap `a # b` and index connditions upon which `a # b` induces an extension on a spring.

- `SigmaSpec`: This is `\sigma(X)` from the paper.
- `DyadicImage`: The assertion that a multiplicative `NNRat` valued valuation has all values equal to `1 / (2 ^ n)` for some `n`.
- `Index`: The definition of an index with `I_1, I_2` from the paper, except that mulriplicative valuations are used. Mathemtically this is the same but the statements must be reformulated.
- `IndexedSpring`: A spring together with an index.
- `Extension`: Assertion that one `SpringTriple` extends another.
- `VExtension`: Assersion that one `IndexedSpring` extends another as springs and that the valuation is additionally an extension.
- `AdjoinSubring`: The ring `A[B]` in the paper.
- `Induces`: The proposition that a `SpringTriple` induces an extension of another.

After this, there are many lemmas introduced for the main theorem of this section, which is:

- `InduceExt`: Theorem 3 of the original paper stating index conditions on which `a # b` induces a spring extension.

### `SectionFive`

Here, the `M` ocnstruction is introduced. This functor takes an indexed spring and attaches `a # b` wherever possible. The main theorem here gives cditions on `A` under which `M(A)` is affine.

- `Simple`: assertion tat a `SpringTriple` is simple. That is, we can find some integral domain `R` and a map `A_x -> R`, injective for each `x`, with finite image.
- `GofIndexedSpring`: The `G(A, v)` construction from the paper.
- `IteratedExtension`: The `A^n` obtained by adjoining `a # b` for each `(a, b)` in `G(A^{n-1}, v)`.
- `M`: The `M` functor defined as a supremum over `n` of the `IteratedExtension n`'s.
- `MAffine`: Theorem 4 of the original paper. If `A, v` is simple, then `M(A), v` is affine.

### `SectionSix`

This file proves the main theorem on objects.

- `SpaceWithIndeterminates`: A space with indeterminates.
- `WI_Te`: The element `T_e` of the paper.
- `WI_A`: The ambient ring of the `H` construction.

Many lemmas follow showing how, given a `SpaceWithIndeterminates`, we can satisfy the axioms of an `IndexedSpring` which is additionally `Simple`. Using these, `H` is defined. Finally:

- `HochsterMain`: For every spectral space `X`, we may find a commutative ring `A` with `Spec A ≃ X`.

### `SectionSeven`

This section is an extension of the original `.tex` files and proves Hochster's theorem for morphisms.

- `H_morphism`: The `H` construction but for morphisms.
- `SpringMorphism`: A morphism of `SpringTriple`'s.
- `mInducedHom_maps_iteratedExtension`: Given `SpringMorphism`'s, we can form morphisms on their `IteradedExtension`'s.
- `M_morphism`: The `M` construction but for morphisms.
- `MorphismInversion`: Given a morphism `f : X -> Y` of spectral spaces, we can find reduced commutative rings `A`, `B` with `α X ≃ Spec A`, `β : Y ≃ Spec B` and a map `h : A -> B` such that `Spec h ∘ α = β ∘ f`.

## Comparator verification

The repository includes comparator-facing wrapper files for the headline theorems:

* trusted challenge file/module: [`Challenge.lean`](Challenge.lean) / `Challenge` (imports only Mathlib) — also viewable in the [live Lean playground](https://live.lean-lang.org/#codez=PQWgUAwg9gDgngJwJYHMAWAXABACgMYCUWATAAzEBsWAggnmkgEYCGANgCZYBCCUA7gDsApgDoarVlmToMAZylDZQhADch7EWABKQ1kOZLOAVwHtlNGM3pCSI0llZI8QgUqwGsZ2XmSN1WJAEsDDQbADMkPSwAGQBJCABRADkAZQTNEGAwJABbGCgEbABZZhDHRjAwUABCMABiLGg85gRSgqx6Nj0BFHD2gAkoelkMZQByeRChAqEcyoAVBnkkSdCOtC6XXqwIqLD2gAM9ZgEYXjUEYDwoZtaMAoOxLFjsXPzC+SgBVjgsErKmAAadymLAjUqKMCMKAhYJrKCMABWQjw2BOnByBRgSxyAQEF1kSC+cOmCFmsgyWTAJiQBJsRkqoEaN0sd3anQkWxs4NGORcGAAXFgEhdfrIYCiMK1JOKrDYVlg0DdppiEGgYE5glASVgzrluRLUQgjHMoGEwcqOjcjBhSrSbMgemJMmApjNcQB5JGS+Q4AAaWCF8zgEqwRiIAG15rAoKwoCgnGwUpZnFg/QBdLAR5OS6XJuVpzMCsBYUtYQDARLgtIGsMHQ+HcAB9GtNHJaQIoLBaAjApJfWYwDC/f1YQDCRIAcgiwAAVkHyc0aTV2iAKALwWhAIOCMkDM25tBDrTY9bm23n8oUi5Riw1SthYHLMGBYPwYPhCFxgm/Sz9y+TXDeKPkpiTNqzBgI6nZKpiqrYisuIvm+H5TO4siyEMSAQpw1w5DkNp2moUgdhSWAum6ZK4kUWI4vIADeAZBiG9IAL5YDRACaNZ1sxJZllGMZxgmeBJimNgZlm863qw+apmJfH5AJiZSSJWBsZm2ZfsJBaqTxpY4OaQoBoASYQqUQOBoPpzyyBJ0olE+YTLjpFa4NQnGMWGplcK59amc2Qqtu2PQ0D5LY3G2HbcAQjm6b5lk6OwRjOJw1DBUKsSyHFCX+FwkVlmWOCAI3ANYBhO06zkI1mLsluCAE3ANYcSVM76hVuLZbgaA1p5hkANQAFRBYCUVlo1c5fiaIjYY+ipYIAGERYIVa61bN+lrmhG5bkAA)
* solution wrapper file/module: [`Solution.lean`](Solution.lean) / `Solution`
* config: [`comparator/hochster.json`](comparator/hochster.json)

Use a `leanprover/comparator` checkout whose toolchain matches this project (currently the
`v4.28.0` tag), plus `landrun` on `PATH`:

```sh
COMPARATOR_DIR=$(mktemp -d /tmp/comparator.XXXXXX)
git clone https://github.com/leanprover/comparator "$COMPARATOR_DIR"
git -C "$COMPARATOR_DIR" checkout v4.28.0
scripts/comparator.sh "$COMPARATOR_DIR"
```

Output:

```
Build completed successfully (8035 jobs).
Exporting #[Objects, Morphisms, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList] from Solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```
