# MathOverflow 481673: Solving the Bring Quintic with a Single Jacobi Theta Constant

This repository provides a complete, self-contained Lean 4 and Mathlib formalization (together
with an accompanying 17-page paper at `paper/mathoverflow_481673.pdf`) resolving
[MathOverflow question 481673](https://mathoverflow.net/questions/481673), *"Two new formulas to
solve the Bring quintic using only Jacobi $\vartheta_3(q)$ and $\vartheta_4(q)$?"*, posed by Tito
Piezas III on November 2, 2024 (examining two formulas stated without proof or derivation by Emil
Jann Fiedler in 2022), together with both companion questions on $\vartheta_2$ and the underlying
modular unification.

## Mathematical Summary

For the shared five-dissection theta parameter
$u_n(\vartheta; p, q) = (\vartheta(\zeta_5^n p)\vartheta(q^5) - \vartheta(q)^2) / (\vartheta(\zeta_5^n p)^2 - 4\vartheta(q)^2 + 5\vartheta(q^5)^2)$
($\zeta_5 = e^{2\pi i/5}$, $n \in \{0, 1, 2, 3, 4\}$) and rational Bring map
$\Phi(u) = (5 u^3 - 5 u^2 + u)/(10 u^2 - 6 u + 1)$, we prove from first principles:

1. **Formula I in $\vartheta_3$ and its lemniscatic limit (Theorem 1.1).** For every
   $c \in \mathbb{R} \setminus \{0\}$ and either root $k \in (0, 1)$ of the Bring--Legendre octic
   $256 k^8 - 512 k^6 + (384 + c^4) k^4 - (128 + c^4) k^2 + 16 = 0$ (including the explicit
   nested-radical root `modulusI c`), all denominators are nonzero and
   $x_n = -c\,\Phi(u_n(\vartheta_3; q_{1/5}(k), q(k)))$ gives all five distinct roots of
   $X^5 + 5 X + c = 0$ with zero radical-sign ambiguity. At $c = 0$ ($k = 1/\sqrt{2}$, $\tau = i$),
   $\vartheta_3(e^{-\pi})^2/\vartheta_3(e^{-5\pi})^2 = 5(\sqrt{5} - 2)$ and the Fiedler resolvent
   degenerates to $(5 X - 1)(10 X^2 - 6 X + 1)$.
2. **Formula II in $\vartheta_4$ and Fricke-arc casus irreducibilis (Theorem 1.2).** For every real
   $c$ with $|c| \ge 4$ and either root $k \in (0, 1)$ of Hermite's quartic
   $k^4 + (c/2)^2 k^3 + 2 k^2 - (c/2)^2 k + 1 = 0$ (including `modulusIITrig c` and
   `modulusIIRad |c|`, while `modulusIIRad c = 1/k_1 > 1` for $c \le -4$), all denominators are
   nonzero and $x_n = c\,\Phi(u_n(\vartheta_4; q_{1/5}(k), q(k)))$ gives all five roots of
   $X^5 - 5 X + c = 0$ (including the double root $\pm 1$ at $c = \pm 4$). For $0 < |c| < 4$,
   Formula II extends along the open Fricke-circle arc $\tau = \sqrt{2} e^{i\varphi}$,
   $\varphi \in (\pi/4, \pi/2)$, recovering all three real roots and the conjugate pair.
3. **Formula III in $\vartheta_2$ and sharp branch obstructions (Theorem 1.3).** At
   $\tau'(k) = -1/\tau(k)$ with $t = e^{\pi i\tau'(k)/20}$, the single-modulus quarter-nome
   formula $x_n^{\mathrm{III}} = c\,\Phi(u_n(\widetilde{\vartheta}_2; t, t^5))$ (equivalently
   $\theta_2((\tau'(k) + 8 n)/5)$) and the modular-shift completion $\tau'_n = -1/(\tau(k) + 2 n)$
   both recover all five roots of $X^5 - 5 X + c = 0$, whereas for every $c \ge 2000$ the naive
   principal-branch candidate fails for all $n \in \{1, 2, 3, 4\}$ and the $2 n$-shift candidate
   succeeds for $n \in \{0, 4\}$ while failing for all $n \in \{1, 2, 3\}$.
4. **Fiedler resolvent, level-5 modular units, even spin orbit, and Klein $j$ (Theorems 1.4, 2.2,
   3.2, 4.1, 5.1).** All three formulas arise from a single Fiedler resolvent over the level-$5$
   theta curve, rotated by the $S_3 = \mathrm{PSL}_2(\mathbb{Z})/\Gamma(2)$ action on the even
   spin invariants $(I_3, I_4, I_2)$; the $c = 2$ Bring--Legendre octic is irreducible over
   $\mathbb{Q}$ whereas $I_4(k^2)$ is a rational square yielding Hermite's quartic, and Klein's
   $j$-invariant satisfies explicit quadratics with CM double roots $j = 1728$, $8000$, and $-3375$.

## Key Declarations in `Mathoverflow481673.lean`

All public declarations live in namespace `Mathoverflow481673` and use the single import
`Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable`.

### Public Definitions (`#L10`--`#L4931`)

- Fiedler resolvent and invariant (`#L10`--`#L30`): `zeta5` ([`#L10`](Mathoverflow481673.lean#L10)), `bringFactor` ([`#L15`](Mathoverflow481673.lean#L15)), `fiedlerResolvent` ([`#L20`](Mathoverflow481673.lean#L20)), `fiedlerInvariant` ([`#L30`](Mathoverflow481673.lean#L30)).
- Jacobi theta constants and modular lambda (`#L743`--`#L764`): `theta2` ([`#L743`](Mathoverflow481673.lean#L743)), `theta2Quarter` ([`#L748`](Mathoverflow481673.lean#L748)), `theta2Tau` ([`#L752`](Mathoverflow481673.lean#L752)), `theta3` ([`#L756`](Mathoverflow481673.lean#L756)), `theta4` ([`#L760`](Mathoverflow481673.lean#L760)), `modularLambda` ([`#L764`](Mathoverflow481673.lean#L764)).
- Level-5 theta Hauptmoduln (`#L2202`--`#L2209`): `level5Hauptmodul` ([`#L2202`](Mathoverflow481673.lean#L2202)), `level5HauptmodulTheta2` ([`#L2209`](Mathoverflow481673.lean#L2209)).
- Complete elliptic integral, nome, and Gauss integral (`#L3866`--`#L3883`): `ellipticK` ([`#L3866`](Mathoverflow481673.lean#L3866)), `ellipticTau` ([`#L3870`](Mathoverflow481673.lean#L3870)), `nome` ([`#L3874`](Mathoverflow481673.lean#L3874)), `nomeFifth` ([`#L3878`](Mathoverflow481673.lean#L3878)), `gaussEllipticIntegral` ([`#L3883`](Mathoverflow481673.lean#L3883)).
- Formulas I, II, III, even-spin invariants, and Klein $j$ (`#L4812`--`#L4931`): `thetaParamDenom` ([`#L4812`](Mathoverflow481673.lean#L4812)), `thetaParam` ([`#L4818`](Mathoverflow481673.lean#L4818)), `bringOctic` ([`#L4823`](Mathoverflow481673.lean#L4823)), `modulusI` ([`#L4827`](Mathoverflow481673.lean#L4827)), `rootI` ([`#L4832`](Mathoverflow481673.lean#L4832)), `bringQuartic` ([`#L4837`](Mathoverflow481673.lean#L4837)), `modulusIITrig` ([`#L4842`](Mathoverflow481673.lean#L4842)), `modulusIIRad` ([`#L4848`](Mathoverflow481673.lean#L4848)), `rootII` ([`#L4855`](Mathoverflow481673.lean#L4855)), `rootITau` ([`#L4860`](Mathoverflow481673.lean#L4860)), `rootIITau` ([`#L4868`](Mathoverflow481673.lean#L4868)), `compTau` ([`#L4875`](Mathoverflow481673.lean#L4875)), `rootIIIPrincipal` ([`#L4881`](Mathoverflow481673.lean#L4881)), `rootIIITauShift` ([`#L4889`](Mathoverflow481673.lean#L4889)), `rootIIIModular` ([`#L4896`](Mathoverflow481673.lean#L4896)), `rootIIIQuarter` ([`#L4905`](Mathoverflow481673.lean#L4905)), `spinInvariant3` ([`#L4911`](Mathoverflow481673.lean#L4911)), `spinInvariant4` ([`#L4916`](Mathoverflow481673.lean#L4916)), `spinInvariant2` ([`#L4921`](Mathoverflow481673.lean#L4921)), `kleinJFromLambda` ([`#L4926`](Mathoverflow481673.lean#L4926)), `bringOcticRatPoly` ([`#L4931`](Mathoverflow481673.lean#L4931)).

### Exported Theorems (`#L501`--`#L8195`)

| Declaration | Location | Statement |
| --- | --- | --- |
| `fiedlerResolvent_tschirnhaus_elimination` | [`#L501`](Mathoverflow481673.lean#L501) | Resultant--reciprocity Tschirnhaus elimination for $\Phi(u_n)$ (Theorem 2.2(a)) |
| `fiedlerResolvent_bring_factorizations` | [`#L596`](Mathoverflow481673.lean#L596) | Complete Bring factorizations $X^5 \pm 5 X + c$ from $c^4 = \pm J(A)$ (Theorem 2.2(b)) |
| `fiedlerResolvent_discriminant_and_lemniscatic` | [`#L653`](Mathoverflow481673.lean#L653) | Double-root square identity and lemniscatic $\mathcal{F}_1(X)$ collapse (Theorem 2.2(c)) |
| `jacobi_triple_product` | [`#L1306`](Mathoverflow481673.lean#L1306) | Jacobi triple product identity for all $\lvert q \rvert < 1$, $z \ne 0$ (equation (3.2)) |
| `jacobi_quartic_and_landen` | [`#L1837`](Mathoverflow481673.lean#L1837) | Jacobi quartic $\vartheta_2^4 + \vartheta_4^4 = \vartheta_3^4$ and Landen doubling (equation (3.5)) |
| `level5_berndt_and_bring_legendre` | [`#L3448`](Mathoverflow481673.lean#L3448) | Degree-$5$ theta--multiplier and level-$5$ $I_3, I_4$ identities (Theorem 3.2) |
| `jacobi_elliptic_inversion` | [`#L4631`](Mathoverflow481673.lean#L4631) | Positivity of $K$, $\vartheta_3(q(k))^2 = 2 K(k)/\pi$, and $\lambda(\tau(k)) = k^2$ (Theorem 4.1(b)) |
| `bring_theta3_general_tau` | [`#L5013`](Mathoverflow481673.lean#L5013) | General $\tau \in \mathcal{H}$ and complex $c$ factorization for Formula I (Theorem 5.1(a)) |
| `bring_theta4_general_tau` | [`#L5115`](Mathoverflow481673.lean#L5115) | General $\tau \in \mathcal{H}$ and complex $c$ factorization for Formula II (Theorem 5.1(b)) |
| `bringOctic_classification` | [`#L5246`](Mathoverflow481673.lean#L5246) | Exact classification of roots of the Bring octic in $(0, 1)$ (Theorem 1.1(a)) |
| `bring_formula_I` | [`#L5353`](Mathoverflow481673.lean#L5353) | Formula I: nonvanishing, factorization, distinctness, conjugation (Theorem 1.1(a)) |
| `bring_formula_I_lemniscatic` | [`#L5399`](Mathoverflow481673.lean#L5399) | Lemniscatic $c = 0$ limit: $m(i) = 5(\sqrt{5} - 2)$, $A_3(i) = 1$, pole (Theorem 1.1(b)) |
| `bringQuartic_classification` | [`#L5662`](Mathoverflow481673.lean#L5662) | Complete classification of Hermite's quartic and $k_{\mathrm{II}}^{\mathrm{rad}}$ (Theorem 1.2(a)) |
| `bring_formula_II` | [`#L5869`](Mathoverflow481673.lean#L5869) | Formula II for $\lvert c \rvert \ge 4$, including double-root $c = \pm 4$ (Theorem 1.2(b)) |
| `bring_formula_II_casus_irreducibilis` | [`#L6049`](Mathoverflow481673.lean#L6049) | Fricke-circle extension of Formula II across $0 < \lvert c \rvert < 4$ (Theorem 1.2(c)) |
| `bring_formula_III_resolutions` | [`#L6320`](Mathoverflow481673.lean#L6320) | Single-modulus five-root $\widetilde{\vartheta}_2$ Formula III, $n \in \{0, 4\}$, and $\tau'_n$ (Theorem 1.3(a)) |
| `bring_formula_III_branch_obstruction` | [`#L7540`](Mathoverflow481673.lean#L7540) | Branch-cut failure on $\{1, 2, 3, 4\}$ and $\{1, 2, 3\}$ for $c \ge 2000$ (Theorem 1.3(b)) |
| `bring_spin_orbit_octic_and_kleinJ` | [`#L8104`](Mathoverflow481673.lean#L8104) | $S_3$ orbit, irreducible $c = 2$ octic, Klein $j$ quadratics, and CM roots (Theorem 1.4) |
| `bring_formulas_main` | [`#L8195`](Mathoverflow481673.lean#L8195) | Headline resolution of Formulas I and II for MathOverflow Question 481673 |

Every exported theorem uses only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`, with zero `sorry`, zero custom axioms, and zero `maxHeartbeats` overrides.

## Repository Layout

- `Mathoverflow481673.lean` -- standalone Lean 4 entry point (38 public definitions and 19 exported
  theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 19 exported theorems.
- `paper/mathoverflow_481673.tex`, `paper/mathoverflow_481673.pdf` -- self-contained 17-page AMS
  paper aligned 1-to-1 with `Mathoverflow481673.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
