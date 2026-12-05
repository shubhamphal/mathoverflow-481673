module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section

namespace Mathoverflow481673

noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

noncomputable def bringFactor (u : ℂ) : ℂ :=
  (5 * u ^ 3 - 5 * u ^ 2 + u) / (10 * u ^ 2 - 6 * u + 1)

noncomputable def fiedlerResolvent (A : ℂ) : Polynomial ℂ :=
  Polynomial.C (25 * (A - 1) ^ 2) * Polynomial.X ^ 5 -
    Polynomial.C (50 * A * (A - 1)) * Polynomial.X ^ 4 +
    Polynomial.C (5 * A * (7 * A + 3)) * Polynomial.X ^ 3 -
    Polynomial.C (10 * A * (A + 3)) * Polynomial.X ^ 2 +
    Polynomial.C (A * (A + 10)) * Polynomial.X -
    Polynomial.C A

noncomputable def fiedlerInvariant (A : ℂ) : ℂ :=
  (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) / A

theorem fiedlerResolvent_tschirnhaus_elimination (A : ℂ) (u : Fin 5 → ℂ)
    (hA0 : A ≠ 0) (hA1 : A ≠ 1) (hA2 : A ^ 2 - 6 * A + 25 ≠ 0)
    (hres : Polynomial.C (25 * (A - 1) ^ 2) * ∏ n : Fin 5, (Polynomial.X - Polynomial.C (u n)) =
      fiedlerResolvent A) :
    fiedlerInvariant A ≠ 0 ∧ (∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (bringFactor (u n))) =
        Polynomial.X ^ 5 + Polynomial.C (5 / fiedlerInvariant A) * Polynomial.X -
          Polynomial.C (1 / fiedlerInvariant A) := by
  sorry

theorem fiedlerResolvent_bring_factorizations (A c : ℂ) (u : Fin 5 → ℂ)
    (hA0 : A ≠ 0) (hc : c ≠ 0)
    (hres : Polynomial.C (25 * (A - 1) ^ 2) * ∏ n : Fin 5, (Polynomial.X - Polynomial.C (u n)) =
      fiedlerResolvent A) :
    (c ^ 4 = fiedlerInvariant A → (∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (-c * bringFactor (u n))) =
          Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C c) ∧
    (c ^ 4 = -fiedlerInvariant A → (∀ n : Fin 5, 10 * u n ^ 2 - 6 * u n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (c * bringFactor (u n))) =
          Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C c) := by
  sorry

theorem fiedlerResolvent_discriminant_and_lemniscatic :
    (∀ A : ℂ, (A - 1) ^ 4 * (A ^ 2 - 6 * A + 25) + 256 * A =
      (A ^ 3 - 5 * A ^ 2 + 15 * A + 5) ^ 2) ∧
    fiedlerResolvent 1 =
      (5 * Polynomial.X - 1) * (10 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1) := by
  sorry

noncomputable def theta2 (z : ℂ) : ℂ :=
  2 * z ^ ((1 : ℂ) / 4) * ∑' n : ℕ, z ^ (n * (n + 1))

noncomputable def theta2Quarter (t : ℂ) : ℂ :=
  2 * t * ∑' n : ℕ, t ^ (4 * (n * (n + 1)))

noncomputable def theta2Tau (τ : ℂ) : ℂ :=
  theta2Quarter (Complex.exp (Real.pi * Complex.I * τ / 4))

noncomputable def theta3 (z : ℂ) : ℂ :=
  ∑' n : ℤ, z ^ (n ^ 2)

noncomputable def theta4 (z : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * z ^ (n ^ 2)

noncomputable def modularLambda (τ : ℂ) : ℂ :=
  theta2Tau τ ^ 4 / theta3 (Complex.exp (Real.pi * Complex.I * τ)) ^ 4

theorem jacobi_triple_product (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasProd
      (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) *
        (1 + z⁻¹ * q ^ (2 * k + 1)))
      (∑' n : ℤ, z ^ n * q ^ (n ^ 2)) := by
  sorry

theorem jacobi_quartic_and_landen :
    (∀ τ : ℂ, 0 < τ.im →
      let q := Complex.exp (Real.pi * Complex.I * τ)
      theta2Tau τ ^ 4 + theta4 q ^ 4 = theta3 q ^ 4 ∧
        theta3 q ^ 2 + theta4 q ^ 2 = 2 * theta3 (q ^ 2) ^ 2 ∧
        theta3 q * theta4 q = theta4 (q ^ 2) ^ 2) ∧
    (∀ q : ℝ, q ∈ Set.Ico (0 : ℝ) 1 →
      theta2 (q : ℂ) ^ 4 + theta4 (q : ℂ) ^ 4 = theta3 (q : ℂ) ^ 4) := by
  sorry

noncomputable def level5Hauptmodul (τ : ℂ) : ℂ :=
  let q := Complex.exp (Real.pi * Complex.I * τ); let m := theta3 q ^ 2 / theta3 (q ^ 5) ^ 2
  25 * (m - 1) / (m * (5 - m))

noncomputable def level5HauptmodulTheta2 (τ' : ℂ) : ℂ :=
  let m2 := theta2Tau τ' ^ 2 / theta2Tau (5 * τ') ^ 2; 25 * (m2 - 1) / (m2 * (5 - m2))

theorem level5_berndt_and_bring_legendre (τ : ℂ) (hτ : 0 < τ.im) :
    let q := Complex.exp (Real.pi * Complex.I * τ); let a2 := theta2Tau τ
    let a3 := theta3 q; let a4 := theta4 q; let b2 := theta2Tau (5 * τ); let b3 := theta3 (q ^ 5)
    let b4 := theta4 (q ^ 5); let m := a3 ^ 2 / b3 ^ 2; let lam := modularLambda τ
    a3 ^ 2 ≠ b3 ^ 2 ∧ 5 * b3 ^ 2 ≠ a3 ^ 2 ∧
      a2 * a4 * (a3 ^ 2 - b3 ^ 2) = b2 * b4 * (5 * b3 ^ 2 - a3 ^ 2) ∧
      256 * lam * (1 - lam) = (m - 1) * (5 - m) ^ 5 / m ^ 5 ∧
      level5Hauptmodul τ ≠ 0 ∧
      16 * (2 * lam - 1) ^ 4 / (lam * (1 - lam)) = fiedlerInvariant (level5Hauptmodul τ) ∧
      level5Hauptmodul (τ + 5) ≠ 0 ∧
      16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2) =
        -fiedlerInvariant (level5Hauptmodul (τ + 5)) := by
  sorry

noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / Real.sqrt ((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))

noncomputable def ellipticTau (k : ℝ) : ℂ :=
  (ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k : ℝ) * Complex.I

noncomputable def nome (k : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ellipticTau k)

noncomputable def nomeFifth (k : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ellipticTau k / 5)

noncomputable def gaussEllipticIntegral (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2)

theorem jacobi_elliptic_inversion (k : ℝ) (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let k' := Real.sqrt (1 - k ^ 2)
    0 < ellipticK k ∧ 0 < ellipticK k' ∧ 0 < (ellipticTau k).im ∧ (nomeFifth k) ^ 5 = nome k ∧
      theta3 (nome k) ^ 2 = ((2 * ellipticK k / Real.pi : ℝ) : ℂ) ∧
      modularLambda (ellipticTau k) = ((k ^ 2 : ℝ) : ℂ) := by
  sorry

noncomputable def thetaParamDenom (θ : ℂ → ℂ) (q15 q : ℂ) (n : Fin 5) : ℂ :=
  θ (zeta5 ^ (n : ℕ) * q15) ^ 2 - 4 * θ q ^ 2 + 5 * θ (q ^ 5) ^ 2

noncomputable def thetaParam (θ : ℂ → ℂ) (q15 q : ℂ) (n : Fin 5) : ℂ :=
  (θ (zeta5 ^ (n : ℕ) * q15) * θ (q ^ 5) - θ q ^ 2) / thetaParamDenom θ q15 q n

noncomputable def bringOctic (c k : ℝ) : Prop :=
  256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 = 0

noncomputable def modulusI (c : ℝ) : ℝ :=
  Real.sqrt (1 / 2 + c * Real.sqrt (-c ^ 2 + Real.sqrt (c ^ 4 + 256)) / (16 * Real.sqrt 2))

noncomputable def rootI (c k : ℝ) (n : Fin 5) : ℂ :=
  -(c : ℂ) * bringFactor (thetaParam theta3 (nomeFifth k) (nome k) n)

noncomputable def bringQuartic (c k : ℝ) : Prop :=
  k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1 = 0

noncomputable def modulusIITrig (c : ℝ) : ℝ :=
  Real.tan (1 / 4 * Real.arcsin (16 / c ^ 2))

noncomputable def modulusIIRad (c : ℝ) : ℝ :=
  Real.sqrt
    ((Real.sqrt 2 * c - Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))) /
      (Real.sqrt 2 * c + Real.sqrt (c ^ 2 + Real.sqrt (c ^ 4 - 256))))

noncomputable def rootII (c k : ℝ) (n : Fin 5) : ℂ :=
  (c : ℂ) * bringFactor (thetaParam theta4 (nomeFifth k) (nome k) n)

noncomputable def rootITau (c τ : ℂ) (n : Fin 5) : ℂ :=
  -c * bringFactor
    (thetaParam theta3 (Complex.exp (Real.pi * Complex.I * τ / 5))
      (Complex.exp (Real.pi * Complex.I * τ)) n)

noncomputable def rootIITau (c τ : ℂ) (n : Fin 5) : ℂ :=
  c * bringFactor
    (thetaParam theta4 (Complex.exp (Real.pi * Complex.I * τ / 5))
      (Complex.exp (Real.pi * Complex.I * τ)) n)

noncomputable def compTau (k : ℝ) : ℂ :=
  -1 / ellipticTau k

noncomputable def rootIIIPrincipal (c k : ℝ) (n : Fin 5) : ℂ :=
  (c : ℂ) * bringFactor
    (thetaParam theta2 (Complex.exp (Real.pi * Complex.I * compTau k / 5))
      (Complex.exp (Real.pi * Complex.I * compTau k)) n)

noncomputable def rootIIITauShift (c k : ℝ) (n : Fin 5) : ℂ :=
  let τ' := compTau k; let a := theta2Tau ((τ' + 2 * (n : ℕ)) / 5)
  let b := theta2Tau τ'; let d := theta2Tau (5 * τ')
  (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))

noncomputable def rootIIIModular (c k : ℝ) (n : Fin 5) : ℂ :=
  let τ' := -1 / (ellipticTau k + 2 * (n : ℕ)); let a := theta2Tau (τ' / 5)
  let b := theta2Tau τ'; let d := theta2Tau (5 * τ')
  (c : ℂ) * bringFactor ((a * d - b ^ 2) / (a ^ 2 - 4 * b ^ 2 + 5 * d ^ 2))

noncomputable def rootIIIQuarter (c k : ℝ) (n : Fin 5) : ℂ :=
  let t := Complex.exp (Real.pi * Complex.I * compTau k / 20)
  (c : ℂ) * bringFactor (thetaParam theta2Quarter t (t ^ 5) n)

noncomputable def spinInvariant3 (lam : ℂ) : ℂ :=
  16 * (2 * lam - 1) ^ 4 / (lam * (1 - lam))

noncomputable def spinInvariant4 (lam : ℂ) : ℂ :=
  16 * (1 + lam) ^ 4 / (lam * (1 - lam) ^ 2)

noncomputable def spinInvariant2 (lam : ℂ) : ℂ :=
  16 * (lam - 2) ^ 4 / (lam ^ 2 * (1 - lam))

noncomputable def kleinJFromLambda (lam : ℂ) : ℂ :=
  256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2)

noncomputable def bringOcticRatPoly (c : ℚ) : Polynomial ℚ :=
  256 * Polynomial.X ^ 8 - 512 * Polynomial.X ^ 6 + Polynomial.C (384 + c ^ 4) * Polynomial.X ^ 4 -
    Polynomial.C (128 + c ^ 4) * Polynomial.X ^ 2 + 16

theorem bring_theta3_general_tau (τ c : ℂ) (hτ : 0 < τ.im) (hc : c ≠ 0)
    (hc4 : c ^ 4 = spinInvariant3 (modularLambda τ))
    (hrem : let q := Complex.exp (Real.pi * Complex.I * τ)
      theta3 q ^ 4 - 4 * theta3 q ^ 2 * theta3 (q ^ 5) ^ 2 + 5 * theta3 (q ^ 5) ^ 4 ≠ 0 ∨
        c ^ 4 ≠ -648) :
    let p := Complex.exp (Real.pi * Complex.I * τ / 5)
    let q := Complex.exp (Real.pi * Complex.I * τ)
    (∀ n : Fin 5, thetaParamDenom theta3 p q n ≠ 0) ∧ (∀ n : Fin 5,
        10 * thetaParam theta3 p q n ^ 2 - 6 * thetaParam theta3 p q n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootITau c τ n)) =
        Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C c := by
  sorry

theorem bring_theta4_general_tau (τ c : ℂ) (hτ : 0 < τ.im) (hc : c ≠ 0)
    (hc4 : c ^ 4 = spinInvariant4 (modularLambda τ))
    (hrem : let q := Complex.exp (Real.pi * Complex.I * τ)
      theta4 q ^ 4 - 4 * theta4 q ^ 2 * theta4 (q ^ 5) ^ 2 + 5 * theta4 (q ^ 5) ^ 4 ≠ 0 ∨
        c ^ 4 ≠ 648) :
    let p := Complex.exp (Real.pi * Complex.I * τ / 5)
    let q := Complex.exp (Real.pi * Complex.I * τ)
    (∀ n : Fin 5, thetaParamDenom theta4 p q n ≠ 0) ∧ (∀ n : Fin 5,
        10 * thetaParam theta4 p q n ^ 2 - 6 * thetaParam theta4 p q n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootIITau c τ n)) =
        Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C c := by
  sorry

theorem bringOctic_classification (c : ℝ) (hc : c ≠ 0) :
    modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧ modulusI (-c) ∈ Set.Ioo (0 : ℝ) 1 ∧
      modulusI c ≠ modulusI (-c) ∧
      modulusI c ^ 2 + modulusI (-c) ^ 2 = 1 ∧
      (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → (bringOctic c k ↔ k = modulusI c ∨ k = modulusI (-c))) ∧
      (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 →
        (bringOctic c k ↔ spinInvariant3 ((k ^ 2 : ℝ) : ℂ) = ((c : ℂ) ^ 4))) := by
  sorry

theorem bring_formula_I (c : ℝ) (hc : c ≠ 0) :
    modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringOctic c (modulusI c) ∧
      ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringOctic c k →
        (∀ n : Fin 5, thetaParamDenom theta3 (nomeFifth k) (nome k) n ≠ 0) ∧
        (∀ n : Fin 5, 10 * thetaParam theta3 (nomeFifth k) (nome k) n ^ 2 -
            6 * thetaParam theta3 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootI c k n)) =
          Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
        Function.Injective (rootI c k) ∧
        (rootI c k 0).im = 0 ∧
        starRingEnd ℂ (rootI c k 1) = rootI c k 4 ∧
        starRingEnd ℂ (rootI c k 2) = rootI c k 3 := by
  sorry

theorem bring_formula_I_lemniscatic :
    modulusI 0 = 1 / Real.sqrt 2 ∧ bringOctic 0 (1 / Real.sqrt 2) ∧
      ellipticTau (1 / Real.sqrt 2) = Complex.I ∧
      modularLambda Complex.I = 1 / 2 ∧
      theta3 (Complex.exp (-Real.pi)) ^ 2 / theta3 (Complex.exp (-5 * Real.pi)) ^ 2 =
        ((5 * (Real.sqrt 5 - 2) : ℝ) : ℂ) ∧
      level5Hauptmodul Complex.I = 1 ∧
      fiedlerInvariant (level5Hauptmodul Complex.I) = 0 ∧
      (∃ n : Fin 5,
        thetaParamDenom theta3 (Complex.exp (-Real.pi / 5)) (Complex.exp (-Real.pi)) n = 0) := by
  sorry

theorem bringQuartic_classification :
    (∀ c k : ℝ, |c| < 4 → k ∈ Set.Ioo (0 : ℝ) 1 → ¬bringQuartic c k) ∧ (∀ c : ℝ, 4 ≤ |c| →
        let k1 := modulusIITrig c; let k2 := (1 - k1) / (1 + k1)
        k1 ∈ Set.Ioo (0 : ℝ) 1 ∧ k2 ∈ Set.Ioo (0 : ℝ) 1 ∧ (4 < |c| → k1 ≠ k2) ∧
          (|c| = 4 → k1 = Real.sqrt 2 - 1 ∧ k2 = Real.sqrt 2 - 1) ∧
          (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → (bringQuartic c k ↔ k = k1 ∨ k = k2)) ∧
          (∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 →
            (bringQuartic c k ↔ spinInvariant4 ((k ^ 2 : ℝ) : ℂ) = (c : ℂ) ^ 4)) ∧
          modulusIIRad |c| = k1 ∧
          (4 ≤ c → modulusIIRad c = k1) ∧
          (c ≤ -4 → modulusIIRad c = 1 / k1 ∧ 1 < modulusIIRad c ∧
            bringQuartic c (-modulusIIRad c) ∧ ¬bringQuartic c (modulusIIRad c))) := by
  sorry

theorem bring_formula_II (c : ℝ) (hc : 4 ≤ |c|) :
    modulusIITrig c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringQuartic c (modulusIITrig c) ∧
      (4 ≤ c → modulusIIRad c = modulusIITrig c) ∧
      ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringQuartic c k →
        (∀ n : Fin 5, thetaParamDenom theta4 (nomeFifth k) (nome k) n ≠ 0) ∧
        (∀ n : Fin 5, 10 * thetaParam theta4 (nomeFifth k) (nome k) n ^ 2 -
            6 * thetaParam theta4 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootII c k n)) =
          Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
        (4 < |c| → Function.Injective (rootII c k)) ∧
        (rootII c k 0).im = 0 ∧
        starRingEnd ℂ (rootII c k 1) = rootII c k 4 ∧
        starRingEnd ℂ (rootII c k 2) = rootII c k 3 := by
  sorry

theorem bring_formula_II_casus_irreducibilis (c : ℝ) (hc0 : c ≠ 0) (hc4 : |c| < 4) :
    ∃ φ : ℝ, φ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2) ∧
      let τ : ℂ := (Real.sqrt 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
      let p : ℂ := Complex.exp (Real.pi * Complex.I * τ / 5)
      let q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
      0 < τ.im ∧ spinInvariant4 (modularLambda τ) = (c : ℂ) ^ 4 ∧
        (∀ n : Fin 5, thetaParamDenom theta4 p q n ≠ 0) ∧
        (∀ n : Fin 5, 10 * thetaParam theta4 p q n ^ 2 - 6 * thetaParam theta4 p q n + 1 ≠ 0) ∧
        ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootIITau (c : ℂ) τ n)) =
          Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
        Function.Injective (rootIITau (c : ℂ) τ) := by
  sorry

theorem bring_formula_III_resolutions (c : ℝ) (hc : 4 ≤ |c|) (k : ℝ)
    (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hq : bringQuartic c k) :
    let t : ℂ := Complex.exp (Real.pi * Complex.I * compTau k / 20)
    (∀ n : Fin 5, thetaParamDenom theta2Quarter t (t ^ 5) n ≠ 0) ∧ (∀ n : Fin 5,
        10 * thetaParam theta2Quarter t (t ^ 5) n ^ 2 -
          6 * thetaParam theta2Quarter t (t ^ 5) n + 1 ≠ 0) ∧
      ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootIIIQuarter c k n)) =
        Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ) ∧
      (4 < |c| → Function.Injective (rootIIIQuarter c k)) ∧
      (rootIIIQuarter c k 0).im = 0 ∧
      starRingEnd ℂ (rootIIIQuarter c k 1) = rootIIIQuarter c k 4 ∧
      starRingEnd ℂ (rootIIIQuarter c k 2) = rootIIIQuarter c k 3 ∧
      (∀ n : Fin 5,
        theta2Quarter (zeta5 ^ (n : ℕ) * t) = theta2Tau ((compTau k + 8 * (n : ℕ)) / 5)) ∧
      rootIIIPrincipal c k 0 = rootII c k 0 ∧
      rootIIITauShift c k 0 = rootII c k 0 ∧
      rootIIIQuarter c k 0 = rootII c k 0 ∧
      rootIIITauShift c k 4 = rootIIIQuarter c k 1 ∧
      rootIIITauShift c k 4 ^ 5 - 5 * rootIIITauShift c k 4 + (c : ℂ) = 0 ∧
      (∀ n : Fin 5, rootIIIModular c k n = rootII c k n) := by
  sorry

theorem bring_formula_III_branch_obstruction (c : ℝ) (hc : 2000 ≤ c) :
    let k : ℝ := (1 - modulusIITrig c) / (1 + modulusIITrig c); let τ' : ℂ := compTau k
    let qp15 : ℂ := Complex.exp (Real.pi * Complex.I * τ' / 5)
    let qp : ℂ := Complex.exp (Real.pi * Complex.I * τ')
    k ∈ Set.Ioo (0 : ℝ) 1 ∧ bringQuartic c k ∧
      (∀ n : Fin 5, thetaParamDenom theta2 qp15 qp n ≠ 0) ∧
      (∀ n : Fin 5,
        10 * thetaParam theta2 qp15 qp n ^ 2 - 6 * thetaParam theta2 qp15 qp n + 1 ≠ 0) ∧
      (∀ n : Fin 5, theta2Tau ((τ' + 2 * (n : ℕ)) / 5) ^ 2 - 4 * theta2Tau τ' ^ 2 +
          5 * theta2Tau (5 * τ') ^ 2 ≠ 0) ∧
      (∀ n : Fin 5,
        n ≠ 0 → rootIIIPrincipal c k n ^ 5 - 5 * rootIIIPrincipal c k n + (c : ℂ) ≠ 0) ∧
      rootIIITauShift c k 0 ^ 5 - 5 * rootIIITauShift c k 0 + (c : ℂ) = 0 ∧
      rootIIITauShift c k 4 ^ 5 - 5 * rootIIITauShift c k 4 + (c : ℂ) = 0 ∧
      (∀ n : Fin 5,
        n ≠ 0 → n ≠ 4 → rootIIITauShift c k n ^ 5 - 5 * rootIIITauShift c k n + (c : ℂ) ≠ 0) := by
  sorry

theorem bring_spin_orbit_octic_and_kleinJ :
    (∀ lam : ℂ, lam ≠ 0 → lam ≠ 1 → spinInvariant3 (1 - lam) = spinInvariant3 lam ∧
        spinInvariant4 (1 - lam) = spinInvariant2 lam ∧
        spinInvariant2 (1 - lam) = spinInvariant4 lam ∧
        spinInvariant3 (lam / (lam - 1)) = -spinInvariant4 lam ∧
        spinInvariant4 (lam / (lam - 1)) = -spinInvariant3 lam ∧
        spinInvariant2 (lam / (lam - 1)) = spinInvariant2 lam) ∧
      (∀ k : ℂ, k ≠ 0 → k ^ 2 ≠ 1 →
        spinInvariant4 (k ^ 2) = (4 * (1 + k ^ 2) ^ 2 / (k * (1 - k ^ 2))) ^ 2) ∧
      (∀ c k : ℂ, k ≠ 0 → k ^ 2 ≠ 1 → (spinInvariant4 (k ^ 2) = c ^ 4 ↔
          (k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1) *
            (k ^ 4 - (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 + (c / 2) ^ 2 * k + 1) = 0)) ∧
      Irreducible (bringOcticRatPoly 2) ∧
      (∀ lam : ℂ, lam ≠ 0 → lam ≠ 1 →
        let j := kleinJFromLambda lam; let s3 := spinInvariant3 lam
        let s4 := spinInvariant4 lam; let s2 := spinInvariant2 lam
        j ^ 2 - (s3 ^ 2 + 207 * s3 + 3456) * j + (144 - s3) ^ 3 = 0 ∧
          j ^ 2 - (s4 ^ 2 - 207 * s4 + 3456) * j + (144 + s4) ^ 3 = 0 ∧
          j ^ 2 - (s2 ^ 2 - 207 * s2 + 3456) * j + (144 + s2) ^ 3 = 0) ∧
      (∀ t : ℂ, (t ^ 2 + 207 * t + 3456) ^ 2 - 4 * (144 - t) ^ 3 = t * (t + 256) * (t + 81) ^ 2 ∧
          (t ^ 2 - 207 * t + 3456) ^ 2 - 4 * (144 + t) ^ 3 = t * (t - 256) * (t - 81) ^ 2) ∧
      (∀ j : ℂ, j ^ 2 - ((0 : ℂ) ^ 2 - 207 * 0 + 3456) * j + (144 + 0) ^ 3 = (j - 1728) ^ 2 ∧
          j ^ 2 - ((256 : ℂ) ^ 2 - 207 * 256 + 3456) * j + (144 + 256) ^ 3 = (j - 8000) ^ 2 ∧
          j ^ 2 - ((81 : ℂ) ^ 2 - 207 * 81 + 3456) * j + (144 + 81) ^ 3 = (j + 3375) ^ 2) := by
  sorry

theorem bring_formulas_main :
    (∀ c : ℝ, c ≠ 0 → modulusI c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringOctic c (modulusI c) ∧
        ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringOctic c k →
          (∀ n : Fin 5, thetaParamDenom theta3 (nomeFifth k) (nome k) n ≠ 0) ∧
          (∀ n : Fin 5, 10 * thetaParam theta3 (nomeFifth k) (nome k) n ^ 2 -
              6 * thetaParam theta3 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
          ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootI c k n)) =
            Polynomial.X ^ 5 + 5 * Polynomial.X + Polynomial.C (c : ℂ)) ∧
    (∀ c : ℝ, 4 ≤ |c| → modulusIITrig c ∈ Set.Ioo (0 : ℝ) 1 ∧ bringQuartic c (modulusIITrig c) ∧
        (4 ≤ c → modulusIIRad c = modulusIITrig c) ∧
        ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 → bringQuartic c k →
          (∀ n : Fin 5, thetaParamDenom theta4 (nomeFifth k) (nome k) n ≠ 0) ∧
          (∀ n : Fin 5, 10 * thetaParam theta4 (nomeFifth k) (nome k) n ^ 2 -
              6 * thetaParam theta4 (nomeFifth k) (nome k) n + 1 ≠ 0) ∧
          ∏ n : Fin 5, (Polynomial.X - Polynomial.C (rootII c k n)) =
            Polynomial.X ^ 5 - 5 * Polynomial.X + Polynomial.C (c : ℂ)) := by
  sorry

end Mathoverflow481673

end
