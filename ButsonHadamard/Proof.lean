/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ButsonHadamard.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Proofs for `FormalConjectures.Wikipedia.ButsonHadamardMatrix`

1. `OMA.solution_prime_divisibility`: Butson's prime divisibility theorem (1962).
2. `OMA.solution_not_forall`: Disproof of existence of `H(p, m * p)` for all odd primes `p` and
   `m ≥ 1`, via nonexistence of `H(3, 15)` (de Launey 1984 / Winterhof 2000).
-/

open scoped BigOperators
open ButsonHadamardMatrix

namespace ButsonHadamardProof

/- Part 1: Butson's prime divisibility theorem -/

public theorem butson_prime_divisibility_proof {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hex : ∃ M, ButsonHadamardMatrix.IsButsonHadamard (n := n) p M) : p ∣ n := by
  revert p n hp hn hex
  intro p n hp hn hex
  rcases hex with ⟨M, hp_pos, hpow, horth⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  have horth01 : ∑ j : Fin n, M i0 j * star (M i1 j) = 0 := by
    have h01 := congr_fun (congr_fun horth i0) i1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hi01] using h01
  have hz_pow : ∀ j : Fin n, (M i0 j * star (M i1 j)) ^ p = 1 := by
    intro j
    rw [mul_pow, hpow i0 j, one_mul, ← star_pow, hpow i1 j, star_one]
  have hex_exp : ∀ j : Fin n, ∃ r : Fin p, ζ ^ (r : ℕ) = M i0 j * star (M i1 j) := by
    intro j
    rcases hζ.eq_pow_of_pow_eq_one (hz_pow j) with ⟨k, hk, hkz⟩
    exact ⟨⟨k, hk⟩, hkz⟩
  choose a ha using hex_exp
  let c : Fin p → ℕ := fun r => (Finset.univ.filter (fun j : Fin n => a j = r)).card
  have hsum_c : ∑ r : Fin p, c r = n := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin p))) (g := a)
    simpa [c] using h
  have hsum_ζ : ∑ r : Fin p, (c r : ℂ) * ζ ^ (r : ℕ) = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin p)))
      (g := a)
      (fun j _ => Finset.mem_univ (a j))
      (fun j => M i0 j * star (M i1 j))
    rw [horth01] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : ∀ j ∈ Finset.univ.filter (fun j : Fin n => a j = r),
        M i0 j * star (M i1 j) = ζ ^ (r : ℕ) := by
      intro j hj
      have hj' : a j = r := (Finset.mem_filter.mp hj).2
      rw [← hj', ha j]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  let P : Polynomial ℚ := ∑ r : Fin p, Polynomial.C (c r : ℚ) * Polynomial.X ^ (r : ℕ)
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_X, map_natCast]
    exact hsum_ζ
  have hminpoly_dvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ hP_eval
  have hminpoly_eq : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ := by
    have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hp_pos
    have hmon : (Polynomial.cyclotomic p ℚ).Monic := Polynomial.cyclotomic.monic p ℚ
    have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζ.isRoot_cyclotomic hp_pos
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  rw [hminpoly_eq] at hminpoly_dvd
  rcases hminpoly_dvd with ⟨Q, hPQ⟩
  have hP_coeff : ∀ k : ℕ, (hk : k < p) → P.coeff k = (c ⟨k, hk⟩ : ℚ) := by
    intro k hk
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro r _ hr
      have hne : k ≠ (r : ℕ) := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_coeff_ge : ∀ k : ℕ, p ≤ k → P.coeff k = 0 := by
    intro k hk
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : k ≠ (r : ℕ) := by omega
    simp [hne]
  have hP_deg : P.natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    exact hP_coeff_ge k (by omega)
  have hΦ_monic : (Polynomial.cyclotomic p ℚ).Monic := Polynomial.cyclotomic.monic p ℚ
  have hΦ_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hQ_deg : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hmul_deg : (Polynomial.cyclotomic p ℚ * Q).natDegree =
          (Polynomial.cyclotomic p ℚ).natDegree + Q.natDegree :=
        hΦ_monic.natDegree_mul' hQ0
      rw [← hPQ, hΦ_deg] at hmul_deg
      omega
  have hQ_C : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hΦ_prime : Polynomial.cyclotomic p ℚ = ∑ i ∈ Finset.range p, Polynomial.X ^ i :=
    Polynomial.cyclotomic_prime ℚ p
  have hc_const : ∀ r : Fin p, c r = c ⟨0, hp.pos⟩ := by
    have hcoeff_eq : ∀ r : Fin p, (c r : ℚ) = Q.coeff 0 := by
      intro r
      rw [← hP_coeff r.val r.isLt, hPQ, hQ_C, hΦ_prime, Polynomial.coeff_mul_C,
        Polynomial.finsetSum_coeff]
      have h1 : (∑ i ∈ Finset.range p, (Polynomial.X ^ i : Polynomial ℚ).coeff r.val) = 1 := by
        rw [Finset.sum_eq_single r.val]
        · simp [Polynomial.coeff_X_pow]
        · intro i _ hi
          simp [Polynomial.coeff_X_pow, Ne.symm hi]
        · intro hr
          exact absurd (Finset.mem_range.mpr r.isLt) hr
      rw [h1, one_mul, Polynomial.coeff_C_zero]
    intro r
    have hq : (c r : ℚ) = (c ⟨0, hp.pos⟩ : ℚ) := by
      rw [hcoeff_eq r, hcoeff_eq ⟨0, hp.pos⟩]
    exact Nat.cast_injective hq
  have hn_eq : n = p * c ⟨0, hp.pos⟩ := by
    rw [← hsum_c]
    calc
      ∑ r : Fin p, c r = ∑ _r : Fin p, c ⟨0, hp.pos⟩ :=
        Finset.sum_congr rfl fun r _ => hc_const r
      _ = p * c ⟨0, hp.pos⟩ := by simp
  exact ⟨c ⟨0, hp.pos⟩, hn_eq⟩

/- Part 2: Nonexistence of H(3, 15) -/

private noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  apply Complex.ext
  · simp [omega3, sq, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega3, sq, Complex.mul_im]
    ring

private lemma star_omega3 : star omega3 = -1 - omega3 := by
  apply Complex.ext
  · simp [omega3]; norm_num
  · simp [omega3]

private lemma cube_eq_one_iff_omega3 (z : ℂ) (hz : z ^ 3 = 1) :
    z = 1 ∨ z = omega3 ∨ z = -1 - omega3 := by
  have hprod : (z - 1) * (z - omega3) * (z - (-1 - omega3)) = 0 := by
    have h1 : (z - 1) * (z - omega3) * (z - (-1 - omega3)) =
        (z ^ 3 - 1) - (z - 1) * (omega3 ^ 2 + omega3 + 1) := by ring
    rw [h1, hz, omega3_sq_add_omega3_add_one]
    ring
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private def eisensteinSubring : Subring ℂ where
  carrier := {z : ℂ | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega3}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ - b₁ * b₂, ?_⟩
    push_cast
    linear_combination (b₁ : ℂ) * (b₂ : ℂ) * omega3_sq_add_omega3_add_one

private lemma det_mem_eisensteinSubring {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, M i j ∈ eisensteinSubring) : M.det ∈ eisensteinSubring := by
  rw [Matrix.det_apply]
  refine Subring.sum_mem eisensteinSubring fun σ _ => ?_
  have hprod : (∏ i : Fin n, M (σ i) i) ∈ eisensteinSubring :=
    Subring.prod_mem eisensteinSubring fun i _ => hM (σ i) i
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) ∈ eisensteinSubring :=
    ⟨Equiv.Perm.sign σ, 0, by simp⟩
  rw [Units.smul_def, zsmul_eq_mul]
  exact Subring.mul_mem eisensteinSubring hsign hprod

private lemma eisenstein_norm_mul_star (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * omega3) * star ((a : ℂ) + (b : ℂ) * omega3) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  have hstar : star ((a : ℂ) + (b : ℂ) * omega3) = (a : ℂ) + (b : ℂ) * (-1 - omega3) := by
    rw [star_add, star_mul, star_omega3, Complex.star_def, map_intCast, map_intCast]
    ring
  rw [hstar]
  push_cast
  linear_combination -(b : ℂ) ^ 2 * omega3_sq_add_omega3_add_one

private lemma eisenstein_norm_dvd_five (a b : ℤ) (h : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2) :
    (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := by
  have h5 : ∀ x y : ZMod 5, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hz : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
  push_cast at hz
  obtain ⟨ha, hb⟩ := h5 (a : ZMod 5) (b : ZMod 5) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb⟩

private lemma eisenstein_norm_ne_five_odd_pow (m : ℤ) (hm : ¬ (5 : ℤ) ∣ m) :
    ∀ k : ℕ, ∀ a b : ℤ, a ^ 2 - a * b + b ^ 2 ≠ 5 ^ (2 * k + 1) * m := by
  intro k
  induction k with
  | zero =>
    intro a b hab
    have hdvd : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
      rw [hab]
      exact ⟨m, by ring⟩
    rcases eisenstein_norm_dvd_five a b hdvd with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
    apply hm
    refine ⟨a' ^ 2 - a' * b' + b' ^ 2, ?_⟩
    have hmul : 5 * m = 5 * (5 * (a' ^ 2 - a' * b' + b' ^ 2)) := by
      calc 5 * m = 5 ^ (2 * 0 + 1) * m := by ring
        _ = (5 * a') ^ 2 - (5 * a') * (5 * b') + (5 * b') ^ 2 := hab.symm
        _ = 5 * (5 * (a' ^ 2 - a' * b' + b' ^ 2)) := by ring
    exact mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) hmul
  | succ k ih =>
    intro a b hab
    have hdvd : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
      rw [hab]
      refine ⟨5 ^ (2 * k + 2) * m, ?_⟩
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      ring
    rcases eisenstein_norm_dvd_five a b hdvd with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
    apply ih a' b'
    have hmul : 25 * (a' ^ 2 - a' * b' + b' ^ 2) = 25 * (5 ^ (2 * k + 1) * m) := by
      calc 25 * (a' ^ 2 - a' * b' + b' ^ 2)
          = (5 * a') ^ 2 - (5 * a') * (5 * b') + (5 * b') ^ 2 := by ring
        _ = 5 ^ (2 * (k + 1) + 1) * m := hab
        _ = 5 ^ ((2 * k + 1) + 2) * m := by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
        _ = 25 * (5 ^ (2 * k + 1) * m) := by rw [pow_add]; ring
    exact mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0) hmul

public theorem not_forall_odd_prime_mul_exists_proof :
    ¬ ∀ (p m : ℕ), p.Prime → 3 ≤ p → 1 ≤ m →
      ∃ M, ButsonHadamardMatrix.IsButsonHadamard (n := m * p) p M := by
  intro h
  rcases h 3 5 Nat.prime_three (by omega) (by omega) with ⟨M, _, hpow, horth⟩
  have hM_mem : ∀ i j, M i j ∈ eisensteinSubring := by
    intro i j
    rcases cube_eq_one_iff_omega3 (M i j) (hpow i j) with h1 | h2 | h3
    · exact ⟨1, 0, by simp [h1]⟩
    · exact ⟨0, 1, by simp [h2]⟩
    · exact ⟨-1, -1, by push_cast; rw [h3]; ring⟩
  rcases det_mem_eisensteinSubring M hM_mem with ⟨a, b, hdet⟩
  have hdet_mul : M.det * star M.det = (15 : ℂ) ^ 15 := by
    have h1 := congr_arg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at h1
    simpa using h1
  rw [hdet, eisenstein_norm_mul_star] at hdet_mul
  have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) = (((15 : ℤ) ^ 15 : ℤ) : ℂ) := by
    rw [Int.cast_pow, Int.cast_ofNat]
    exact hdet_mul
  have hnorm : a ^ 2 - a * b + b ^ 2 = (15 : ℤ) ^ 15 := Int.cast_injective hcast
  have h15 : (15 : ℤ) ^ 15 = 5 ^ (2 * 7 + 1) * (3 ^ 15) := by
    rw [show (15 : ℤ) = 5 * 3 by norm_num, mul_pow]
  have hndvd : ¬ (5 : ℤ) ∣ (3 : ℤ) ^ 15 := by
    intro hdvd
    have hprime : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h3 : (5 : ℤ) ∣ 3 := hprime.dvd_of_dvd_pow hdvd
    omega
  rw [h15] at hnorm
  exact eisenstein_norm_ne_five_odd_pow (3 ^ 15) hndvd 7 a b hnorm

end ButsonHadamardProof

