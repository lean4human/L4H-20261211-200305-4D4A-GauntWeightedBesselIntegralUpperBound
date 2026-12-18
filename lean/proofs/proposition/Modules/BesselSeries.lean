import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace Gaunt

noncomputable def besselI (α y : ℝ) : ℝ :=
  ∑' k : ℕ, Real.rpow (y / 2) (α + 2 * (k : ℝ)) /
    ((Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1))

noncomputable def coeff (ν : ℝ) (k : ℕ) : ℝ :=
  1 / (Real.rpow 2 ν * 2 ^ (2 * k) * (Nat.factorial k : ℝ) * Real.Gamma (ν + k + 1))

noncomputable def A (ν x : ℝ) : ℝ :=
  ∑' k : ℕ, coeff ν k * x ^ (2 * k)

noncomputable def C (ν x : ℝ) : ℝ := A (ν+1) x

noncomputable def B (ν x : ℝ) : ℝ := x * C ν x

theorem B_eq (ν x : ℝ) : B ν x = x * C ν x := rfl

theorem B_zero (ν : ℝ) : B ν 0 = 0 := by simp [B]

theorem coeff_pos (ν : ℝ) (hν : -(1/2:ℝ) < ν) (k : ℕ) : 0 < coeff ν k := by
  have h : 0 < Real.Gamma (ν + k + 1) :=
    Real.Gamma_pos_of_pos (by have hk : 0 ≤ (k:ℝ) := by positivity
                              linarith)
  unfold coeff
  have h2 : 0 < Real.rpow 2 ν := Real.rpow_pos_of_pos (by norm_num) _
  positivity

theorem coeff_shift (ν : ℝ) (k : ℕ) :
    (2 * (k:ℝ) + 2) * coeff ν (k+1) = coeff (ν+1) k := by
  unfold coeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_add, mul_one, pow_add,
    show ν + ((k:ℝ) + 1) + 1 = ν + 1 + k + 1 by ring]
  change _ = 1 / ((2:ℝ) ^ (ν + 1) * _ * _ * _)
  rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  have hk : (k:ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * (k:ℝ) + 2 = 2 * ((k:ℝ)+1) by ring]
  change 2 * (↑k + 1) * (1 / ((2:ℝ) ^ ν * _ * _ * _)) = _
  field_simp

theorem coeff_gamma (ν : ℝ) (hν : -(1/2:ℝ) < ν) (k : ℕ) :
    (2*ν + 2 + 2*(k:ℝ)) * coeff (ν+1) k = coeff ν k := by
  have h : 0 < ν + k + 1 := by
    have hk : 0 ≤ (k:ℝ) := by positivity
    linarith
  unfold coeff
  rw [show ν+1+(k:ℝ)+1 = (ν+k+1)+1 by ring, Real.Gamma_add_one h.ne']
  change _ * (1 / ((2:ℝ) ^ (ν + 1) * _ * _ * _)) = _
  rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  rw [show 2 * ν + 2 + 2 * (k:ℝ) = 2 * (ν+k+1) by ring]
  change _ = 1 / ((2:ℝ) ^ ν * _ * _ * _)
  field_simp

theorem term_nonneg (ν x : ℝ) (hν : -(1/2:ℝ) < ν) (k : ℕ) :
    0 ≤ coeff ν k * x ^ (2*k) :=
  mul_nonneg (coeff_pos ν hν k).le (by rw [pow_mul]; positivity)

theorem summable_A (ν x : ℝ) (hν : -(1/2:ℝ) < ν) :
    Summable (fun k => coeff ν k * x ^ (2*k)) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (x^2)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  simp only [Real.norm_eq_abs, abs_of_nonneg (term_nonneg ν x hν _)]
  have hv : x^2 < (k:ℝ) := hN.trans_le (by exact_mod_cast hk)
  rw [show 2*(k+1) = 2*k+2 by omega, pow_add]
  rw [← coeff_gamma ν hν k, ← coeff_shift]
  have hd : 2*x^2 ≤ (2*ν+2+2*(k:ℝ))*(2*k+2) := by
    have hu : 0 ≤ (k:ℝ) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 2*ν+1 by linarith) hu]
  have h0 : 0 ≤ coeff ν (k+1) * x ^ (2*k) :=
    mul_nonneg (coeff_pos ν hν (k+1)).le (by rw [pow_mul]; positivity)
  linarith only [mul_le_mul_of_nonneg_right hd h0]

theorem A_pos (ν x : ℝ) (hν : -(1/2:ℝ) < ν) : 0 < A ν x := by
  apply (summable_A ν x hν).tsum_pos (term_nonneg ν x hν) 0
  simpa using coeff_pos ν hν 0

theorem C_pos (ν x : ℝ) (hν : -(1/2:ℝ) < ν) : 0 < C ν x :=
  A_pos (ν+1) x (by linarith)

theorem C_bound (ν x : ℝ) (hν : -(1/2:ℝ) < ν) :
    (2*ν+2) * C ν x ≤ A ν x := by
  have hν' : -(1/2:ℝ) < ν+1 := by linarith
  unfold C A
  rw [← tsum_mul_left]
  apply ((summable_A (ν+1) x hν').mul_left _).tsum_le_tsum _ (summable_A ν x hν)
  intro k
  rw [← coeff_gamma ν hν k]
  nlinarith only [mul_nonneg (show (0:ℝ) ≤ k by positivity) (term_nonneg (ν+1) x hν' k)]

theorem deriv_A (ν x : ℝ) (hν : -(1/2:ℝ) < ν) :
    HasDerivAt (A ν) (B ν x) x := by
  let R := |x| + 1
  have hx : x ∈ Set.Ioo (-R) R := abs_lt.mp (show |x| < |x| + 1 by linarith)
  have hν' : -(1/2:ℝ) < ν+1 := by linarith
  have hs := (summable_nat_add_iff 1).mpr (summable_A ν x hν)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (y : ℝ) => coeff ν (k+1) * y ^ (2*(k+1)))
    (g' := fun k y => y * (coeff (ν+1) k * y ^ (2*k)))
    ((summable_A (ν+1) R hν').mul_left R) isOpen_Ioo isPreconnected_Ioo
    (by
      intro k y _
      have h := (hasDerivAt_pow (2*(k+1)) y).const_mul (coeff ν (k+1))
      rw [← coeff_shift, show 2*(k+1)-1 = 2*k+1 by omega] at *
      convert h using 1
      push_cast
      ring)
    (by
      intro k y hy
      have hb := (abs_lt.mpr hy).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (coeff_pos (ν+1) hν' k)]
      exact mul_le_mul hb (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hb _)
        (coeff_pos (ν+1) hν' k).le) (term_nonneg (ν+1) |y| hν' k) ((abs_nonneg y).trans hb))
    hx hs hx
  have ha : A ν = fun y => coeff ν 0 +
      ∑' k : ℕ, coeff ν (k+1) * y ^ (2*(k+1)) := by
    funext y
    simpa only [A, mul_zero, pow_zero, mul_one] using
      (summable_A ν y hν).tsum_eq_zero_add
  rw [ha, B, C, A, ← tsum_mul_left]
  exact hd.const_add (coeff ν 0)

theorem deriv_B (ν x : ℝ) (hν : -(1/2:ℝ) < ν) :
    HasDerivAt (B ν) (A ν x - (2*ν+1) * C ν x) x := by
  let R := |x| + 1
  have hx : x ∈ Set.Ioo (-R) R := abs_lt.mp (show |x| < |x| + 1 by linarith)
  have hν' : -(1/2:ℝ) < ν+1 := by linarith
  have hb : B ν = fun y => ∑' k : ℕ, y * (coeff (ν+1) k * y ^ (2*k)) := by
    funext y
    rw [B, C, A, tsum_mul_left]
  rw [hb, C, A, A, ← tsum_mul_left, ← (summable_A ν x hν).tsum_sub
    ((summable_A (ν+1) x hν').mul_left (2*ν+1))]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (y : ℝ) => y * (coeff (ν+1) k * y ^ (2*k)))
    (g' := fun k y => coeff ν k * y ^ (2*k) - (2*ν+1) * (coeff (ν+1) k * y ^ (2*k)))
    (summable_A ν R hν) isOpen_Ioo isPreconnected_Ioo ?_ ?_ hx
    ((summable_A (ν+1) x hν').mul_left x) hx
  · intro k y _
    have h := (hasDerivAt_pow (2*k+1) y).const_mul (coeff (ν+1) k)
    rw [Nat.add_sub_cancel] at h
    rw [← coeff_gamma ν hν k]
    convert h using 1
    · funext z
      ring
    · push_cast
      ring
  · intro k y hy
    have hm := (abs_lt.mpr hy).le
    have h0 : 0 ≤ coeff ν k * y ^ (2*k) - (2*ν+1) * (coeff (ν+1) k * y ^ (2*k)) := by
      rw [← coeff_gamma ν hν k]
      linarith only [mul_nonneg (show (0:ℝ) ≤ 2*(k:ℝ)+1 by positivity)
        (term_nonneg (ν+1) y hν' k)]
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    refine (sub_le_self _ (mul_nonneg (by linarith) (term_nonneg (ν+1) y hν' k))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (coeff_pos ν hν k).le
    exact (le_abs_self _).trans ((abs_pow y (2*k)).le.trans
      (pow_le_pow_left₀ (abs_nonneg y) hm _))

end Gaunt
