import BesselSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set

namespace Gaunt

private theorem from_derivative {f d : ℝ → ℝ} {r x : ℝ}
    (hd : ∀ y, HasDerivAt f (d y) y)
    (hn : ∀ y, r ≤ y → 0 ≤ d y) (hx : r ≤ x) : f r ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r) hc.continuousOn
    (f' := d) (fun y _ => (hd y).hasDerivWithinAt)
    (fun y hy => hn y (interior_subset hy))
  exact hm (mem_Ici.mpr (le_refl r)) (mem_Ici.mpr hx) hx

theorem B_le_A (ν x : ℝ) (hν : -(1/2:ℝ) < ν) (hx : 0 ≤ x) :
    B ν x ≤ A ν x := by
  let f := fun t => Real.exp t * (A ν t - B ν t)
  have hd (t : ℝ) : HasDerivAt f (Real.exp t * ((2*ν+1) * C ν t)) t := by
    convert (Real.hasDerivAt_exp t).mul
      ((deriv_A ν t hν).sub (deriv_B ν t hν)) using 1
    simp only [Pi.sub_apply]
    ring
  have hs : 0 < 2*ν+1 := by linarith
  have h := from_derivative hd (fun t _ => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg hs.le (C_pos ν t hν).le)) hx
  have hf : 0 < f 0 := by simpa [f, B_zero] using A_pos ν 0 hν
  exact (sub_pos.mp (pos_of_mul_pos_right (hf.trans_le h) (Real.exp_pos _).le)).le

noncomputable def J (ν γ x : ℝ) := ∫ t in (0:ℝ)..x, Real.exp (-γ*t) * A ν t

theorem deriv_J (ν γ x : ℝ) (hν : -(1/2:ℝ) < ν) :
    HasDerivAt (J ν γ) (Real.exp (-γ*x) * A ν x) x := by
  have ha : Continuous (A ν) := continuous_iff_continuousAt.mpr
    (fun t => (deriv_A ν t hν).continuousAt)
  have hc : Continuous (fun t => Real.exp (-γ*t) * A ν t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ha
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem short_bound (ν γ x : ℝ) (hν : -(1/2:ℝ) < ν) (hγ : 0 < γ) (hx : 0 ≤ x) :
    J ν γ x ≤ (2*ν+2) * B ν x := by
  let f := fun t => (2*ν+2) * B ν t - J ν γ t
  let d := fun t => (2*ν+2) * (A ν t - (2*ν+1) * C ν t) - Real.exp (-γ*t) * A ν t
  have hd (t : ℝ) : HasDerivAt f (d t) t :=
    ((deriv_B ν t hν).const_mul _).sub (deriv_J ν γ t hν)
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ d t := by
    have he : Real.exp (-γ*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht)
    have hs : 0 ≤ 2*ν+1 := by linarith
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_left (C_bound ν t hν) hs,
      mul_le_mul_of_nonneg_right he (A_pos ν t hν).le]
  have hf : f 0 = 0 := by simp [f, J, B_zero]
  exact sub_nonneg.mp (hf ▸ from_derivative hd hn hx : (0:ℝ) ≤ f x)

private theorem tail_estimate (ν γ x : ℝ) (hν : -(1/2:ℝ) < ν)
    (hγ : 0 < γ) (hg : γ < 1) (hx : 2*(2*ν+1)/(1-γ) ≤ x) :
    (1-γ)/2 * A ν x ≤ A ν x - (2*ν+1) * C ν x - γ * B ν x := by
  have hd := sub_pos.mpr hg
  have hs : 0 < 2*ν+1 := by linarith
  have hx' : 0 ≤ x := le_trans (by positivity) hx
  have hu : (2*ν+1) * C ν x ≤ (1-γ)/2 * B ν x := by
    rw [B_eq]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hx) (C_pos ν x hν).le
    linarith only [h]
  have hb := mul_le_mul_of_nonneg_left (B_le_A ν x hν hx')
    (show 0 ≤ (1+γ)/2 by linarith)
  linarith only [hu,hb]

private theorem extend_bound (ν γ M r x : ℝ) (hν : -(1/2:ℝ) < ν)
    (hγ : 0 < γ) (hg : γ < 1) (hr : 2*(2*ν+1)/(1-γ) ≤ r)
    (hM : 2/(1-γ) ≤ M) (hx : r ≤ x)
    (hi : J ν γ r < M * Real.exp (-γ*r) * B ν r) :
    J ν γ x < M * Real.exp (-γ*x) * B ν x := by
  let f := fun y => M * Real.exp (-γ*y) * B ν y - J ν γ y
  let d := fun y => Real.exp (-γ*y) *
      (M * (A ν y - (2*ν+1) * C ν y - γ * B ν y) - A ν y)
  have hf (y : ℝ) : HasDerivAt f (d y) y := by
    have he := ((hasDerivAt_id' y).const_mul (-γ)).exp
    convert (((he.const_mul M).mul (deriv_B ν y hν)).sub (deriv_J ν γ y hν)) using 1
    unfold d
    ring
  have hn (y : ℝ) (hy : r ≤ y) : 0 ≤ d y := by
    have hpos : 0 < 1-γ := sub_pos.mpr hg
    have hM' : 0 ≤ M := le_trans (by positivity) hM
    have hb := mul_le_mul_of_nonneg_left (tail_estimate ν γ y hν hγ hg
      (hr.trans hy)) hM'
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp hM) (A_pos ν y hν).le
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [h,hb])
  exact sub_pos.mp (lt_of_lt_of_le (show 0 < f r from sub_pos.mpr hi)
    (from_derivative hf hn hx))

theorem integral_bound (ν γ : ℝ) (hν : -(1/2:ℝ) < ν) (hγ : 0 < γ) (hg : γ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 < x → J ν γ x < M * Real.exp (-γ*x) * B ν x := by
  let r := 2*(2*ν+1)/(1-γ)
  let M := (2*ν+2)*Real.exp (γ*r) + 2/(1-γ)
  have hd : 0 < 1-γ := sub_pos.mpr hg
  have hs : 0 < 2*ν+1 := by linarith
  have hs' : 0 < 2*ν+2 := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hM : 2/(1-γ) ≤ M := le_add_of_nonneg_left (by positivity)
  have short (y : ℝ) (hy : 0 < y) (hy' : y ≤ r) :
      J ν γ y < M * Real.exp (-γ*y) * B ν y := by
    have hb : 0 < B ν y := by rw [B_eq]; exact mul_pos hy (C_pos ν y hν)
    have hm : (2*ν+2)*Real.exp (γ*y) < M :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy' hγ.le)) hs'.le)
        (lt_add_of_pos_right _ (by positivity))
    apply lt_of_le_of_lt (short_bound ν γ y hν hγ hy.le)
    apply mul_lt_mul_of_pos_right _ hb
    have he := mul_lt_mul_of_pos_right hm (Real.exp_pos (-γ*y))
    rwa [mul_assoc (2*ν+2), ← Real.exp_add,
      show γ*y + -γ*y = 0 by ring, Real.exp_zero, mul_one] at he
  refine ⟨M, lt_of_lt_of_le (by positivity) hM, ?_⟩
  intro x hx
  rcases le_total x r with h | h
  · exact short x hx h
  · exact extend_bound ν γ M r x hν hγ hg le_rfl hM h (short r hr le_rfl)

end Gaunt
