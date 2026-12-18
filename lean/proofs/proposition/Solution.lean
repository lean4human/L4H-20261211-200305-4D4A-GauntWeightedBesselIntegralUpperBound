import Target
import BesselBound
import BesselEquiv

open MeasureTheory Gaunt

/-- The continuous extension at zero does not change the interval integral. -/
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro I ν γ hν hγ hg
  obtain ⟨M, hM, bound⟩ := integral_bound ν γ hν hγ hg
  refine ⟨M, hM, ?_⟩
  intro x hx
  have heq : (∫ t in (0:ℝ)..x, Real.exp (-γ*t) * (I ν t / Real.rpow t ν)) =
      J ν γ x := by
    unfold J
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact congrArg (fun u : ℝ => Real.exp (-γ*t) * u) (A_eq_bessel ν t ht.1).symm
  have h := bound x hx
  rw [B_eq_bessel ν x hx] at h
  rw [heq]
  exact h
