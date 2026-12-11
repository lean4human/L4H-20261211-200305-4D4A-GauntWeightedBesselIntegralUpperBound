import Mathlib

def wishpool_target_prop : Prop :=
  let besselI : ℝ → ℝ → ℝ := fun α y =>
    tsum (fun k : ℕ =>
      Real.rpow (y / 2) (α + 2 * (k : ℝ)) /
        ((Nat.factorial k : ℝ) * Real.Gamma (α + (k : ℝ) + 1)))
  ∀ ν γ : ℝ, -(1 / 2 : ℝ) < ν → 0 < γ → γ < 1 →
    ∃ M : ℝ, 0 < M ∧
      ∀ x : ℝ, 0 < x →
        intervalIntegral.integral
          (fun t : ℝ => Real.exp (-γ * t) * (besselI ν t / Real.rpow t ν))
          0 x MeasureTheory.volume <
          M * Real.exp (-γ * x) * (besselI (ν + 1) x / Real.rpow x ν)
