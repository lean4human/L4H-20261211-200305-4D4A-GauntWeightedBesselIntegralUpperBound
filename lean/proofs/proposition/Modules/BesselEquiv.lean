import BesselSeries

namespace Gaunt

theorem A_eq_bessel (ν x : ℝ) (hx : 0 < x) :
    A ν x = besselI ν x / Real.rpow x ν := by
  change A ν x = besselI ν x / x ^ ν
  rw [eq_div_iff (Real.rpow_pos_of_pos hx ν).ne', A, besselI, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  change coeff ν k * x ^ (2 * k) * x ^ ν =
    (x / 2) ^ (ν + 2 * (k : ℝ)) / ((Nat.factorial k : ℝ) * Real.Gamma (ν + k + 1))
  rw [Real.rpow_add (by positivity : 0 < x / 2), Real.div_rpow hx.le (by norm_num) ν,
    show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by simp,
    Real.rpow_natCast, div_pow, coeff, show Real.rpow 2 ν = (2 : ℝ) ^ ν by rfl]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem B_eq_bessel (ν x : ℝ) (hx : 0 < x) :
    B ν x = besselI (ν + 1) x / Real.rpow x ν := by
  rw [B, C, A_eq_bessel _ _ hx]
  change x * (besselI (ν + 1) x / x ^ (ν + 1)) = besselI (ν + 1) x / x ^ ν
  rw [Real.rpow_add_one hx.ne']
  field_simp

end Gaunt
