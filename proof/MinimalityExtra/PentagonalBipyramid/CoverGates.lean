module

public import MinimalityExtra.PentagonalBipyramid.CoverRows

/-!
# The rows as the gates of the two systems of the cover

`gateG i`, `gateX i`: the row with gate number `i`, written out, with the operands in the order of the gates.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

section

variable {n w z D g tau rho nu lam Q S : ℝ} (h : RowsG n w z D g tau rho nu lam Q S)

include h

/-- Row `h>=0`. -/
theorem gateG80 : 0 ≤ ((((1 : ℤ) : ℝ) - w) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) := by
  have k := h.h0; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `14s`. -/
theorem gateG101 : 0 ≤ ((((D * (((((1 : ℤ) : ℝ) - w) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) - (S * (((1 : ℤ) : ℝ) + (n + D))))) * (((nu + ((1 : ℤ) : ℝ)) + (lam * (n - (D * nu)))) + (n * Q))) - (Q * (((1 : ℤ) : ℝ) + (n + D)))) - (lam * (n + ((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + (D * rho)))))) := by
  have k := h.row14; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `aS<=h`. -/
theorem gateG94 : 0 ≤ (((((1 : ℤ) : ℝ) - w) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) - (S * (((1 : ℤ) : ℝ) + (n + D)))) := by
  have k := h.hsig; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S2`. -/
theorem gateG113 : 0 ≤ ((z * ((((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))) * (n - (D * nu))) * (((((1 : ℤ) : ℝ) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) + (Q * (w * D))) - (S * ((n + D) + (((1 : ℤ) : ℝ) + (w * D))))))) - ((((((1 : ℤ) : ℝ) + (n - (D * g))) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((D * g) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho))))) * ((((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (nu * ((n + D) + (((1 : ℤ) : ℝ) + (w * D))))) + (lam * ((D * nu) + ((((1 : ℤ) : ℝ) + (w * D)) * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho))))))))) := by
  have k := h.S2; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S3`. -/
theorem gateG125 : 0 ≤ (((((1 : ℤ) : ℝ) - (z * (n + (D * tau)))) * ((((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))) * (Q - S)) - ((g - (n - (D * g))) - (nu * (((1 : ℤ) : ℝ) + (n - (D * g))))))) + ((n - (D * nu)) * ((lam * (((((1 : ℤ) : ℝ) + (n - (D * g))) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((D * g) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho)))))) - (z * (g + (rho * (((1 : ℤ) : ℝ) + (w * D)))))))) := by
  have k := h.S3; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S4`. -/
theorem gateG139 : 0 ≤ ((z * ((((((1 : ℤ) : ℝ) + (n + D)) * (n - (D * nu))) * (tau + ((Q + (S * (n + D))) - ((1 : ℤ) : ℝ)))) - (((n + D) + (D * lam)) * ((n + (D * tau)) * (tau + nu))))) + (((n - (D * nu)) * (((1 : ℤ) : ℝ) - (D * lam))) * ((tau + nu) * (((1 : ℤ) : ℝ) - z)))) := by
  have k := h.S4; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S6`. -/
theorem gateG155 : 0 ≤ ((((tau + nu) * ((((1 : ℤ) : ℝ) + (D * rho)) - (D * tau))) * ((((g + ((1 : ℤ) : ℝ)) / ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D)))) * (((n - (D * nu)) * (((1 : ℤ) : ℝ) - (D * lam))) - (z * ((D * tau) * ((n + D) + (D * lam)))))) - (z * ((nu + (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (lam * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho)))))))) - (z * ((tau * (n + (D * tau))) * (((nu + (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (lam * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho))))) - (((n + D) + (D * lam)) * (((g + ((1 : ℤ) : ℝ)) / ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D)))) * (D * nu))))))) := by
  have k := h.S6; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `12q`. -/
theorem gateG219 : 0 ≤ ((((((n - (D * g)) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) - (g * (((1 : ℤ) : ℝ) - (z * (D * tau))))) - (z * (rho * (n * (((1 : ℤ) : ℝ) + (w * D)))))) + (Q * (((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))))) + (((z * (((((1 : ℤ) : ℝ) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) + (Q * (w * D))) * (((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))) * (n - (D * nu))))) - ((((1 : ℤ) : ℝ) + (rho * (n + D))) * ((((1 : ℤ) : ℝ) + (w * D)) * (((((1 : ℤ) : ℝ) + (n - (D * g))) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((D * g) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho)))))))) / (min ((n + D) + (((1 : ℤ) : ℝ) + (w * D))) ((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + ((((1 : ℤ) : ℝ) + (D * rho)) / n)))))) := by
  have k := h.row12; dsimp only at k; simp only [Int.cast_one, mul_comm D rho]; linear_combination k

/-- Row `H1`. -/
theorem gateG58 : 0 ≤ ((((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + (D * rho))) - ((n - (D * g)) * (n + (D * tau)))) - (D * tau)) := by
  have k := h.H1; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `H2`. -/
theorem gateG240 : 0 ≤ ((n * ((g + ((1 : ℤ) : ℝ)) / ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))))) - tau) := by
  have k := h.H2; simp only [Int.cast_one]; linear_combination k

/-- Row `bv<=bt`. -/
theorem gateG243 : 0 ≤ (tau - (z * (nu * (n + D)))) := by
  have k := h.ten; linear_combination k

/-- Row `v<=n`. -/
theorem gateG29 : 0 ≤ (n - (D * nu)) := by
  have k := h.vn; linear_combination k

/-- Row `B>=0`. -/
theorem gateG51 : 0 ≤ (((1 : ℤ) : ℝ) - (z * (n + (D * tau)))) := by
  have k := h.B0; simp only [Int.cast_one]; linear_combination k

/-- Row `x>=0`. -/
theorem gateG13 : 0 ≤ (n - (D * g)) := by
  have k := h.x0; linear_combination k

/-- Row `t>=t0`. -/
theorem gateG248 : 0 ≤ ((tau * ((n - (D * g)) * (n + (((1 : ℤ) : ℝ) + (w * D))))) - ((((1 : ℤ) : ℝ) + (w * D)) * ((((1 : ℤ) : ℝ) + (n - (D * g))) - (z * ((n - (D * g)) + (((1 : ℤ) : ℝ) + (w * D))))))) := by
  have k := h.t_ge; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `J<=xan`. -/
theorem gateG272 : 0 ≤ ((z * (n * ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))))) - (((((1 : ℤ) : ℝ) + (n - (D * g))) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((D * g) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho)))))) := by
  have k := h.J49; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `b50`. -/
theorem gateG279 : 0 ≤ ((z * (((((1 : ℤ) : ℝ) + (n + D)) * (n * (n + D))) + ((n + D) * (n + ((1 : ℤ) : ℝ))))) - (((1 : ℤ) : ℝ) + (n + D))) := by
  have k := h.b_lt; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S2C`. -/
theorem gateG286 : 0 ≤ ((z * (((((1 : ℤ) : ℝ) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) + (Q * (w * D))) * (n * ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D)))))) - ((((1 : ℤ) : ℝ) + (rho * (n + D))) * ((((1 : ℤ) : ℝ) + (w * D)) * ((((1 : ℤ) : ℝ) + (n - (D * g))) - (z * ((n - (D * g)) + (((1 : ℤ) : ℝ) + (w * D)))))))) := by
  have k := h.core; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `F<=pbn`. -/
theorem gateG289 : 0 ≤ ((n * (g + ((1 : ℤ) : ℝ))) - (z * (((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D))) * (((1 : ℤ) : ℝ) + (rho * (n + D)))))) := by
  have k := h.Fpbn; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `16b`. -/
theorem gateG147 : 0 ≤ ((((g + ((1 : ℤ) : ℝ)) / ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D)))) * (((n - (D * nu)) * (((1 : ℤ) : ℝ) - (D * lam))) - (z * ((D * tau) * ((n + D) + (D * lam)))))) - (z * ((nu + (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (lam * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho))))))) := by
  have k := h.E16; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `l<=1`. -/
theorem gateG40 : 0 ≤ (((1 : ℤ) : ℝ) - (D * lam)) := by
  have k := h.l1; simp only [Int.cast_one]; linear_combination k

/-- Row `apn>F`. -/
theorem gateG298 : 0 ≤ ((((g + ((1 : ℤ) : ℝ)) / ((n - (D * g)) * (((1 : ℤ) : ℝ) + (n + D)))) * (n * (((1 : ℤ) : ℝ) + (n + D)))) - (((1 : ℤ) : ℝ) + (rho * (n + D)))) := by
  have k := h.apn; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `xR<n`. -/
theorem gateG300 : 0 ≤ (g - (rho * (n - (D * g)))) := by
  have k := h.xR; linear_combination k

end

section

variable {n w z D x tau rho nu lam Q S : ℝ} (h : RowsX n w z D x tau rho nu lam Q S)

include h

/-- Row `h>=0`. -/
theorem gateX87 : 0 ≤ ((((1 : ℤ) : ℝ) - w) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) := by
  have k := h.h0; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `14s`. -/
theorem gateX108 : 0 ≤ ((((D * (((((1 : ℤ) : ℝ) - w) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) - (S * (((1 : ℤ) : ℝ) + (n + D))))) * (((nu + ((1 : ℤ) : ℝ)) + (lam * (n - (D * nu)))) + (n * Q))) - (Q * (((1 : ℤ) : ℝ) + (n + D)))) - (lam * (n + ((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + (D * rho)))))) := by
  have k := h.row14; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `aS<=h`. -/
theorem gateX101 : 0 ≤ (((((1 : ℤ) : ℝ) - w) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) - (S * (((1 : ℤ) : ℝ) + (n + D)))) := by
  have k := h.hsig; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S2`. -/
theorem gateX121 : 0 ≤ ((z * (((x * (((1 : ℤ) : ℝ) + (n + D))) * (n - (D * nu))) * (((((1 : ℤ) : ℝ) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) + (Q * (w * D))) - (S * ((n + D) + (((1 : ℤ) : ℝ) + (w * D))))))) - ((((x + ((1 : ℤ) : ℝ)) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((n - x) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho))))) * ((((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (nu * ((n + D) + (((1 : ℤ) : ℝ) + (w * D))))) + (lam * ((D * nu) + ((((1 : ℤ) : ℝ) + (w * D)) * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho))))))))) := by
  have k := h.S2; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S3`. -/
theorem gateX133 : 0 ≤ (((((1 : ℤ) : ℝ) - (z * (n + (D * tau)))) * (((x * (((1 : ℤ) : ℝ) + (n + D))) * (Q - S)) - ((((n - x) / D) - x) - (nu * (x + ((1 : ℤ) : ℝ)))))) + ((n - (D * nu)) * ((lam * (((x + ((1 : ℤ) : ℝ)) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((n - x) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho)))))) - (z * (((n - x) / D) + (rho * (((1 : ℤ) : ℝ) + (w * D)))))))) := by
  have k := h.S3; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S4`. -/
theorem gateX147 : 0 ≤ ((z * ((((((1 : ℤ) : ℝ) + (n + D)) * (n - (D * nu))) * (tau + ((Q + (S * (n + D))) - ((1 : ℤ) : ℝ)))) - (((n + D) + (D * lam)) * ((n + (D * tau)) * (tau + nu))))) + (((n - (D * nu)) * (((1 : ℤ) : ℝ) - (D * lam))) * ((tau + nu) * (((1 : ℤ) : ℝ) - z)))) := by
  have k := h.S4; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S6`. -/
theorem gateX163 : 0 ≤ ((((tau + nu) * ((((1 : ℤ) : ℝ) + (D * rho)) - (D * tau))) * (((min (min (((n + D) - x) / (D * (x * (((1 : ℤ) : ℝ) + (n + D))))) (((1 : ℤ) : ℝ) / (D * (n + D)))) (x / (D * (((1 : ℤ) : ℝ) + (w * D))))) * (((n - (D * nu)) * (((1 : ℤ) : ℝ) - (D * lam))) - (z * ((D * tau) * ((n + D) + (D * lam)))))) - (z * ((nu + (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (lam * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho)))))))) - (z * ((tau * (n + (D * tau))) * (((nu + (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (lam * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho))))) - (((n + D) + (D * lam)) * ((min (min (((n + D) - x) / (D * (x * (((1 : ℤ) : ℝ) + (n + D))))) (((1 : ℤ) : ℝ) / (D * (n + D)))) (x / (D * (((1 : ℤ) : ℝ) + (w * D))))) * (D * nu))))))) := by
  have k := h.S6; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `12q`. -/
theorem gateX227 : 0 ≤ (((((x * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) - (((n - x) / D) * (((1 : ℤ) : ℝ) - (z * (D * tau))))) - (z * (rho * (n * (((1 : ℤ) : ℝ) + (w * D)))))) + (Q * ((x * (((1 : ℤ) : ℝ) + (n + D))) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))))) + (((z * (((((1 : ℤ) : ℝ) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) + (Q * (w * D))) * ((x * (((1 : ℤ) : ℝ) + (n + D))) * (n - (D * nu))))) - ((((1 : ℤ) : ℝ) + (rho * (n + D))) * ((((1 : ℤ) : ℝ) + (w * D)) * (((x + ((1 : ℤ) : ℝ)) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((n - x) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho)))))))) / (min ((n + D) + (((1 : ℤ) : ℝ) + (w * D))) ((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + ((((1 : ℤ) : ℝ) + (D * rho)) / n)))))) := by
  have k := h.row12; dsimp only at k; simp only [Int.cast_one, mul_comm D rho]; linear_combination k

/-- Row `H1`. -/
theorem gateX65 : 0 ≤ ((((((1 : ℤ) : ℝ) + (w * D)) * (((1 : ℤ) : ℝ) + (D * rho))) - (x * (n + (D * tau)))) - (D * tau)) := by
  have k := h.H1; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `H2`. -/
theorem gateX248 : 0 ≤ ((n * (min (min (((n + D) - x) / (D * (x * (((1 : ℤ) : ℝ) + (n + D))))) (((1 : ℤ) : ℝ) / (D * (n + D)))) (x / (D * (((1 : ℤ) : ℝ) + (w * D)))))) - tau) := by
  have k := h.H2; simp only [Int.cast_one]; linear_combination k

/-- Row `bv<=bt`. -/
theorem gateX251 : 0 ≤ (tau - (z * (nu * (n + D)))) := by
  have k := h.ten; linear_combination k

/-- Row `v<=n`. -/
theorem gateX36 : 0 ≤ (n - (D * nu)) := by
  have k := h.vn; linear_combination k

/-- Row `B>=0`. -/
theorem gateX58 : 0 ≤ (((1 : ℤ) : ℝ) - (z * (n + (D * tau)))) := by
  have k := h.B0; simp only [Int.cast_one]; linear_combination k

/-- Row `x>=0`. -/
theorem gateX4 : 0 ≤ x := by
  have k := h.x0; linear_combination k

/-- Row `t>=t0`. -/
theorem gateX256 : 0 ≤ ((tau * (x * (n + (((1 : ℤ) : ℝ) + (w * D))))) - ((((1 : ℤ) : ℝ) + (w * D)) * ((x + ((1 : ℤ) : ℝ)) - (z * (x + (((1 : ℤ) : ℝ) + (w * D))))))) := by
  have k := h.t_ge; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `J<=xan`. -/
theorem gateX280 : 0 ≤ ((z * (n * (x * (((1 : ℤ) : ℝ) + (n + D))))) - (((x + ((1 : ℤ) : ℝ)) * (((1 : ℤ) : ℝ) - (z * (n + (D * tau))))) + (z * ((n - x) + ((((1 : ℤ) : ℝ) + (w * D)) * (D * rho)))))) := by
  have k := h.J49; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `b50`. -/
theorem gateX287 : 0 ≤ ((z * (((((1 : ℤ) : ℝ) + (n + D)) * (n * (n + D))) + ((n + D) * (n + ((1 : ℤ) : ℝ))))) - (((1 : ℤ) : ℝ) + (n + D))) := by
  have k := h.b_lt; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `S2C`. -/
theorem gateX294 : 0 ≤ ((z * (((((1 : ℤ) : ℝ) - (rho * (((1 : ℤ) : ℝ) + (w * D)))) + (Q * (w * D))) * (n * (x * (((1 : ℤ) : ℝ) + (n + D)))))) - ((((1 : ℤ) : ℝ) + (rho * (n + D))) * ((((1 : ℤ) : ℝ) + (w * D)) * ((x + ((1 : ℤ) : ℝ)) - (z * (x + (((1 : ℤ) : ℝ) + (w * D)))))))) := by
  have k := h.core; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `F<=pbn`. -/
theorem gateX297 : 0 ≤ ((n * (((1 : ℤ) : ℝ) + ((n - x) / D))) - (z * ((x * (((1 : ℤ) : ℝ) + (n + D))) * (((1 : ℤ) : ℝ) + (rho * (n + D)))))) := by
  have k := h.Fpbn; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `16b`. -/
theorem gateX155 : 0 ≤ (((min (min (((n + D) - x) / (D * (x * (((1 : ℤ) : ℝ) + (n + D))))) (((1 : ℤ) : ℝ) / (D * (n + D)))) (x / (D * (((1 : ℤ) : ℝ) + (w * D))))) * (((n - (D * nu)) * (((1 : ℤ) : ℝ) - (D * lam))) - (z * ((D * tau) * ((n + D) + (D * lam)))))) - (z * ((nu + (((1 : ℤ) : ℝ) + (rho * (n + D)))) + (lam * ((n - (D * nu)) + (((1 : ℤ) : ℝ) + (D * rho))))))) := by
  have k := h.E16; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `l<=1`. -/
theorem gateX47 : 0 ≤ (((1 : ℤ) : ℝ) - (D * lam)) := by
  have k := h.l1; simp only [Int.cast_one]; linear_combination k

/-- Row `apn>F`. -/
theorem gateX306 : 0 ≤ (((min (min (((n + D) - x) / (D * (x * (((1 : ℤ) : ℝ) + (n + D))))) (((1 : ℤ) : ℝ) / (D * (n + D)))) (x / (D * (((1 : ℤ) : ℝ) + (w * D))))) * (n * (((1 : ℤ) : ℝ) + (n + D)))) - (((1 : ℤ) : ℝ) + (rho * (n + D)))) := by
  have k := h.apn; dsimp only at k; simp only [Int.cast_one]; linear_combination k

/-- Row `xR<n`. -/
theorem gateX308 : 0 ≤ (n - (x * (((1 : ℤ) : ℝ) + (D * rho)))) := by
  have k := h.xR; simp only [Int.cast_one]; linear_combination k

end

end MinimalityExtra.PentagonalBipyramid.OpenShape
