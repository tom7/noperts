module

public import Minimality.OffBandT2Free
public import Minimality.OffBandT2Cert
public import Minimality.OffBandT2Lin

@[expose] public section

/-!
# s609: the G0 linear basis cell of the off-band tie T2

Rows `A 0, D1 1, D4 2, M4 3, L2 4, L5 5, L8 6, P4 7`; `G0 = {A, L2, Lab, P4}`, tight `(m00, m22, m12)`,
sign `-1`; `Lab = L5` (`Γ46 ≤ 0`, columns `0 4 5 7`) or `L8` (`Γ46 > 0`, columns `0 4 6 7`).
Cramer multipliers (sign `-1`), `bepG = r(e-1) - f(q-1)`, `q2G = f(r-f)(q-b) + (r-c) bepG`:
`OffBandT2Lin.lamC L2 = f p (r-c)^2 v`, `OffBandT2Lin.lamC P4 = f p (r-c)(r-f) v`, `OffBandT2Lin.lamC Lab = f p q2G`, with `v = bepG` (L5) or `v = b` (L8).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2G0

open Minimality.OffBandDepths Minimality.OffBandT2Cert Minimality.OffBandT2Lin

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- `bepG = r(e-1) - f(q-1)` (= `-be`). -/
def bepG (x : Sh) : ℝ := x.r * (x.e - 1) - x.f * (x.q - 1)

/-- `Γ46 ≤ 0` forces `bepG > 0`. -/
theorem bep_pos (x : Sh) (hx : T2F x) (hg : gam x ≤ 0) : 0 < bepG x := by
  by_contra h
  push Not at h
  have h1 := mul_pos hx.hb hx.hf1
  have h2 := mul_nonneg hx.hac (neg_nonneg.2 h)
  have : gam x = x.b * (x.d * x.r - x.f * x.p) - (x.a + x.c - 1) * bepG x := by
    simp only [gam, bepG]; ring
  nlinarith

/-! ### `f ≤ r` on `Γ46 ≤ 0` (identity `id_lam`) -/

/-! ### Non-vacuity -/

noncomputable def wA : Sh :=
  ⟨368/1000, 475/100, 276/100, 932/1000, 23/100, 102/100, 837/1000, 146/100, 117/1000⟩
noncomputable def wB : Sh :=
  ⟨508/1000, 2843/1000, 13824/1000, 946/1000, 121/1000, 1505/1000, 983/1000, 1147/1000, 62/100⟩

end Minimality.OffBandT2G0
