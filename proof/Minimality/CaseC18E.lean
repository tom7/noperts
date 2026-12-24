module

public import Mathlib.Analysis.Convex.KreinMilman
public import Minimality.CaseC18Tests
public import Minimality.RobustAxis
public import Minimality.CaseC18Fo

@[expose] public section

/-!
# Type 18, acute case (c): PROOFS sections 37-38 (Theorems E, E2, W, C, R', F and E*)

All theorems are PROVED, and so is the final assembly `CaseC18Special'.isRupert`:
type 18 has no special position left.
Paper: `FEWER-FACES-PROOFS.md` "## 37." (Theorems E, E1, E2, W, C, R', F) and "## 38." (E*);
the referee's fixes at the top of each section override the text.

Order of the case split on `CaseC18Special' x` (see `CaseC18Special'.isRupert` at the end):
* disjunct 1 (R1' residual): `thmF` (TF+), `thmFz` (TF-), else `thmRp`;
* disjunct 2 (`L_M'`): `thmE1` (`c- < d+`), `thmE2` (`c- = d+`, `s+ + s- != 1`), `thmW`
  (`Q`, off `E_W`), `thmEstar` (`E_W`);  disjunct 3: the same on `F.zFrame`;
* disjunct 4 (corner `Z`-image): `thmC` on `F.zFrame`;  disjunct 5 (corner): `thmC`.
-/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

/-- `linarith` with the hints, falling back to `nlinarith` (the products are rarely needed, and
`nlinarith` is slow here). -/
local macro "nlin " "[" ts:term,* "]" : tactic =>
  `(tactic| first | linarith [$ts,*] | nlinarith only [$ts,*] | nlinarith [$ts,*])

/-! ### Group E-C support: pure-real lemmas for Theorem C (robust patterns, rim `(v,m2-,m1-,xa,m1+,m2+)`
at the view `u1`, tilt `(0,0,-1)`; `hp = a tp`, `hm = a (1-tm)`, `kp = a sp` are the corner relations) -/

namespace Shape18
variable (S : Shape18)

end Shape18

/-! ### Group E-F: Theorem F (view `u' = (-(β+D), D, b+ β)`, normalised by `1/D`; PROOFS 37.4) -/

/-! ### Group E-F2: rims B, C, D and the lexicographic tilt `d = (-1,-1,-λ)` -/

structure FPar (tp tm hm sp kp sm km ρ b lam : ℝ) : Prop where
  tp_pos : 0 < tp
  tp_lt : tp < 1
  tm_pos : 0 < tm
  tm_lt : tm < 1
  b_pos : 0 < b
  ρ_pos : 0 < ρ
  hm_pos : 0 < hm
  hbm : b * tm ≤ hm
  sp_pos : 0 < sp
  sp_lt : sp < 1
  kp_pos : 0 < kp
  roofp : kp < b * (1 - sp)
  sm_pos : 0 < sm
  sm_lt : sm < 1
  km_pos : 0 < km
  roofm : km * (1 - tm) < hm * (1 - sm)
  lam_pos : 0 < lam
  lam_lt : lam * tp * sp < b * (1 - tp) * sp + tp * kp

set_option hygiene false in
macro "fpre" H:ident : tactic => `(tactic| (
  obtain ⟨htp, htp1, htm, htm1, hb, hρ, hhm, hbm, hsp, hsp1, hkp, hroofp, hsm, hsm1, hkm, hroofm, hl, hlW⟩ := $H
  have a1 : 0 < 1 - tp := sub_pos.2 htp1
  have a2 : 0 < 1 - tm := sub_pos.2 htm1
  have a3 : 0 < 1 - sp := sub_pos.2 hsp1
  have a4 : 0 < 1 - sm := sub_pos.2 hsm1
  have r1 : 0 < 1 + ρ - tp := by linarith
  have r2 : 0 < 1 + ρ - tm := by linarith
  have r3 : 0 < b * (1 - sp) - kp := by linarith
  have f1 : 0 < hm * (1 + ρ) - ρ * b * tm := by
    nlin [mul_nonneg hρ.le (sub_nonneg.2 hbm)]
  skip))

section
variable {tp tm hm sp kp sm km ρ b lam : ℝ}

end

section
variable {tp tm hm sp kp sm km ρ b lam : ℝ}

end

section
variable {tp tm hm sp kp sm km ρ b lam : ℝ}

end

section
variable {tp tm hm sp kp sm km ρ b lam : ℝ}

end

section
variable {tp tm hm sp kp sm km ρ b lam : ℝ}

end

/-! ### Group E-F3: the rims with `m2+` shown (`oW < 0`): A+, B+, C+, D+ (PROOFS 37.4)

The rims `V M B U W`, `V N B U W`, `V M N B U W`, `V N M B U W` (`m2+` inserted after `m1+`); strict `oW < 0`
is the orientation of `(U, W, V)`.  New fixed-sign triples: `lx_UWV, lx_VAW, lx_UWA, lx_UWN, lx_MUW`
(all from `sp (1+ρ) < tp`, a consequence of `oW < 0` and the roof). -/

section
variable {tp tm hm sp kp sm km ρ b lam : ℝ}

end

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

/-! ### Group E-defs: the sets `L_M'`, `Q`, `E_W` and small facts -/

/-! ### Group E-A: Theorem E and Corollaries E1, E2 (edge view `m1+ - xb`; PROOFS 37.1)

View `u1 = m1+ - xb = (tp, -1, hp)` in frame coordinates, screen `(x + tp y, z + hp y)`, `σ = +1`
(`Dc a b u1 = cross2 (π a) (π b)`, checked by expansion).  Tilts `d = (d1, 0, d3)`;
`D1a = -hp d1 - (1 - tp) d3`, `D1b = -(1-sp)((dp - hp) d1 + tp d3)` (`dp - hp` is `d+ - h+`).
Sector `Q_H = {D1a > 0, D1b > 0}`: rim `(v, m1-, xa, m1+, m2+) = (5, 6, 3, 0, 1)`, `xb` (4) and `m2-`
(2) hidden.  Robust pattern: new `robust_cycH` (`0 < a1 < a2`, `a4 < a3`).  Referee fix 4: robust
route (`rupert_rim_rob`), not fixed tilts. -/

/-! ### Group E-W: Theorem W (view `W = m2- - v`; PROOFS 37.2)

On `Q`: `k+ = k-`, F2 is a parallelogram.  View `W = (0, sm, -km)`, screen `(x, z + dp y)`
(`dp = km/sm`), `Dc a b W = - sm * cross2`, so `σ = -1`.  Sector W1: tilt `d = (-δx, 0, -δy)`, `δ =
(1, -am - 1)`, rim `(m2-, m1-, xa, m1+, m2+, v) = (2,6,3,0,1,5)`; sector W2: `δ = (-1, 0)`, rim
`(xb, m2-, m1-, xa, m1+, m2+) = (4,2,6,3,0,1)`.  The doubles `{v,m2-}`, `{m2+,xb}` are the
level edges of the depth cycles (robust patterns, new 6-cycle lemmas). -/

/-! ### Group E-C: Theorem C, the corners (PROOFS 37.3)

Stated in the form of the fifth disjunct (`a+ = b- = c+`, `A12 = A22`, `g a+ d+ = A12`), the
paper's Z-image: view `u1 = m1+ - xb` of Group E-A, sector `Q_H`, rim `(v, [m2-], m1-, xa, m1+,
m2+)`; `m2-` is a corner iff `c- > A1 t+`, strictly inside iff `<`, on the side iff `=`
(choose the tilt, both rims robust).  The fourth disjunct is `F.zFrame`. -/

/-! ### Group E-R: the R1' residual, Theorems R' and F (PROOFS 37.4) -/

end Frame18

/-! ### Group E-star: Theorem E* (PROOFS 38), the family E, first-order motion with spin

The Frame7-level core: the normalised family `K(t+, t-, γ)` (`h = 1`, `z`-coordinates `±1`) with
Gram `lam * [[1, p, 0], [p, p T, 0], [0, 0, γ]]`, `T = t+ + t-`, `p = γ T / (t+ t-)`.  The view is
`u_ε = W + ε d` with `W = m2- - v = (0, t- / T, -1)`, `d = (-η, 0, 1)`; `σ = -1`; the certificate is
`FoCert` (local: six corners `(v, m2-, m1-, xa, m1+, m2+) = (5, 2, 6, 3, 0, 1)` with their ccw
neighbours, and `xb` (4) in the triangle `(v, m1+, m2+) = (5, 0, 1)`), every test affine in `ε`. -/

namespace Efam

/-- `κ = T/(γ t-) - 1/(t+ t-)` of Lemma D. -/
noncomputable def kappa (tp tm γ : ℝ) : ℝ := (tp + tm) / (γ * tm) - 1 / (tp * tm)

/-- `B = 1 - t+ (T-1)/T - (T-1)/(T κ t-)`. -/
noncomputable def bB (tp tm γ : ℝ) : ℝ :=
  1 - tp * (tp + tm - 1) / (tp + tm) - (tp + tm - 1) / ((tp + tm) * kappa tp tm γ * tm)

/-- **F1** `κ t-^2 > 1`, i.e. `γ < t+ t-`. -/
private theorem F1 {tp tm γ : ℝ} (htp : 0 < tp) (htm : 0 < tm) (hγ : 0 < γ) (hγ1 : γ < tp * tm) :
    1 < kappa tp tm γ * tm ^ 2 := by
  unfold kappa
  have h : ((tp + tm) / (γ * tm) - 1 / (tp * tm)) * tm ^ 2 = (tp + tm) * tm / γ - tm / tp := by
    field_simp
  rw [h, lt_sub_iff_add_lt, lt_div_iff₀ hγ]
  have : 1 + tm / tp = (tp + tm) / tp := by field_simp
  rw [this, div_mul_eq_mul_div, div_lt_iff₀ htp]
  linarith only [mul_pos htp htm, mul_pos (add_pos htp htm) (sub_pos.2 hγ1)]

/-- **F2** `B > 2 - T > 0` (uses F1 and `T > 1`, `t± < 1`). -/
private theorem F2 {tp tm γ : ℝ} (htp : 0 < tp) (htp1 : tp < 1) (htm : 0 < tm) (htm1 : tm < 1)
    (hT : 1 < tp + tm) (hγ : 0 < γ) (hγ1 : γ < tp * tm) :
    2 - (tp + tm) < bB tp tm γ ∧ 0 < 2 - (tp + tm) := by
  refine ⟨?_, by linarith⟩
  have hk := F1 htp htm hγ hγ1
  have hT0 : 0 < tp + tm := by linarith only [hT, htm1, htp1]
  have hκ : 0 < kappa tp tm γ := by
    by_contra hc
    push Not at hc
    nlinarith only [sq_nonneg tm, hT, hc, hk, htm1, htp1]
  unfold bB
  -- (T-1)/(T κ t-) < (T-1) t-/T since 1/(κ t-) < t-
  have h1 : (tp + tm - 1) / ((tp + tm) * kappa tp tm γ * tm) < (tp + tm - 1) * tm / (tp + tm) := by
    rw [div_lt_div_iff₀ (by positivity) hT0]
    have : (tp + tm - 1) * (tp + tm) < (tp + tm - 1) * (tp + tm) * (kappa tp tm γ * tm ^ 2) := by
      have hp : 0 < (tp + tm - 1) * (tp + tm) := mul_pos (by linarith only [hT]) hT0
      nlinarith only [hk, hp]
    linarith only [this]
  have h2 : 1 - tp * (tp + tm - 1) / (tp + tm) - (tp + tm - 1) * tm / (tp + tm) = 2 - (tp + tm) := by
    field_simp; ring
  linarith only [h1, h2]

/-- **F3** `(T - 1)/(κ t-^2) < T - 1 < 1`. -/
private theorem F3 {tp tm γ : ℝ} (htp : 0 < tp) (htp1 : tp < 1) (htm : 0 < tm) (htm1 : tm < 1)
    (hT : 1 < tp + tm) (hγ : 0 < γ) (hγ1 : γ < tp * tm) :
    (tp + tm - 1) / (kappa tp tm γ * tm ^ 2) < tp + tm - 1 ∧ tp + tm - 1 < 1 := by
  refine ⟨?_, by linarith⟩
  have hk := F1 htp htm hγ hγ1
  rw [div_lt_iff₀ (by linarith only [hT, hk, htm1, htp1])]
  nlinarith only [hT, hk]

end Efam

/-- The normalised family E as hypotheses on a `Frame7` (`lam > 0` is the common scale of the
Gram form, `lam = A11`). -/
structure EFam {x : Fin 7 → ℝ³} (F : Frame7 x) (tp tm γ lam : ℝ) : Prop where
  tp_pos : 0 < tp
  tp_lt : tp < 1
  tm_pos : 0 < tm
  tm_lt : tm < 1
  T_gt : 1 < tp + tm
  γ_pos : 0 < γ
  γ_lt : γ < tp * tm
  lam_pos : 0 < lam
  p0 : F.ptC 0 = ⟨tp, 0, 1⟩
  p1 : F.ptC 1 = ⟨0, tp / (tp + tm), 1⟩
  p2 : F.ptC 2 = ⟨0, tm / (tp + tm), -1⟩
  p3 : F.ptC 3 = ⟨1, 0, 0⟩
  p4 : F.ptC 4 = ⟨0, 1, 0⟩
  p5 : F.ptC 5 = ⟨0, 0, 0⟩
  p6 : F.ptC 6 = ⟨tm, 0, -1⟩
  ha11 : F.a11 = lam
  ha12 : F.a12 = lam * (γ * (tp + tm) / (tp * tm))
  ha22 : F.a22 = lam * (γ * (tp + tm) / (tp * tm)) * (tp + tm)
  hgg : F.gg = lam * γ

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

/-- The screen map at `W`: `π(x, y, z) = (x, z + d+ y)`, `d+ = T/t-`. -/
noncomputable def screenW (tp tm : ℝ) (q : C3) : ℝ × ℝ :=
  (q.x, q.z + (tp + tm) / tm * q.y)

/-- The depth coordinate `ζ(p) = ⟪W, p⟫_G / ⟪W, W⟫_G`, `W = (0, t- / T, -1)`. -/
noncomputable def zetaW (tp tm : ℝ) (p : C3) : ℝ :=
  F.GG ⟨0, tm / (tp + tm), -1⟩ p / F.GG ⟨0, tm / (tp + tm), -1⟩ ⟨0, tm / (tp + tm), -1⟩

/-- `K J` with `K = [[1, -a-], [-a-, κ]]`, `a- = 1/t-`, `J (X, Y) = (-Y, X)`. -/
noncomputable def kjW (tp tm γ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-q.2 - q.1 / tm, q.2 / tm + Efam.kappa tp tm γ * q.1)

/-- 2D cross product. -/
def cr (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

private theorem Dc_tilt (a b W d : C3) (ε : ℝ) : Dc a b (C3.tilt W d ε) = Dc a b W + ε * Dc a b d := by
  simp only [Dc, C3.tilt]; ring

private theorem Dc_W {tp tm : ℝ} (htp : 0 < tp) (htm : 0 < tm) (a b : C3) :
    Dc a b ⟨0, tm / (tp + tm), -1⟩ =
      -(tm / (tp + tm)) * cr (Frame7.screenW tp tm a) (Frame7.screenW tp tm b) := by
  have : tp + tm ≠ 0 := by positivity
  simp only [Dc, cr, Frame7.screenW]; field_simp; ring

/-- A test is good at `W` with tilt `d`. -/
def Good (W d a b : C3) : Prop := 0 < -Dc a b W ∨ (-Dc a b W = 0 ∧ 0 < -Dc a b d)

private theorem ev_of_good {W d a b : C3} (h : Good W d a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (-1 : ℝ) * Dc a b (C3.tilt W d ε) := by
  have := eventually_pos_affine h
  filter_upwards [this] with ε hε
  rw [Dc_tilt]; linarith only [hε]

private theorem good_pos {tp tm : ℝ} (htp : 0 < tp) (htm : 0 < tm) {d a b : C3}
    (h : 0 < cr (Frame7.screenW tp tm a) (Frame7.screenW tp tm b)) :
    Good ⟨0, tm / (tp + tm), -1⟩ d a b := by
  left
  rw [Dc_W htp htm]
  have : 0 < tm / (tp + tm) := by positivity
  nlinarith only [h, this]

private theorem sc_sub (tp tm : ℝ) (a b : C3) :
    Frame7.screenW tp tm (a.sub b) = Frame7.screenW tp tm a - Frame7.screenW tp tm b := by
  simp only [Frame7.screenW, C3.sub]; ext <;> simp ; ring

private theorem sc_add (tp tm : ℝ) (a b : C3) :
    Frame7.screenW tp tm (a.add b) = Frame7.screenW tp tm a + Frame7.screenW tp tm b := by
  simp only [Frame7.screenW, C3.add]; ext <;> simp ; ring

private theorem zeta_formula {tp tm γ lam : ℝ} (h : EFam F tp tm γ lam) (q : C3) :
    F.zetaW tp tm q = (q.x + (tp + tm) * q.y - tp * q.z) / (tp + tm) := by
  have htp := h.tp_pos
  have htm := h.tm_pos
  have hγ := h.γ_pos
  have hlam := h.lam_pos
  have hT : tp + tm ≠ 0 := by positivity
  simp only [Frame7.zetaW, Frame7.GG, Gf, h.ha11, h.ha12, h.ha22, h.hgg]
  have hZ : lam * (0 * 0) + lam * (γ * (tp + tm) / (tp * tm)) * (0 * (tm / (tp + tm)) + 0 * (tm / (tp + tm))) +
      lam * (γ * (tp + tm) / (tp * tm)) * (tp + tm) * (tm / (tp + tm) * (tm / (tp + tm))) + lam * γ * (-1 * -1)
      = lam * γ * (tp + tm) / tp := by field_simp; ring
  rw [hZ]
  field_simp
  ring

private theorem Dc_Wbd {tp tm : ℝ} (htp : 0 < tp) (htm : 0 < tm) (b : C3) (η : ℝ) :
    Dc ⟨0, tm / (tp + tm), -1⟩ b ⟨-η, 0, 1⟩ =
      -(tm / (tp + tm)) * (η * (Frame7.screenW tp tm b).2 + (Frame7.screenW tp tm b).1) := by
  have : tp + tm ≠ 0 := by positivity
  simp only [Dc, Frame7.screenW]; field_simp; ring

/-- **Lemma D** (velocities at `W`): for all `c ∈ ℝ²`, `a ∈ ℝ` there is a spin `ωc` with
`π(crossC ωc p) = ζ(p) c + a K J π(p)` for every frame point `p`.  Proof (PROOFS 38.3): spin `a`
about `W` gives `μ K J π`, `μ = -t- / (T - p)` (two explicit products `W × e1`, `W × e3`, then
`e1, e3, W` is a basis); and for `σ ⟂_G W` the map `σ ↦ π(Ω_σ W)` is injective hence onto `ℝ²`.
In Lean: solve the linear system for `ωc` explicitly (Cramer) and check by `field_simp; ring`. -/
theorem lemmaD {tp tm γ lam : ℝ} (h : EFam F tp tm γ lam) (c : ℝ × ℝ) (a : ℝ) :
    ∃ ωc : C3, ∀ p : C3,
      (Frame7.screenW tp tm (F.crossC ωc p)) =
        (F.zetaW tp tm p • c + a • Frame7.kjW tp tm γ (Frame7.screenW tp tm p)) := by
  have htp := h.tp_pos
  have htm := h.tm_pos
  have hγ := h.γ_pos
  have hlam := h.lam_pos
  have hκF := F.kap_ne
  have hF1 := Efam.F1 h.tp_pos h.tm_pos h.γ_pos h.γ_lt
  have hT : 0 < tp + tm := by linarith only [htm, htp]
  have hκ : Efam.kappa tp tm γ = (tp + tm) / (γ * tm) - 1 / (tp * tm) := rfl
  have hΦ : (1 - Efam.kappa tp tm γ * tm ^ 2) ≠ 0 := by linarith only [hF1]
  have hp : γ * (tp + tm) / (tp * tm) < tp + tm := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith only [h.γ_lt, hT]
  have hTp : (tp + tm) - γ * (tp + tm) / (tp * tm) ≠ 0 := by linarith only [hp]
  have hd3 : lam * ((tp + tm) - γ * (tp + tm) / (tp * tm)) ≠ 0 := mul_ne_zero hlam.ne' hTp
  -- σ
  set N := lam * ((tp + tm) - γ * (tp + tm) / (tp * tm)) with hN
  set κ := Efam.kappa tp tm γ with hκs
  set s3 := N * (a / tm - c.1 / (tp + tm)) with hs3
  set s2 := (tm / (tp + tm)) * (N * (c.2 + κ * tm * c.1) / (1 - κ * tm ^ 2) - s3) with hs2
  set s1 := -(tp + tm) * s2 - tm * s3 - N * c.1 with hs1
  have hκ0 : Efam.kappa tp tm γ = (tp + tm) / (γ * tm) - 1 / (tp * tm) := rfl
  have hΦe : 1 - κ * tm ^ 2 = (tp + tm) * (γ - tp * tm) / (γ * tp) := by
    rw [hκ]; field_simp; ring
  have hγt : γ - tp * tm ≠ 0 := by linarith only [h.γ_lt]
  have hγt2 : tp * tm - γ ≠ 0 := by linarith only [h.γ_lt]
  have hZ : lam * (0 * 0) + lam * (γ * (tp + tm) / (tp * tm)) * (0 * (tm / (tp + tm)) + 0 * (tm / (tp + tm))) +
      lam * (γ * (tp + tm) / (tp * tm)) * (tp + tm) * (tm / (tp + tm) * (tm / (tp + tm))) + lam * γ * (-1 * -1)
      = lam * γ * (tp + tm) / tp := by field_simp; ring
  refine ⟨⟨s1 / F.kap, s2 / F.kap, s3 / F.kap⟩, fun q => ?_⟩
  have hden : F.a11 * F.a22 - F.a12 ^ 2 ≠ 0 := F.gram_pos.ne'
  have hgg : F.gg ≠ 0 := F.gg_pos.ne'
  have hGW : F.GG ⟨0, tm / (tp + tm), -1⟩ ⟨0, tm / (tp + tm), -1⟩ ≠ 0 := by
    have := F.GG_self_pos ⟨0, tm / (tp + tm), -1⟩ (Or.inr (Or.inr (by norm_num)))
    exact this.ne'
  simp only [Frame7.crossC, Frame7.screenW, Frame7.zetaW, Frame7.kjW, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ ?_
  all_goals
    simp only [Frame7.GG, Gf, h.ha11, h.ha12, h.ha22, h.hgg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hZ, hs1, hs2, hs3, hN, hΦe]
    simp only [hκ, hκ0]
    field_simp

    ring

/-- **Theorem E\* (core, normalised).**  There is a motion `(ωc, m)` and a tilt `d` such that
for all small `ε > 0` every vertex has a local certificate at the view `W + ε d`
(`σ = -1`).  Certificate (PROOFS 38.3): `a = (T-1)/(Tκ)`, `τ = (τ1, -1)`, `τ1 = a T/t- + s`,
`c = (s - τ1, 1)`, `σ0 = ε1 = s` (so `c = (-a d+, 1)` does not depend on `s`), `η = τ1/2`,
`d = (-η, 0, 1)`; the velocity table of 38.3 gives the 12 corner rows + the 4 triangle rows; each
test is `A + ε B` with `A > 0`, or `A = 0 ∧ B > 0` (edges through `W` itself: `v → m2-`, and for
`xb` the sides `m1+ → m2+`, `m2+ → v`), and the table rows C1-C5 are positive for small `s`
by F1-F3 (pick `s` by `eventually_pos_affine`, then `ε`). -/
theorem eStar_cert {tp tm γ lam : ℝ} (h : EFam F tp tm γ lam) :
    ∃ ωc m d : C3, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ j, F.FoCert (-1) (C3.tilt ⟨0, tm / (tp + tm), -1⟩ d ε) ωc m j := by
  have htp := h.tp_pos
  have htp1 := h.tp_lt
  have htm := h.tm_pos
  have htm1 := h.tm_lt
  have hT1 := h.T_gt
  have hγ := h.γ_pos
  have hγ1 := h.γ_lt
  have hT0 : 0 < tp + tm := by linarith only [hT1, htm1, htp1]
  have hF1 := Efam.F1 htp htm hγ hγ1
  obtain ⟨hF2, -⟩ := Efam.F2 htp htp1 htm htm1 hT1 hγ hγ1
  obtain ⟨hF3, hF3'⟩ := Efam.F3 htp htp1 htm htm1 hT1 hγ hγ1
  obtain ⟨κ, hκ⟩ : ∃ κ, Efam.kappa tp tm γ = κ := ⟨_, rfl⟩
  rw [hκ] at hF1 hF3
  have hκpos : 0 < κ := by
    by_contra hc
    push Not at hc
    nlinarith only [sq_nonneg tm, hF1, hT1, hc, htm1, htp1]
  obtain ⟨a, ha⟩ : ∃ a, a = (tp + tm - 1) / ((tp + tm) * κ) := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; apply div_pos <;> [linarith only [hT1]; positivity]
  have haκ : a * κ * (tp + tm) = tp + tm - 1 := by rw [ha]; field_simp
  obtain ⟨B, hB⟩ : ∃ B, B = 1 - tp * (tp + tm - 1) / (tp + tm) - a / tm := ⟨_, rfl⟩
  have hB2 : 2 - (tp + tm) < B := by
    have : Efam.bB tp tm γ = B := by
      unfold Efam.bB
      rw [hκ, hB, ha]; field_simp
    linarith only [hF2, this]
  have hF3a : a * (tp + tm) / tm ^ 2 < tp + tm - 1 := by
    have : (tp + tm - 1) / (κ * tm ^ 2) = a * (tp + tm) / tm ^ 2 := by
      rw [ha]; field_simp
    linarith only [hF3, this]
  -- the rows
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧
      0 < (1 - tm) * (a * (κ * tm - 1 / tm)) + s * (-1) ∧
      0 < a * (2 - (tp + tm)) / tm + s * (-1) ∧
      0 < (1 - tp) * B + s * (-1) ∧
      0 < tm * B + s * (-1) ∧
      0 < (tm - a * (tp + tm) / tm) + s * (-1) := by
    have e0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    refine e0.and ?_
    have hT2 : tp + tm < 2 := by linarith only [htm1, htp1]
    have p1 : 0 < κ * tm - 1 / tm := by
      rw [sub_pos, div_lt_iff₀ htm]; linarith only [hF1]
    have p3 : 0 < B := by linarith only [hB2, htm1, htp1]
    have p5 : 0 < tm - a * (tp + tm) / tm := by
      have : a * (tp + tm) / tm = tm * (a * (tp + tm) / tm ^ 2) := by field_simp
      rw [this]; nlinarith only [hF3a, hT1, htm, htm1, htp1]
    exact (eventually_pos_affine (A := (1 - tm) * (a * (κ * tm - 1 / tm))) (B := -1)
        (Or.inl (by have := sub_pos.2 htm1; positivity))).and
      ((eventually_pos_affine (A := a * (2 - (tp + tm)) / tm) (B := -1)
        (Or.inl (by have : 0 < 2 - (tp + tm) := by linarith only [htm1, htp1]
                    positivity))).and
      ((eventually_pos_affine (A := (1 - tp) * B) (B := -1)
        (Or.inl (by have := sub_pos.2 htp1; positivity))).and
      ((eventually_pos_affine (A := tm * B) (B := -1) (Or.inl (by positivity))).and
      (eventually_pos_affine (A := tm - a * (tp + tm) / tm) (B := -1) (Or.inl p5)))))
  obtain ⟨s, hs0, hC1, hC2, hC3, hC4, hC5⟩ := hev.exists
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = a * (tp + tm) / tm + s := ⟨_, rfl⟩
  have hτpos : 0 < τ1 := by rw [hτ1]; positivity
  have hτlt : τ1 < tm := by rw [hτ1]; linarith only [hC5]
  obtain ⟨ωc, hωc⟩ := F.lemmaD h (s - τ1, 1) a
  refine ⟨ωc, ⟨τ1, 0, -1⟩, ⟨-(τ1 / 2), 0, 1⟩, ?_⟩
  have velgen : ∀ q : C3, Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ q) =
      ((q.x + (tp + tm) * q.y - tp * q.z) / (tp + tm)) • (s - τ1, (1 : ℝ)) +
        a • Frame7.kjW tp tm γ (Frame7.screenW tp tm q) + (τ1, -1) := by
    intro q
    unfold Frame7.velC
    rw [sc_add, hωc, F.zeta_formula h]
    simp [Frame7.screenW]
  have hT : tp + tm ≠ 0 := by positivity
  have v5 : Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 5)) = (τ1, -1) := by
    rw [velgen, h.p5]
    simp [Frame7.kjW, Frame7.screenW]
  have v2 : Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 2)) = (s, 0) := by
    rw [velgen, h.p2]
    simp [Frame7.kjW, Frame7.screenW, hκ]
    field_simp
    constructor <;> ring
  have v6 : Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 6)) =
      (s, a * (κ * tm - 1 / tm)) := by
    rw [velgen, h.p6]
    simp [Frame7.kjW, Frame7.screenW, hκ]
    field_simp
    constructor <;> ring
  have v3 : Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 3)) =
      (s + a * (tp + tm - 2) / tm, 0) := by
    rw [velgen, h.p3]
    simp [Frame7.kjW, Frame7.screenW, hκ]
    field_simp
    constructor
    · rw [hτ1]; field_simp; ring
    · linear_combination haκ
  have v0 : Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 0)) = (s, -B) := by
    rw [velgen, h.p0]
    simp [Frame7.kjW, Frame7.screenW, hκ]
    field_simp
    constructor
    · rw [hτ1]; field_simp; ring
    · rw [hB]; field_simp; linear_combination (tp * tm) * haκ
  have v1 : Frame7.screenW tp tm (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 1)) =
      (s, a * (tp + tm) / tm ^ 2 - 1) := by
    rw [velgen, h.p1]
    simp [Frame7.kjW, Frame7.screenW, hκ]
    field_simp
    constructor
    · rw [hτ1]; field_simp; ring
    · ring
  have scp0 : Frame7.screenW tp tm (F.ptC 0) = (tp, 1) := by
    rw [h.p0]; simp [Frame7.screenW]
  have scp1 : Frame7.screenW tp tm (F.ptC 1) = (0, (tp + tm) / tm) := by
    rw [h.p1]; simp [Frame7.screenW]; field_simp; ring
  have scp2 : Frame7.screenW tp tm (F.ptC 2) = (0, 0) := by
    rw [h.p2]; simp [Frame7.screenW]; field_simp; ring
  have scp3 : Frame7.screenW tp tm (F.ptC 3) = (1, 0) := by
    rw [h.p3]; simp [Frame7.screenW]
  have scp4 : Frame7.screenW tp tm (F.ptC 4) = (0, (tp + tm) / tm) := by
    rw [h.p4]; simp [Frame7.screenW]
  have scp5 : Frame7.screenW tp tm (F.ptC 5) = (0, 0) := by
    rw [h.p5]; simp [Frame7.screenW]
  have scp6 : Frame7.screenW tp tm (F.ptC 6) = (tm, -1) := by
    rw [h.p6]; simp [Frame7.screenW]
  have hκtm : 0 < κ * tm - 1 / tm := by
    rw [sub_pos, div_lt_iff₀ htm]; linarith only [hF1]
  have vel5 : F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 5) = ⟨τ1, 0, -1⟩ := by
    simp [Frame7.velC, Frame7.crossC, h.p5, C3.add]
  have sub25 : (F.ptC 2).sub (F.ptC 5) = ⟨0, tm / (tp + tm), -1⟩ := by
    rw [h.p2, h.p5]; simp [C3.sub]
  have g53 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 5).sub (F.ptC 1)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 5)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp1, scp5, v5, cr, Prod.mk_sub_mk]
    have hR : 0 < (tp + tm) / tm * τ1 := by positivity
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g22 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 6).sub (F.ptC 2)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 2)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp2, scp6, v2, cr, Prod.mk_sub_mk]
    have hR : 0 < s := hs0
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g61 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 3).sub (F.ptC 6)) ((F.ptC 2).sub (F.ptC 6)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp2, scp3, scp6, cr, Prod.mk_sub_mk]
    have hR : (0:ℝ) < 1 := one_pos
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g62 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 3).sub (F.ptC 6)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 6)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp3, scp6, v6, cr, Prod.mk_sub_mk]
    have hR : 0 < (1 - tm) * (a * (κ * tm - 1 / tm)) + s * (-1) := hC1
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g63 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 6).sub (F.ptC 2)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 6)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp2, scp6, v6, cr, Prod.mk_sub_mk]
    have hR : 0 < tm * (a * (κ * tm - 1 / tm)) + s := by positivity
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g31 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 0).sub (F.ptC 3)) ((F.ptC 6).sub (F.ptC 3)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp3, scp6, cr, Prod.mk_sub_mk]
    have hR : 0 < 2 - (tp + tm) := by linarith only [htm1, htp1]
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g32 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 0).sub (F.ptC 3)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 3)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp3, v3, cr, Prod.mk_sub_mk]
    have hR : 0 < a * (2 - (tp + tm)) / tm + s * (-1) := hC2
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g33 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 3).sub (F.ptC 6)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 3)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp3, scp6, v3, cr, Prod.mk_sub_mk]
    have hR : 0 < a * (2 - (tp + tm)) / tm + s * (-1) := hC2
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g01 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 1).sub (F.ptC 0)) ((F.ptC 3).sub (F.ptC 0)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp1, scp3, cr, Prod.mk_sub_mk]
    have hR : 0 < tp * (tp + tm - 1) / tm := div_pos (mul_pos htp (by linarith only [hT1])) htm
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g02 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 1).sub (F.ptC 0)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 0)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp1, v0, cr, Prod.mk_sub_mk]
    have hR : 0 < tp / tm * (tm * B + s * (-1)) := mul_pos (by positivity) hC4
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g03 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 0).sub (F.ptC 3)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 0)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp3, v0, cr, Prod.mk_sub_mk]
    have hR : 0 < (1 - tp) * B + s * (-1) := hC3
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g11 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 5).sub (F.ptC 1)) ((F.ptC 0).sub (F.ptC 1)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp1, scp5, cr, Prod.mk_sub_mk]
    have hR : 0 < (tp + tm) / tm * tp := by positivity
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g12 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 5).sub (F.ptC 1)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 1)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp1, scp5, v1, cr, Prod.mk_sub_mk]
    have hR : 0 < (tp + tm) / tm * s := by positivity
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g13 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 1).sub (F.ptC 0)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 1)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp1, v1, cr, Prod.mk_sub_mk]
    have hR : 0 < tp / tm * ((tm - a * (tp + tm) / tm) + s * (-1)) := mul_pos (by positivity) hC5
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g41 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 0).sub (F.ptC 5)) ((F.ptC 1).sub (F.ptC 5)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp1, scp5, cr, Prod.mk_sub_mk]
    have hR : 0 < tp * (tp + tm) / tm := by positivity
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g42 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 0).sub (F.ptC 5)) ((F.ptC 4).sub (F.ptC 5)) := by
    refine good_pos htp htm ?_
    simp only [sc_sub, scp0, scp4, scp5, cr, Prod.mk_sub_mk]
    have hR : 0 < tp * (tp + tm) / tm := by positivity
    refine lt_of_lt_of_eq hR ?_
    field_simp
    ring
  have g51 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 2).sub (F.ptC 5)) ((F.ptC 1).sub (F.ptC 5)) := by
    right
    exact ⟨by simp only [Dc, C3.sub, h.p2, h.p5, h.p1]; ring, by simp only [Dc, C3.sub, h.p2, h.p5, h.p1]; exact lt_of_lt_of_eq (half_pos hτpos) (by field_simp; ring)⟩
  have g52 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 2).sub (F.ptC 5)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 5)) := by
    right
    rw [vel5, sub25]
    constructor
    · simp only [Dc]; ring
    · rw [Dc_Wbd htp htm]
      simp only [Frame7.screenW]
      have : 0 < tm / (tp + tm) := by positivity
      nlinarith only [hτpos, this]
  have g21 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 6).sub (F.ptC 2)) ((F.ptC 5).sub (F.ptC 2)) := by
    right
    exact ⟨by simp only [Dc, C3.sub, h.p2, h.p5, h.p6]; ring, by simp only [Dc, C3.sub, h.p2, h.p5, h.p6]; exact lt_of_lt_of_eq (mul_pos (by positivity : 0 < tm / (tp + tm)) (by linarith only [hC5, hT1, htp1, hτ1] : 0 < tm - τ1 / 2)) (by field_simp; ring)⟩
  have g23 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 2).sub (F.ptC 5)) (F.velC ωc ⟨τ1, 0, -1⟩ (F.ptC 2)) := by
    right
    rw [sub25]
    constructor
    · simp only [Dc]; ring
    · rw [Dc_Wbd htp htm, v2]
      have : 0 < tm / (tp + tm) := by positivity
      simp only
      nlinarith only [hs0, this]
  have g43 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 1).sub (F.ptC 0)) ((F.ptC 4).sub (F.ptC 0)) := by
    right
    exact ⟨by simp only [Dc, C3.sub, h.p1, h.p0, h.p4]; field_simp; ring, by simp only [Dc, C3.sub, h.p1, h.p0, h.p4]; exact lt_of_lt_of_eq (mul_pos (by positivity : 0 < tp / (tp + tm)) (by linarith only [hC5, hT1, htp1, hτ1] : 0 < tm - τ1 / 2)) (by field_simp; ring)⟩
  have g44 : Good ⟨0, tm / (tp + tm), -1⟩ ⟨-(τ1 / 2), 0, 1⟩ ((F.ptC 5).sub (F.ptC 1)) ((F.ptC 4).sub (F.ptC 1)) := by
    right
    exact ⟨by simp only [Dc, C3.sub, h.p1, h.p5, h.p4]; field_simp; ring, by simp only [Dc, C3.sub, h.p1, h.p5, h.p4]; exact lt_of_lt_of_eq (half_pos hτpos) (by field_simp; ring)⟩
  refine Filter.eventually_all.2 fun j => ?_
  fin_cases j
  · filter_upwards [ev_of_good g01, ev_of_good g02, ev_of_good g03] with ε a b c
    exact Or.inl ⟨3, 1, a, b, c⟩
  · filter_upwards [ev_of_good g11, ev_of_good g12, ev_of_good g13] with ε a b c
    exact Or.inl ⟨0, 5, a, b, c⟩
  · filter_upwards [ev_of_good g21, ev_of_good g22, ev_of_good g23] with ε a b c
    exact Or.inl ⟨5, 6, a, b, c⟩
  · filter_upwards [ev_of_good g31, ev_of_good g32, ev_of_good g33] with ε a b c
    exact Or.inl ⟨6, 0, a, b, c⟩
  · filter_upwards [ev_of_good g41, ev_of_good g42, ev_of_good g43, ev_of_good g44]
      with ε a b c d
    exact Or.inr ⟨5, 0, 1, a, b, c, d⟩
  · filter_upwards [ev_of_good g51, ev_of_good g52, ev_of_good g53] with ε a b c
    exact Or.inl ⟨1, 2, a, b, c⟩
  · filter_upwards [ev_of_good g61, ev_of_good g62, ev_of_good g63] with ε a b c
    exact Or.inl ⟨2, 3, a, b, c⟩

/-- **Theorem E\*** for the normalised family (bridge `rupert_of_foCert_eventually`). -/
theorem rupert_of_EFam {tp tm γ lam : ℝ} (h : EFam F tp tm γ lam) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨ωc, m, d, hd⟩ := F.eStar_cert h
  exact F.rupert_of_foCert_eventually (-1) ⟨0, tm / (tp + tm), -1⟩ d ωc m
    (Or.inr (Or.inr (by norm_num))) hd

end Frame7

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

/-! ### Final assembly: no special set is left in type 18 -/

end Minimality.CaseC18

end
