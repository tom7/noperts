module

public import Minimality.Type29Planes

/-!
# Type 29: the rim 0235 in the plane of the facet 356

Views in the plane of 356: `X U + W C`, `U = x3 - x6`, `C = x5 - x6`.  The first is the line 234/356, `Y1 = P U + Y2 C`; the second is `Yd = ρ Y1 + (T Y2 + δ) C` with
`ρ = k F08 - h F28`, `T = F23` (`F08`, `F28`, `F23`: the convexity quantities `x0F8`, `x2F8`, `x2F3`).
The rows 0, 5 and 0, 2 at `Y1` with the weights `F28 - F08` and `F08` add up to `-ρ U + (ρ + T) C` (no `x4 - x6`), and the row 3, 5 at `Yd` is `U - C`.
The sum of the two is `⟪U, C⟫ (T (P + Y2) + δ) - δ |C|² < 0`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Rim0235
open Minimality.H29.Edge34 Minimality.H29.Edge36 Minimality.H29.RimCerts12

/-- **Region W11.**  `A0`, `A1` are the facets 012 and 015 at the line 234/356. -/
structure RegionW11 (a b h c e k s t : ℝ) : Prop where
  hu1 : 0 ≤ s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hq : a * (1 - k) - c * (1 - h) < 0
  hm : (1 - t) * a - s * b - s * h + s ≤ (1 - t) * c + s * e - s * k + s
  hr : h * ((1 - t) * c + s * e - s * k + s) < k * ((1 - t) * a - s * b - s * h + s)
  hA4 : k * (s + t - 1) < e * s + (1 + c - k) * (1 - t)
  G0 : (k * ((1 - t) * a - s * b - s * h + s) - h * ((1 - t) * c + s * e - s * k + s)) *
      ((k * b + h * e) * (s * ((1 + c - k) + e)) + (k * a - h * c) * (e * (s + t - 1)) - (a * e + b * c) * (e * s + (1 + c - k) * (1 - t))) +
    ((a * e + a * (1 - k) - c * (1 - b - h)) * (t * (1 + c - k) - (s - 1) * e)) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) < 0
  G1 : (k * ((1 - t) * a - s * b - s * h + s) - h * ((1 - t) * c + s * e - s * k + s)) *
      (h * (s * ((1 + c - k) + e)) - a * (e * s + (1 + c - k) * (1 - t))) +
    ((a * e + a * (1 - k) - c * (1 - b - h)) * (t * (1 + c - k) - (s - 1) * e)) * (h * s) < 0

section geom
variable {x : Fin 7 → ℝ³}

/-- `row_gen` for all twelve quadrilateral rims. -/
theorem row_gen12 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (m : Fin 12) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < -rimSgn12 m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ -rimSgn12 m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < -rimSgn12 m i * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) (j : Fin 4) :
    0 ≤ ⟪x (rimPair12 m j).1 - x (rimPair12 m j).2, Y N (v 0) (v 1) (v 2)⟫ := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hW : ConeW (rimSgn12 m) a b h c e k s t ![-v 0, -v 1, -v 2] := by
    intro i
    show 0 ≤ rimSgn12 m i * ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i
    have e : ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i = -ffp a b h c e k s t (v 0) (v 1) (v 2) i := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, mul_neg, ← neg_mul]
    rcases hv i with h | h
    exacts [h.le, h.1]
  have hI : ConeS (rimSgn12 m) a b h c e k s t ![-(K * v 0 + d 0), -(K * v 1 + d 1), -(K * v 2 + d 2)] := by
    intro i
    show 0 < rimSgn12 m i * ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i
    have e : ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i =
        -(K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i) := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e]
    have := hKi i
    linarith
  have r := weak_rows12 N hN ha2 hb0 L m hI hW j
  have e1 : Y N (-v 0) (-v 1) (-v 2) = -Y N (v 0) (v 1) (v 2) := by unfold Y; module
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e1, inner_neg_right] at r
  rw [inner_sub_left]; linarith

theorem w11_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (R : RegionW11 a b h c e k s t) : False := by
  obtain ⟨hu1, hq, hm, hr, hA4, G0, G1⟩ := R
  have ha := H.ha
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hY2 := H.x2F7
  have hT := H.x2F3
  have h08 := H.x0F8
  have hP : 0 < e * s + (1 + c - k) * (1 - t) := add_pos_of_pos_of_nonneg (mul_pos he hs) (mul_nonneg hg0 ht0.le)
  have hC2 := F8_aux H ht1 h1 hq
  have hhs := mul_pos hh hs
  have F2 := mul_pos H.x2F8 H.x4F2
  have F3 := mul_pos (by linarith : 0 < (1 + c - k) + e) H.x0F8
  have F4 := mul_pos he (sub_pos.2 hA4)
  have F7 := mul_pos hsg hY2
  have comb : ((1 - t) * c + s * e - s * k + s - ((1 - t) * a - s * b - s * h + s)) • (x 0 - x 5) + ((1 - t) * a - s * b - s * h + s) • (x 0 - x 2) =
      (-(k * ((1 - t) * a - s * b - s * h + s) - h * ((1 - t) * c + s * e - s * k + s))) • (x 3 - x 6) +
      ((k * ((1 - t) * a - s * b - s * h + s) - h * ((1 - t) * c + s * e - s * k + s)) + (a * e + a * (1 - k) - c * (1 - b - h))) • (x 5 - x 6) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
    have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel,
      show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6, h2, h0]
    module
  have hρ := sub_pos.2 hr
  have hm' := sub_nonneg.2 hm
  have hW := mul_pos hT hY2
  generalize hρd : k * ((1 - t) * a - s * b - s * h + s) - h * ((1 - t) * c + s * e - s * k + s) = ρ at comb hρ G0 G1
  generalize hTd : a * e + a * (1 - k) - c * (1 - b - h) = T at comb hT hW G0 G1
  generalize hWd : T * (t * (1 + c - k) - (s - 1) * e) = W at hW G0 G1
  have A0 : (k * b + h * e) * (s * ((1 + c - k) + e)) + (k * a - h * c) * (e * (s + t - 1)) - (a * e + b * c) * (e * s + (1 + c - k) * (1 - t)) < 0 := by
    by_contra hcon
    linarith [mul_nonneg hρ.le (not_lt.1 hcon), mul_nonneg hW.le hu1]
  have A1 : h * (s * ((1 + c - k) + e)) - a * (e * s + (1 + c - k) * (1 - t)) < 0 := by
    by_contra hcon
    linarith [mul_nonneg hρ.le (not_lt.1 hcon), mul_pos hW hhs]
  -- the rows at the line 234/356
  have r1 : ∀ j, 0 ≤ ⟪x (rimPair12 4 j).1 - x (rimPair12 4 j).2, Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t)))⟫ := by
    refine row_gen12 N hN ha2 hb0 L 4 (v := ![s * ((1 + c - k) + e), e * (s + t - 1), -(e * s + (1 + c - k) * (1 - t))]) (d := ![1, 0, 0]) (fun i => ?_)
    fin_cases i
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn12, ffp]; ring
      · simp [rimSgn12, ffp]; exact he
    · left; simp [rimSgn12, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn12, ffp]; ring
      · simp [rimSgn12, ffp]; exact ht1
  -- the row 3, 5 further towards the edge 56
  obtain ⟨δ, hδ, d0, d1, -⟩ := small_step (-(s * (k * b + h * e) - (1 - t) * (k * a - h * c))) (-(h * s)) 0 0 0 0 (neg_pos.2 G0) (neg_pos.2 G1)
    one_pos one_pos one_pos one_pos
  have hWδ : 0 < W + δ := add_pos hW hδ
  have r2 : 0 ≤ ⟪x 3 - x 5, Y N (ρ * (s * ((1 + c - k) + e)) + (W + δ) * s) (ρ * (e * (s + t - 1)) + (W + δ) * (t - 1)) (-(ρ * (e * s + (1 + c - k) * (1 - t))))⟫ := by
    have k2 := mul_pos hρ F2
    have k2' := mul_pos hWδ hC2
    have k3 := mul_pos hρ F3
    have k3' := mul_pos hWδ h08
    have k4 := mul_pos hρ F4
    have k4' := mul_pos hWδ (mul_pos ht0 hk0)
    have k5 := mul_pos hρ hP
    have k6 := mul_pos hWδ hP
    have k7 := mul_pos hρ F7
    have k7' := mul_pos hWδ hsg
    refine row_gen12 N hN ha2 hb0 L 4 (v := ![ρ * (s * ((1 + c - k) + e)) + (W + δ) * s, ρ * (e * (s + t - 1)) + (W + δ) * (t - 1), -(ρ * (e * s + (1 + c - k) * (1 - t)))])
      (d := ![1, 0, 0]) (fun i => ?_) 3
    fin_cases i
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn12, ffp]; ring
      · simp [rimSgn12, ffp]; exact ht1
  have r02 := r1 0
  have r05 := r1 1
  simp only [show rimPair12 4 0 = (0, 2) from rfl, show rimPair12 4 1 = (0, 5) from rfl] at r02 r05
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have y1 : Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t))) =
      (e * s + (1 + c - k) * (1 - t)) • (x 3 - x 6) + (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by rw [h36, h56]; unfold Y; module
  have y2 : Y N (ρ * (s * ((1 + c - k) + e)) + (W + δ) * s) (ρ * (e * (s + t - 1)) + (W + δ) * (t - 1)) (-(ρ * (e * s + (1 + c - k) * (1 - t)))) =
      (ρ * (e * s + (1 + c - k) * (1 - t))) • (x 3 - x 6) + (ρ * (t * (1 + c - k) - (s - 1) * e) + (W + δ)) • (x 5 - x 6) := by rw [h36, h56]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have p1 := add_nonneg (mul_nonneg hm' r05) (mul_nonneg h08.le r02)
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, comb, y1] at p1
  rw [y2, show x 3 - x 5 = (x 3 - x 6) + (-1 : ℝ) • (x 5 - x 6) by module] at r2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p1 r2
  rw [real_inner_comm (x 3 - x 6) (x 5 - x 6)] at p1 r2
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = UC at *
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = UU at *
  generalize ⟪x 5 - x 6, x 5 - x 6⟫ = CC at *
  generalize e * s + (1 + c - k) * (1 - t) = P at *
  generalize t * (1 + c - k) - (s - 1) * e = Y2 at *
  subst hWd
  linarith [mul_nonneg (mul_pos hT hP).le (neg_nonneg.2 hUC), mul_nonneg (mul_pos hT hY2).le (neg_nonneg.2 hUC), mul_nonneg hδ.le (neg_nonneg.2 hUC), mul_pos hδ hCC]

/-- `RegionW11` in the letters of the normal form. -/
def RegionW11N (N : NF29 x) : Prop := RegionW11 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW11_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW11N N) : False :=
  w11_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) ht1 h1 (by linarith) R

end geom

/-- The open statement `Planes.StageGOpen29Q17` with one more hypothesis, the negation of `RegionW11N`. -/
def StageGOpen29Q18 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ RegionW11N N → False

theorem stageGOpen29Q17_of_Q18 (hQ : StageGOpen29Q18) : Planes.StageGOpen29Q17 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2
    (fun R => regionW11_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.Rim0235
