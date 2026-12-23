module

public import Minimality.Type29.Edge34C
public import Minimality.Type29NF
public import Minimality.Type29.SixSigns

/-!
# Type 29: no view sees exactly one triangular facet

A view that sees one triangular facet and no other has a triangular rim, and three depths are always unimodal: the solid is Rupert, for every metric (`triangle_false`, all eight triangular facets).
(Facet 015, and facets 012, 035 at one tangent view, were known: `isRupert_of_triangle015_cell`, `isRupert_of_chamber015023Triangle`.)

`wallK`: at the common direction of the facets 015 and 023 this gives, for `h c < a (k - 1)`, the polynomial inequality `0 ≤ k P + e h q`, `P = h M + a p`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.Triangle
open Minimality.H29.Edge34

/-- The vertices of the triangular facets (index 5, the quadrilateral 1456, is not used). -/
def triCyc : Fin 9 → ZMod 3 → Fin 7 :=
  ![![0, 1, 2], ![0, 1, 5], ![0, 2, 3], ![0, 3, 5], ![1, 2, 4], ![1, 4, 5], ![2, 3, 4], ![3, 4, 6], ![3, 5, 6]]

section geom
variable {x : Fin 7 → ℝ³}

/-- **No view of a Nopert sees exactly one triangular facet.** -/
theorem triangle_false (N : NF29 x) (hN : IsNopert (univ.image x)) (f : Fin 9) (hf : f ≠ 5) (q : ℝ³)
    (h : CellAt (s0x_fac29 N.facets) {f} (univ.erase f) q) : False := by
  have hcyc := (by decide : ∀ f : Fin 9, f ≠ 5 → S0xCycUD s0x_S29 (triCyc f) {f} (univ.erase f)) f hf
  have hinj := (by decide : ∀ f : Fin 9, Function.Injective (triCyc f)) f
  obtain ⟨D⟩ := silL_of_cell (s0x_fac29 N.facets) hcyc h.cellLe h
  have hq : q ≠ 0 := by
    intro he
    have hp := h.1 f (by simp)
    rw [he, inner_zero_right] at hp
    exact lt_irrefl 0 hp
  exact hN.2 (s0x_sil_isRupert_lex le_rfl N.inj hinj hq D (by intro _ b c d hb hbc hcd hd; omega))

/-- The same at a view `v` of the closed cell, with a direction `d` into the open cell, in coordinates. -/
theorem triangle_false' (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t)
    (f : Fin 9) (hf : f ≠ 5) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i = f then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i = f then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i = f then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) : False := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hD2 := stageG_D2pos N
  have key : ∀ i : Fin 9, ⟪(s0x_fac29 N.facets).N i, Y N (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2)⟫ =
      N.D ^ 2 * (K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i) := by
    intro i; rw [inner_Y, ff_eq L]; congr 1; fin_cases i <;> simp [ffp] <;> ring
  refine triangle_false N hN f hf (Y N (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2)) ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : i = f := by simpa using hi
    have h1 := hKi i
    rw [ite_eq_left hi', one_mul, one_mul] at h1
    rw [key]; exact mul_pos hD2 h1
  · have hi' : i ≠ f := by simpa using hi
    have h1 := hKi i
    rw [ite_eq_right hi'] at h1
    rw [key]; exact mul_neg_of_pos_of_neg hD2 (by linarith)

/-- `D3 < 0` when `h c ≤ a (k - 1)`, ties included. -/
theorem D3_neg {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (hL : h < a) (h1 : h ≤ 1) (hb : b - 1 < a - h)
    (hJ : h * c ≤ a * (k - 1)) : D3 a b h c e k s t < 0 := by
  have hhc := mul_pos H.hh H.hc
  have hq : a * (1 - k) - c * (1 - h) < 0 := by
    have := mul_nonneg H.hc.le (sub_nonneg.2 h1)
    linarith
  have hLp := sub_pos.2 hL
  obtain ⟨q, hqq⟩ : ∃ q, q = a * (1 - k) - c * (1 - h) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)) := ⟨_, rfl⟩
  have e3 : D3 a b h c e k s t = (s - 1) * P + (a - h) * t * q := by unfold D3; rw [hP, hqq]
  have hE : 0 < P + q * (1 - b) := by
    have : P + q * (1 - b) = a * e + a * (1 - k) - c * (1 - b - h) := by rw [hP, hqq]; ring
    rw [this]; exact H.x2F3
  rw [← hqq] at hq
  by_contra hcon
  push Not at hcon
  have hLtq : (a - h) * t * q < 0 := mul_neg_of_pos_of_neg (mul_pos hLp H.ht) hq
  have hsP : 0 < (s - 1) * P := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsP with ⟨hs, hPp⟩ | ⟨hs, hPn⟩
  · have e2 : t * ((a * e + b * (1 + c - k) + e * (1 - h)) * (h * c - a * (k - 1))) =
        e * D3 a b h c e k s t + P * (t * (1 + c - k) - (s - 1) * e) := by unfold D3; rw [hP]; ring
    have p1 := mul_pos hPp H.x2F7
    have p2 := mul_nonneg H.he.le hcon
    have p3 := mul_nonneg H.ht.le (mul_nonneg H.x24.le (by linarith : 0 ≤ a * (k - 1) - h * c))
    linarith
  · have hb1 : 0 < b - 1 := by
      by_contra hb1
      push Not at hb1
      have := mul_nonneg (neg_nonneg.2 hq.le) (by linarith : 0 ≤ 1 - b)
      linarith
    have p1 : (1 - s) * (b - 1) < t * (a - h) :=
      mul_lt_mul'' (by linarith [H.hst]) hb (by linarith) hb1.le
    have p2 : (1 - s) * (-P) ≤ (1 - s) * (-q * (b - 1)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have p3 := mul_pos (neg_pos.2 hq) (sub_pos.2 p1)
    linarith

/-- **A wall**: if `h c < a (k - 1)` then `0 ≤ k P + e h q`, else some view sees only the facet 012. -/
theorem wallK (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hL : h < a) (h1 : h ≤ 1) (hb : b - 1 < a - h) (hJ : h * c < a * (k - 1)) :
    0 ≤ k * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + e * (h * (a * (1 - k) - c * (1 - h))) := by
  by_contra hcon
  push Not at hcon
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hD := D3_neg H hL h1 hb hJ.le
  have hhc := mul_pos H.hh H.hc
  have hq : a * (1 - k) - c * (1 - h) < 0 := by
    have := mul_nonneg H.hc.le (sub_nonneg.2 h1)
    linarith
  have f0 := mul_pos H.x0F4 hM
  have f3 := mul_pos H.ha H.x2F3
  have f5 := mul_pos H.hh (neg_pos.2 hq)
  have f6 := mul_pos H.x24 (sub_pos.2 hJ)
  have f8 : 0 < (1 - t) * (-(a * (a * (1 - k) - c * (1 - h)))) + s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) +
      s * (h * (a * (1 - k) - c * (1 - h))) := by
    refine (mul_pos_iff_of_pos_left (mul_pos H.ha H.hh)).1 ?_
    have e8 : a * h * ((1 - t) * (-(a * (a * (1 - k) - c * (1 - h)))) + s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) +
        s * (h * (a * (1 - k) - c * (1 - h)))) = s * h * (a * (a * e + a * (1 - k) - c * (1 - b - h))) +
        a * ((1 - t) * a - s * b - s * h + s) * (h * -(a * (1 - k) - c * (1 - h))) := by ring
    rw [e8]
    exact add_pos (mul_pos (mul_pos H.hs H.hh) f3) (mul_pos (mul_pos H.ha H.x0F8) f5)
  unfold D3 at hD
  have ha := H.ha
  obtain ⟨w, hd⟩ : ∃ w : ℝ, (a * (1 - k) - c * (1 - h)) * w = -((a * e + b * c) + 1) :=
    ⟨-((a * e + b * c) + 1) / (a * (1 - k) - c * (1 - h)), by have := hq.ne; field_simp⟩
  -- a direction with `F1 < 0` and `F2 < 0`
  refine triangle_false' N hN L 0 (by decide)
    (v := ![-(a * (a * (1 - k) - c * (1 - h))), h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)), h * (a * (1 - k) - c * (1 - h))])
    (d := ![0, w, -1]) (fun i => ?_)
  fin_cases i
  · left; simp [ffp]; linarith
  · right; constructor <;> simp [ffp]
    · linarith
    · exact ha
  · right; constructor
    · refine le_of_eq ?_; simp [ffp]; ring
    · have e2 : ffp a b h c e k s t 0 w (-1) 2 = (a * (1 - k) - c * (1 - h)) * w + (a * e + b * c) := by simp [ffp]; ring
      have e3 : 0 < (if (2 : Fin 9) = 0 then (1 : ℝ) else -1) * ffp a b h c e k s t 0 w (-1) 2 := by
        rw [e2, hd, ite_eq_right (by decide)]; linarith
      exact e3
  · left; simp [ffp]; linarith
  · left; simp [ffp]; linarith
  · left; simp [ffp]; linarith
  · left; simp [ffp]; linarith
  · left; simp [ffp]; linarith
  · left; simp [ffp]; linarith

end geom

end Minimality.H29.Triangle
