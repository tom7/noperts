module

public import Minimality.Type29Two356

/-!
# Type 29: a total order on the rim 03415, inside the plane of the facet 346

The view `v = U + w B`, `U = x3 - x6`, `B = x4 - x6`, lies strictly inside a side of the cone of the rim 03415 (it is not the common direction of two facets).
There `y5 < y0 < y3 < y4 < y1`, so this rim cannot fail (`chain_false`).  The rows used, with `C = x5 - x6`, `S = s + t - 1`, `P = x3 - x4 = U - B`:

* `R34`: the row 3, 4 of the rim 0143 at `U + w1 B`;  `R14`: the row 1, 4 of the same rim at `U + w0 B`;
* the two cases at the edge 34 (`cases34`).  Case A dies by `R34` alone: `(h S w1 - F08) (|B|² - ⟪U, B⟫) ≤ 0`.  Case B gives `y3 < y4` for `w S (k - h) > F28 - F08`.
* `y4 < y1` from `R14` and case B;  `y5 < y0` and `y0 < y3` from `R34` and `R14`, with the free weights `n1`, `n2`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Rim03415
open Minimality.H29.Edge34 Minimality.H29.Rim0235 Minimality.H29.RimCerts12

/-- The rim 03415. -/
def cycQ : ZMod 5 → Fin 7 := ![0, 3, 4, 1, 5]
/-- Its facets seen from the front at `-v`. -/
def upQ : Finset (Fin 9) := {0, 1, 2, 4, 6}
/-- Its facets seen from behind at `-v`. -/
def dnQ : Finset (Fin 9) := {3, 5, 7, 8}

/-- What every variant needs: `w0`, `w1` in the cone of the rim 0143, `w` in the cone of the rim 03415, a free weight `n1`.  It gives all relations of the chain except `y0 < y3`. -/
structure RegionBase (a b h c e k s t w0 w1 w n1 : ℝ) : Prop where
  hs1 : 1 ≤ s
  hMH : k * b + h * e < a * e + b * c
  w0p : 0 < w0
  w1p : 0 < w1
  w0w : w0 < w
  p3 : ((1 - t) * a - s * b - s * h + s) < w0 * (t * a - (s - 1) * (1 - b - h))
  p0 : a * e + b * c < s * (k * b + h * e) + t * (k * a - h * c) + w0 * ((s - 1) * (k * b + h * e) + t * (k * a - h * c))
  p4 : e < k * t * (1 + w0)
  p2 : 0 < (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) + w0 * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))
  p1 : h * (s + w0 * (s - 1)) < a
  q3 : ((1 - t) * a - s * b - s * h + s) < w1 * (t * a - (s - 1) * (1 - b - h))
  q0 : a * e + b * c < s * (k * b + h * e) + t * (k * a - h * c) + w1 * ((s - 1) * (k * b + h * e) + t * (k * a - h * c))
  q4 : e < k * t * (1 + w1)
  q2 : 0 < (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) + w1 * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))
  q1 : h * (s + w1 * (s - 1)) < a
  r3 : ((1 - t) * a - s * b - s * h + s) < w * (t * a - (s - 1) * (1 - b - h))
  r0 : a * e + b * c < s * (k * b + h * e) + t * (k * a - h * c) + w * ((s - 1) * (k * b + h * e) + t * (k * a - h * c))
  r4 : e < k * t * (1 + w)
  r2 : 0 < (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) + w * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))
  r1 : a < h * (s + w * (s - 1))
  hkh : h < k
  hf2 : (t * (1 + c - k) - (s - 1) * e) ≤ (t * a + (s - 1) * b - t * h + t)
  hfS : (s + t - 1) ≤ (t * a + (s - 1) * b - t * h + t)
  hA : ((1 - t) * a - s * b - s * h + s) < h * (s + t - 1) * w1
  hw : ((1 - t) * c + s * e - s * k + s) - ((1 - t) * a - s * b - s * h + s) < w * (s + t - 1) * (k - h)
  u1 : h * (s + t - 1) * (w - w1 + 1) + ((1 - t) * a - s * b - s * h + s) ≤ n1
  u2 : n1 * w0 < w * ((1 - t) * a - s * b - s * h + s) + h * (s + t - 1) * w1
  u3 : (1 - t) * ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) ≤ t * n1
  u4 : (1 - t) * ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) * w ≤ t * n1 * w0

/-- **Region W14**: the base, and `y0 < y3` from the rows 3, 4 and 1, 4 of the rim 0143 with a free weight `n2`. -/
structure RegionW14 (a b h c e k s t w0 w1 w n1 n2 : ℝ) : Prop extends RegionBase a b h c e k s t w0 w1 w n1 where
  n2p : 0 ≤ n2
  v1 : (1 - h) * (s + t - 1) * (w - w1 + 1) - ((1 - t) * a - s * b - s * h + s) ≤ n2
  v2 : n2 * w0 < (1 - h) * (s + t - 1) * w1 - w * ((1 - t) * a - s * b - s * h + s)

section geom
variable {x : Fin 7 → ℝ³}

/-- A rim 03415 with `y5 < y0 < y3 < y4 < y1` does not fail. -/
theorem chain_false (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upQ then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upQ then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upQ then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i))
    (c1 : ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ < ⟪x 0, Y N (v 0) (v 1) (v 2)⟫) (c2 : ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ < ⟪x 3, Y N (v 0) (v 1) (v 2)⟫)
    (c3 : ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ < ⟪x 4, Y N (v 0) (v 1) (v 2)⟫) (c4 : ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ < ⟪x 1, Y N (v 0) (v 1) (v 2)⟫) : False := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hlin : ∀ i, ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i =
      K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  obtain ⟨B, b', c', d', h1, h2, h3, h4, hm⟩ := CertTree.rim_mode N hN L (m := 5) (by norm_num) (cyc := cycQ) (by decide) (U := upQ) (D := dnQ)
    (by decide) (v := v) (I := ![K * v 0 + d 0, K * v 1 + d 1, K * v 2 + d 2])
    (fun i hi => by
      have h5 := hv i
      have h6 := hKi i
      simp only [hi, ite_true, one_mul] at h5 h6
      refine ⟨h5.elim le_of_lt And.left, ?_⟩
      show 0 < ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i
      rw [hlin]; exact h6)
    (fun i hi => by
      have hi' : i ∉ upQ := by revert i; decide
      have h5 := hv i
      have h6 := hKi i
      simp only [hi', ite_false] at h5 h6
      refine ⟨by rcases h5 with h5 | h5 <;> linarith [h5], ?_⟩
      show ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i < 0
      rw [hlin]; linarith)
  have r1 := hm _ (List.mem_cons_self ..)
  have r2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have r3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have r4 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  clear hm
  set y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫ with hy
  have r1 : y (cycQ (B + b')) ≤ y (cycQ B) := r1
  have r2 : y (cycQ (B + b')) ≤ y (cycQ (B + c')) := r2
  have r3 : y (cycQ (B + d')) ≤ y (cycQ B) := r3
  have r4 : y (cycQ (B + d')) ≤ y (cycQ (B + c')) := r4
  have c1 : y 5 < y 0 := c1
  have c2 : y 0 < y 3 := c2
  have c3 : y 3 < y 4 := c3
  have c4 : y 4 < y 1 := c4
  clear_value y
  have key : ∀ B : ZMod 5, ∀ b' c' d' : Fin 5, 0 < b' → b' < c' → c' < d' →
      (cycQ (B + (b' : ℕ)), cycQ B, cycQ (B + (c' : ℕ)), cycQ (B + (d' : ℕ))) ∈
        ([(3, 0, 4, 1), (3, 0, 4, 5), (3, 0, 1, 5), (4, 0, 1, 5), (4, 3, 1, 5), (4, 3, 1, 0), (4, 3, 5, 0), (1, 3, 5, 0), (1, 4, 5, 0), (1, 4, 5, 3), (1, 4, 0, 3), (5, 4, 0, 3), (5, 1, 0, 3), (5, 1, 0, 4), (5, 1, 3, 4), (0, 1, 3, 4), (0, 5, 3, 4), (0, 5, 3, 1), (0, 5, 4, 1), (3, 5, 4, 1)] : List (Fin 7 × Fin 7 × Fin 7 × Fin 7)) := by decide
  have hq := key B ⟨b', by omega⟩ ⟨c', by omega⟩ ⟨d', h4⟩ h1 h2 h3
  simp only at hq
  generalize cycQ (B + (b' : ℕ)) = p at *
  generalize cycQ B = q at *
  generalize cycQ (B + (c' : ℕ)) = r at *
  generalize cycQ (B + (d' : ℕ)) = u at *
  clear key hv hKi hlin
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hq <;> linarith

/-- The vectors used, in terms of `x3 - x6`, `x4 - x6`, `x5 - x6`. -/
theorem frame (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) :
    (s + t - 1) • (x 0 - x 5) = (h * (s + t - 1)) • (x 3 - x 6) + ((1 - t) * a - s * b - s * h + s) • (x 4 - x 6) + ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) • (x 5 - x 6) ∧
    (s + t - 1) • (x 3 - x 0) = ((1 - h) * (s + t - 1)) • (x 3 - x 6) + (-((1 - t) * a - s * b - s * h + s)) • (x 4 - x 6) + (-(t * a + (s - 1) * b - t * h + t)) • (x 5 - x 6) ∧
    (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) ∧
    ∀ w, Y N (s + w * (s - 1)) (t + w * t) (-1) = (x 3 - x 6) + w • (x 4 - x 6) := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h36, h46, h56, show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, h0]; module
  · rw [h36, h46, h56, show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, h0]; module
  · rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  · intro w; rw [h36, h46]; unfold Y; module

/-- The two rows of the rim 0143 in the plane of the facet 346, in terms of `x3 - x6`, `x4 - x6`, `x5 - x6`. -/
theorem rows_0143 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t w0 w1 w n1 : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionBase a b h c e k s t w0 w1 w n1) :
    0 ≤ ⟪(1 - t) • (x 4 - x 6) + t • (x 5 - x 6), (x 3 - x 6) + w0 • (x 4 - x 6)⟫ ∧ 0 ≤ ⟪x 3 - x 4, (x 3 - x 6) + w1 • (x 4 - x 6)⟫ := by
  obtain ⟨hs1, -, w0p, w1p, w0w, p3, p0, p4, p2, p1, q3, q0, q4, q2, q1, -⟩ := R
  have hs := H.hs
  have ht := H.ht
  have hsg : 0 < s + t - 1 := by linarith
  have hY2 := H.x2F7
  have R14 : 0 ≤ ⟪x 1 - x 4, Y N (s + w0 * (s - 1)) (t + w0 * t) (-1)⟫ := by
    have m6 := mul_pos w0p hY2
    have m8 := mul_pos w0p hsg
    refine row_gen N hN ha2 hb0 L 0 (v := ![s + w0 * (s - 1), t + w0 * t, -1]) (d := ![0, 0, 1]) (fun i => ?_) 1
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ht
    · left; simp [rimSgn, ffp]; linarith
  have R34 : 0 ≤ ⟪x 3 - x 4, Y N (s + w1 * (s - 1)) (t + w1 * t) (-1)⟫ := by
    have m6 := mul_pos w1p hY2
    have m8 := mul_pos w1p hsg
    refine row_gen N hN ha2 hb0 L 0 (v := ![s + w1 * (s - 1), t + w1 * t, -1]) (d := ![0, 0, 1]) (fun i => ?_) 3
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ht
    · left; simp [rimSgn, ffp]; linarith
  obtain ⟨-, -, e14, yw⟩ := frame N L
  rw [yw] at R14 R34
  refine ⟨?_, R34⟩
  rw [← e14, real_inner_smul_left]
  exact mul_nonneg hsg.le R14

/-- **The core**: in the base region only `y0 < y3` can be missing. -/
theorem w14_core (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t w0 w1 w n1 : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1)
    (hC : (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) ∨ (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0))
    (R : RegionBase a b h c e k s t w0 w1 w n1) (Z : 0 < (s + t - 1) * ⟪x 3 - x 0, Y N (s + w * (s - 1)) (t + w * t) (-1)⟫) : False := by
  have R' := R
  obtain ⟨hs1, -, w0p, w1p, w0w, p3, p0, p4, p2, p1, q3, q0, q4, q2, q1, r3, r0, r4, r2, r1, hkh, hf2, hfS, hA, hw, u1, u2, u3, u4⟩ := R
  obtain ⟨P14, R34⟩ := rows_0143 N hN ha2 hb0 L H R'
  obtain ⟨e05, -, e14, yw⟩ := frame N L
  have hs := H.hs
  have ht := H.ht
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith
  have hY2 := H.x2F7
  have wp : 0 < w := w0p.trans w0w
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have e34 : x 3 - x 4 = (x 3 - x 6) + (-1 : ℝ) • (x 4 - x 6) := by module
  have e20 : (s + t - 1) • (x 2 - x 0) = ((k - h) * (s + t - 1)) • (x 3 - x 6) + (((1 - t) * c + s * e - s * k + s) - ((1 - t) * a - s * b - s * h + s)) • (x 4 - x 6) + ((t * (1 + c - k) - (s - 1) * e) - (t * a + (s - 1) * b - t * h + t)) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, h2, h0]; module
  have key := chain_false N hN L (v := ![s + w * (s - 1), t + w * t, -1]) (d := ![0, 0, 1]) (fun i => by
    have m6 := mul_pos wp hY2
    have m8 := mul_pos wp hsg
    fin_cases i
    · left; simp [upQ, ffp]; linarith
    · left; simp [upQ, ffp]; linarith
    · left; simp [upQ, ffp]; linarith
    · left; simp [upQ, ffp]; linarith
    · left; simp [upQ, ffp]; linarith
    · left; simp [upQ, ffp]
    · left; simp [upQ, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [upQ, ffp]; ring
      · simp [upQ, ffp]; exact ht
    · left; simp [upQ, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  have sw : ∀ i j, 0 < (s + t - 1) * ⟪x i - x j, Y N (s + w * (s - 1)) (t + w * t) (-1)⟫ → ⟪x j, Y N (s + w * (s - 1)) (t + w * t) (-1)⟫ < ⟪x i, Y N (s + w * (s - 1)) (t + w * t) (-1)⟫ := by
    intro i j hij
    have := (mul_pos_iff_of_pos_left hsg).1 hij
    rw [inner_sub_left] at this; linarith
  have k1 := fun z => key (sw 0 5 z)
  have k3 := fun z1 z3 => k1 z1 (sw 3 0 Z) (sw 4 3 z3)
  have k4 := fun z1 z3 z4 => k3 z1 z3 (sw 1 4 z4)
  clear key k1 k3 sw Z
  rw [e34] at R34
  rw [yw, ← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left, e05, e14,
    show x 4 - x 3 = (x 4 - x 6) + (-1 : ℝ) • (x 3 - x 6) by module] at k4
  have hC' : (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪(s + t - 1) • (x 0 - x 5), x 3 - x 4⟫ ≤ 0) ∨ (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪(s + t - 1) • (x 2 - x 0), x 3 - x 4⟫ ≤ 0) := by
    simp only [real_inner_smul_left]
    exact hC.imp (fun z => ⟨z.1, mul_nonpos_of_nonneg_of_nonpos hsg.le z.2⟩) (fun z => ⟨z.1, mul_nonpos_of_nonneg_of_nonpos hsg.le z.2⟩)
  rw [e05, e20, e34] at hC'
  clear hC
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at P14 R34 k4 hC'
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at R34 k4 hC'
  rw [real_inner_comm (x 3 - x 6) (x 5 - x 6)] at P14 k4 hC'
  rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at P14 k4 hC'
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at P14
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  generalize ⟪x 3 - x 6, x 4 - x 6⟫ = ub at *
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = uc at *
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = bc at *
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = uu at *
  generalize ⟪x 4 - x 6, x 4 - x 6⟫ = bb at *
  clear e34 e14 e05 e20 yw h6 h2 h0 h36 h46 h56 R' p3 p0 p4 p2 p1 q3 q0 q4 q2 q1 r3 r0 r4 r2 r1 hY2 hs1
  have hh := H.hh
  clear H L
  generalize ((1 - t) * a - s * b - s * h + s) = F08 at *
  generalize (t * a + (s - 1) * b - t * h + t) = F7 at *
  generalize ((1 - t) * c + s * e - s * k + s) = F8 at *
  generalize (t * (1 + c - k) - (s - 1) * e) = Y2 at *
  generalize s + t - 1 = S at *
  have D : 0 < bb - ub := by linarith
  have q34 := mul_nonneg (mul_pos hh hsg).le R34
  rcases hC' with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · linarith [mul_nonneg (sub_nonneg.2 hfS) g1, mul_pos (sub_pos.2 hA) D]
  · refine k4 ?_ ?_ ?_
    · have i1 := mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 u1)) (neg_nonneg.2 hUB)
      have i2 := mul_pos (mul_pos ht0 (sub_pos.2 u2)) hBB
      have i3 := mul_nonneg (sub_nonneg.2 u3) (neg_nonneg.2 hUC)
      have i4 := mul_nonneg (sub_nonneg.2 u4) (neg_nonneg.2 hBC)
      have n1p : 0 ≤ n1 := by
        have : 0 ≤ t * n1 := (mul_nonneg ht0.le (sub_nonneg.2 hfS)).trans u3
        by_contra j; linarith [mul_pos ht (neg_pos.2 (not_le.1 j))]
      refine (mul_pos_iff_of_pos_left ht0).1 ?_
      linarith [mul_nonneg ht0.le q34, mul_nonneg n1p P14]
    · refine (mul_pos_iff_of_pos_left (sub_pos.2 hkh)).1 ?_
      linarith [mul_pos (sub_pos.2 hw) D, mul_nonneg (sub_nonneg.2 hf2) (neg_nonneg.2 g1)]
    · by_contra hcon
      have hcon := not_lt.1 hcon
      have j1 : (w - w0) * ((1 - t) * bb + t * bc) ≤ 0 := by linarith
      have j2 : (1 - t) * bb + t * bc ≤ 0 := by
        by_contra j; linarith [mul_pos (sub_pos.2 w0w) (not_le.1 j)]
      have j3 : 0 ≤ t * uc := by linarith [mul_nonneg w0p.le (neg_nonneg.2 j2), mul_nonneg ht0.le (neg_nonneg.2 hUB)]
      have j4 : 0 ≤ t * (bc - uc) := mul_nonneg ht.le (by linarith)
      linarith [mul_pos ht0 hBB]

theorem w14_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t w0 w1 w n1 n2 : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (hh1 : h ≤ 1)
    (hC : (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) ∨ (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0))
    (R : RegionW14 a b h c e k s t w0 w1 w n1 n2) : False := by
  refine w14_core N hN hOB ha2 hb0 L H ht1 hC R.toRegionBase ?_
  obtain ⟨P14, R34⟩ := rows_0143 N hN ha2 hb0 L H R.toRegionBase
  obtain ⟨-, e30, -, yw⟩ := frame N L
  have v1 := R.v1
  have v2 := R.v2
  have n2p := R.n2p
  have w0p := R.w0p
  have wp := w0p.trans R.w0w
  have hfS := R.hfS
  have ht := H.ht
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [R.hs1]
  rw [yw, ← real_inner_smul_left, e30]
  rw [show x 3 - x 4 = (x 3 - x 6) + (-1 : ℝ) • (x 4 - x 6) by module] at R34
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at P14 R34 ⊢
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at P14 R34 ⊢
  rw [real_inner_comm (x 3 - x 6) (x 5 - x 6)] at P14 ⊢
  rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at P14 ⊢
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  generalize ⟪x 3 - x 6, x 4 - x 6⟫ = ub at *
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = uc at *
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = bc at *
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = uu at *
  generalize ⟪x 4 - x 6, x 4 - x 6⟫ = bb at *
  clear R H L e30 yw hC
  generalize ((1 - t) * a - s * b - s * h + s) = F08 at *
  generalize (t * a + (s - 1) * b - t * h + t) = F7 at *
  have hf0 : 0 ≤ F7 := hsg.le.trans hfS
  generalize s + t - 1 = S at *
  have i1 := mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 v1)) (neg_nonneg.2 hUB)
  have i2 := mul_pos (mul_pos ht0 (sub_pos.2 v2)) hBB
  have i3 := mul_nonneg (add_nonneg (mul_nonneg ht0.le hf0) (mul_nonneg ht.le n2p)) (neg_nonneg.2 hUC)
  have i4 := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg ht0.le hf0) wp.le) (mul_nonneg (mul_nonneg ht.le n2p) w0p.le)) (neg_nonneg.2 hBC)
  refine (mul_pos_iff_of_pos_left ht0).1 ?_
  linarith [mul_nonneg ht0.le (mul_nonneg (mul_nonneg (sub_nonneg.2 hh1) hsg.le) R34), mul_nonneg n2p P14]

/-- `RegionW14` for some ratios and weights, in the letters of the normal form. -/
def RegionW14N (N : NF29 x) : Prop := ∃ w0 w1 w n1 n2, RegionW14 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t w0 w1 w n1 n2

theorem regionW14_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (R : RegionW14N N) : False := by
  obtain ⟨w0, w1, w, n1, n2, R⟩ := R
  have H := cvx_of N ha2 hb0
  have hL : N.h0 < -N.a0 := by
    have h2 := mul_nonneg H.hh.le (sub_nonneg.2 R.hs1)
    linarith [R.q1, mul_nonneg R.w1p.le h2]
  exact w14_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H ht1 h1
    (cases34 N hN hOB hL (by linarith [R.hMH])) R

end geom

/-- The open statement `Two356.StageGOpen29Q20` with one more hypothesis, the negation of `RegionW14N`. -/
def StageGOpen29Q21 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ RegionW14N N → False

theorem stageGOpen29Q20_of_Q21 (hQ : StageGOpen29Q21) : Two356.StageGOpen29Q20 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13
    (fun R => regionW14_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) R)

end Minimality.H29.Rim03415
