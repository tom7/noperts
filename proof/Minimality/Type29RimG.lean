module

public import Minimality.Type29RimF

/-!
# Type 29: the rim 01432 seen along the edge 23

Let `J = a (k - 1) - h c > 0` and let the line of the facets 012 and 1456 point into the cone of 1235 (`u1 ≤ 0`, `u2 ≤ 0`).  At the view `V = x2 - x3` the three statements of `modesG` are:
* `z2 < z3`, i.e. `0 < |x2 - x3|^2`: nothing to prove;
* `z0 < z2`: follows from the next one by `vW = (k - h) (x1 - x0) + h (x2 - x0)` and the row 2, 3 of the rim 1235 at `vW`;
* `z1 < z0`, i.e. `0 < ⟪x1 - x0, x2 - x3⟫`: `V` is a positive combination of `v'` (line of 035 and 234, rim 0143, row 1, 0), `-p` (line of 015 and 023, rim 0142, row 0, 1) and `x4 - x6`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.RimG
open Minimality.H29.Edge34

def cycG : ZMod 5 → Fin 7 := ![0, 1, 4, 3, 2]
def upG : Finset (Fin 9) := {0, 4, 6}
def dnG : Finset (Fin 9) := {1, 2, 3, 5, 7, 8}

/-- `F1` on the common direction of the facets 035 and 234 is negative when `h c < a (k - 1)`. -/
theorem D1_neg {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (hL : h < a) (hJ : h * c < a * (k - 1)) (hg : k ≤ 1 + c) :
    (1 - b) * (1 + c - k) < (a - h) * e := by
  have hLp := sub_pos.2 hL
  have h3 := H.x2F3
  rcases le_total b 1 with hb | hb
  · have p1 := mul_nonneg (sub_nonneg.2 hb) (sub_pos.2 hJ).le
    have p2 := mul_pos hLp h3
    have p3 := mul_pos hLp (sub_pos.2 hJ)
    refine lt_of_mul_lt_mul_left ?_ H.ha.le
    linarith
  · have p1 := mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hg)
    have p2 := mul_pos hLp H.he
    linarith

section geom
variable {x : Fin 7 → ℝ³}

/-- **Three statements for the ten failure modes of 01432**, at any view of the closed cone with a direction `d` into the open cone. -/
theorem modesG (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upG then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upG then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upG then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    let y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫
    y 1 ≤ y 0 ∨ y 0 ≤ y 2 ∨ y 2 ≤ y 3 := by
  intro y
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hlin : ∀ i, ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i =
      K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  obtain ⟨B, b', c', d', h1, h2, h3, h4, hm⟩ := CertTree.rim_mode N hN L (m := 5) (by norm_num) (cyc := cycG) (by decide) (U := upG) (D := dnG)
    (by decide) (v := v) (I := ![K * v 0 + d 0, K * v 1 + d 1, K * v 2 + d 2])
    (fun i hi => by
      have h5 := hv i
      have h6 := hKi i
      simp only [hi, ite_true, one_mul] at h5 h6
      refine ⟨h5.elim le_of_lt And.left, ?_⟩
      show 0 < ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i
      rw [hlin]; exact h6)
    (fun i hi => by
      have hi' : i ∉ upG := by revert i; decide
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
  have r1 : y (cycG (B + b')) ≤ y (cycG B) := r1
  have r2 : y (cycG (B + b')) ≤ y (cycG (B + c')) := r2
  have r3 : y (cycG (B + d')) ≤ y (cycG B) := r3
  have r4 : y (cycG (B + d')) ≤ y (cycG (B + c')) := r4
  have key : ∀ B : ZMod 5, ∀ b' c' d' : Fin 5, 0 < b' → b' < c' → c' < d' →
      (cycG (B + (b' : ℕ)), cycG B, cycG (B + (c' : ℕ)), cycG (B + (d' : ℕ))) ∈
        ([(1, 0, 4, 3), (1, 0, 4, 2), (1, 0, 3, 2), (4, 0, 3, 2), (4, 1, 3, 2), (4, 1, 3, 0), (4, 1, 2, 0), (3, 1, 2, 0), (3, 4, 2, 0), (3, 4, 2, 1), (3, 4, 0, 1), (2, 4, 0, 1), (2, 3, 0, 1), (2, 3, 0, 4), (2, 3, 1, 4), (0, 3, 1, 4), (0, 2, 1, 4), (0, 2, 1, 3), (0, 2, 4, 3), (1, 2, 4, 3)] : List (Fin 7 × Fin 7 × Fin 7 × Fin 7)) := by decide
  have hq := key B ⟨b', by omega⟩ ⟨c', by omega⟩ ⟨d', h4⟩ h1 h2 h3
  simp only at hq
  generalize cycG (B + (b' : ℕ)) = p at *
  generalize cycG B = q at *
  generalize cycG (B + (c' : ℕ)) = r at *
  generalize cycG (B + (d' : ℕ)) = u at *
  clear key hv hKi hlin
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  clear_value y
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hq <;>
    linarith

/-- **Region W8**: `J > 0`, the line of 012 and 1456 in the closed cone of 1235 (`hu1`, `hu2`), `x4` deeper than `x2` below the facet 035 (`h4`), and the signs of two coefficients of `x1 - x0`. -/
structure RegionW8 (a b h c e k s t : ℝ) : Prop where
  hJ : h * c < a * (k - 1)
  hu1 : s * (k * b + h * e) - (1 - t) * (k * a - h * c) ≤ 0
  hu2 : (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  h4 : a * e + a * (1 - k) - c * (1 - b - h) < a + (1 - b - h)
  hc1 : a < a * t + b * s + h * s
  hc2 : 0 ≤ (a - h) * t + b * (s - 1)

theorem w8_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (R : RegionW8 a b h c e k s t) : False := by
  obtain ⟨hJ, hu1, hu2, h4, hc1, hc2⟩ := R
  have ha := H.ha
  have hc := H.hc
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hhc := mul_pos hh hc
  have hch := mul_nonneg hc.le (sub_nonneg.2 h1)
  have hk1 : 1 < k := by
    by_contra hk
    push Not at hk
    linarith [mul_nonneg ha.le (sub_nonneg.2 hk)]
  have hq : a * (1 - k) - c * (1 - h) < 0 := by linarith
  have hL : h < a := by
    have p := mul_le_mul_of_nonneg_left (by linarith : k - 1 ≤ c) ha.le
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hJ p) hc.le
  have hhk := hk_of H h1 hq
  have hZ := H.x0F4
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos H.hb hc)
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hD1 := D1_neg H hL hJ hg
  have hgh := mul_nonneg hh.le hg0
  have hhe := mul_pos hh he
  have ht0 : 0 < 1 - t := (mul_pos_iff_of_pos_right hZ).1 (by linarith [mul_pos hs hH])
  have hP : 0 < h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)) := by
    have w := Triangle.wallK N hN L H hL h1 hb hJ
    have p := mul_pos he (mul_pos hh (neg_pos.2 hq))
    exact (mul_pos_iff_of_pos_left hk0).1 (by linarith)
  have hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0 := by
    have b1 := mul_pos H.hb (sub_pos.2 hk1)
    have b3 := mul_nonneg he.le (sub_nonneg.2 h1)
    have b4 := mul_pos ht (sub_pos.2 hJ)
    have b6 := mul_pos ht hhc
    rcases le_total 1 s with hs1 | hs1
    · have c1 := mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ e - (b * (1 - k) + e * (1 - h)))
      have c2 := H.x2F7
      have c3 := mul_pos ht (sub_pos.2 hk1)
      linarith
    · have c1 : (1 - s) * b < t * a := by
        have d1 := mul_nonneg (sub_nonneg.2 hs1) (mul_pos hh he).le
        exact lt_of_mul_lt_mul_left (by linarith : k * ((1 - s) * b) < k * (t * a)) hk0.le
      have c2 := mul_pos (sub_pos.2 c1) (sub_pos.2 hk1)
      have c3 := mul_nonneg (sub_nonneg.2 hs1) b3
      have c4 := mul_nonneg ht.le hch
      linarith
  -- the rows
  have rp := (RimW.rows_p N hN ha2 hb0 L H hL h1 hb hJ).1
  have r10 : 0 ≤ ⟪x 1 - x 0, Y N (a * (e + (1 + c - k))) (e * (a + (1 - b - h))) ((1 - b - h) * (1 + c - k) - a * e)⟫ := by
    have f0 := add_pos (mul_pos H.x2F3 hH) (mul_pos (sub_pos.2 h4) hM)
    have f1 := mul_pos ha (sub_pos.2 hD1)
    have f2 := mul_pos H.x2F3 H.x4F2
    have f4 := mul_pos he (sub_pos.2 h4)
    have f7 := mul_pos (by linarith : 0 < a + (1 - b - h)) H.x2F7
    have f8 := mul_pos (by linarith : 0 < e + (1 + c - k)) H.x0F8
    refine row_gen N hN ha2 hb0 L 0 (v := ![a * (e + (1 + c - k)), e * (a + (1 - b - h)), (1 - b - h) * (1 + c - k) - a * e]) (d := ![0, 1, -(1 / 2)]) (fun i => ?_) 0
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  have r23 : 0 ≤ ⟪x 2 - x 3, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫ := by
    have f1 := mul_pos hh hZ
    have f2 := mul_pos (sub_pos.2 hhk) hM
    have f3 := mul_pos (sub_pos.2 hhk) ha
    have f3' := mul_pos hh H.x2F3
    have f4 := mul_pos hk0 hH
    have f6 := mul_pos he hZ
    have f6' := mul_nonneg hg0 hH.le
    obtain ⟨w, hw1, hw2⟩ : ∃ w : ℝ, a * e + b * c < (k * b + h * e) * w ∧ s + t < t * w := by
      have p1 := div_pos hM hH
      have p2 := div_pos (by linarith : 0 < s + t) ht
      refine ⟨(a * e + b * c) / (k * b + h * e) + (s + t) / t + 1, ?_, ?_⟩
      · rw [← div_lt_iff₀' hH]; linarith
      · rw [← div_lt_iff₀' ht]; linarith
    have hw0 : 0 < w := (mul_pos_iff_of_pos_left ht).1 (by linarith)
    refine row_gen N hN ha2 hb0 L 1 (v := ![k * a - h * c, -(k * b + h * e), 0]) (d := ![w, 1, -1]) (fun i => ?_) 1
    fin_cases i
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor <;> simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith [mul_pos hw0 ht0]
  -- the rim 01432 at `x2 - x3`
  have hm := modesG N hN L (v := ![c, e, 1 - k]) (d := ![0, 2 * (a * e + b * c), a * (1 - k) - c * (1 - h)]) (fun i => by
    have p3 := H.x2F3
    have p7 := H.x2F7
    have p8 := H.x2F8
    have q2 := mul_pos hM (neg_pos.2 hq)
    have q6 := mul_nonneg hM.le hg0
    have q6' := mul_pos he (neg_pos.2 hq)
    fin_cases i
    · left; simp [upG, ffp]; linarith
    · left; simp [upG, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [upG, ffp]; ring
      · simp [upG, ffp]; linarith
    · left; simp [upG, ffp]; linarith
    · left; simp [upG, ffp]; linarith
    · left; simp [upG, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [upG, ffp]; ring
      · simp [upG, ffp]; linarith
    · left; simp [upG, ffp]; linarith
    · left; simp [upG, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have hV : Y N c e (1 - k) = x 2 - x 3 := by
    rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, h2]; simp [Y]; module
  rw [hV] at hm
  have v10 : (s + t - 1) • (x 1 - x 0) = (-((s + t - 1) * h)) • (x 3 - x 6) + (a * t + b * s + h * s - a) • (x 4 - x 6) +
      (-((a - h) * t + b * (s - 1))) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 1 - x 0 = -(x 0 - x 1) by abel, h0]; module
  obtain ⟨hUB, -, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hPB : 0 < ⟪x 1 - x 0, x 4 - x 6⟫ := by
    refine (mul_pos_iff_of_pos_left hsg).1 ?_
    rw [← real_inner_smul_left, v10, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    have p1 := mul_nonneg (mul_pos hsg hh).le (neg_nonneg.2 hUB)
    have p2 := mul_pos (sub_pos.2 hc1) hBB
    have p3 := mul_nonneg hc2 (neg_nonneg.2 hBC)
    linarith
  obtain ⟨J, hJd⟩ : ∃ J, J = a * (k - 1) - h * c := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2, w2 = -((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T, T = (a * e + b * c) + (b * (1 - k) + e * (1 - h)) := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = (a * e + b * c) + (a * (1 - k) - c * (1 - h)) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = t * (1 + c - k) - (s - 1) * e := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJd]; linarith
  have hw0 : 0 < w2 := by rw [hw2]; linarith
  have hT0 : 0 < T := by rw [hTd]; exact H.x4F2
  have hG0 : 0 < G := by rw [hGd]; exact H.x5F2
  have hy0 : 0 < y2 := by rw [hy2]; exact H.x2F7
  have hid : (J * w2 * (e * (a + (1 - b - h))) + y2 * G * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + J * G * T * t) • (x 2 - x 3) =
      (e * J * w2) • Y N (a * (e + (1 + c - k))) (e * (a + (1 - b - h))) ((1 - b - h) * (1 + c - k) - a * e) -
      (e * y2 * G) • Y N (a * (a * (1 - k) - c * (1 - h))) (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h)))) +
      (e * (J * G * T)) • (x 4 - x 6) := by
    rw [h46, show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, h2, hJd, hw2, hTd, hGd, hy2]; simp only [Y]; module
  have hPV : 0 < ⟪x 1 - x 0, x 2 - x 3⟫ := by
    have d1 := mul_pos (mul_pos hJ0 hw0) (mul_pos he (by linarith : 0 < a + (1 - b - h)))
    have d2 := mul_pos (mul_pos hy0 hG0) hP
    have d3 := mul_pos (mul_pos (mul_pos hJ0 hG0) hT0) ht
    refine (mul_pos_iff_of_pos_left (add_pos (add_pos d1 d2) d3)).1 ?_
    rw [← real_inner_smul_right, hid, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have q1 := mul_nonneg (mul_pos (mul_pos he hJ0) hw0).le r10
    have q2 := mul_nonneg (mul_pos (mul_pos he hy0) hG0).le (sub_nonneg.2 rp)
    have q3 := mul_pos (mul_pos he (mul_pos (mul_pos hJ0 hG0) hT0)) hPB
    rw [← inner_sub_left, ← neg_sub (x 1) (x 0), inner_neg_left] at q2
    linarith
  have hVV : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  rcases hm with hm | hm | hm
  · rw [inner_sub_left] at hPV; linarith
  · have e1 : Y N (k * a - h * c) (-(k * b + h * e)) 0 = (k - h) • (x 0 - x 1) + h • (x 0 - x 2) := by
      rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, h0, h2]; simp only [Y]; module
    rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 2 - x 3), real_inner_comm (x 0 - x 2) (x 2 - x 3),
      ← neg_sub (x 1) (x 0), inner_neg_left] at r23
    have p1 := mul_pos (sub_pos.2 hhk) hPV
    have p2 : ⟪x 0 - x 2, x 2 - x 3⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have p3 := mul_nonneg hh.le (neg_nonneg.2 p2)
    linarith
  · rw [inner_sub_left] at hVV; linarith

/-- `RegionW8` in the letters of the normal form. -/
def RegionW8N (N : NF29 x) : Prop := RegionW8 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW8_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW8N N) : False :=
  w8_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) h1 (by linarith) (by linarith [N.t345_0]) R

end geom

/-- The open statement `RimF.StageGOpen29Q10` with one more hypothesis, the negation of `RegionW8N`. -/
def StageGOpen29Q11 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RegionW8N N → False

theorem stageGOpen29Q10_of_Q11 (hQ : StageGOpen29Q11) : RimF.StageGOpen29Q10 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7
    (fun R => regionW8_false N hI hD.ha2 hD.hb0 hD.hOB (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.RimG
