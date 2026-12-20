module

public import Minimality.Type29RimW

/-!
# Type 29: the second view, the rim 02465 at the common direction of the facets 1456 and 234

When `z1 ≤ z2` at `vW` the rim 12364 gives nothing (`RimW.core_false` excludes everything else).  Then use the direction `w = (g, e, 0)`, `g = 1 + c - k`, of the line of 1456 and 234.
In the frame `B = x4 - x6`, `C = x5 - x6` both views are in the plane of 1456, and `w` is in the cone of `-vW` and `-C`:

* `row_D`: `0 ≤ ⟪x1 - x4, B⟫`, from the rim 0143 at the line of 023 and 346.
* `modesV`: a failure of the rim 02465 at `w` is `z6 ≤ z4`, or `z4 ≤ z2`, or (`z5 ≤ z0` and `z5 ≤ z6`): three statements for the ten failure modes.
* `w3_false`: `⟪x2 - x1, ·⟫ ≥ 0` at `vW` (the failure there) and at `C` (`row12_C`), so at `-w`; with `k (x0 - x1) = h (x2 - x1) - vW` all three statements fail.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.RimV
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.RimW

def cycV : ZMod 5 → Fin 7 := ![0, 2, 4, 6, 5]
def upV : Finset (Fin 9) := {0, 1, 4, 5}
def dnV : Finset (Fin 9) := {2, 3, 6, 7, 8}

section geom
variable {x : Fin 7 → ℝ³}

/-- **Three statements for the ten failure modes of 02465**, at any view of the closed cone with a direction `d` into the open cone. -/
theorem modesV (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upV then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upV then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upV then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    let y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫
    y 4 ≤ y 6 ∨ y 2 ≤ y 4 ∨ (y 0 ≤ y 5 ∧ y 6 ≤ y 5) := by
  intro y
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hlin : ∀ i, ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i =
      K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  obtain ⟨B, b', c', d', h1, h2, h3, h4, hm⟩ := CertTree.rim_mode N hN L (m := 5) (by norm_num) (cyc := cycV) (by decide) (U := upV) (D := dnV)
    (by decide) (v := v) (I := ![K * v 0 + d 0, K * v 1 + d 1, K * v 2 + d 2])
    (fun i hi => by
      have h5 := hv i
      have h6 := hKi i
      simp only [hi, ite_true, one_mul] at h5 h6
      refine ⟨h5.elim le_of_lt And.left, ?_⟩
      show 0 < ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i
      rw [hlin]; exact h6)
    (fun i hi => by
      have hi' : i ∉ upV := by revert i; decide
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
  have r1 : y (cycV (B + b')) ≤ y (cycV B) := r1
  have r2 : y (cycV (B + b')) ≤ y (cycV (B + c')) := r2
  have r3 : y (cycV (B + d')) ≤ y (cycV B) := r3
  have r4 : y (cycV (B + d')) ≤ y (cycV (B + c')) := r4
  have key : ∀ B : ZMod 5, ∀ b' c' d' : Fin 5, 0 < b' → b' < c' → c' < d' →
      (cycV (B + (b' : ℕ)), cycV B, cycV (B + (c' : ℕ)), cycV (B + (d' : ℕ))) ∈
        ([(2, 0, 4, 6), (2, 0, 4, 5), (2, 0, 6, 5), (4, 0, 6, 5), (4, 2, 6, 5), (4, 2, 6, 0), (4, 2, 5, 0), (6, 2, 5, 0), (6, 4, 5, 0), (6, 4, 5, 2), (6, 4, 0, 2), (5, 4, 0, 2), (5, 6, 0, 2), (5, 6, 0, 4), (5, 6, 2, 4), (0, 6, 2, 4), (0, 5, 2, 4), (0, 5, 2, 6), (0, 5, 4, 6), (2, 5, 4, 6)] : List (Fin 7 × Fin 7 × Fin 7 × Fin 7)) := by decide
  have hq := key B ⟨b', by omega⟩ ⟨c', by omega⟩ ⟨d', h4⟩ h1 h2 h3
  simp only at hq
  generalize cycV (B + (b' : ℕ)) = p at *
  generalize cycV B = q at *
  generalize cycV (B + (c' : ℕ)) = r at *
  generalize cycV (B + (d' : ℕ)) = u at *
  clear key hv hKi hlin
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  clear_value y
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hq <;>
    first
    | linarith
    | (exact absurd (n3 (by linarith)) (by linarith))

/-- The row 1, 4 of the rim 0143 at the line of the facets 023 and 346. -/
theorem row_Dr (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hD : D3 a b h c e k s t < 0)
    (hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hF0 : t * (1 + c - k) - (s - 1) * e < t * a + (s - 1) * b - t * h + t)
    (hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
      e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) :
    0 ≤ ⟪x 1 - x 4, Y N (-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1)) (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))))
      ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hmu := H.x4F2
  have g0 := mul_pos hM (sub_pos.2 hF0)
  have g3 := mul_pos H.x5F2 H.x0F7
  have g6 := mul_pos hmu H.x2F7
  have g8 := mul_pos hsg T6
  have g7 := H.x0F7
  unfold D3 at hD
  set v : Fin 3 → ℝ := ![-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1),
    t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))),
    (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))] with hvd
  have r := row_gen N hN ha2 hb0 L 0 (v := v) (d := ![a + 1, -b, -h]) (fun i => ?_) 1
  · exact r
  · fin_cases i
    · left; simp [rimSgn, ffp, hvd]; linarith
    · left; simp [rimSgn, ffp, hvd]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp, hvd]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp, hvd]; linarith
    · left; simp [rimSgn, ffp, hvd]; linarith
    · left; simp [rimSgn, ffp, hvd]; linarith
    · left; simp [rimSgn, ffp, hvd]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp, hvd]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp, hvd]; linarith

/-- **`0 ≤ (1 - t) ⟪B, B⟫ + t ⟪B, C⟫`**, i.e. `0 ≤ ⟪x1 - x4, x4 - x6⟫`: the row 1, 4 of the rim 0143 at the line of the facets 023 and 346. -/
theorem row_D (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (hD : D3 a b h c e k s t < 0)
    (hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hF0 : t * (1 + c - k) - (s - 1) * e < t * a + (s - 1) * b - t * h + t)
    (hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
      e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) :
    0 ≤ (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  refine bound_BC N hOB L H ht1 (by linarith) (by simp [ffp]; ring) ?_ (row_Dr N hN ha2 hb0 L H hD hr2 T6 hF0 hF4)
  have g8 := mul_pos hsg T6
  simp [ffp]; linarith

/-- **Region W3**: the cone of 12364 at `vW`, and four sign conditions (`K3`; `y0 = x1 - vW / k` against `x5 - x6`, twice; the line of 023 and 346 in the cone of the rim 0143, twice). -/
structure RegionW3 (a b h c e k s t : ℝ) : Prop where
  hJ : h * c < a * (k - 1)
  hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hu2 : (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  hK3 : s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h))) < 0
  hm1 : s * (k * b + h * e) - (1 - t) * (k * a - h * c) < s * k
  hm2 : (s - 1) * k + (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  hF0 : t * (1 + c - k) - (s - 1) * e < t * a + (s - 1) * b - t * h + t
  hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
    e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))

theorem w3_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (R : RegionW3 a b h c e k s t) : False := by
  obtain ⟨hJ, hu1, hu2, hK3, hm1, hm2, hF0, hF4⟩ := R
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
  have hZ := H.x0F4
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hD := Triangle.D3_neg H hL h1 hb hJ.le
  have hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0 := by
    have b1 := mul_pos H.hb (sub_pos.2 hk1)
    have b2 := mul_pos he hh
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
  have hC := row12_C N hN ha2 hb0 L H ht1 h1 hg hq hu1.le
  have hDB := row_D N hN hOB ha2 hb0 L H ht1 hD hr2 T6 hF0 hF4
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  -- the failure at `vW`
  have hv21 : ⟪x 2, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫ ≤ ⟪x 1, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫ := by
    by_contra hcon
    push Not at hcon
    exact core_false N hN hOB ha2 hb0 L H h1 hg hb T6 hJ hu1 hu2 hcon hK3
  obtain ⟨al, hal⟩ : ∃ al, al = (1 - t) * (1 + c - k) + s * e := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = t * (1 + c - k) - (s - 1) * e := ⟨_, rfl⟩
  have hbe0 : 0 < be := by rw [hbe]; exact H.x2F7
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hal0 : 0 < al := by
    have := mul_nonneg (sub_pos.2 ht1).le hg0
    have := mul_pos hs he
    linarith
  obtain ⟨u1, hu1d⟩ : ∃ u1, u1 = s * (k * b + h * e) - (1 - t) * (k * a - h * c) := ⟨_, rfl⟩
  obtain ⟨u2, hu2d⟩ : ∃ u2, u2 = (1 - s) * (k * b + h * e) - t * (k * a - h * c) := ⟨_, rfl⟩
  rw [← hu1d] at hu1 hm1
  have hu2' : u2 ≤ 0 := by rw [hu2d]; exact hu2
  have hYv : (s + t - 1) • Y N (k * a - h * c) (-(k * b + h * e)) 0 = -(u1 • (x 4 - x 6) + u2 • (x 5 - x 6)) := by
    have hY := frame_Y N L (k * a - h * c) (-(k * b + h * e)) 0
    have e8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 = u1 := by rw [hu1d]; simp [ffp]; ring
    have e7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 = u2 := by rw [hu2d]; simp [ffp]; ring
    rw [e8, e7, mul_zero, zero_smul, zero_add] at hY
    exact hY
  have hYw : (s + t - 1) • Y N (1 + c - k) e 0 = al • (x 4 - x 6) + be • (x 5 - x 6) := by
    have hY := frame_Y N L (1 + c - k) e 0
    have e8 : ffp a b h c e k s t (1 + c - k) e 0 8 = -al := by rw [hal]; simp [ffp]; ring
    have e7 : ffp a b h c e k s t (1 + c - k) e 0 7 = -be := by rw [hbe]; simp [ffp]; ring
    rw [e8, e7, mul_zero, zero_smul, zero_add] at hY
    rw [hY]; module
  -- the rim 02465 at `w`
  have hm := modesV N hN L (v := ![1 + c - k, e, 0]) (d := ![0, 0, 1]) (fun i => by
    have p0 := mul_nonneg hH.le hg0
    have p0' := mul_pos hZ he
    have p1 := mul_nonneg hh.le hg0
    have p2 := mul_pos (sub_pos.2 hk1) H.x4F2
    have p3 := mul_pos (sub_pos.2 hk1) (by linarith : 0 < a + 1 - b - h)
    have p3' := H.x2F3
    have p4 := mul_pos hk0 he
    have p7 := H.x2F7
    have p8 := mul_nonneg (sub_pos.2 ht1).le hg0
    have p8' := mul_pos hs he
    fin_cases i
    · left; simp [upV, ffp]; linarith
    · right; constructor
      · simp [upV, ffp]; linarith
      · simp [upV, ffp]; exact ha
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith
    · right; constructor <;> simp [upV, ffp]
    · right; constructor
      · refine le_of_eq ?_; simp [upV, ffp]; ring
      · simp [upV, ffp]; exact he
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  obtain ⟨Yv, hYvd⟩ : ∃ Yv, Yv = Y N (k * a - h * c) (-(k * b + h * e)) 0 := ⟨_, rfl⟩
  obtain ⟨Yw, hYwd⟩ : ∃ Yw, Yw = Y N (1 + c - k) e 0 := ⟨_, rfl⟩
  rw [← hYvd] at hYv hv21
  rw [← hYwd] at hYw hm
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  have v50 : ((s + t - 1) * k) • (x 5 - x 0) = -(((s + t - 1) * h) • (x 2 - x 1)) + (-(s * k - u1)) • (x 4 - x 6) +
      ((s - 1) * k + u2) • (x 5 - x 6) := by
    rw [h46, h56, show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h0, h2, hu1d, hu2d]; module
  -- `x2 - x1` at `-w`
  have b12 : 0 ≤ u1 * ⟪x 2 - x 1, x 4 - x 6⟫ + u2 * ⟪x 2 - x 1, x 5 - x 6⟫ := by
    have e1 : (s + t - 1) * ⟪x 2 - x 1, Yv⟫ = -(u1 * ⟪x 2 - x 1, x 4 - x 6⟫ + u2 * ⟪x 2 - x 1, x 5 - x 6⟫) := by
      rw [← real_inner_smul_right, hYv, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e2 : ⟪x 2 - x 1, Yv⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    linarith [mul_nonneg hsg.le (neg_nonneg.2 e2)]
  have c12 : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫ := by rw [← neg_sub (x 1) (x 2), inner_neg_left]; linarith
  have w12 : 0 ≤ ⟪x 2 - x 1, Yw⟫ := by
    have e1 : (s + t - 1) * ⟪x 2 - x 1, Yw⟫ = al * ⟪x 2 - x 1, x 4 - x 6⟫ + be * ⟪x 2 - x 1, x 5 - x 6⟫ := by
      rw [← real_inner_smul_right, hYw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have p1 := mul_nonneg hal0.le b12
    have p2 := mul_nonneg (mul_pos hbe0 hu1).le c12
    have p3 := mul_nonneg (mul_nonneg hal0.le (neg_nonneg.2 hu2')) c12
    have p4 : 0 ≤ (u1 * (s + t - 1)) * ⟪x 2 - x 1, Yw⟫ := by
      rw [mul_assoc, e1]; linarith
    exact nonneg_of_mul_nonneg_right p4 (mul_pos hu1 hsg)
  -- `t w = be (x1 - x4) + e (x4 - x6)`
  have htw : (t * (s + t - 1)) • Yw = (be * (s + t - 1)) • (x 1 - x 4) + (e * (s + t - 1)) • (x 4 - x 6) := by
    rw [mul_smul, hYw, mul_smul be, v14, hal, hbe]; module
  have hDBx : 0 ≤ ⟪x 4 - x 6, x 1 - x 4⟫ := by
    have e1 : (s + t - 1) * ⟪x 4 - x 6, x 1 - x 4⟫ = (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
      rw [← real_inner_smul_right, v14, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact nonneg_of_mul_nonneg_right (by rw [e1]; exact hDB) hsg
  have hPB : 0 < ⟪x 4 - x 6, Yw⟫ := by
    have e1 : (t * (s + t - 1)) * ⟪x 4 - x 6, Yw⟫ = (be * (s + t - 1)) * ⟪x 4 - x 6, x 1 - x 4⟫ + (e * (s + t - 1)) * ⟪x 4 - x 6, x 4 - x 6⟫ := by
      rw [← real_inner_smul_right, htw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    refine (mul_pos_iff_of_pos_left (mul_pos ht hsg)).1 ?_
    rw [e1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos hbe0 hsg).le hDBx) (mul_pos (mul_pos he hsg) hBB)
  have hP14 : 0 < ⟪x 1 - x 4, Yw⟫ := by
    have hDD : 0 < ⟪x 1 - x 4, x 1 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have e1 : (t * (s + t - 1)) * ⟪x 1 - x 4, Yw⟫ = (be * (s + t - 1)) * ⟪x 1 - x 4, x 1 - x 4⟫ + (e * (s + t - 1)) * ⟪x 1 - x 4, x 4 - x 6⟫ := by
      rw [← real_inner_smul_right, htw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [real_inner_comm (x 4 - x 6) (x 1 - x 4)] at e1
    refine (mul_pos_iff_of_pos_left (mul_pos ht hsg)).1 ?_
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hbe0 hsg) hDD) (mul_nonneg (mul_pos he hsg).le hDBx)
  rcases hm with hm | hm | ⟨hm, hm'⟩
  · rw [inner_sub_left] at hPB; linarith
  · rw [inner_sub_left] at hP14 w12; linarith
  · have hPC : 0 ≤ ⟪x 5 - x 6, Yw⟫ := by rw [inner_sub_left]; linarith
    have e1 : ((s + t - 1) * k) * ⟪x 5 - x 0, Yw⟫ = -((s + t - 1) * h * ⟪x 2 - x 1, Yw⟫) + (-(s * k - u1)) * ⟪x 4 - x 6, Yw⟫ +
        ((s - 1) * k + u2) * ⟪x 5 - x 6, Yw⟫ := by
      rw [← real_inner_smul_left, v50, inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have p0 : 0 ≤ ⟪x 5 - x 0, Yw⟫ := by rw [inner_sub_left]; linarith
    have p1 := mul_nonneg (mul_pos hsg hk0).le p0
    have p2 := mul_nonneg (mul_pos hsg hh).le w12
    have p3 := mul_pos (sub_pos.2 hm1) hPB
    have p4 := mul_nonneg (by rw [hu2d]; linarith : 0 ≤ -((s - 1) * k + u2)) hPC
    linarith

/-- `RegionW3` in the letters of the normal form. -/
def RegionW3N (N : NF29 x) : Prop := RegionW3 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW3_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW3N N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact w3_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 h1 (by linarith) (by linarith [N.t345_0]) (by linarith) R

end geom

/-- The open statement `RimW.StageGOpen29Q5` with one more hypothesis, the negation of `RegionW3N`. -/
def StageGOpen29Q6 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RegionW1N N → ¬ RegionW2N N → ¬ RegionW3N N → False

theorem stageGOpen29Q5_of_Q6 (hQ : StageGOpen29Q6) : RimW.StageGOpen29Q5 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2
    (fun R => regionW3_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.RimV
