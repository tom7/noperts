module

public import Minimality.Cell2LC
public import Minimality.RimCellClosed
public import Minimality.EdgeViewLink

@[expose] public section

/-!
# Level-chord letters from facet signs (`lcRows_of_cell`)

A level-chord letter `LCRows F f a b c` (facet `f`, chord `a - b`, apex `c`, view the foot
`m = footVec (x a) (x b) (x c)`) follows from facet signs alone:

* the rim `r` (with `r 0 = a`, `r 1 = b`) is an up/down silhouette path for its edges `i ≠ 0`
  (`S0xPathUD`, decidable), at a view `m` with strict facings of those facets (`CellAt`);
* `r 2 ∉ S f`;
* (quad facets only) the vertices of `f` off `a, b, c` lie on the side of `c` of the chord inside `f`;
* the rim depths at `m` are cyclically unimodal.

The rim rows `hR` come from `edge_same_sign` (each silhouette edge has one sign over all other vertices)
chained along the path by the triangle identity `det3_tri`; the chord orientation `hdir` is not a
hypothesis: the four-vector identity `det3_normal` (`N ⊥ e`, `N ⊥ m`) links edge 1's row at `r 0` with
`det3 N e m`; the facet row `hF` at the apex is the identity `det3_chord`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC

namespace Minimality.LCCell

/-! ## Identities -/

theorem inn3 (u v : ℝ³) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Four-vector identity, paired with `N`. -/
private theorem det3_normal_id (N e y w : ℝ³) :
    ⟪N, N⟫ * det3 e y w + det3 N e w * ⟪N, y⟫ = det3 N y w * ⟪N, e⟫ + det3 N e y * ⟪N, w⟫ := by
  simp only [det3_expand, inn3]; ring

/-- For `N ⊥ e`, `N ⊥ w`: `|N|^2 det3 e y w = -det3 N e w ⟪N, y⟫`. -/
private theorem det3_normal (N e y w : ℝ³) (he : ⟪N, e⟫ = 0) (hw : ⟪N, w⟫ = 0) :
    ⟪N, N⟫ * det3 e y w = -(det3 N e w * ⟪N, y⟫) := by
  have h := det3_normal_id N e y w
  rw [he, hw, mul_zero, mul_zero, add_zero] at h
  linarith

/-- Triangle identity: the orientation of `A B C` read from edge `AB` or edge `BC`. -/
private theorem det3_tri (A B C w : ℝ³) : det3 (B - A) (C - A) w = det3 (C - B) (A - B) w := by
  simp only [det3_expand, PiLp.sub_apply]; ring

/-- The chord row at the foot view is the apex row of the facet. -/
private theorem det3_chord (N A B C : ℝ³) :
    det3 N (B - A) (footVec A B C) = -det3 (B - A) (C - A) N := by
  rw [footVec_eq]
  simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det3_crossL (A B Y u : ℝ³) :
    det3 (cross A B) Y u = ⟪A, Y⟫ * ⟪B, u⟫ - ⟪B, Y⟫ * ⟪A, u⟫ := by
  simp only [det3_expand, inn3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

private theorem det3_smulL (μ : ℝ) (A Y u : ℝ³) : det3 (μ • A) Y u = μ * det3 A Y u := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

private theorem pos_of_sign (σ a b : ℝ) (hab : 0 < a * b) (hb : 0 < σ * b) : 0 < σ * a := by
  have h := mul_pos hab hb
  have e : a * b * (σ * b) = σ * a * (b * b) := by ring
  rw [e] at h
  by_contra hn
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (mul_self_nonneg b)
  linarith

private theorem natCast_ne_zero {k j : ℕ} [NeZero k] (h1 : 1 ≤ j) (h2 : j < k) : ((j : ℕ) : ZMod k) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt h2] at this
  omega

/-! ## Silhouette edges (type-free) -/

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- `Q`-positivity of a vertex off a silhouette edge at `p` (`A` up, `B` down at `u`). -/
private theorem edgeQ_pos (F : S0xFac m S x) {A B : Fin m} {p y : Fin n} {u : ℝ³}
    (hA : 0 < ⟪F.N A, u⟫) (hB : ⟪F.N B, u⟫ < 0) (hpA : p ∈ S A) (hpB : p ∈ S B)
    (hy : y ∉ S A ∨ y ∉ S B) :
    0 < ⟪F.N A, x y - x p⟫ * ⟪F.N B, u⟫ - ⟪F.N B, x y - x p⟫ * ⟪F.N A, u⟫ := by
  rw [F.inner_sub, F.inner_sub, F.zero A p hpA, F.zero B p hpB, sub_zero, sub_zero]
  have a1 := F.le A y
  have b1 := F.le B y
  rcases hy with h | h
  · have := F.neg A y h
    nlinarith [mul_pos_of_neg_of_neg this hB, mul_nonneg (neg_nonneg.2 b1) hA.le]
  · have := F.neg B y h
    nlinarith [mul_pos (neg_pos.2 this) hA, mul_nonneg_of_nonpos_of_nonpos a1 hB.le]

/-- **A silhouette edge has one sign.**  Edge `p → q` in an up facet `A` and a down facet `B` at `u`:
the rows `det3 (x q - x p) (x y - x p) u` of any two vertices `y, y'` off `A ∩ B` have the same sign. -/
theorem edge_same_sign (F : S0xFac m S x) (hx : Function.Injective x) {A B : Fin m} {p q : Fin n}
    {u : ℝ³} (hpq : p ≠ q) (hA : 0 < ⟪F.N A, u⟫) (hB : ⟪F.N B, u⟫ < 0)
    (hpA : p ∈ S A) (hpB : p ∈ S B) (hqA : q ∈ S A) (hqB : q ∈ S B)
    {y y' : Fin n} (hy : y ∉ S A ∨ y ∉ S B) (hy' : y' ∉ S A ∨ y' ∉ S B) :
    0 < det3 (x q - x p) (x y - x p) u * det3 (x q - x p) (x y' - x p) u := by
  have Q := edgeQ_pos F hA hB hpA hpB hy
  have Q' := edgeQ_pos F hA hB hpA hpB hy'
  have hcr : cross (F.N A) (F.N B) ≠ 0 := by
    intro h
    have e := det3_crossL (F.N A) (F.N B) (x y - x p) u
    have z : det3 (0 : ℝ³) (x y - x p) u = 0 := by simp [det3_expand]
    rw [h, z] at e
    linarith
  have h1 : ⟪F.N A, x q - x p⟫ = 0 := by rw [F.inner_sub, F.zero A q hqA, F.zero A p hpA, sub_zero]
  have h2 : ⟪F.N B, x q - x p⟫ = 0 := by rw [F.inner_sub, F.zero B q hqB, F.zero B p hpB, sub_zero]
  obtain ⟨μ, hμ⟩ := h21_mul_cross hcr h1 h2
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hμ
    exact hpq (hx hμ).symm
  rw [hμ, det3_smulL, det3_smulL, det3_crossL, det3_crossL]
  have e : μ * (⟪F.N A, x y - x p⟫ * ⟪F.N B, u⟫ - ⟪F.N B, x y - x p⟫ * ⟪F.N A, u⟫) *
      (μ * (⟪F.N A, x y' - x p⟫ * ⟪F.N B, u⟫ - ⟪F.N B, x y' - x p⟫ * ⟪F.N A, u⟫)) =
      (μ * μ) * ((⟪F.N A, x y - x p⟫ * ⟪F.N B, u⟫ - ⟪F.N B, x y - x p⟫ * ⟪F.N A, u⟫) *
        (⟪F.N A, x y' - x p⟫ * ⟪F.N B, u⟫ - ⟪F.N B, x y' - x p⟫ * ⟪F.N A, u⟫)) := by ring
  rw [e]
  exact mul_pos (mul_self_pos.2 hμ0) (mul_pos Q Q')

/-- Up/down silhouette condition for the edges `i ≠ 0` of `c` (edge `0` is left free: there the chord
lies in an edge-on facet). -/
def S0xPathUD {k : ℕ} [NeZero k] (S : Fin m → Finset (Fin n)) (c : ZMod k → Fin n)
    (U Dn : Finset (Fin m)) : Prop :=
  ∀ i, i ≠ 0 → ∃ a ∈ U, ∃ b ∈ Dn, c i ∈ S a ∧ c i ∈ S b ∧ c (i + 1) ∈ S a ∧ c (i + 1) ∈ S b ∧
    ∀ q : Fin n, q ≠ c i → q ≠ c (i + 1) → q ∉ S a ∨ q ∉ S b

instance {k : ℕ} [NeZero k] (S : Fin m → Finset (Fin n)) (c : ZMod k → Fin n)
    (U Dn : Finset (Fin m)) : Decidable (S0xPathUD S c U Dn) := by
  unfold S0xPathUD; infer_instance

/-- The rows of edge `i` of the path `r` with sign `σ` at the view `u`. -/
def EdgeRows {k : ℕ} (x : Fin n → ℝ³) (r : ZMod k → Fin n) (σ : ℝ) (u : ℝ³) (i : ZMod k) : Prop :=
  ∀ q : Fin n, q ≠ r i → q ≠ r (i + 1) → 0 < σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) u

private theorem path_same_sign (F : S0xFac m S x) (hx : Function.Injective x) {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (r : ZMod k → Fin n) (hr : Function.Injective r) {U Dn : Finset (Fin m)}
    (hcyc : S0xPathUD S r U Dn) {u : ℝ³} (hcell : CellAt F U Dn u) {i : ZMod k} (hi : i ≠ 0)
    {y y' : Fin n} (hy1 : y ≠ r i) (hy2 : y ≠ r (i + 1)) (hy1' : y' ≠ r i) (hy2' : y' ≠ r (i + 1)) :
    0 < det3 (x (r (i + 1)) - x (r i)) (x y - x (r i)) u *
      det3 (x (r (i + 1)) - x (r i)) (x y' - x (r i)) u := by
  obtain ⟨n1, -⟩ := zmod_ne hk
  obtain ⟨A, hA, B, hB, h0a, h0b, h1a, h1b, hs⟩ := hcyc i hi
  have hne : r i ≠ r (i + 1) := fun h => n1 (by have := hr h; linear_combination -this)
  exact edge_same_sign F hx hne (hcell.1 A hA) (hcell.2 B hB) h0a h0b h1a h1b (hs y hy1 hy2)
    (hs y' hy1' hy2')

/-- **Path rows.**  On a silhouette path (edges `i ≠ 0`) at a cell view, the row sign `σ` of edge `1`
at the vertex `r 0` propagates to every row of every edge `i ≠ 0`. -/
theorem path_rows (F : S0xFac m S x) (hx : Function.Injective x) {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (r : ZMod k → Fin n) (hr : Function.Injective r) {U Dn : Finset (Fin m)}
    (hcyc : S0xPathUD S r U Dn) {u : ℝ³} (hcell : CellAt F U Dn u) {σ : ℝ}
    (h0 : 0 < σ * det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) u) :
    ∀ i : ZMod k, i ≠ 0 → EdgeRows x r σ u i := by
  obtain ⟨n1, n2⟩ := zmod_ne hk
  have d1 : ∀ j : ZMod k, r j ≠ r (j + 1) := fun j h => n1 (by have := hr h; linear_combination -this)
  have d2 : ∀ j : ZMod k, r (j + 1 + 1) ≠ r j := fun j h => n2 (by
    have := hr h; linear_combination this)
  have e12 : (1 : ZMod k) + 1 = 2 := one_add_one_eq_two
  have r01 : r 0 ≠ r 1 := by simpa using d1 0
  have r02 : r 0 ≠ r (1 + 1) := fun h => n2 (by have := hr h; rw [e12] at this; exact this.symm)
  have base : EdgeRows x r σ u 1 := by
    intro q hq1 hq2
    have h := path_same_sign F hx hk r hr hcyc hcell n1 hq1 hq2 r01 r02
    rw [e12] at h ⊢
    exact pos_of_sign σ _ _ h h0
  have step : ∀ i : ZMod k, i ≠ 0 → i + 1 ≠ 0 → EdgeRows x r σ u i → EdgeRows x r σ u (i + 1) := by
    intro i hi hi1 ih q hq1 hq2
    have hA := ih (r (i + 1 + 1)) (d2 i) (fun h => d1 (i + 1) h.symm)
    rw [det3_tri] at hA
    have h := path_same_sign F hx hk r hr hcyc hcell hi1 hq1 hq2 (d1 i) (fun h => d2 i h.symm)
    exact pos_of_sign σ _ _ h hA
  have all : ∀ j : ℕ, j + 2 ≤ k → EdgeRows x r σ u ((j : ZMod k) + 1) := by
    intro j
    induction j with
    | zero => intro _; simpa using base
    | succ j ih =>
      intro hj
      have c1 : ((j : ZMod k) + 1) ≠ 0 := by
        have := natCast_ne_zero (k := k) (j := j + 1) (by omega) (by omega)
        push_cast at this; exact this
      have c2 : ((j : ZMod k) + 1 + 1) ≠ 0 := by
        have := natCast_ne_zero (k := k) (j := j + 2) (by omega) (by omega)
        push_cast at this; rw [add_assoc, one_add_one_eq_two]; exact this
      have := step _ c1 c2 (ih (by omega))
      push_cast; exact this
  intro i hi
  have hv : i.val ≠ 0 := fun h => hi ((ZMod.val_eq_zero i).1 h)
  have hlt := ZMod.val_lt i
  have e : (((i.val - 1 : ℕ) : ZMod k) + 1) = i := by
    have : ((i.val - 1 : ℕ) : ZMod k) + 1 = ((i.val - 1 + 1 : ℕ) : ZMod k) := by push_cast; ring
    rw [this, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hv), ZMod.natCast_zmod_val]
  rw [← e]
  exact all _ (by omega)

/-! ## The level-chord letter from a cell (type 24) -/

/-- For a triangle facet `f = {a, b, c}` the extra facet rows `hfac` of `lcRows_of_cell` are vacuous. -/
theorem hfac_of_tri {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b c : Fin 7}
    (htri : ∀ q ∈ s0x_S24 f, q = a ∨ q = b ∨ q = c) :
    ∀ q ∈ s0x_S24 f, q ≠ a → q ≠ b → q ≠ c →
      0 < det3 (x b - x a) (x q - x a) (F.N f) * det3 (x b - x a) (x c - x a) (F.N f) := by
  intro q hq h1 h2 h3
  rcases htri q hq with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3

/-- **Level-chord letter from facet signs.**  Facet `f ∋ a, b, c`, foot view `m` of `c` on `ab`; a rim
`r` starting `a, b` whose edges `i ≠ 0` are up/down silhouette edges at `m` (`hcyc`, `hcell`, both
decidable once the facet signs are known), `r 2` off `f`, the vertices of `f` off `a, b, c` on the side
of `c` (vacuous for triangles, `hfac_of_tri`), and unimodal rim depths. -/
theorem lcRows_of_cell {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b c : Fin 7}
    (ha : a ∈ s0x_S24 f) (hb : b ∈ s0x_S24 f) (hc : c ∈ s0x_S24 f)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r : ZMod (N + 1) → Fin 7) (hr : Function.Injective r)
    (hr0 : r 0 = a) (hr1 : r 1 = b) (hr2 : r 2 ∉ s0x_S24 f)
    {U Dn : Finset (Fin 9)} (hcyc : S0xPathUD s0x_S24 r U Dn)
    (hcell : CellAt F U Dn (footVec (x a) (x b) (x c)))
    (hfac : ∀ q ∈ s0x_S24 f, q ≠ a → q ≠ b → q ≠ c →
      0 < det3 (x b - x a) (x q - x a) (F.N f) * det3 (x b - x a) (x c - x a) (F.N f))
    (hU : IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x a) (x b) (x c)⟫) 0)) :
    LCRows F f a b c := by
  have hx := EdgeViewLink.inj_of_fac24 F
  have hk : 3 ≤ N + 1 := by omega
  have he : ⟪F.N f, x b - x a⟫ = 0 := kfacet_perp F hb ha
  have hu0 : ⟪F.N f, footVec (x a) (x b) (x c)⟫ = 0 :=
    footVec_perp (kfacet_perp F ha hc) (kfacet_perp F hb hc)
  have hY : ⟪F.N f, x (r 2) - x a⟫ < 0 := by
    rw [F.inner_sub, F.zero f a ha, sub_zero]; exact F.neg f _ hr2
  have hNN : 0 < ⟪F.N f, F.N f⟫ := real_inner_self_pos.2 (fun h => by
    rw [h, inner_zero_left] at hY; exact lt_irrefl _ hY)
  obtain ⟨n1, n2⟩ := zmod_ne hk
  have htri : det3 (x (r 2) - x (r 1)) (x (r 0) - x (r 1)) (footVec (x a) (x b) (x c)) =
      det3 (x b - x a) (x (r 2) - x a) (footVec (x a) (x b) (x c)) := by
    have := det3_tri (x (r 0)) (x (r 1)) (x (r 2)) (footVec (x a) (x b) (x c))
    rw [hr0, hr1] at this ⊢; exact this.symm
  have hsq := path_same_sign F hx hk r hr hcyc hcell (i := 1) n1 (y := r 0) (y' := r 0)
    (fun h => n1 (hr h).symm) (by rw [one_add_one_eq_two]; exact fun h => n2 (hr h).symm)
    (fun h => n1 (hr h).symm) (by rw [one_add_one_eq_two]; exact fun h => n2 (hr h).symm)
  rw [one_add_one_eq_two, htri] at hsq
  have hnorm := det3_normal (F.N f) (x b - x a) (x (r 2) - x a) _ he hu0
  set D := det3 (x b - x a) (x (r 2) - x a) (footVec (x a) (x b) (x c)) with hD
  set G := det3 (F.N f) (x b - x a) (footVec (x a) (x b) (x c)) with hG
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0, zero_mul, neg_zero] at hnorm
    rcases mul_eq_zero.1 hnorm with h | h
    · exact hNN.ne' h
    · rw [h, mul_zero] at hsq; exact lt_irrefl _ hsq
  let σ : ℝ := if 0 < G then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : 0 < G
    · left; simp [σ, h]
    · right; simp [σ, h]
  have hdir : 0 < σ * G := by
    by_cases h : 0 < G
    · simp [σ, h]
    · have : G < 0 := lt_of_le_of_ne (not_lt.1 h) hG0
      simp only [σ, h, ite_false]; linarith
  have hbase : 0 < σ * D := by
    have key : ⟪F.N f, F.N f⟫ * (σ * D) = (σ * G) * (-⟪F.N f, x (r 2) - x a⟫) := by
      linear_combination σ * hnorm
    have := mul_pos hdir (neg_pos.2 hY)
    rw [← key] at this
    exact pos_of_mul_pos_right this hNN.le
  have hR := path_rows F hx hk r hr hcyc hcell (σ := σ) (by rw [htri]; exact hbase)
  have hc' : 0 < -σ * det3 (x b - x a) (x c - x a) (F.N f) := by
    have e := det3_chord (F.N f) (x a) (x b) (x c)
    rw [← hG] at e
    rw [e] at hdir; linarith
  refine ⟨N, inferInstance, r, σ, -σ, hN, hσ, hr0, hr1, hdir, ?_, ?_, hU⟩
  · intro q hq h1 h2
    by_cases hqc : q = c
    · subst hqc; exact hc'
    · exact pos_of_sign (-σ) _ _ (hfac q hq (fun h => h1 (congrArg x h))
        (fun h => h2 (congrArg x h)) hqc) hc'
  · intro i hi q h1 h2
    exact hR i hi q (fun h => h1 (congrArg x h)) (fun h => h2 (congrArg x h))

/-- 4-rim form: distinct merged depths replace unimodality. -/
theorem lcRows_of_cell_four {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b c : Fin 7}
    (ha : a ∈ s0x_S24 f) (hb : b ∈ s0x_S24 f) (hc : c ∈ s0x_S24 f)
    (r : ZMod 4 → Fin 7) (hr : Function.Injective r)
    (hr0 : r 0 = a) (hr1 : r 1 = b) (hr2 : r 2 ∉ s0x_S24 f)
    {U Dn : Finset (Fin 9)} (hcyc : S0xPathUD s0x_S24 r U Dn)
    (hcell : CellAt F U Dn (footVec (x a) (x b) (x c)))
    (hfac : ∀ q ∈ s0x_S24 f, q ≠ a → q ≠ b → q ≠ c →
      0 < det3 (x b - x a) (x q - x a) (F.N f) * det3 (x b - x a) (x c - x a) (F.N f))
    (hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (r i), footVec (x a) (x b) (x c)⟫) 0)) :
    LCRows F f a b c :=
  lcRows_of_cell F ha hb hc (N := 3) (by norm_num) r hr hr0 hr1 hr2 hcyc hcell hfac
    (isCyclicUnimodal_three _ hdist)

/-! ## Test: `Cell2LC.lc016_four` with facet-sign rows -/

section Test
open Minimality.Cell2LC
variable {x : Fin 7 → ℝ³}

theorem lcFval (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) = F.f t (x 1) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have h := congrArg (fun y => ⟪F.N t, y⟫) (hrep x F v)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  linarith

end Test

end Minimality.LCCell
