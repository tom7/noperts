module

public import MinimalityExtra.TriangularShadow

@[expose] public section

/-!
# A chain of tetrahedra has a triangular shadow

Let `T 0, …, T m` be a chain of tetrahedra with vertices `x 0, …, x (n - 1)`, `n = m + 4`
(`IsTetrahedronChain`). Two neighbors `T k` and `T (k + 1)` share an *inner triangle* `abc`. At each of its
edges the solid has a *left* face, which belongs to a tetrahedron up to `T k`, and a *right* face,
which belongs to a later one. The numbers of the vertices tell them apart: The third corner of a
left face is less than `k + 4`, and that of a right face is not.

Suppose that there is no triangular shadow. Then for each inner triangle the determinant of the
normals of a face at `ab`, one at `bc` and one at `ca` has one weak sign on all eight choices
(`nonneg_corners`). We go along the chain and show that this sign is always `+`
(`LeftState`):

* At the first inner triangle the three left faces meet in a vertex of degree 3, and the determinant
  of their normals has the sign of the tetrahedron (`vertex_sign`).
* The next inner triangle after `abc` is `dbc`, with the new vertex `d = k + 4` in the place of the dropped
  vertex `a`. The faces `abd` and `cad` are right faces for `abc` and left faces for `dbc`. So the two
  triangles have two choices in common: `abd`, `cad` and either face at `bc`. The determinant is not
  zero at both (`exists_ne_zero`), so the sign passes on.
* At the last inner triangle the three right faces meet in a vertex of degree 3 on the other side of
  it, and their determinant is negative.

This contradiction proves the theorem. The sides are compared by the orientation of the faces: Two
faces `abp` and `abq` at an edge have opposite orientations.
-/

open scoped RealInnerProductSpace
open Finset
open MinimalityExtra (HasTriangularShadow IsTetrahedronChain)

namespace Minimality.TriangularShadow

/-- `ν` is an inner normal of the face `t` of the solid with vertices `x 0, …, x (n - 1)`. -/
def IsFaceNormal (n : ℕ) (x : ℕ → ℝ³) (t : Finset ℕ) (ν : ℝ³) : Prop :=
  ∀ j ∈ t, j < n ∧ ∀ i < n, (i ∈ t → ⟪ν, x i - x j⟫ = 0) ∧ (i ∉ t → 0 < ⟪ν, x i - x j⟫)

section
variable {n : ℕ} {x : ℕ → ℝ³} {N : Finset ℕ → ℝ³} {t : Finset ℕ} {ν : ℝ³}

theorem IsFaceNormal.zero (h : IsFaceNormal n x t ν) {i j : ℕ} (hj : j ∈ t) (hi : i ∈ t) :
    ⟪ν, x i - x j⟫ = 0 :=
  ((h j hj).2 i (h i hi).1).1 hi

theorem IsFaceNormal.pos (h : IsFaceNormal n x t ν) {i j : ℕ} (hj : j ∈ t) (hi : i ∉ t) (hn : i < n) :
    0 < ⟪ν, x i - x j⟫ :=
  ((h j hj).2 i hn).2 hi

theorem IsFaceNormal.nonneg (h : IsFaceNormal n x t ν) {i j : ℕ} (hj : j ∈ t) (hn : i < n) :
    0 ≤ ⟪ν, x i - x j⟫ := by
  by_cases hi : i ∈ t
  · exact (h.zero hj hi).ge
  · exact (h.pos hj hi hn).le

/-- An affine function that is zero on a face and negative at the other vertices gives a normal. -/
theorem exists_isFaceNormal (ht : ∀ i ∈ t, i < n)
    (h : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i < n, (i ∈ t → φ (x i) = 0) ∧ (i ∉ t → φ (x i) < 0)) :
    ∃ ν, IsFaceNormal n x t ν := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨-(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear),
    fun j hj => ⟨ht j hj, fun i hi => ?_⟩⟩
  have e : ⟪-(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear),
      x i - x j⟫ = -φ (x i) := by
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have := φ.linear_apply_vsub (x i) (x j)
    simp only [vsub_eq_sub, (hφ j (ht j hj)).1 hj, sub_zero] at this
    simp [this]
  rw [e]
  exact ⟨fun h => by rw [(hφ i hi).1 h, neg_zero], fun h => neg_pos.2 ((hφ i hi).2 h)⟩

/-- `P false` and `P true` are the third corners of two faces at the edge `ab`: A positive combination of
their normals supports the solid exactly along the edge. -/
private theorem edge_plane {a b : ℕ} {P : Bool → ℕ} (hne : P false ≠ P true)
    (hP : ∀ i, IsFaceNormal n x {a, b, P i} (N {a, b, P i})) {p : ℝ³}
    (hp : Between (fun i => N {a, b, P i}) p) :
    ⟪p, x b - x a⟫ = 0 ∧ ∀ v ∈ (range n).image x, v ≠ x a → v ≠ x b → 0 < ⟪p, v - x a⟫ := by
  refine ⟨(hp _).1 fun i => (hP i).zero (by simp) (by simp), fun v hv ha hb => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hv
  have hl := mem_range.1 hl
  have la : l ≠ a := by rintro rfl; exact ha rfl
  have lb : l ≠ b := by rintro rfl; exact hb rfl
  refine (hp _).2 (fun i => (hP i).nonneg (by simp) hl) ?_
  by_cases h : l = P false
  · exact ⟨true, (hP true).pos (by simp)
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨la, lb, fun e => hne (h.symm.trans e)⟩) hl⟩
  · exact ⟨false, (hP false).pos (by simp) (by simp [la, lb, h]) hl⟩

private theorem ne_of_edge {a b c : ℕ} {P : Bool → ℕ} (hne : P false ≠ P true)
    (hP : ∀ i, IsFaceNormal n x {a, b, P i} (N {a, b, P i})) (hc : c < n) (ca : c ≠ a) (cb : c ≠ b) :
    x c ≠ x a := by
  intro e
  have : ∀ i, c = P i := fun i => by
    by_contra h
    have := (hP i).pos (i := c) (j := a) (by simp) (by simp [ca, cb, h]) hc
    rw [e, sub_self, inner_zero_right] at this
    exact this.false
  exact hne ((this _).symm.trans (this _))

/-- **A triangle of edges that is not a shadow has one sign.** Let `P`, `Q`, `R` be the third corners of the
two faces at the edges `ab`, `bc`, `ca`. If the solid has no triangular shadow and the determinant of
the normals is positive for one choice of a face at each edge, then it is nonnegative for all eight. -/
theorem nonneg_corners (hno : ¬ HasTriangularShadow ((range n).image x)) {a b c : ℕ} (hab : a ≠ b)
    (hbc : b ≠ c) (hca : c ≠ a) {P Q R : Bool → ℕ}
    (hP : ∀ i, IsFaceNormal n x {a, b, P i} (N {a, b, P i})) (hP' : P false ≠ P true)
    (hQ : ∀ i, IsFaceNormal n x {b, c, Q i} (N {b, c, Q i})) (hQ' : Q false ≠ Q true)
    (hR : ∀ i, IsFaceNormal n x {c, a, R i} (N {c, a, R i})) (hR' : R false ≠ R true) {i j l : Bool}
    (hpos : 0 < det3 (N {a, b, P i}) (N {b, c, Q j}) (N {c, a, R l})) (i' j' l' : Bool) :
    0 ≤ det3 (N {a, b, P i'}) (N {b, c, Q j'}) (N {c, a, R l'}) := by
  by_contra hn
  obtain ⟨p, q, r, hp, hq, hr, h0⟩ := exists_between_det3_eq_zero (fun i => N {a, b, P i})
    (fun i => N {b, c, Q i}) (fun i => N {c, a, R i}) hpos (not_le.1 hn)
  have ha := (hP false a (by simp)).1
  have hb := (hP false b (by simp)).1
  have hc := (hQ false c (by simp)).1
  have hm : ∀ {a}, a < n → x a ∈ (range n).image x := fun h => mem_image_of_mem x (mem_range.2 h)
  obtain ⟨p1, p2⟩ := edge_plane hP' hP hp
  obtain ⟨q1, q2⟩ := edge_plane hQ' hQ hq
  obtain ⟨r1, r2⟩ := edge_plane hR' hR hr
  exact hno (hasTriangularShadow_of_planes (hm ha) (hm hb) (hm hc) (ne_of_edge hQ' hQ ha hab hca.symm)
    (ne_of_edge hR' hR hb hbc hab.symm) (ne_of_edge hP' hP hc hca hbc.symm) p1 q1 r1 p2 q2 r2 h0)

/-- **The common choices of two neighboring triangles.** Let `abd` and `cad` be faces of the solid, and
let `K false`, `K true` be the third corners of the two faces at the edge `bc`. The determinants of the
normals of `abd`, `cad` with those of the two faces at `bc` are not both 0. Otherwise the line `ad`
would lie in all four planes. -/
theorem exists_ne_zero {a b c d e : ℕ} {K : Bool → ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c) (hK : ∀ i, IsFaceNormal n x {b, c, K i} (N {b, c, K i}))
    (hK' : K false ≠ K true) (hKb : ∀ i, K i ≠ b ∧ K i ≠ c)
    (hM : IsFaceNormal n x {a, b, d} (N {a, b, d})) (hR : IsFaceNormal n x {c, a, d} (N {c, a, d}))
    (hF : IsFaceNormal n x {a, b, e} ν) (hde : d ≠ e) :
    ∃ i, det3 (N {a, b, d}) (N {b, c, K i}) (N {c, a, d}) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hbn := (hM b (by simp)).1
  have hcn := (hR c (by simp)).1
  have hdn := (hR d (by simp)).1
  have m0 := hM.pos (i := c) (j := b) (by simp) (by simp [hca, hbc.symm, hd.2.2.symm]) hcn
  have n0 := hR.pos (i := b) (j := c) (by simp) (by simp [hab.symm, hbc, hd.2.1.symm]) hbn
  have n1 : ⟪N {c, a, d}, x c - x b⟫ = -⟪N {c, a, d}, x b - x c⟫ := by
    rw [← inner_neg_right, neg_sub]
  have n2 : ⟪N {c, a, d}, x d - x b⟫ = -⟪N {c, a, d}, x b - x c⟫ := by
    have := hR.zero (i := d) (j := c) (by simp) (by simp)
    simp only [inner_sub_right] at this ⊢
    linarith
  have mad := hM.zero (i := d) (j := a) (by simp) (by simp)
  have mbd := hM.zero (i := d) (j := b) (by simp) (by simp)
  have rad := hR.zero (i := d) (j := a) (by simp) (by simp)
  have kbc : ∀ i, ⟪N {b, c, K i}, x c - x b⟫ = 0 := fun i => (hK i).zero (by simp) (by simp)
  have kk : ∀ i, ⟪N {b, c, K i}, x (K i) - x b⟫ = 0 := fun i => (hK i).zero (by simp) (by simp)
  -- `d - a` is orthogonal to both faces at `bc`
  have hκ : ∀ i, ⟪N {b, c, K i}, x d - x a⟫ = 0 := by
    intro i
    have g := det3_mul_det3 (N {a, b, d}) (N {b, c, K i}) (N {c, a, d}) (x c - x b) (x d - x a)
      (x d - x b)
    rw [hno i, mad, mbd, rad, n1, n2, kbc] at g
    have : (⟪N {a, b, d}, x c - x b⟫ * ⟪N {c, a, d}, x b - x c⟫) * ⟪N {b, c, K i}, x d - x a⟫ = 0 := by
      linear_combination g
    exact (mul_eq_zero.1 this).resolve_left (mul_pos m0 n0).ne'
  -- the faces at `bc` and the face `abd` have independent normals
  have a0 := (hK false).pos (i := K true) (j := b) (by simp)
    (by simp [(hKb true).1, (hKb true).2, hK'.symm]) (hK true _ (by simp)).1
  have a1 := (hK true).pos (i := K false) (j := b) (by simp)
    (by simp [(hKb false).1, (hKb false).2, hK']) (hK false _ (by simp)).1
  have hD : det3 (N {b, c, K false}) (N {b, c, K true}) (N {a, b, d}) ≠ 0 := by
    intro h0
    have g := det3_mul_det3 (N {b, c, K false}) (N {b, c, K true}) (N {a, b, d}) (x c - x b)
      (x (K false) - x b) (x (K true) - x b)
    rw [h0, kbc, kbc, kk, kk] at g
    have := mul_pos (mul_pos a0 a1) m0
    linarith
  have e0 := eq_zero_of_inner3 hD (hκ false) (hκ true) mad
  have := hF.pos (i := d) (j := a) (by simp) (by simp [hd.1, hd.2.1, hde]) hdn
  rw [e0, inner_zero_right] at this
  exact this.false

/-- **The choice at a vertex of degree 3.** If `v` has the neighbors `a`, `b`, `c` only, the determinant of the
normals of the faces `abv`, `bcv`, `cav` has the sign of the tetrahedron `v a b c`. -/
theorem vertex_sign {a b c v : ℕ} {p q r : ℝ³} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hv : a ≠ v ∧ b ≠ v ∧ c ≠ v) (hP : IsFaceNormal n x {a, b, v} p)
    (hQ : IsFaceNormal n x {b, c, v} q) (hR : IsFaceNormal n x {c, a, v} r) :
    0 < det3 p q r * det4 (x v) (x a) (x b) (x c) := by
  have g := det3_mul_det3 p q r (x a - x v) (x b - x v) (x c - x v)
  rw [hP.zero (i := a) (j := v) (by simp) (by simp), hP.zero (i := b) (j := v) (by simp) (by simp),
    hQ.zero (i := b) (j := v) (by simp) (by simp), hQ.zero (i := c) (j := v) (by simp) (by simp),
    hR.zero (i := c) (j := v) (by simp) (by simp), hR.zero (i := a) (j := v) (by simp) (by simp)] at g
  have h1 := hP.pos (i := c) (j := v) (by simp) (by simp [hca, hbc.symm, hv.2.2]) (hR c (by simp)).1
  have h2 := hQ.pos (i := a) (j := v) (by simp) (by simp [hab, hca.symm, hv.1]) (hP a (by simp)).1
  have h3 := hR.pos (i := b) (j := v) (by simp) (by simp [hab.symm, hbc, hv.2.1]) (hP b (by simp)).1
  have := mul_pos (mul_pos h1 h2) h3
  change 0 < _ * det3 (x a - x v) (x b - x v) (x c - x v)
  rw [g]
  linarith

/-- The face `abp`, read in this order, turns counterclockwise as seen from the inside. -/
def IsPositive (n : ℕ) (x : ℕ → ℝ³) (a b p : ℕ) : Prop :=
  ∀ l < n, l ≠ a → l ≠ b → l ≠ p → 0 < det4 (x a) (x b) (x p) (x l)

/-- One vertex off the face decides its orientation. -/
theorem isPositive_of_one {a b p l : ℕ} (h : IsFaceNormal n x {a, b, p} ν) (hl : l < n) (la : l ≠ a)
    (lb : l ≠ b) (lp : l ≠ p) (hpos : 0 < det4 (x a) (x b) (x p) (x l)) : IsPositive n x a b p := by
  intro m hm ma mb mp
  have c := congrArg (fun v => ⟪ν, v⟫) (cramer (x b - x a) (x p - x a) (x l - x a) (x m - x a))
  simp only [inner_add_right, real_inner_smul_right, h.zero (i := b) (j := a) (by simp) (by simp),
    h.zero (i := p) (j := a) (by simp) (by simp), mul_zero, zero_add] at c
  have h1 := h.pos (i := l) (j := a) (by simp) (by simp [la, lb, lp]) hl
  have h2 := h.pos (i := m) (j := a) (by simp) (by simp [ma, mb, mp]) hm
  exact pos_of_mul_pos_left (c ▸ mul_pos hpos h2) h1.le

theorem det4_swap12 (a b c d : ℝ³) : det4 b a c d = -det4 a b c d := by
  change det3 _ _ _ = -det3 _ _ _
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem det4_swap23 (a b c d : ℝ³) : det4 a c b d = -det4 a b c d := by
  change det3 _ _ _ = -det3 _ _ _
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem det4_swap34 (a b c d : ℝ³) : det4 a b d c = -det4 a b c d := by
  change det3 _ _ _ = -det3 _ _ _
  simp only [det3_expand, PiLp.sub_apply]; ring

/-! ### The induction along the chain -/

/-- The state of the induction at the inner triangle `abc` of `T k` and `T (k + 1)`. The left faces at its edges
have the third corners `p`, `q`, `r`, and they are oriented coherently. The determinant of the normals of
three faces at `ab`, `bc`, `ca` is nonnegative for all choices of left and right faces. -/
structure LeftState (n : ℕ) (x : ℕ → ℝ³) (N : Finset ℕ → ℝ³) (T : ℕ → Finset ℕ)
    (k a b c p q r : ℕ) : Prop where
  tet : T (k + 1) = {a, b, c, k + 4}
  ne : a ≠ b ∧ b ≠ c ∧ c ≠ a
  lt : a < k + 4 ∧ b < k + 4 ∧ c < k + 4
  lt' : p < k + 4 ∧ q < k + 4 ∧ r < k + 4
  hp : p ≠ a ∧ p ≠ b
  hq : q ≠ b ∧ q ≠ c
  hr : r ≠ c ∧ r ≠ a
  fp : IsFaceNormal n x {a, b, p} (N {a, b, p})
  fq : IsFaceNormal n x {b, c, q} (N {b, c, q})
  fr : IsFaceNormal n x {c, a, r} (N {c, a, r})
  op : IsPositive n x a b p
  oq : IsPositive n x b c q
  or : IsPositive n x c a r
  nonneg : ∀ p' q' r', k + 4 ≤ p' → k + 4 ≤ q' → k + 4 ≤ r' →
    IsFaceNormal n x {a, b, p'} (N {a, b, p'}) → IsFaceNormal n x {b, c, q'} (N {b, c, q'}) →
    IsFaceNormal n x {c, a, r'} (N {c, a, r'}) → ∀ i j l : Bool,
    0 ≤ det3 (N {a, b, bif i then p' else p}) (N {b, c, bif j then q' else q})
      (N {c, a, bif l then r' else r})

variable {T : ℕ → Finset ℕ} {k a b c p q r : ℕ}

/-- The state is symmetric in the three edges. -/
theorem LeftState.rotate (S : LeftState n x N T k a b c p q r) : LeftState n x N T k b c a q r p where
  tet := by rw [S.tet]; ext; simp only [mem_insert, mem_singleton]; tauto
  ne := ⟨S.ne.2.1, S.ne.2.2, S.ne.1⟩
  lt := ⟨S.lt.2.1, S.lt.2.2, S.lt.1⟩
  lt' := ⟨S.lt'.2.1, S.lt'.2.2, S.lt'.1⟩
  hp := S.hq
  hq := S.hr
  hr := S.hp
  fp := S.fq
  fq := S.fr
  fr := S.fp
  op := S.oq
  oq := S.or
  or := S.op
  nonneg p' q' r' h1 h2 h3 f1 f2 f3 i j l := by
    rw [← det3_cyclic]; exact S.nonneg r' p' q' h3 h1 h2 f3 f1 f2 l i j

/-- The next inner triangle, when `a` is dropped: The new vertex `k + 4` takes its place. -/
theorem LeftState.step (hno : ¬ HasTriangularShadow ((range n).image x))
    (S : LeftState n x N T k a b c p q r) (hT : T (k + 1 + 1) = insert (k + 1 + 4) ((T (k + 1)).erase a))
    (f1 : IsFaceNormal n x {a, b, k + 4} (N {a, b, k + 4}))
    (f2 : IsFaceNormal n x {c, a, k + 4} (N {c, a, k + 4})) :
    LeftState n x N T (k + 1) (k + 4) b c a q a := by
  obtain ⟨hab, hbc, hca⟩ := S.ne
  obtain ⟨la, lb, lc⟩ := S.lt
  obtain ⟨lp, lq, lr⟩ := S.lt'
  have hd : k + 4 < n := (f1 (k + 4) (by simp)).1
  have e1 : ({k + 4, b, a} : Finset ℕ) = {a, b, k + 4} := by
    ext; simp only [mem_insert, mem_singleton]; clear * -; tauto
  have e2 : ({c, k + 4, a} : Finset ℕ) = {c, a, k + 4} := by
    ext; simp only [mem_insert, mem_singleton]; clear * -; tauto
  have g1 : IsFaceNormal n x {k + 4, b, a} (N {k + 4, b, a}) := by rw [e1]; exact f1
  have g2 : IsFaceNormal n x {c, k + 4, a} (N {c, k + 4, a}) := by rw [e2]; exact f2
  refine ⟨?_, ⟨by omega, hbc, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, hab⟩, S.hq, ⟨hca.symm, by omega⟩, g1, S.fq, g2, ?_, S.oq, ?_, ?_⟩
  · rw [hT, S.tet]; ext i; simp only [mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro (h | ⟨h, h'⟩) <;> tauto
    · rintro (h | h | h | h)
      · exact Or.inr ⟨by omega, by tauto⟩
      · exact Or.inr ⟨by omega, by tauto⟩
      · exact Or.inr ⟨by omega, by tauto⟩
      · exact Or.inl h
  · refine isPositive_of_one g1 (l := p) (by omega) (by omega) S.hp.2 S.hp.1 ?_
    have := S.op (k + 4) hd (by omega) (by omega) (by omega)
    rw [det4_swap12, det4_swap23, det4_swap12, det4_swap34]
    simpa using this
  · refine isPositive_of_one g2 (l := r) (by omega) S.hr.1 (by omega) S.hr.2 ?_
    have := S.or (k + 4) hd (by omega) (by omega) (by omega)
    rw [det4_swap23, det4_swap34]
    simpa using this
  · intro p' q' r' h1 h2 h3 F1 F2 F3
    have g := S.nonneg (k + 4) q' (k + 4) le_rfl (by omega) le_rfl f1 F2 f2
    have hK : ∀ j, IsFaceNormal n x {b, c, bif j then q' else q} (N {b, c, bif j then q' else q}) := by
      rintro (_ | _)
      · exact S.fq
      · exact F2
    obtain ⟨j, hj⟩ := exists_ne_zero (K := fun j => bif j then q' else q) hab hbc hca
      ⟨by omega, by omega, by omega⟩ hK (by simp; omega)
      (by rintro (_ | _)
          · exact S.hq
          · simp; omega) f1 f2 S.fp (by omega)
    have pos := lt_of_le_of_ne (g true j true) (by simpa using hj.symm)
    refine nonneg_corners hno (P := fun j => bif j then p' else a) (Q := fun j => bif j then q' else q)
      (R := fun j => bif j then r' else a) (by omega) hbc (by omega) ?_ (by simp; omega) hK
      (by simp; omega) ?_ (by simp; omega) (i := false) (j := j) (l := false) ?_
    · rintro (_ | _)
      · exact g1
      · exact F1
    · rintro (_ | _)
      · exact g2
      · exact F3
    · simpa [e1, e2] using pos

/-- At the end of the chain the three right faces meet in the last vertex. This is impossible. -/
theorem LeftState.finish (S : LeftState n x N T k a b c p q r)
    (f1 : IsFaceNormal n x {a, b, k + 4} (N {a, b, k + 4}))
    (f2 : IsFaceNormal n x {b, c, k + 4} (N {b, c, k + 4}))
    (f3 : IsFaceNormal n x {c, a, k + 4} (N {c, a, k + 4})) : False := by
  obtain ⟨hab, hbc, hca⟩ := S.ne
  obtain ⟨la, lb, lc⟩ := S.lt
  obtain ⟨lp, lq, lr⟩ := S.lt'
  have hd : k + 4 < n := (f1 (k + 4) (by simp)).1
  have g := S.nonneg _ _ _ le_rfl le_rfl le_rfl f1 f2 f3 true true true
  have v := vertex_sign hab hbc hca ⟨by omega, by omega, by omega⟩ f1 f2 f3
  have o := S.op (k + 4) hd (by omega) (by omega) (by omega)
  have o' : IsPositive n x b a (k + 4) := by
    refine isPositive_of_one (ν := N {a, b, k + 4}) (l := p) ?_ (S.fp p (by simp)).1 S.hp.2 S.hp.1
      (by omega) ?_
    · rwa [show ({b, a, k + 4} : Finset ℕ) = {a, b, k + 4} by
        ext; simp only [mem_insert, mem_singleton]; clear * -; tauto]
    · rw [det4_swap12, det4_swap34]; simpa using o
  have o2 := o' c (f3 c (by simp)).1 hbc.symm hca (by omega)
  have o3 : det4 (x (k + 4)) (x a) (x b) (x c) < 0 := by
    rw [det4_swap12, det4_swap23, det4_swap12]; linarith
  have := neg_of_mul_pos_left v o3.le
  simp only [Bool.cond_true] at g
  linarith

/-- The start of the chain: The left faces of the first inner triangle meet in the dropped vertex `z`. -/
theorem leftState_zero (hno : ¬ HasTriangularShadow ((range n).image x)) {z : ℕ}
    (hT : T 1 = {a, b, c, 4}) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hz : a ≠ z ∧ b ≠ z ∧ c ≠ z)
    (l4 : a < 4 ∧ b < 4 ∧ c < 4 ∧ z < 4) (f1 : IsFaceNormal n x {a, b, z} (N {a, b, z}))
    (f2 : IsFaceNormal n x {b, c, z} (N {b, c, z})) (f3 : IsFaceNormal n x {c, a, z} (N {c, a, z}))
    (hpos : 0 < det4 (x z) (x a) (x b) (x c)) : LeftState n x N T 0 a b c z z z := by
  have v := pos_of_mul_pos_left (vertex_sign hab hbc hca hz f1 f2 f3) hpos.le
  refine ⟨hT, ⟨hab, hbc, hca⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨hz.1.symm, hz.2.1.symm⟩, ⟨hz.2.1.symm, hz.2.2.symm⟩, ⟨hz.2.2.symm, hz.1.symm⟩, f1, f2, f3,
    ?_, ?_, ?_, ?_⟩
  · refine isPositive_of_one f1 (l := c) (f2 c (by simp)).1 hca hbc.symm hz.2.2 ?_
    rw [det4_swap23, det4_swap12]; simpa using hpos
  · refine isPositive_of_one f2 (l := a) (f1 a (by simp)).1 hab hca.symm hz.1 ?_
    rw [det4_swap23, det4_swap12, det4_swap34, det4_swap23]; simpa using hpos
  · refine isPositive_of_one f3 (l := b) (f1 b (by simp)).1 hbc hab.symm hz.2.1 ?_
    rw [det4_swap23, det4_swap12, det4_swap23, det4_swap34]; simpa using hpos
  · intro p' q' r' h1 h2 h3 F1 F2 F3
    refine nonneg_corners hno (P := fun j => bif j then p' else z) (Q := fun j => bif j then q' else z)
      (R := fun j => bif j then r' else z) hab hbc hca ?_ (by simp; omega) ?_ (by simp; omega) ?_
      (by simp; omega) (i := false) (j := false) (l := false) v
    · rintro (_ | _)
      · exact f1
      · exact F1
    · rintro (_ | _)
      · exact f2
      · exact F2
    · rintro (_ | _)
      · exact f3
      · exact F3

end

/-! ### The combinatorics of the chain -/

section
variable {n : ℕ} {x : ℕ → ℝ³} {T : ℕ → Finset ℕ}

/-- The corners of `T k` are among the first `k + 4` vertices. -/
theorem _root_.MinimalityExtra.IsTetrahedronChain.lt (h : IsTetrahedronChain n x T) :
    ∀ k, k + 4 ≤ n → ∀ i ∈ T k, i < k + 4 := by
  intro k
  induction k with
  | zero => intro _ i hi; rw [h.2.1] at hi; simp at hi; omega
  | succ k ih =>
    intro hk i hi
    obtain ⟨d, -, -, e⟩ := h.2.2.1 k (by omega)
    rw [e, mem_insert, mem_erase] at hi
    rcases hi with rfl | ⟨-, hi⟩
    · omega
    · have := ih (by omega) i hi; omega

/-- A dropped vertex does not come back. -/
theorem _root_.MinimalityExtra.IsTetrahedronChain.gone (h : IsTetrahedronChain n x T) {j e : ℕ} (hj : j + 4 < n) (he : e ∈ T j)
    (he' : e ∉ T (j + 1)) : ∀ i, j < i → i + 4 ≤ n → e ∉ T i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => he'
  | succ i hi ih =>
    intro hn hc
    obtain ⟨d, -, -, e'⟩ := h.2.2.1 i (by omega)
    rw [e', mem_insert, mem_erase] at hc
    have := h.lt j (by omega) e he
    rcases hc with rfl | ⟨-, hc⟩
    · omega
    · exact ih (by omega) hc

/-- A triangle of `T j` is a face of the solid if it contains the newest vertex of `T j` (or `j = 0`) and
a vertex that is dropped next (or `T j` is the last tetrahedron). -/
theorem _root_.MinimalityExtra.IsTetrahedronChain.exists_normal (h : IsTetrahedronChain n x T) {j : ℕ} {t : Finset ℕ}
    (hj : j + 4 ≤ n) (hc : t.card = 3) (ht : t ⊆ T j) (h0 : j = 0 ∨ j + 3 ∈ t)
    (h1 : j + 4 = n ∨ ∃ e ∈ t, e ∉ T (j + 1)) : ∃ ν, IsFaceNormal n x t ν := by
  refine exists_isFaceNormal (fun i hi => (h.lt j hj i (ht hi)).trans_le hj)
    (h.2.2.2 t hc ⟨j, ⟨hj, ht⟩, ?_⟩)
  rintro i ⟨hi, hti⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases h0 with h0 | h0
    · omega
    · have := h.lt i hi _ (hti h0); omega
  · exact hij
  · rcases h1 with h1 | ⟨e, he, he'⟩
    · omega
    · exact absurd (hti he) (h.gone (by omega) (ht he) he' i hij hi)

end

private theorem card3 {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({a, b, c} : Finset ℕ).card = 3 :=
  card_eq_three.2 ⟨a, b, c, hab, hca.symm, hbc, rfl⟩

/-- A tetrahedron has a triangular shadow: Look from a vertex to the center of the opposite face. -/
theorem hasTriangularShadow_tetrahedron {x : ℕ → ℝ³} (h : det4 (x 3) (x 0) (x 1) (x 2) ≠ 0) :
    HasTriangularShadow ((range 4).image x) := by
  have hm : ∀ {a}, a < 4 → x a ∈ (range 4).image x := fun h => mem_image_of_mem x (mem_range.2 h)
  refine hasTriangularShadow_of_weights (a := x 0) (b := x 1) (c := x 2)
    (u := x 3 - (1 / 3 : ℝ) • (x 0 + x 1 + x 2)) (hm (by omega)) (hm (by omega)) (hm (by omega)) ?_ ?_
  · intro h0
    apply h
    change det3 _ _ _ = 0
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination -h0
  · intro v hv v0 v1 v2
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    have hi := mem_range.1 hi
    have : i = 3 := by
      interval_cases i
      · exact absurd rfl v0
      · exact absurd rfl v1
      · exact absurd rfl v2
      · rfl
    subst this
    exact ⟨-1, 1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩

theorem _root_.MinimalityExtra.tetrahedronChainHasTriangularShadow : MinimalityExtra.TetrahedronChainHasTriangularShadow := by
  classical
  intro n x T h
  by_contra hno
  let N : Finset ℕ → ℝ³ := fun t => if h : ∃ ν, IsFaceNormal n x t ν then h.choose else 0
  have hN : ∀ {t}, (∃ ν, IsFaceNormal n x t ν) → IsFaceNormal n x t (N t) := fun {t} ht => by
    simp only [N, dite_eq_left ht]; exact ht.choose_spec
  -- the first tetrahedron
  have start : ∀ {a b c z : ℕ}, T 0 = {a, b, c, z} → a ≠ b → b ≠ c → c ≠ a → (a ≠ z ∧ b ≠ z ∧ c ≠ z) →
      (0 + 4 = n ∨ z ∉ T (0 + 1)) → IsFaceNormal n x {a, b, z} (N {a, b, z}) ∧
        IsFaceNormal n x {b, c, z} (N {b, c, z}) ∧ IsFaceNormal n x {c, a, z} (N {c, a, z}) := by
    intro a b c z e hab hbc hca hz hl
    have hl' : ∀ {s : Finset ℕ}, z ∈ s → (0 + 4 = n ∨ ∃ e ∈ s, e ∉ T (0 + 1)) := fun hs =>
      hl.imp_right fun hl => ⟨z, hs, hl⟩
    refine ⟨hN (h.exists_normal h.1 (card3 hab hz.2.1 hz.1.symm) ?_ (Or.inl rfl) (hl' (by simp))),
      hN (h.exists_normal h.1 (card3 hbc hz.2.2 hz.2.1.symm) ?_ (Or.inl rfl) (hl' (by simp))),
      hN (h.exists_normal h.1 (card3 hca hz.1 hz.2.2.symm) ?_ (Or.inl rfl) (hl' (by simp)))⟩ <;>
    · rw [e]; intro i; simp only [mem_insert, mem_singleton]; clear * - hz hl; tauto
  obtain hn4 | hn5 := h.1.eq_or_lt
  · obtain ⟨f1, f2, f3⟩ := start h.2.1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have v := vertex_sign (by omega) (by omega) (by omega) (by omega) f1 f2 f3
    subst hn4
    exact hno (hasTriangularShadow_tetrahedron (right_ne_zero_of_mul v.ne'))
  -- the state at each inner triangle
  have key : ∀ k, k + 5 ≤ n → ∃ a b c p q r, LeftState n x N T k a b c p q r := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨z, hz, hz3, e⟩ := h.2.2.1 0 (by omega)
      obtain ⟨a, b, c, hab, hbc, hca, hza, l4, e0, e1⟩ : ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
          (a ≠ z ∧ b ≠ z ∧ c ≠ z) ∧ (a < 4 ∧ b < 4 ∧ c < 4 ∧ z < 4) ∧ T 0 = {a, b, c, z} ∧
          T 1 = {a, b, c, 4} := by
        rw [h.2.1] at hz e ⊢
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨1, 2, 3, by omega, by omega, by omega, by omega, by omega, by decide, e.trans (by decide)⟩
        · exact ⟨0, 2, 3, by omega, by omega, by omega, by omega, by omega, by decide, e.trans (by decide)⟩
        · exact ⟨0, 1, 3, by omega, by omega, by omega, by omega, by omega, by decide, e.trans (by decide)⟩
        · exact absurd rfl hz3
      have hz1 : z ∉ T (0 + 1) := by rw [e1]; simp; omega
      obtain ⟨f1, f2, f3⟩ := start e0 hab hbc hca hza (Or.inr hz1)
      have v := vertex_sign hab hbc hca hza f1 f2 f3
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul v.ne') with hneg | hpos
      · have e0' : T 0 = {b, a, c, z} := by rw [e0, Finset.insert_comm]
        obtain ⟨f1, f2, f3⟩ := start e0' hab.symm hca.symm hbc.symm ⟨hza.2.1, hza.1, hza.2.2⟩ (Or.inr hz1)
        exact ⟨_, _, _, _, _, _, leftState_zero hno (by rw [e1, Finset.insert_comm]) hab.symm hca.symm
          hbc.symm ⟨hza.2.1, hza.1, hza.2.2⟩ (by omega) f1 f2 f3 (by rw [det4_swap23]; linarith)⟩
      · exact ⟨_, _, _, _, _, _, leftState_zero hno e1 hab hbc hca hza l4 f1 f2 f3 hpos⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b, c, p, q, r, S⟩ := ih (by omega)
      obtain ⟨e, he, he', eT⟩ := h.2.2.1 (k + 1) (by omega)
      have go : ∀ {a b c p q r}, LeftState n x N T k a b c p q r → e = a →
          ∃ a b c p q r, LeftState n x N T (k + 1) a b c p q r := by
        rintro a b c p q r S rfl
        have l := S.lt
        have hne := S.ne
        have hg : e ∉ T (k + 1 + 1) := by rw [eT]; simp; omega
        refine ⟨_, _, _, _, _, _, S.step hno eT
          (hN (h.exists_normal (j := k + 1) (by omega) (card3 hne.1 (by omega) (by omega)) ?_
            (Or.inr (by simp)) (Or.inr ⟨e, by simp, hg⟩)))
          (hN (h.exists_normal (j := k + 1) (by omega) (card3 hne.2.2 (by omega) (by omega)) ?_
            (Or.inr (by simp)) (Or.inr ⟨e, by simp, hg⟩)))⟩ <;>
        · rw [S.tet]; intro i; simp only [mem_insert, mem_singleton]; clear * - ih l hne; tauto
      rw [S.tet] at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with he | he | he | he
      · exact go S he
      · exact go S.rotate he
      · exact go S.rotate.rotate he
      · omega
  -- the last inner triangle
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  obtain ⟨a, b, c, p, q, r, S⟩ := key k le_rfl
  have l := S.lt
  have hne := S.ne
  refine S.finish
    (hN (h.exists_normal (j := k + 1) (by omega) (card3 hne.1 (by omega) (by omega)) ?_
      (Or.inr (by simp)) (Or.inl (by omega))))
    (hN (h.exists_normal (j := k + 1) (by omega) (card3 hne.2.1 (by omega) (by omega)) ?_
      (Or.inr (by simp)) (Or.inl (by omega))))
    (hN (h.exists_normal (j := k + 1) (by omega) (card3 hne.2.2 (by omega) (by omega)) ?_
      (Or.inr (by simp)) (Or.inl (by omega)))) <;>
  · rw [S.tet]; intro i; simp only [mem_insert, mem_singleton]; clear * - l hne; tauto

theorem _root_.MinimalityExtra.tetrahedronChainIsLocallyRupert : MinimalityExtra.TetrahedronChainIsLocallyRupert := fun n x T h =>
  MinimalityExtra.triangularShadowIsLocallyRupert _ (MinimalityExtra.tetrahedronChainHasTriangularShadow n x T h)

/-! ### Chains with any number of vertices exist -/

/-- The parameters of the example: `0`, then `n`, then `1, 2, 3, …`. -/
def curveParam (n i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then n else (i : ℝ) - 1

/-- `s ↦ (s, s², s³)` turns a cubic polynomial into an affine function on space. -/
theorem exists_affine_cubic (a b c σ : ℝ) : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ s : ℝ,
    φ !₂[s, s ^ 2, s ^ 3] = σ * ((s - a) * (s - b) * (s - c)) := by
  let L : ℝ³ →ₗ[ℝ] ℝ := (σ * (a * b + b * c + c * a)) • (EuclideanSpace.proj 0).toLinearMap +
    (-σ * (a + b + c)) • (EuclideanSpace.proj 1).toLinearMap + σ • (EuclideanSpace.proj 2).toLinearMap
  refine ⟨L.toAffineMap + AffineMap.const ℝ ℝ³ (-σ * (a * b * c)), fun s => ?_⟩
  simp [L]; ring

theorem _root_.MinimalityExtra.tetrahedronChainsExist : MinimalityExtra.TetrahedronChainsExist := by
  intro n hn
  refine ⟨fun i => !₂[curveParam n i, curveParam n i ^ 2, curveParam n i ^ 3], hn, rfl, ?_, ?_⟩
  · intro k _
    refine ⟨k + 2, by simp, by omega, ?_⟩
    ext i; simp only [mem_insert, mem_singleton, mem_erase]; omega
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  -- a cubic with the right zeros and signs gives a face
  have face : ∀ (t : Finset ℕ) (a b c σ : ℝ), (∀ i < n,
      (i ∈ t → σ * ((curveParam n i - a) * (curveParam n i - b) * (curveParam n i - c)) = 0) ∧
      (i ∉ t → σ * ((curveParam n i - a) * (curveParam n i - b) * (curveParam n i - c)) < 0)) →
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i < n,
        (i ∈ t → φ !₂[curveParam n i, curveParam n i ^ 2, curveParam n i ^ 3] = 0) ∧
        (i ∉ t → φ !₂[curveParam n i, curveParam n i ^ 2, curveParam n i ^ 3] < 0) := by
    intro t a b c σ h
    obtain ⟨φ, hφ⟩ := exists_affine_cubic a b c σ
    exact ⟨φ, fun i hi => by rw [hφ]; exact h i hi⟩
  have p0 : curveParam n 0 = 0 := rfl
  have p1 : curveParam n 1 = n := rfl
  have p2 : ∀ i, curveParam n (i + 2) = i + 1 := fun i => by simp [curveParam]; ring
  -- two consecutive numbers are not separated by an integer
  have cons : ∀ i j : ℕ, i ≠ j → i ≠ j + 1 → 0 < ((i : ℝ) + 1 - (j + 1)) * ((i : ℝ) + 1 - (j + 2)) := by
    intro i j h1 h2
    rcases lt_or_gt_of_ne h1 with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith only [this]
    · have : (j : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : j + 2 ≤ i)
      nlinarith only [this]
  intro t hc ⟨k, ⟨hk, ht⟩, huniq⟩
  have hkn : (k : ℝ) + 4 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  -- which triangle is it?
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ ({0, 1, k + 2, k + 3} : Finset ℕ), t = ({0, 1, k + 2, k + 3} : Finset ℕ).erase d := by
    have h4 : ({0, 1, k + 2, k + 3} : Finset ℕ).card = 4 := by
      rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_pair (by omega)]
    obtain ⟨d, hd⟩ := card_eq_one.1 (show (({0, 1, k + 2, k + 3} : Finset ℕ) \ t).card = 1 by
      rw [card_sdiff_of_subset ht, h4, hc])
    have hd' : d ∈ ({0, 1, k + 2, k + 3} : Finset ℕ) \ t := by rw [hd]; simp
    refine ⟨d, (mem_sdiff.1 hd').1, ?_⟩
    rw [erase_eq, ← hd, Finset.sdiff_sdiff_eq_self ht]
  simp only [mem_insert, mem_singleton] at hd
  have mem : ∀ i, i ∈ ({0, 1, k + 2, k + 3} : Finset ℕ).erase d ↔
      i ≠ d ∧ (i = 0 ∨ i = 1 ∨ i = k + 2 ∨ i = k + 3) := fun i => by simp
  rcases hd with rfl | rfl | rfl | rfl
  · -- the face `1 (k+2) (k+3)`
    refine face _ n (k + 1) (k + 2) 1 fun i hi => ?_
    rw [mem]
    rcases i with _ | _ | i
    · rw [p0]; refine ⟨by simp, fun _ => ?_⟩
      have := mul_pos (by linarith : (0 : ℝ) < k + 1) (by linarith : (0 : ℝ) < k + 2)
      nlinarith only [hN, this]
    · rw [zero_add, p1]; exact ⟨fun _ => by ring, by simp⟩
    · rw [p2]
      have hin : (i : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : i + 3 ≤ n)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl | rfl : i = k ∨ i = k + 1 := by omega
        · ring
        · push_cast; ring
      · have := cons i k (by omega) (by omega)
        nlinarith only [hin, this]
  · -- the face `0 (k+2) (k+3)`
    refine face _ 0 (k + 1) (k + 2) (-1) fun i hi => ?_
    rw [mem]
    rcases i with _ | _ | i
    · rw [p0]; exact ⟨fun _ => by ring, by simp⟩
    · rw [zero_add, p1]; refine ⟨by simp, fun _ => ?_⟩
      have := mul_pos (by linarith : (0 : ℝ) < n - (k + 1)) (by linarith : (0 : ℝ) < n - (k + 2))
      nlinarith only [hN, this]
    · rw [p2]
      have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl | rfl : i = k ∨ i = k + 1 := by omega
        · ring
        · push_cast; ring
      · have := cons i k (by omega) (by omega)
        nlinarith only [this]
  · -- `0 1 (k+3)`: this is the last tetrahedron
    have hkl : k + 4 = n := by
      by_contra hne
      have := huniq (k + 1) ⟨by omega, fun i hi => by
        rw [mem] at hi; simp only [mem_insert, mem_singleton]; omega⟩
      omega
    have hkl' : (k : ℝ) + 4 = n := by exact_mod_cast hkl
    refine face _ 0 n (k + 2) (-1) fun i hi => ?_
    rw [mem]
    rcases i with _ | _ | i
    · rw [p0]; exact ⟨fun _ => by ring, by simp⟩
    · rw [zero_add, p1]; exact ⟨fun _ => by ring, by simp⟩
    · rw [p2]
      have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl : i = k + 1 := by omega
        push_cast; ring
      · have hik : (i : ℝ) ≤ k := by exact_mod_cast (by omega : i ≤ k)
        have := mul_pos (by linarith : (0 : ℝ) < n - (i + 1)) (by linarith : (0 : ℝ) < k + 2 - (i + 1))
        nlinarith only [this]
  · -- `0 1 (k+2)`: this is the first tetrahedron
    have hk1 : k = 0 := by
      by_contra hne
      have := huniq (k - 1) ⟨by omega, fun i hi => by
        rw [mem] at hi; simp only [mem_insert, mem_singleton]; omega⟩
      omega
    subst hk1
    refine face _ 0 n 1 1 fun i hi => ?_
    rw [mem]
    rcases i with _ | _ | i
    · rw [p0]; exact ⟨fun _ => by ring, by simp⟩
    · rw [zero_add, p1]; exact ⟨fun _ => by ring, by simp⟩
    · rw [p2]
      have hin : (i : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : i + 3 ≤ n)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain rfl : i = 0 := by omega
        simp
      · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
        have := mul_pos (by linarith : (0 : ℝ) < n - (i + 1)) (by linarith : (0 : ℝ) < i)
        nlinarith only [hin, hi1, this]

end Minimality.TriangularShadow

end
