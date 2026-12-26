module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SymmetricOpening

/-!
# The Septoperts need their symmetry

Move one vertex of the Septopert (or of Septopert Classic) by a small amount.  The solid becomes Rupert,
unless the vertex is the apex and stays on the axis, so that the symmetry is kept.

The solids have integer coordinates and the symmetries permute the coordinates.  By
`SymOpen.exists_radius_of_openings` it is enough to give, for every direction `δ` of the moving vertex, a
symmetry, a view and a first-order motion that opens the solid.  A `Pose` is a symmetry and a view, with
the triangles of outer vertices that catch the inner ones; `Good` is the test in integers.

* Vertex 6 (on the axis): the mirror that swaps the coordinates 0 and 1 and one view serve all `δ` with
  `δ 0 > δ 1`, and the 3-fold rotation gives `δ 1 > δ 2` and `δ 2 > δ 0`.  One of the three holds unless
  `δ` is on the axis.
* Vertices 0 and 3 (on the mirror that swaps the coordinates 1 and 2): the mirror and two views serve
  `δ 1 ≠ δ 2`.  The rest is the plane `(a, b, b)`; it is covered by three or four sectors, and in each
  sector one pose serves both ends, hence all directions in between (`Opening.combo`).
* The other vertices follow by the 3-fold rotation.
-/

@[expose] public section

namespace SymReq
open Minimality SymOpen
open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ## Integer test for an opening -/

/-- An integer vector as a point of space. -/
def toR (v : Fin 3 → ℤ) : ℝ³ := !₂[(v 0 : ℝ), (v 1 : ℝ), (v 2 : ℝ)]

/-- The linear map that permutes the coordinates, `(G v) k = v (π k)`. -/
def permMat (π : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l => if l = π k then 1 else 0

theorem permMat_apply (π : Fin 3 → Fin 3) (v : ℝ³) (k : Fin 3) :
    (permMat π).toEuclideanLin v k = v (π k) := by
  simp [permMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem permMat_orth {π : Fin 3 → Fin 3} (h : Function.Injective π) :
    permMat π ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext k l
  simp [permMat, Matrix.mul_apply, Matrix.one_apply, h.eq_iff, eq_comm]

/-- The triple product `(a × b) · c`. -/
def idet (a b c : Fin 3 → ℤ) : ℤ :=
  (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2

/-- The cross product. -/
def icross (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem det3_toR (a b c : Fin 3 → ℤ) : Minimality.det3 (toR a) (toR b) (toR c) = idet a b c := by
  simp [Minimality.det3, Minimality.cross, toR, idet, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem toR_sub (a b : Fin 3 → ℤ) : toR a - toR b = toR (a - b) := by
  ext k; fin_cases k <;> simp [toR]

theorem toR_apply (a : Fin 3 → ℤ) (k : Fin 3) : toR a k = a k := by
  fin_cases k <;> simp [toR]

/-- A symmetry (the permutation `π` of the coordinates, `σ` of the vertices), a view `w`, and for every
outer vertex `c` a triangle `T c` of outer vertices around the points next to `c`. -/
structure Pose where
  π : Fin 3 → Fin 3
  σ : Fin 7 → Fin 7
  w : Fin 3 → ℤ
  T : Fin 7 → Fin 3 → Fin 7

/-- Vertex `i` moves by `δ`, the others stay. -/
def imove (i : Fin 7) (δ : Fin 3 → ℤ) (j : Fin 7) : Fin 3 → ℤ := if j = i then δ else 0

/-- `openVel` in integers. -/
def ivel (X : Fin 7 → Fin 3 → ℤ) (P : Pose) (i : Fin 7) (δ ω τ : Fin 3 → ℤ) (j : Fin 7) : Fin 3 → ℤ :=
  fun k => imove i δ j (P.π k) + icross ω (X (P.σ j)) k + τ k - imove i δ (P.σ j) k

/-- `LeftOf` in integers. -/
def ILeftOf (X : Fin 7 → Fin 3 → ℤ) (w v : Fin 3 → ℤ) (c a b : Fin 7) : Prop :=
  0 < idet (X b - X a) (X c - X a) w ∨ ((c = a ∨ c = b) ∧ 0 < idet (X b - X a) v w)

/-- The pose has the symmetry of `X`. -/
def Pose.Fits (X : Fin 7 → Fin 3 → ℤ) (P : Pose) : Prop :=
  P.w ≠ 0 ∧ (∀ k l, P.π k = P.π l → k = l) ∧ ∀ j k, X j (P.π k) = X (P.σ j) k

/-- The motion `(ω, τ)` opens `X` at the pose `P` when vertex `i` moves by `δ`. -/
def Good (X : Fin 7 → Fin 3 → ℤ) (P : Pose) (i : Fin 7) (δ ω τ : Fin 3 → ℤ) : Prop :=
  ∀ j, 0 < idet (X (P.T (P.σ j) 1) - X (P.T (P.σ j) 0)) (X (P.T (P.σ j) 2) - X (P.T (P.σ j) 0)) P.w ∧
    ILeftOf X P.w (ivel X P i δ ω τ j) (P.σ j) (P.T (P.σ j) 0) (P.T (P.σ j) 1) ∧
    ILeftOf X P.w (ivel X P i δ ω τ j) (P.σ j) (P.T (P.σ j) 1) (P.T (P.σ j) 2) ∧
    ILeftOf X P.w (ivel X P i δ ω τ j) (P.σ j) (P.T (P.σ j) 2) (P.T (P.σ j) 0)

instance (X P) : Decidable (Pose.Fits X P) := by unfold Pose.Fits; infer_instance
instance (X P i δ ω τ) : Decidable (Good X P i δ ω τ) := by unfold Good ILeftOf; infer_instance

/-- The points with integer coordinates `X`. -/
def pts (X : Fin 7 → Fin 3 → ℤ) : Fin 7 → ℝ³ := fun j => toR (X j)

theorem single_toR (i : Fin 7) (δ : Fin 3 → ℤ) (j : Fin 7) :
    (Pi.single i (toR δ) : Fin 7 → ℝ³) j = toR (imove i δ j) := by
  by_cases h : j = i
  · subst h; simp [imove]
  · ext k; fin_cases k <;> simp [imove, h, toR]

theorem openVel_toR (X : Fin 7 → Fin 3 → ℤ) (P : Pose) (i : Fin 7) (δ ω τ : Fin 3 → ℤ) (j : Fin 7) :
    openVel (permMat P.π) P.σ (pts X) (Pi.single i (toR δ)) (toR ω) (toR τ) j =
      toR (ivel X P i δ ω τ j) := by
  ext k
  rw [openVel, single_toR, single_toR, toR_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply,
    permMat_apply, toR_apply, toR_apply, toR_apply]
  have : Minimality.cross (toR ω) (pts X (P.σ j)) k = icross ω (X (P.σ j)) k := by
    fin_cases k <;> simp [Minimality.cross, icross, pts, toR]
  rw [this, ivel]
  push_cast
  rfl

theorem ILeftOf.leftOf {X : Fin 7 → Fin 3 → ℤ} {w v : Fin 3 → ℤ} {c a b : Fin 7}
    (h : ILeftOf X w v c a b) : LeftOf (pts X) (toR w) (toR v) c a b := by
  unfold LeftOf pts
  rw [toR_sub, toR_sub, det3_toR, det3_toR]
  exact_mod_cast h

theorem Good.opening {X : Fin 7 → Fin 3 → ℤ} {P : Pose} {i : Fin 7} {δ ω τ : Fin 3 → ℤ}
    (h : Good X P i δ ω τ) :
    Opening (permMat P.π) P.σ (toR P.w) (P.T ∘ P.σ) (pts X) (Pi.single i (toR δ)) (toR ω) (toR τ) := by
  intro j
  obtain ⟨h0, h1, h2, h3⟩ := h j
  rw [openVel_toR]
  refine ⟨?_, h1.leftOf, h2.leftOf, h3.leftOf⟩
  unfold pts
  rw [toR_sub, toR_sub, det3_toR]
  exact_mod_cast h0

theorem Pose.Fits.w_ne {X : Fin 7 → Fin 3 → ℤ} {P : Pose} (h : P.Fits X) : toR P.w ≠ 0 := by
  intro h0
  refine h.1 (funext fun k => ?_)
  have := congrArg (fun v : ℝ³ => v k) h0
  simp only [toR_apply] at this
  exact Int.cast_eq_zero.mp this

theorem Pose.Fits.sym {X : Fin 7 → Fin 3 → ℤ} {P : Pose} (h : P.Fits X) (j : Fin 7) :
    (permMat P.π).toEuclideanLin (pts X j) = pts X (P.σ j) := by
  ext k
  rw [permMat_apply, pts, pts, toR_apply, toR_apply, h.2.2]

/-! ## Directions that open -/

section dir
variable {X : Fin 7 → Fin 3 → ℤ} {F : Set (Fin 7 → ℝ³)} {P : Pose} {i : Fin 7}

/-- If the symmetry fixes the vertex `i`, a direction may be changed by a multiple and by a fixed vector. -/
theorem opens_of_mirror (hP : P.Fits X) (hF : ∀ x ∈ F, ∀ j, (permMat P.π).toEuclideanLin (x j) = x (P.σ j))
    (hσ : ∀ j, P.σ j = i ↔ j = i) {δ ω τ : Fin 3 → ℤ} (h : Good X P i δ ω τ) {α : ℝ} (hα : 0 < α)
    {f d : ℝ³} (hf : (permMat P.π).toEuclideanLin f = f) (hd : d = α • toR δ + f) :
    Opens F (pts X) (Pi.single i d) := by
  have h1 := (h.opening.combo hα.le le_rfl (by simpa using hα) h.opening).add_symmetric
    (f := Pi.single i f) (fun j => by
      by_cases hj : j = i
      · rw [(hσ j).mpr hj, hj, Pi.single_eq_same, hf]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun e => hj ((hσ j).mp e), map_zero])
  have e : α • (Pi.single i (toR δ) : Fin 7 → ℝ³) + (0 : ℝ) • (Pi.single i (toR δ) : Fin 7 → ℝ³) +
      (Pi.single i f : Fin 7 → ℝ³) = Pi.single i d := by
    rw [hd, Pi.single_add, Pi.single_smul, zero_smul, add_zero]
  rw [e] at h1
  exact ⟨_, permMat_orth fun k l => hP.2.1 k l, P.σ, toR P.w, P.T ∘ P.σ, _, _, hP.w_ne, hF, h1⟩

/-- A pose that serves two directions serves the sector between them. -/
theorem opens_of_ends (hP : P.Fits X) (hF : ∀ x ∈ F, ∀ j, (permMat P.π).toEuclideanLin (x j) = x (P.σ j))
    {δ ω τ δ' ω' τ' : Fin 3 → ℤ} (h : Good X P i δ ω τ) (h' : Good X P i δ' ω' τ') {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < α + β) {d : ℝ³} (hd : d = α • toR δ + β • toR δ') :
    Opens F (pts X) (Pi.single i d) := by
  have h1 := h.opening.combo hα hβ hs h'.opening
  rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add, ← hd] at h1
  exact ⟨_, permMat_orth fun k l => hP.2.1 k l, P.σ, toR P.w, P.T ∘ P.σ, _, _, hP.w_ne, hF, h1⟩

/-- `opens_of_ends` in the plane `(a, b, b)`. -/
theorem opens_sector (hP : P.Fits X) (hF : ∀ x ∈ F, ∀ j, (permMat P.π).toEuclideanLin (x j) = x (P.σ j))
    {ω τ ω' τ' : Fin 3 → ℤ} {p q p' q' : ℤ} (h : Good X P i ![p, q, q] ω τ)
    (h' : Good X P i ![p', q', q'] ω' τ') (hD : 0 < p * q' - q * p') {a b : ℝ} (h0 : a ≠ 0 ∨ b ≠ 0)
    (h1 : 0 ≤ p * b - q * a) (h2 : 0 ≤ a * q' - b * p') : Opens F (pts X) (Pi.single i !₂[a, b, b]) := by
  have hD' : (0 : ℝ) < p * q' - q * p' := by exact_mod_cast hD
  refine opens_of_ends hP hF h h' (div_nonneg h2 hD'.le) (div_nonneg h1 hD'.le) ?_ ?_
  · rw [← add_div]
    refine div_pos (lt_of_le_of_ne (add_nonneg h2 h1) fun e => ?_) hD'
    have e1 : (p : ℝ) * b - q * a = 0 := by linarith
    have e2 : a * q' - b * p' = 0 := by linarith
    have ha : a * (p * q' - q * p') = 0 := by linear_combination p * e2 + p' * e1
    have hb : b * (p * q' - q * p') = 0 := by linear_combination q * e2 + q' * e1
    rcases h0 with h0 | h0
    · exact (mul_ne_zero h0 hD'.ne') ha
    · exact (mul_ne_zero h0 hD'.ne') hb
  · have ea : (a * q' - b * p') / (p * q' - q * p') * p + (p * b - q * a) / (p * q' - q * p') * p' = a := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD'.ne']; ring
    have eb : (a * q' - b * p') / (p * q' - q * p') * q + (p * b - q * a) / (p * q' - q * p') * q' = b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD'.ne']; ring
    ext k
    fin_cases k
    · simpa [toR] using ea.symm
    · simpa [toR] using eb.symm
    · simpa [toR] using eb.symm

end dir

/-! ## The three mirrors and the rotations -/

def pr : Fin 3 → Fin 3 := ![2, 0, 1]
def pr2 : Fin 3 → Fin 3 := ![1, 2, 0]
def ps01 : Fin 3 → Fin 3 := ![1, 0, 2]
def ps02 : Fin 3 → Fin 3 := ![2, 1, 0]
def ps12 : Fin 3 → Fin 3 := ![0, 2, 1]
def sr : Fin 7 → Fin 7 := ![1, 2, 0, 4, 5, 3, 6]
def sr2 : Fin 7 → Fin 7 := ![2, 0, 1, 5, 3, 4, 6]
def ss01 : Fin 7 → Fin 7 := ![1, 0, 2, 4, 3, 5, 6]
def ss02 : Fin 7 → Fin 7 := ![2, 1, 0, 5, 4, 3, 6]
def ss12 : Fin 7 → Fin 7 := ![0, 2, 1, 3, 5, 4, 6]

theorem self_family {X : Fin 7 → Fin 3 → ℤ} {P : Pose} (hP : P.Fits X) :
    ∀ x ∈ ({pts X} : Set (Fin 7 → ℝ³)), ∀ j, (permMat P.π).toEuclideanLin (x j) = x (P.σ j) := by
  rintro _ rfl; exact hP.sym

/-- A vertex on the mirror `ps12`: two good poses for the two sides of the mirror, and the plane of the
mirror, serve all directions. -/
theorem opens_of_mirror12 {X : Fin 7 → Fin 3 → ℤ} {i : Fin 7} (hi : ∀ j, ss12 j = i ↔ j = i)
    {w w' : Fin 3 → ℤ} {T T' : Fin 7 → Fin 3 → Fin 7} {ω τ ω' τ' : Fin 3 → ℤ} {n : ℤ} (hn : 0 < n)
    (hP : Pose.Fits X ⟨ps12, ss12, w, T⟩) (h : Good X ⟨ps12, ss12, w, T⟩ i ![0, n, -n] ω τ)
    (hP' : Pose.Fits X ⟨ps12, ss12, w', T'⟩) (h' : Good X ⟨ps12, ss12, w', T'⟩ i ![0, -n, n] ω' τ')
    (hc : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → Opens {pts X} (pts X) (Pi.single i !₂[a, b, b])) (d : ℝ³)
    (hd : d ≠ 0) : Opens {pts X} (pts X) (Pi.single i d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (permMat ps12).toEuclideanLin !₂[d 0, (d 1 + d 2) / 2, (d 1 + d 2) / 2] =
      !₂[d 0, (d 1 + d 2) / 2, (d 1 + d 2) / 2] := by
    ext k; rw [permMat_apply]; fin_cases k <;> simp [ps12]
  rcases lt_trichotomy (d 1) (d 2) with h12 | h12 | h12
  · refine opens_of_mirror hP' (self_family hP') hi h' (α := (d 2 - d 1) / (2 * n))
      (div_pos (by linarith) (by linarith)) hf ?_
    ext k; fin_cases k <;> simp [toR] <;> field_simp <;> ring
  · have e : d = !₂[d 0, d 1, d 1] := by ext k; fin_cases k <;> simp [h12]
    rw [e]
    refine hc _ _ ?_
    by_contra hcon
    push Not at hcon
    exact hd (by rw [e, hcon.1, hcon.2]; ext k; fin_cases k <;> simp)
  · refine opens_of_mirror hP (self_family hP) hi h (α := (d 1 - d 2) / (2 * n))
      (div_pos (by linarith) (by linarith)) hf ?_
    ext k; fin_cases k <;> simp [toR] <;> field_simp <;> ring

/-- The solids obtained by moving the apex along the axis. -/
def axisFamily (X : Fin 7 → Fin 3 → ℤ) : Set (Fin 7 → ℝ³) :=
  {x | ∃ t : ℝ, x = Function.update (pts X) 6 !₂[t, t, t]}

theorem axisFamily_sym {X : Fin 7 → Fin 3 → ℤ} {P : Pose} (hP : P.Fits X) (h6 : ∀ j, P.σ j = 6 ↔ j = 6) :
    ∀ x ∈ axisFamily X, ∀ j, (permMat P.π).toEuclideanLin (x j) = x (P.σ j) := by
  rintro _ ⟨t, rfl⟩ j
  by_cases hj : j = 6
  · rw [(h6 j).mpr hj, hj, Function.update_self]
    ext k
    rw [permMat_apply]
    have : ∀ l : Fin 3, (!₂[t, t, t] : ℝ³) l = t := by intro l; fin_cases l <;> simp
    rw [this, this]
  · rw [Function.update_of_ne hj, Function.update_of_ne fun e => hj ((h6 j).mp e), hP.sym]

/-- The apex: one good pose for each of the three mirrors serves every direction off the axis. -/
theorem opens_apex {X : Fin 7 → Fin 3 → ℤ} {w0 w1 w2 : Fin 3 → ℤ} {T0 T1 T2 : Fin 7 → Fin 3 → Fin 7}
    {ω0 ω1 ω2 τ0 τ1 τ2 : Fin 3 → ℤ} {n : ℤ} (hn : 0 < n)
    (hP0 : Pose.Fits X ⟨ps01, ss01, w0, T0⟩) (h0 : Good X ⟨ps01, ss01, w0, T0⟩ 6 ![n, -n, 0] ω0 τ0)
    (hP1 : Pose.Fits X ⟨ps12, ss12, w1, T1⟩) (h1 : Good X ⟨ps12, ss12, w1, T1⟩ 6 ![0, n, -n] ω1 τ1)
    (hP2 : Pose.Fits X ⟨ps02, ss02, w2, T2⟩) (h2 : Good X ⟨ps02, ss02, w2, T2⟩ 6 ![-n, 0, n] ω2 τ2)
    (d : ℝ³) (hd : ¬(d 0 = d 1 ∧ d 1 = d 2)) : Opens (axisFamily X) (pts X) (Pi.single 6 d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcase : d 1 < d 0 ∨ d 2 < d 1 ∨ d 0 < d 2 := by
    by_contra hcon
    push Not at hcon
    exact hd ⟨by linarith [hcon.1, hcon.2.1, hcon.2.2], by linarith [hcon.1, hcon.2.1, hcon.2.2]⟩
  rcases hcase with h | h | h
  · refine opens_of_mirror hP0 (axisFamily_sym hP0 (show ∀ j, ss01 j = 6 ↔ j = 6 by decide))
      (show ∀ j, ss01 j = 6 ↔ j = 6 by decide) h0
      (α := (d 0 - d 1) / (2 * n)) (div_pos (by linarith) (by linarith))
      (f := !₂[(d 0 + d 1) / 2, (d 0 + d 1) / 2, d 2]) ?_ ?_
    · ext k; rw [permMat_apply]; fin_cases k <;> simp [ps01]
    · ext k; fin_cases k <;> simp [toR] <;> field_simp <;> ring
  · refine opens_of_mirror hP1 (axisFamily_sym hP1 (show ∀ j, ss12 j = 6 ↔ j = 6 by decide))
      (show ∀ j, ss12 j = 6 ↔ j = 6 by decide) h1
      (α := (d 1 - d 2) / (2 * n)) (div_pos (by linarith) (by linarith))
      (f := !₂[d 0, (d 1 + d 2) / 2, (d 1 + d 2) / 2]) ?_ ?_
    · ext k; rw [permMat_apply]; fin_cases k <;> simp [ps12]
    · ext k; fin_cases k <;> simp [toR] <;> field_simp <;> ring
  · refine opens_of_mirror hP2 (axisFamily_sym hP2 (show ∀ j, ss02 j = 6 ↔ j = 6 by decide))
      (show ∀ j, ss02 j = 6 ↔ j = 6 by decide) h2
      (α := (d 2 - d 0) / (2 * n)) (div_pos (by linarith) (by linarith))
      (f := !₂[(d 0 + d 2) / 2, d 1, (d 0 + d 2) / 2]) ?_ ?_
    · ext k; rw [permMat_apply]; fin_cases k <;> simp [ps02]
    · ext k; fin_cases k <;> simp [toR] <;> field_simp <;> ring

/-! ## From directions to a ball -/

/-- Vertex `i` of `x` can be moved to every point `p` with `|p - x i| < r` and `A p`. -/
def Movable (x : Fin 7 → ℝ³) (i : Fin 7) (A : ℝ³ → Prop) : Prop :=
  ∃ r > 0, ∀ p : ℝ³, dist p (x i) < r → A p → IsRupert (univ.image (Function.update x i p))

theorem continuous_single (i : Fin 7) : Continuous fun d : ℝ³ => (Pi.single i d : Fin 7 → ℝ³) :=
  _root_.continuous_single (A := fun _ : Fin 7 => ℝ³) i

theorem movable_of_opens {x : Fin 7 → ℝ³} {i : Fin 7}
    (h : ∀ d : ℝ³, d ≠ 0 → Opens {x} x (Pi.single i d)) : Movable x i fun p => p ≠ x i := by
  obtain ⟨r, hr, H⟩ := exists_radius_of_openings (F := {x}) (x₀ := x)
    ((isCompact_sphere (0 : ℝ³) 1).image (continuous_single i)) (by
      rintro _ ⟨d, hd, rfl⟩
      refine h d fun e => ?_
      rw [mem_sphere_zero_iff_norm, e, norm_zero] at hd
      exact zero_ne_one hd)
  refine ⟨r, hr, fun p hp hne => ?_⟩
  have hpos : 0 < ‖p - x i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have := H x rfl (by simpa using hr) ‖p - x i‖ hpos (by rwa [← dist_eq_norm]) _
    ⟨‖p - x i‖⁻¹ • (p - x i), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'], rfl⟩
  convert this using 2
  funext j
  by_cases hj : j = i
  · subst hj
    simp [smul_smul, hpos.ne']
  · simp [hj]

/-- Distance from an axis point splits into the part along the axis and the part across it. -/
theorem axis_split (p : ℝ³) (t : ℝ) :
    ‖p - !₂[t, t, t]‖ ^ 2 = ‖p - !₂[(p 0 + p 1 + p 2) / 3, (p 0 + p 1 + p 2) / 3, (p 0 + p 1 + p 2) / 3]‖ ^ 2 +
      ‖(!₂[(p 0 + p 1 + p 2) / 3, (p 0 + p 1 + p 2) / 3, (p 0 + p 1 + p 2) / 3] : ℝ³) - !₂[t, t, t]‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  ring

theorem movable_apex {X : Fin 7 → Fin 3 → ℤ} {t : ℝ} (ht : pts X 6 = !₂[t, t, t])
    (h : ∀ d : ℝ³, ¬(d 0 = d 1 ∧ d 1 = d 2) → Opens (axisFamily X) (pts X) (Pi.single 6 d)) :
    Movable (pts X) 6 fun p => ¬∃ c : ℝ, p = !₂[c, c, c] := by
  have hK : IsCompact (Metric.sphere (0 : ℝ³) 1 ∩ {d : ℝ³ | d 0 + d 1 + d 2 = 0}) :=
    (isCompact_sphere (0 : ℝ³) 1).inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨r, hr, H⟩ := exists_radius_of_openings (F := axisFamily X) (x₀ := pts X)
    (hK.image (continuous_single 6)) (by
      rintro _ ⟨d, ⟨hd, hs⟩, rfl⟩
      refine h d fun ⟨e1, e2⟩ => ?_
      have hs' : d 0 + d 1 + d 2 = 0 := hs
      have : d = 0 := by
        ext k; fin_cases k <;> simp <;> linarith
      rw [mem_sphere_zero_iff_norm, this, norm_zero] at hd
      exact zero_ne_one hd)
  refine ⟨r, hr, fun p hp hne => ?_⟩
  rw [ht, dist_eq_norm] at hp
  set m := (p 0 + p 1 + p 2) / 3 with hm
  have hsp := axis_split p t
  rw [← hm] at hsp
  have hpos : 0 < ‖p - !₂[m, m, m]‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hne ⟨m, e⟩)
  have h1 : ‖p - !₂[m, m, m]‖ < r := lt_of_le_of_lt
    (abs_le_of_sq_le_sq' (by linarith only [hsp, sq_nonneg ‖(!₂[m, m, m] : ℝ³) - !₂[t, t, t]‖])
      (norm_nonneg _)).2 hp
  have h2 : ‖(!₂[m, m, m] : ℝ³) - !₂[t, t, t]‖ < r := lt_of_le_of_lt
    (abs_le_of_sq_le_sq' (by linarith only [hsp, sq_nonneg ‖p - !₂[m, m, m]‖]) (norm_nonneg _)).2 hp
  have := H (Function.update (pts X) 6 !₂[m, m, m]) ⟨m, rfl⟩ (by
      refine (dist_pi_lt_iff hr).mpr fun j => ?_
      by_cases hj : j = 6
      · rw [hj, Function.update_self, ht, dist_eq_norm]; exact h2
      · rw [Function.update_of_ne hj, dist_self]; exact hr) _ hpos h1 _
    ⟨‖p - !₂[m, m, m]‖⁻¹ • (p - !₂[m, m, m]), ⟨by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'], by
      change _ + _ + _ = (0 : ℝ)
      simp [hm]; ring⟩, rfl⟩
  convert this using 2
  funext j
  by_cases hj : j = 6
  · subst hj
    simp [smul_smul, hpos.ne']
  · simp [hj]

/-- The rotation `(x, y, z) ↦ (z, x, y)` carries the statement from vertex `sr i` to vertex `i`. -/
theorem Movable.rotate {X : Fin 7 → Fin 3 → ℤ} (hX : ∀ j k, X j (pr k) = X (sr j) k) {i : Fin 7}
    (h : Movable (pts X) (sr i) fun p => p ≠ pts X (sr i)) :
    Movable (pts X) i fun p => p ≠ pts X i := by
  obtain ⟨r, hr, H⟩ := h
  have hQ : permMat pr ∈ SO3 := by
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨permMat_orth (by decide), ?_⟩
    simp [permMat, pr, Matrix.det_fin_three]
  have hQX : ∀ j, (permMat pr).toEuclideanLin (pts X j) = pts X (sr j) := fun j => by
    ext k; rw [permMat_apply, pts, pts, toR_apply, toR_apply, hX]
  have hinj : Function.Injective sr := by decide
  have hsurj : Function.Surjective sr := by decide
  refine ⟨r, hr, fun p hp hne => ?_⟩
  have hdist : dist ((permMat pr).toEuclideanLin p) (pts X (sr i)) = dist p (pts X i) := by
    rw [← hQX, dist_eq_norm, dist_eq_norm, ← map_sub, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [permMat_apply, Fin.sum_univ_three]
    simp only [pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hne' : (permMat pr).toEuclideanLin p ≠ pts X (sr i) := fun e => hne (by
    rw [← dist_eq_zero, ← hdist, e, dist_self])
  refine isRupert_of_isRupert_image_rotation _ hQ _ ?_
  convert H _ (by rwa [hdist]) hne' using 1
  rw [Finset.image_image]
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  have hval : ∀ j, Function.update (pts X) (sr i) ((permMat pr).toEuclideanLin p) (sr j) =
      (permMat pr).toEuclideanLin (Function.update (pts X) i p j) := fun j => by
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne fun e => hj (hinj e), hQX]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨sr j, hval j⟩
  · rintro ⟨j, rfl⟩; obtain ⟨j, rfl⟩ := hsurj j; exact ⟨j, (hval j).symm⟩

/-- All vertices together. -/
theorem all_vertices {X : Fin 7 → Fin 3 → ℤ} (hX : ∀ j k, X j (pr k) = X (sr j) k)
    (h0 : Movable (pts X) 0 fun p => p ≠ pts X 0) (h3 : Movable (pts X) 3 fun p => p ≠ pts X 3)
    (h6 : Movable (pts X) 6 fun p => ¬∃ c : ℝ, p = !₂[c, c, c]) :
    ∃ r > 0, ∀ (i : Fin 7) (p : ℝ³), dist p (pts X i) < r → p ≠ pts X i →
      (i = 6 → ¬∃ c : ℝ, p = !₂[c, c, c]) → IsRupert (univ.image (Function.update (pts X) i p)) := by
  have h2 := Movable.rotate hX (i := 2) h0
  have h1 := Movable.rotate hX (i := 1) h2
  have h5 := Movable.rotate hX (i := 5) h3
  have h4 := Movable.rotate hX (i := 4) h5
  have key : ∀ i : Fin 7, Movable (pts X) i fun p => p ≠ pts X i ∧ (i = 6 → ¬∃ c : ℝ, p = !₂[c, c, c]) := by
    intro i
    have weak : ∀ {i : Fin 7} {A B : ℝ³ → Prop}, (∀ p, B p → A p) → Movable (pts X) i A →
        Movable (pts X) i B := fun hAB ⟨r, hr, H⟩ => ⟨r, hr, fun p hp hB => H p hp (hAB p hB)⟩
    fin_cases i
    exacts [weak (fun p h => h.1) h0, weak (fun p h => h.1) h1, weak (fun p h => h.1) h2,
      weak (fun p h => h.1) h3, weak (fun p h => h.1) h4, weak (fun p h => h.1) h5,
      weak (fun p h => h.2 rfl) h6]
  choose r hr H using key
  refine ⟨univ.inf' ⟨0, mem_univ _⟩ r, (Finset.lt_inf'_iff _).mpr fun i _ => hr i, fun i p hp h1 h2 => ?_⟩
  exact H i p (hp.trans_le (Finset.inf'_le _ (mem_univ i))) ⟨h1, h2⟩

end SymReq
