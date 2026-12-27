module

public import MinimalityExtra.RigidCells
public import MinimalityExtra.ThreefoldNear

/-!
# From cells to all views

The parts of the proofs of `M18Rigid.rigidAt_m18` and `M7Rigid.hrig_m7` that do not depend on the solid. A tree of triangles covers the cone of
`(-1, 0, 0)`, `(0, 0, 1)`, `(1, 1, 1)`, which is a fundamental domain for the permutations of the coordinates and `u ↦ -u` (`good_all`). At
each leaf and each support, the cell of the triangle, or an extra cell for an edge or a corner, shows that the view is rigid (`Rigid`), or
the support is degenerate (`zOK`). A view along an edge of the solid is separate (`edge_view`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace RigidCells

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear

variable {nv : ℕ} {v : Fin nv → V3} {sd : List (V3 × Fin nv)} {q : Fin 3 → ℝ³}

/-- A tree of triangles. `cut i m μ β γ` puts a new corner `m`, `μ m = β y + γ z`, on the edge `y z` opposite to the corner `i`. -/
inductive Tree where
  | cut (i : ℕ) (m : V3) (μ β γ : ℕ) (l r : Tree)
  | leaf (k : ℕ)

def Good (v : Fin nv → V3) (sd : List (V3 × Fin nv)) (c : ℝ) (q : Fin 3 → ℝ³) (u : ℝ³) : Prop := Rigid v sd u ∨ Degenerate c q u

/-! ### Degenerate views -/

theorem deg_arc {c : ℝ} (hc : 0 ≤ c) {i j k : Fin 3} (hij : i ≠ j) {u : ℝ³} {x y z : ℝ} (hu : u = x • q i + y • q j + z • q k) (hz : z = 0)
    (h : (x ≤ 0 ∧ 0 ≤ y ∧ -x ≤ c * y) ∨ (0 ≤ x ∧ y ≤ 0 ∧ x ≤ -(c * y))) : Degenerate c q u := by
  subst hz
  refine ⟨i, j, hij, y, Or.inr ⟨-x / y, ?_, ?_, ?_⟩⟩
  · rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact div_nonneg (by linarith) h2
    · exact div_nonneg_of_nonpos (by linarith) h2
  · rcases eq_or_ne y 0 with rfl | hy
    · simpa using hc
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [div_le_iff₀ (lt_of_le_of_ne h2 hy.symm)]; linarith
      · rw [div_le_iff_of_neg (lt_of_le_of_ne h2 hy)]; linarith
  · rw [hu]
    rcases eq_or_ne y 0 with rfl | hy
    · have : x = 0 := by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
      simp [this]
    · rw [smul_sub, smul_smul, mul_div_cancel₀ _ hy]; module

theorem deg_mirror {c : ℝ} {i j k : Fin 3} (hij : i ≠ j) {u : ℝ³} {x y z : ℝ} (hu : u = x • q i + y • q j + z • q k)
    (hz : z = 0) (h : x + y = 0) : Degenerate (c) q u := by
  refine ⟨i, j, hij, x, Or.inl ?_⟩
  rw [hu, hz, show y = -x by linarith]; module

/-- `ed` are integer forms that give the coordinates of a view for the edges `q`, up to the factor `k`. -/
def Coord (ed : Fin 3 → V3) (k : ℕ) (q : Fin 3 → ℝ³) : Prop :=
  0 < k ∧ ∀ u : ℝ³, u = (ip (ed 0) u / k) • q 0 + (ip (ed 1) u / k) • q 1 + (ip (ed 2) u / k) • q 2

theorem expand {ed : Fin 3 → V3} {n : ℕ} (hq : Coord ed n q) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u : ℝ³) :
    u = (ip (ed i) u / n) • q i + (ip (ed j) u / n) • q j + (ip (ed k) u / n) • q k := by
  have key : ∀ f : Fin 3 → ℝ³, f i + f j + f k = f 0 + f 1 + f 2 := by
    intro f
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)
  exact (hq.2 u).trans (key fun i => (ip (ed i) u / n) • q i).symm

/-- The arc `q j - t (q i)`, `0 ≤ t ≤ a / b`, or its negative. -/
def arcF (ed : Fin 3 → V3) (a b s : ℤ) (i j k : Fin 3) : List V3 :=
  [ed k, neg (ed k), smul3 (-s) (ed i), smul3 s (ed j), smul3 s (add3 (smul3 a (ed j)) (smul3 b (ed i)))]
def mirF (ed : Fin 3 → V3) (i j k : Fin 3) : List V3 := [ed k, neg (ed k), add3 (ed i) (ed j), neg (add3 (ed i) (ed j))]
def perms : List (Fin 3 × Fin 3 × Fin 3) := [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- All views with this support are multiples of one difference `q i - q j`, the normal of a mirror. -/
def zMir (ed : Fin 3 → V3) (T : Tri) (m : Msk) : Bool := perms.any fun π => (mirF ed π.1 π.2.1 π.2.2).all (nnOn T m)

/-- All views with this support are degenerate. -/
def zOK (ed : Fin 3 → V3) (a b : ℕ) (T : Tri) (m : Msk) : Bool :=
  (perms.any fun π => (arcF ed a b 1 π.1 π.2.1 π.2.2).all (nnOn T m) || (arcF ed a b (-1) π.1 π.2.1 π.2.2).all (nnOn T m)) || zMir ed T m

theorem ip_smul3 (k : ℤ) (f : V3) (u : ℝ³) : ip (smul3 k f) u = k * ip f u := by simp [ip, smul3]; ring

theorem perms_ne : ∀ π ∈ perms, π.1 ≠ π.2.1 ∧ π.1 ≠ π.2.2 ∧ π.2.1 ≠ π.2.2 := by decide

theorem arc_div {x y n a b : ℝ} (hn : 0 < n) (hb : 0 < b) (h1 : x ≤ 0) (h2 : 0 ≤ y) (h : 0 ≤ a * y + b * x) :
    x / n ≤ 0 ∧ 0 ≤ y / n ∧ -(x / n) ≤ a / b * (y / n) := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg h1 hn.le, div_nonneg h2 hn.le, ?_⟩
  rw [div_mul_div_comm, ← neg_div, div_le_div_iff₀ hn (mul_pos hb hn)]
  linarith only [mul_nonneg h hn.le]

/-- The bound `c` for the arcs is arbitrary. For `c < 0` there are no arcs, and only the normals of the mirrors are degenerate. -/
theorem zMir_sound {ed : Fin 3 → V3} {n : ℕ} (hco : Coord ed n q) {T : Tri} {m : Msk} (h : zMir ed T m = true) (c : ℝ) {p q' r : ℝ}
    (hp : Wt m.1 p) (hq : Wt m.2.1 q') (hr : Wt m.2.2 r) : Degenerate c q (pt T p q' r) := by
  have nn : ∀ {f}, nnOn T m f = true → 0 ≤ ip f (pt T p q' r) := fun h => nnOn_ip h hp hq hr
  simp only [zMir, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨i, j, k⟩, hπ, h⟩ := h
  obtain ⟨hij, hik, hjk⟩ := perms_ne _ hπ
  have hu := expand hco hij hik hjk (pt T p q' r)
  simp only [mirF, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := nn h1; have h2 := nn h2; have h3 := nn h3; have h4 := nn h4
  simp only [ip_neg, ip_add3] at h1 h2 h3 h4
  exact deg_mirror hij hu (by rw [show ip (ed k) (pt T p q' r) = 0 by linarith, zero_div])
    (by rw [← add_div, show ip (ed i) (pt T p q' r) + ip (ed j) (pt T p q' r) = 0 by linarith, zero_div])

theorem zOK_sound {ed : Fin 3 → V3} {n a b : ℕ} (hco : Coord ed n q) (hb : 0 < b) {T : Tri} {m : Msk} (h : zOK ed a b T m = true) {p q' r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q') (hr : Wt m.2.2 r) :
    Degenerate (a / b) q (pt T p q' r) := by
  have nn : ∀ {f}, nnOn T m f = true → 0 ≤ ip f (pt T p q' r) := fun h => nnOn_ip h hp hq hr
  rw [zOK, Bool.or_eq_true] at h
  rcases h with h | h
  swap
  · exact zMir_sound hco h _ hp hq hr
  simp only [List.any_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨i, j, k⟩, hπ, h⟩ := h
  obtain ⟨hij, hik, hjk⟩ := perms_ne _ hπ
  have hu := expand hco hij hik hjk (pt T p q' r)
  simp only [arcF, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
  have hn : (0 : ℝ) < n := by exact_mod_cast hco.1
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : (0 : ℝ) ≤ a / b := by positivity
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have h1 := nn h1; have h2 := nn h2; have h3 := nn h3; have h4 := nn h4; have h5 := nn h5
    simp only [ip_neg, ip_smul3, ip_add3] at h1 h2 h3 h4 h5
    push_cast at h1 h2 h3 h4 h5
    exact deg_arc hc hij hu (by rw [show ip (ed k) (pt T p q' r) = 0 by linarith only [h1, h2], zero_div])
      (Or.inl (arc_div hn hb (by linarith) (by linarith) (by linarith)))
  · have h1 := nn h1; have h2 := nn h2; have h3 := nn h3; have h4 := nn h4; have h5 := nn h5
    simp only [ip_neg, ip_smul3, ip_add3] at h1 h2 h3 h4 h5
    push_cast at h1 h2 h3 h4 h5
    obtain ⟨k1, k2, k3⟩ := arc_div (a := (a : ℝ)) (x := -ip (ed i) (pt T p q' r)) (y := -ip (ed j) (pt T p q' r)) hn hb (by linarith) (by linarith) (by linarith)
    rw [neg_div] at k1 k2
    rw [neg_div, neg_div, mul_neg, neg_neg] at k3
    exact deg_arc hc hij hu (by rw [show ip (ed k) (pt T p q' r) = 0 by linarith only [h1, h2], zero_div]) (Or.inr ⟨neg_nonpos.1 k1,
      neg_nonneg.1 k2, k3⟩)

/-! ### The view along an edge

At the view `E` along an edge the vertices `P` and `Q` have the same shadow. In a direction `m` in which they are extreme both have to move
outward. The one that moves less is known from the sign of a linear form of `ω`. There are two such directions, so there are four cases. -/

section Certificates

variable [NeZero nv]

def full : Msk := (true, true, true)

/-- The row ends at the vertex `p` with the shadow of `q`, and `q` moves at least as much as `p` if `0 ≤ g · ω` for `g ∈ H`. -/
def pairOK (v : Fin nv → V3) (E : V3) (ks : List ℕ) (H : List V3) (p q : Fin nv) (r : Rw nv) : Bool :=
  decide (r.p = p) && rowOK v [q] (E, E, E) full r &&
    H.any fun g => ks.any fun k => veq (cr (sub (v q) (v p)) (cr r.c E)) (smul3 k g)

def edgeOK (v : Fin nv → V3) (tab : List (Rw nv)) (E : V3) (ks : List ℕ) (P Q : Fin nv) (C : Cell) (H : List V3) : Bool :=
  veq C.a E && veq C.b E && veq C.c E && decide (full ∈ C.ms) && loadsOK v tab C &&
    [C.U₀, C.U₁, C.U₂].all (setOK (fun r => rowOK v [] (E, E, E) full r || pairOK v E ks H P Q r || pairOK v E ks H Q P r) tab)

theorem pair_val (E c P Q : V3) (t : ℝ) (ω τ : ℝ³) :
    val c Q (pt (E, E, E) t t t) ω τ - val c P (pt (E, E, E) t t t) ω τ = 3 * t * ip (cr (sub Q P) (cr c E)) ω := by
  rw [val_eq, val_eq]; simp [ip, sub, cr, toR, pt]; ring

omit [NeZero nv] in
theorem pair_out {E : V3} {ks : List ℕ} {H : List V3} {p q : Fin nv} {r : Rw nv} (h : pairOK v E ks H p q r = true) {t : ℝ} (ht : 0 < t) {ω τ : ℝ³}
    (hH : ∀ g ∈ H, 0 ≤ ip g ω) (hv : 0 < val r.c (v r.p) (pt (E, E, E) t t t) ω τ) : Out v (pt (E, E, E) t t t) ω τ := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨rfl, h1⟩, g, hg, k, -, h2⟩ := h
  refine rowOK_out h1 (show Wt true t from ht) (show Wt true t from ht) (show Wt true t from ht) hv fun j hj => ?_
  rw [List.mem_singleton.1 hj, ← sub_nonneg, pair_val, veq_eq h2, ip_smul3]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hH g hg)
  push_cast
  positivity

theorem edge_out {tab : List (Rw nv)} {E : V3} {ks : List ℕ} {P Q : Fin nv} {C : Cell} {H : List V3} (h : edgeOK v tab E ks P Q C H = true) {t : ℝ} (ht : 0 < t) {ω : ℝ³} (h0 : ω ≠ 0)
    (hH : ∀ g ∈ H, 0 ≤ ip g ω) (τ : ℝ³) : Out v (pt (E, E, E) t t t) ω τ := by
  obtain ⟨a, b, c, ms, U₀, U₁, U₂, cs⟩ := C
  simp only [edgeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hm⟩, hl⟩, s0, s1, s2⟩ := h
  obtain rfl := veq_eq ha
  obtain rfl := veq_eq hb
  obtain rfl := veq_eq hc
  obtain ⟨i, hi, hv⟩ := loads_sound hl hm (show Wt true t from ht) (show Wt true t from ht) (show Wt true t from ht) h0 τ
  have key := (hi.elim (fun h => setOK_sound s0 h.2) fun h => h.elim (fun h => setOK_sound s1 h.2) fun h => setOK_sound s2 h.2)
  simp only [Bool.or_eq_true] at key
  rcases key with (k | k) | k
  · exact rowOK_out k (show Wt true t from ht) (show Wt true t from ht) (show Wt true t from ht) hv (by simp)
  · exact pair_out k ht hH hv
  · exact pair_out k ht hH hv

/-- The four cells are for the four cases of the signs of `g₀ · ω` and `g₁ · ω`. -/
def edgesOK (v : Fin nv → V3) (tab : List (Rw nv)) (E : V3) (ks : List ℕ) (P Q : Fin nv) (g₀ g₁ : V3) (l : List Cell) : Bool :=
  all2 (fun σ k => edgeOK v tab E ks P Q (l.getD k ⟨E, E, E, [], 0, 0, 0, []⟩) [smul3 σ.1 g₀, smul3 σ.2.1 g₁])
    [(1, 1, 0), (-1, 1, 0), (1, -1, 0), (-1, -1, 0)] [0, 1, 2, 3]

theorem edge_view {tab : List (Rw nv)} {E : V3} {ks : List ℕ} {P Q : Fin nv} {g₀ g₁ : V3} {l : List Cell} (h : edgesOK v tab E ks P Q g₀ g₁ l = true)
    {t : ℝ} (ht : 0 < t) : Rigid v sd (pt (E, E, E) t t t) := by
  intro ω τ h0
  left
  have key : ∀ s : V3, s ∈ [((1, 1, 0) : V3), (-1, 1, 0), (1, -1, 0), (-1, -1, 0)] → 0 ≤ s.1 * ip g₀ ω → 0 ≤ s.2.1 * ip g₁ ω →
      Out v (pt (E, E, E) t t t) ω τ := by
    intro s hs h1 h2
    obtain ⟨k, hk⟩ := all2_sound h hs
    refine edge_out hk ht h0 (fun g hg => ?_) τ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rwa [ip_smul3]
  rcases le_total 0 (ip g₀ ω) with a | a <;> rcases le_total 0 (ip g₁ ω) with b | b
  · exact key (1, 1, 0) (by simp) (by simpa using a) (by simpa using b)
  · exact key (1, -1, 0) (by simp) (by simpa using a) (by simpa using b)
  · exact key (-1, 1, 0) (by simp) (by simpa using a) (by simpa using b)
  · exact key (-1, -1, 0) (by simp) (by simpa using a) (by simpa using b)

/-! ### Edges and corners of the triangles -/

/-- One or two corners that span the views with the support `m`. -/
def ends (T : Tri) : Msk → Option (V3 × V3)
  | (true, false, false) => some (T.1, T.1)
  | (false, true, false) => some (T.2.1, T.2.1)
  | (false, false, true) => some (T.2.2, T.2.2)
  | (true, true, false) => some (T.1, T.2.1)
  | (true, false, true) => some (T.1, T.2.2)
  | (false, true, true) => some (T.2.1, T.2.2)
  | _ => none

theorem ends_sound {T : Tri} {m : Msk} {x : V3 × V3} (h : ends T m = some x) {p q r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q)
    (hr : Wt m.2.2 r) : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ pt T p q r = s • toR x.1 + t • toR x.2 := by
  obtain ⟨m1, m2, m3⟩ := m
  cases m1 <;> cases m2 <;> cases m3 <;> simp only [ends, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp only [Wt, ite_true, Bool.false_eq_true, ite_false] at hp hq hr
  · exact ⟨r / 2, r / 2, by linarith, by linarith, by rw [pt, hp, hq]; module⟩
  · exact ⟨q / 2, q / 2, by linarith, by linarith, by rw [pt, hp, hr]; module⟩
  · exact ⟨q, r, hq, hr, by rw [pt, hp]; module⟩
  · exact ⟨p / 2, p / 2, by linarith, by linarith, by rw [pt, hr, hq]; module⟩
  · exact ⟨p, r, hp, hr, by rw [pt, hq]; module⟩
  · exact ⟨p, q, hp, hq, by rw [pt, hr]; module⟩

/-- The two corners are those of an extra cell in the list `X`, or both are the view `E` along an edge. -/
def extraOK (E : V3) (X : List Cell) (x : V3 × V3) : Bool :=
  (veq x.1 E && veq x.2 E) || X.any fun C => decide (full ∈ C.ms) && veq C.b C.c &&
    ((veq C.a x.1 && veq C.b x.2) || (veq C.a x.2 && veq C.b x.1))

theorem extraOK_sound {tab : List (Rw nv)} {E : V3} {X : List Cell} (hE : ∀ t : ℝ, 0 < t → Rigid v sd (pt (E, E, E) t t t))
    (hX : ∀ C ∈ X, loadsOK v tab C = true ∧ rowsOK v sd tab C = true) {x : V3 × V3} (h : extraOK E X x = true) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : Rigid v sd (s • toR x.1 + t • toR x.2) := by
  obtain ⟨x, y⟩ := x
  simp only [extraOK, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨C, hC, ⟨hm, hb⟩, h⟩
  · simp only
    rw [show x = E from veq_eq h1, show y = E from veq_eq h2]
    have := hE ((s + t) / 3) (by positivity)
    have e : s • toR E + t • toR E = pt (E, E, E) ((s + t) / 3) ((s + t) / 3) ((s + t) / 3) := by rw [pt]; module
    rw [e]; exact this
  · obtain ⟨k1, k2⟩ := hX C hC
    have key : ∀ {s t : ℝ}, 0 < s → 0 < t → Rigid v sd (s • toR C.a + t • toR C.b) := by
      intro s t hs ht
      have ht' : 0 < t / 2 := by linarith
      have := cell_sound k1 k2 hm (show Wt true s from hs) (show Wt true (t / 2) from ht') (show Wt true (t / 2) from ht')
      have e : s • toR C.a + t • toR C.b = pt C.T s (t / 2) (t / 2) := by rw [pt, Cell.T, ← veq_eq hb]; module
      rw [e]; exact this
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← veq_eq h1, ← veq_eq h2]; exact key hs ht
    · rw [← veq_eq h1, ← veq_eq h2, add_comm]; exact key ht hs

/-! ### The tree -/

def msks : List Msk := [(true, true, true), (true, true, false), (true, false, true), (false, true, true), (true, false, false),
  (false, true, false), (false, false, true)]

def getC : List Cell → ℕ → Option Cell
  | [], _ => none
  | C :: _, 0 => some C
  | _ :: l, n + 1 => getC l n

theorem getC_mem {l : List Cell} {n : ℕ} {C : Cell} (h : getC l n = some C) : C ∈ l := by
  induction l generalizing n with
  | nil => cases h
  | cons D l ih =>
    cases n with
    | zero => cases h; exact List.mem_cons_self ..
    | succ n => exact List.mem_cons_of_mem _ (ih h)

def leafOK (z : Tri → Msk → Bool) (E : V3) (X l : List Cell) (T : Tri) (k : ℕ) : Bool :=
  match getC l k with
  | none => false
  | some C => veq C.a T.1 && veq C.b T.2.1 && veq C.c T.2.2 && msks.all fun m => decide (m ∈ C.ms) || z T m ||
      match ends T m with
      | none => false
      | some x => extraOK E X x

def rot (T : Tri) : ℕ → Tri
  | 0 => T
  | 1 => (T.2.1, T.2.2, T.1)
  | _ => (T.2.2, T.1, T.2.1)

def treeOK (leaf : Tri → ℕ → Bool) : Tree → Tri → Bool
  | .leaf k, T => leaf T k
  | .cut i m μ β γ t t', T =>
    decide (0 < μ) && decide (0 < β) && decide (0 < γ) &&
      veq (smul3 μ m) (add3 (smul3 β (rot T i).2.1) (smul3 γ (rot T i).2.2)) &&
      treeOK leaf t ((rot T i).1, (rot T i).2.1, m) && treeOK leaf t' ((rot T i).1, m, (rot T i).2.2)

theorem exists_msk {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : ¬ (p = 0 ∧ q = 0 ∧ r = 0)) :
    ∃ m ∈ msks, Wt m.1 p ∧ Wt m.2.1 q ∧ Wt m.2.2 r := by
  rcases hp.eq_or_lt with hp | hp <;> rcases hq.eq_or_lt with hq | hq <;> rcases hr.eq_or_lt with hr | hr
  · exact absurd ⟨hp.symm, hq.symm, hr.symm⟩ h
  · exact ⟨(false, false, true), by decide, hp.symm, hq.symm, hr⟩
  · exact ⟨(false, true, false), by decide, hp.symm, hq, hr.symm⟩
  · exact ⟨(false, true, true), by decide, hp.symm, hq, hr⟩
  · exact ⟨(true, false, false), by decide, hp, hq.symm, hr.symm⟩
  · exact ⟨(true, false, true), by decide, hp, hq.symm, hr⟩
  · exact ⟨(true, true, false), by decide, hp, hq, hr.symm⟩
  · exact ⟨(true, true, true), by decide, hp, hq, hr⟩

/-- The test of a leaf, for any test `z` of the supports that need no cell. -/
theorem leafOK_sound_of {tab : List (Rw nv)} {c : ℝ} {z : Tri → Msk → Bool}
    (hz : ∀ T m, z T m = true → ∀ p q' r : ℝ, Wt m.1 p → Wt m.2.1 q' → Wt m.2.2 r → Good v sd c q (pt T p q' r)) {E : V3} {X l : List Cell}
    (hE : ∀ t : ℝ, 0 < t → Rigid v sd (pt (E, E, E) t t t)) (hX : ∀ C ∈ X, loadsOK v tab C = true ∧ rowsOK v sd tab C = true)
    (hl : ∀ C ∈ l, loadsOK v tab C = true ∧ rowsOK v sd tab C = true) {T : Tri} {k : ℕ} (h : leafOK z E X l T k = true)
    {x y t : ℝ} (hp : 0 ≤ x) (hq : 0 ≤ y) (hr : 0 ≤ t) (h0 : pt T x y t ≠ 0) : Good v sd c q (pt T x y t) := by
  obtain ⟨m, hm, wp, wq, wr⟩ := exists_msk hp hq hr (by rintro ⟨rfl, rfl, rfl⟩; exact h0 (by simp [pt]))
  unfold leafOK at h
  split at h
  · cases h
  · rename_i C hC
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hT : C.T = T := by rw [Cell.T, veq_eq h1, veq_eq h2, veq_eq h3]
    rcases h4 m hm with (h | h) | h
    · obtain ⟨k1, k2⟩ := hl C (getC_mem hC)
      left
      rw [← hT]
      exact cell_sound k1 k2 h wp wq wr
    · exact hz _ _ h _ _ _ wp wq wr
    · left
      split at h
      · cases h
      · rename_i x hx
        obtain ⟨s, t, hs, ht, e⟩ := ends_sound hx wp wq wr
        rw [e]
        exact extraOK_sound hE hX h hs ht

theorem leafOK_sound {tab : List (Rw nv)} {ed : Fin 3 → V3} {n a b : ℕ} (hco : Coord ed n q) (hb : 0 < b) {E : V3} {X l : List Cell}
    (hE : ∀ t : ℝ, 0 < t → Rigid v sd (pt (E, E, E) t t t)) (hX : ∀ C ∈ X, loadsOK v tab C = true ∧ rowsOK v sd tab C = true)
    (hl : ∀ C ∈ l, loadsOK v tab C = true ∧ rowsOK v sd tab C = true) {T : Tri} {k : ℕ} (h : leafOK (zOK ed a b) E X l T k = true)
    {x y z : ℝ} (hp : 0 ≤ x) (hq : 0 ≤ y) (hr : 0 ≤ z) (h0 : pt T x y z ≠ 0) : Good v sd (a / b) q (pt T x y z) :=
  leafOK_sound_of (fun _ _ h _ _ _ hp hq hr => Or.inr (zOK_sound hco hb h hp hq hr)) hE hX hl h hp hq hr h0

/-- All views with this support are positive multiples of `E`. -/
def edgeAt (E : V3) (T : Tri) (m : Msk) : Bool :=
  match ends T m with
  | none => false
  | some x => veq x.1 E && veq x.2 E

theorem edgeAt_sound {E : V3} (hE : ∀ t : ℝ, 0 < t → Rigid v sd (pt (E, E, E) t t t)) {T : Tri} {m : Msk} (h : edgeAt E T m = true)
    {p q' r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q') (hr : Wt m.2.2 r) : Rigid v sd (pt T p q' r) := by
  unfold edgeAt at h
  split at h
  · cases h
  · rename_i x hx
    obtain ⟨s, t, hs, ht, e⟩ := ends_sound hx hp hq hr
    rw [e]
    exact extraOK_sound (tab := []) (X := []) hE (by simp) (by simpa [extraOK] using h) hs ht

theorem rot_pt (T : Tri) (i : ℕ) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    ∃ p' q' r' : ℝ, 0 ≤ p' ∧ 0 ≤ q' ∧ 0 ≤ r' ∧ pt T p q r = pt (rot T i) p' q' r' := by
  match i with
  | 0 => exact ⟨p, q, r, hp, hq, hr, rfl⟩
  | 1 => exact ⟨q, r, p, hq, hr, hp, by simp only [pt, rot]; abel⟩
  | n + 2 => exact ⟨r, p, q, hr, hp, hq, by simp only [pt, rot]; abel⟩

theorem toR_comb {m y z : V3} {μ β γ : ℕ} (h : smul3 μ m = add3 (smul3 β y) (smul3 γ z)) :
    (μ : ℝ) • toR m = (β : ℝ) • toR y + (γ : ℝ) • toR z := by
  have h1 := congrArg toR h
  have e1 : toR (smul3 μ m) = (μ : ℝ) • toR m := by ext i; fin_cases i <;> simp [toR, smul3]
  have e2 : toR (add3 (smul3 β y) (smul3 γ z)) = (β : ℝ) • toR y + (γ : ℝ) • toR z := by ext i; fin_cases i <;> simp [toR, smul3, add3]
  rwa [e1, e2] at h1

theorem treeOK_sound {leaf : Tri → ℕ → Bool} {G : ℝ³ → Prop} (hG : ∀ {T : Tri} {k : ℕ}, leaf T k = true → ∀ {p q r : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r →
    pt T p q r ≠ 0 → G (pt T p q r)) {t : Tree} {T : Tri} (h : treeOK leaf t T = true) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h0 : pt T p q r ≠ 0) : G (pt T p q r) := by
  induction t generalizing T p q r with
  | leaf k => exact hG h hp hq hr h0
  | cut i m μ β γ t t' ihl ihr =>
    simp only [treeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hμ, hβ⟩, hγ⟩, hm⟩, hl⟩, hr'⟩ := h
    obtain ⟨p', q', s', hp', hq', hs', e⟩ := rot_pt T i hp hq hr
    rw [e] at h0 ⊢
    generalize rot T i = S at *
    obtain ⟨x, y, z⟩ := S
    have hm := toR_comb (veq_eq hm)
    have hμ : (0 : ℝ) < μ := by exact_mod_cast hμ
    have hβ : (0 : ℝ) < β := by exact_mod_cast hβ
    have hγ : (0 : ℝ) < γ := by exact_mod_cast hγ
    simp only at hm hl hr'
    rcases le_total (s' * β) (q' * γ) with hc | hc
    · have e1 : pt (x, y, z) p' q' s' = pt (x, y, m) p' (q' - s' * β / γ) (s' * μ / γ) := by
        have : (s' * μ / γ) • toR m = (s' / γ) • ((μ : ℝ) • toR m) := by rw [smul_smul]; congr 1; ring
        simp only [pt]
        rw [this, hm, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hγ.ne', sub_smul, show s' / γ * β = s' * β / γ by ring]
        abel
      rw [e1] at h0 ⊢
      exact ihl hl hp' (sub_nonneg.2 ((div_le_iff₀ hγ).2 hc)) (by positivity) h0
    · have e1 : pt (x, y, z) p' q' s' = pt (x, m, z) p' (q' * μ / β) (s' - q' * γ / β) := by
        have : (q' * μ / β) • toR m = (q' / β) • ((μ : ℝ) • toR m) := by rw [smul_smul]; congr 1; ring
        simp only [pt]
        rw [this, hm, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hβ.ne', sub_smul, show q' / β * γ = q' * γ / β by ring]
        abel
      rw [e1] at h0 ⊢
      exact ihr hr' hp' (by positivity) (sub_nonneg.2 ((div_le_iff₀ hβ).2 hc)) h0

theorem good_domain {leaf : Tri → ℕ → Bool} {G : ℝ³ → Prop} (hG : ∀ {T : Tri} {k : ℕ}, leaf T k = true → ∀ {p q r : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ r →
    pt T p q r ≠ 0 → G (pt T p q r)) {t : Tree} (h : treeOK leaf t ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true) {u : ℝ³} (h0 : u ≠ 0)
    (h1 : u 0 ≤ u 1) (h2 : u 1 ≤ u 2) (h3 : 0 ≤ u 1) : G u := by
  have e : u = pt ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) (u 1 - u 0) (u 2 - u 1) (u 1) := by
    ext i; fin_cases i <;> simp [pt, toR]
  rw [e] at h0 ⊢
  exact treeOK_sound hG h (sub_nonneg.2 h1) (sub_nonneg.2 h2) h3 h0

end Certificates

/-! ### Symmetries -/

variable {c : ℝ}

theorem Good.neg {u : ℝ³} (h : Good v sd c q (-u)) : Good v sd c q u := by
  rcases h with h | ⟨i, j, hij, c, h⟩
  · refine Or.inl fun ω τ h0 => (h ω τ h0).imp ?_ ?_
    · rintro ⟨m, hm, H⟩
      exact ⟨m, by simpa using hm, H⟩
    · rintro ⟨s, hs, hm, H⟩
      exact ⟨s, hs, by simpa using hm, H⟩
  · refine Or.inr ⟨i, j, hij, -c, ?_⟩
    rcases h with h | ⟨t, h1, h2, h⟩
    · exact Or.inl (by rw [neg_smul, ← h, neg_neg])
    · exact Or.inr ⟨t, h1, h2, by rw [neg_smul, ← h, neg_neg]⟩

def s₀ (x : ℝ³) : ℝ³ := !₂[x 1, x 0, x 2]
def s₁ (x : ℝ³) : ℝ³ := !₂[x 0, x 2, x 1]
def w₀ (x : V3) : V3 := (x.2.1, x.1, x.2.2)
def w₁ (x : V3) : V3 := (x.1, x.2.2, x.2.1)

/-- The map `w` permutes the vertices and the side rows. -/
def Sym7 (v : Fin nv → V3) (sd : List (V3 × Fin nv)) (w : V3 → V3) : Prop :=
  (∀ i, ∃ j, w (v i) = v j) ∧ ∀ s ∈ sd, ∃ t ∈ sd, w s.1 = t.1 ∧ w (v s.2) = v t.2

/-- A reflection `s` that permutes the vertices, the side rows and the edges at the apex keeps the property `Good`. -/
theorem Good.map {s : ℝ³ → ℝ³} (s2 : ∀ x, s (s x) = x) (si : ∀ x y, ⟪s x, y⟫ = ⟪x, s y⟫) (sc : ∀ x y, s (cross (-s x) y) = cross x (s y))
    (sa : ∀ x y, s (x + y) = s x + s y) (sm : ∀ (c : ℝ) x, s (c • x) = c • s x) {w : V3 → V3} (sw : ∀ a, s (toR a) = toR (w a)) (hv : Sym7 v sd w) {π : Equiv.Perm (Fin 3)}
    (he : ∀ i, s (q i) = q (π i)) {u : ℝ³} (h : Good v sd c q (s u)) : Good v sd c q u := by
  obtain ⟨hv, hsd⟩ := hv
  have hp : ∀ i, ∃ j, s (toR (v i)) = toR (v j) := fun i => (hv i).imp fun j h => by rw [sw, h]
  have ss : ∀ x y, s (x - y) = s x - s y := fun x y => by
    rw [sub_eq_add_neg, sa, ← neg_one_smul ℝ y, sm, neg_one_smul, ← sub_eq_add_neg]
  rcases h with h | ⟨i, j, hij, c', h⟩
  · refine Or.inl fun ω τ h0 => ?_
    have h0' : -s ω ≠ 0 := by
      intro h
      apply h0
      rw [← s2 ω, neg_eq_zero.1 h, ← zero_smul ℝ (0 : ℝ³), sm, zero_smul, zero_smul]
    rcases h (-s ω) (s τ) h0' with ⟨m, hm, H⟩ | ⟨x, hx, hm, H⟩
    · refine Or.inl ⟨s m, by rw [si]; exact hm, fun i hi => ?_⟩
      obtain ⟨k, hk⟩ := hp i
      have h1 := H k fun j => by
        obtain ⟨l, hl⟩ := hp j
        have h2 := hi l
        rw [si, si, ← hl, s2, hk] at h2
        exact h2
      have e : s (cross ω (toR (v i))) = cross (-s ω) (toR (v k)) := by rw [← s2 (cross (-s ω) (toR (v k))), sc, ← hk, s2]
      rw [si, sa, e]
      exact h1
    · obtain ⟨y, hy, e1, e2⟩ := hsd x hx
      refine Or.inr ⟨y, hy, by rw [← e1, ← sw, si]; exact hm, ?_⟩
      have e : s (cross ω (toR (v y.2))) = cross (-s ω) (toR (v x.2)) := by
        rw [← s2 (cross (-s ω) (toR (v x.2))), sc, sw, e2]
      rw [← e1, ← sw, si, sa, e]
      exact H
  · refine Or.inr ⟨π i, π j, fun h => hij (π.injective h), c', ?_⟩
    rcases h with h | ⟨t, h1, h2, h⟩
    · exact Or.inl (by rw [← he, ← he, ← ss, ← sm, ← h, s2])
    · exact Or.inr ⟨t, h1, h2, by rw [← he, ← he, ← sm t, ← ss, ← sm, ← h, s2]⟩

theorem Good.swap₀ (hv : Sym7 v sd w₀) (he : ∀ i, s₀ (q i) = q (Equiv.swap 0 1 i)) {u : ℝ³}
    (h : Good v sd c q (s₀ u)) : Good v sd c q u := by
  refine Good.map (s := s₀) (π := Equiv.swap 0 1) ?_ ?_ ?_ ?_ ?_ ?_ hv he h
  · intro x; ext i; fin_cases i <;> simp [s₀]
  · intro x y; simp only [inner3]; simp [s₀]; ring
  · intro x y; ext i; fin_cases i <;> simp [s₀, cross] <;> ring
  · intro x y; ext i; fin_cases i <;> simp [s₀]
  · intro c x; ext i; fin_cases i <;> simp [s₀]
  · intro a; ext i; fin_cases i <;> simp [s₀, w₀, toR]

theorem Good.swap₁ (hv : Sym7 v sd w₁) (he : ∀ i, s₁ (q i) = q (Equiv.swap 1 2 i)) {u : ℝ³}
    (h : Good v sd c q (s₁ u)) : Good v sd c q u := by
  refine Good.map (s := s₁) (π := Equiv.swap 1 2) ?_ ?_ ?_ ?_ ?_ ?_ hv he h
  · intro x; ext i; fin_cases i <;> simp [s₁]
  · intro x y; simp only [inner3]; simp [s₁]; ring
  · intro x y; ext i; fin_cases i <;> simp [s₁, cross] <;> ring
  · intro x y; ext i; fin_cases i <;> simp [s₁]
  · intro c x; ext i; fin_cases i <;> simp [s₁]
  · intro a; ext i; fin_cases i <;> simp [s₁, w₁, toR]

theorem s₀_ne {u : ℝ³} (h : u ≠ 0) : s₀ u ≠ 0 := by
  intro h1
  apply h
  have a := congrArg (fun x : ℝ³ => x 0) h1
  have b := congrArg (fun x : ℝ³ => x 1) h1
  have c := congrArg (fun x : ℝ³ => x 2) h1
  ext i; fin_cases i <;> simp_all [s₀]

theorem s₁_ne {u : ℝ³} (h : u ≠ 0) : s₁ u ≠ 0 := by
  intro h1
  apply h
  have a := congrArg (fun x : ℝ³ => x 0) h1
  have b := congrArg (fun x : ℝ³ => x 1) h1
  have c := congrArg (fun x : ℝ³ => x 2) h1
  ext i; fin_cases i <;> simp_all [s₁]

/-- **The fundamental domain is enough.** -/
theorem good_all (h₀ : Sym7 v sd w₀) (h₁ : Sym7 v sd w₁) (e₀ : ∀ i, s₀ (q i) = q (Equiv.swap 0 1 i)) (e₁ : ∀ i, s₁ (q i) = q (Equiv.swap 1 2 i))
    (dom : ∀ u : ℝ³, u ≠ 0 → u 0 ≤ u 1 → u 1 ≤ u 2 → 0 ≤ u 1 → Good v sd c q u) {u : ℝ³} (h0 : u ≠ 0) : Good v sd c q u := by
  have sorted : ∀ {u : ℝ³}, u ≠ 0 → u 0 ≤ u 1 → u 1 ≤ u 2 → Good v sd c q u := by
    intro u h0 h1 h2
    rcases le_total 0 (u 1) with h | h
    · exact dom _ h0 h1 h2 h
    · -- `-u`, with the coordinates in the opposite order
      refine Good.neg (Good.swap₀ h₀ e₀ (Good.swap₁ h₁ e₁ (Good.swap₀ h₀ e₀ (dom _ ?_ ?_ ?_ ?_))))
      · exact s₀_ne (s₁_ne (s₀_ne (neg_ne_zero.2 h0)))
      · simpa [s₀, s₁] using h2
      · simpa [s₀, s₁] using h1
      · simpa [s₀, s₁] using h
  have half : ∀ {u : ℝ³}, u ≠ 0 → u 0 ≤ u 1 → Good v sd c q u := by
    intro u h0 h1
    rcases le_total (u 1) (u 2) with h2 | h2
    · exact sorted h0 h1 h2
    rcases le_total (u 0) (u 2) with h3 | h3
    · exact Good.swap₁ h₁ e₁ (sorted (s₁_ne h0) (by simpa [s₁] using h3) (by simpa [s₁] using h2))
    · exact Good.swap₁ h₁ e₁ (Good.swap₀ h₀ e₀ (sorted (s₀_ne (s₁_ne h0)) (by simpa [s₀, s₁] using h3) (by simpa [s₀, s₁] using h1)))
  rcases le_total (u 0) (u 1) with h | h
  · exact half h0 h
  · exact Good.swap₀ h₀ e₀ (half (s₀_ne h0) (by simpa [s₀] using h))

/-- Rigidity does not depend on the scale and the order of the vertices. -/
theorem rigidAt_scale {ι κ : Type*} {v : ι → ℝ³} {w : κ → ℝ³} {k : ℝ} (hk : 0 < k) {f : κ → ι} (hf : Function.Surjective f)
    (hw : ∀ i, w i = k • v (f i)) {u : ℝ³} (h : RigidAt v u) : RigidAt w u := by
  intro ω τ h0
  obtain ⟨m, hm, H⟩ := h ω (k⁻¹ • τ) h0
  refine ⟨m, hm, fun i hi => ?_⟩
  have h1 := H (f i) fun j => by
    obtain ⟨l, rfl⟩ := hf j
    have h2 := hi l
    rw [hw, hw, real_inner_smul_right, real_inner_smul_right] at h2
    exact le_of_mul_le_mul_left h2 hk
  have e : cross ω (w i) + τ = k • (cross ω (v (f i)) + k⁻¹ • τ) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, hw]
    congr 1
    ext j; fin_cases j <;> simp [cross] <;> ring
  rw [e, real_inner_smul_right]
  exact mul_pos hk h1

end RigidCells
