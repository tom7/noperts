module

public import MinimalityExtra.SeptopertM18RigidCheck
public import MinimalityExtra.ThreefoldNear

/-!
# The SeptopertM18 is rigid to first order at every view that is not degenerate

The certificates of `RigidData` are combined: the tree covers a fundamental domain of the symmetries (`good_domain`), the view along an edge is
separate (`edge_view`), and the permutations of the coordinates and `u ↦ -u` give all other views (`good_all`). `rigidAt_m18` is the
hypothesis `hrig` of `ThreefoldNear.not_isRupert_near_m18`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace M18Rigid

open Robust MinimalityExtra MinimalityExtra.NearCover ThreefoldNear

noncomputable def pts (i : Fin 7) : ℝ³ := toR (vtx i)

def Good (u : ℝ³) : Prop := RigidAt pts u ∨ Degenerate (22 / 64) edgesM18 u

/-! ### Degenerate views -/

theorem deg_arc {i j k : Fin 3} (hij : i ≠ j) {u : ℝ³} {x y z : ℝ} (hu : u = x • edgesM18 i + y • edgesM18 j + z • edgesM18 k) (hz : z = 0)
    (h : (x ≤ 0 ∧ 0 ≤ y ∧ -(64 * x) ≤ 22 * y) ∨ (0 ≤ x ∧ y ≤ 0 ∧ 64 * x ≤ -(22 * y))) : Degenerate (22 / 64) edgesM18 u := by
  subst hz
  refine ⟨i, j, hij, y, Or.inr ⟨-x / y, ?_, ?_, ?_⟩⟩
  · rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact div_nonneg (by linarith) h2
    · exact div_nonneg_of_nonpos (by linarith) h2
  · rcases eq_or_ne y 0 with rfl | hy
    · norm_num
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [div_le_iff₀ (lt_of_le_of_ne h2 hy.symm)]; linarith
      · rw [div_le_iff_of_neg (lt_of_le_of_ne h2 hy)]; linarith
  · rw [hu]
    rcases eq_or_ne y 0 with rfl | hy
    · have : x = 0 := by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
      simp [this]
    · rw [smul_sub, smul_smul, mul_div_cancel₀ _ hy]; module

theorem deg_mirror {i j k : Fin 3} (hij : i ≠ j) {u : ℝ³} {x y z : ℝ} (hu : u = x • edgesM18 i + y • edgesM18 j + z • edgesM18 k)
    (hz : z = 0) (h : x + y = 0) : Degenerate (22 / 64) edgesM18 u := by
  refine ⟨i, j, hij, x, Or.inl ?_⟩
  rw [hu, hz, show y = -x by linarith]; module

/-- The edges at the apex, times 3. -/
def ed : Fin 3 → V3 := ![(-1, 2, 2), (2, -1, 2), (2, 2, -1)]

theorem expand (u : ℝ³) : u = (ip (ed 0) u / 3) • edgesM18 0 + (ip (ed 1) u / 3) • edgesM18 1 + (ip (ed 2) u / 3) • edgesM18 2 := by
  ext i
  fin_cases i <;> simp [ip, ed, edgesM18] <;> ring

theorem expand' {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u : ℝ³) :
    u = (ip (ed i) u / 3) • edgesM18 i + (ip (ed j) u / 3) • edgesM18 j + (ip (ed k) u / 3) • edgesM18 k := by
  have key : ∀ f : Fin 3 → ℝ³, f i + f j + f k = f 0 + f 1 + f 2 := by
    intro f
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)
  exact (expand u).trans (key fun i => (ip (ed i) u / 3) • edgesM18 i).symm

def arcF (s : ℤ) (i j k : Fin 3) : List V3 :=
  [ed k, neg (ed k), smul3 (-s) (ed i), smul3 s (ed j), smul3 s (add3 (smul3 11 (ed j)) (smul3 32 (ed i)))]
def mirF (i j k : Fin 3) : List V3 := [ed k, neg (ed k), add3 (ed i) (ed j), neg (add3 (ed i) (ed j))]
def perms : List (Fin 3 × Fin 3 × Fin 3) := [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- All views with this support are degenerate. -/
def zOK (T : Tri) (m : Msk) : Bool :=
  perms.any fun π => (arcF 1 π.1 π.2.1 π.2.2).all (nnOn T m) || (arcF (-1) π.1 π.2.1 π.2.2).all (nnOn T m) ||
    (mirF π.1 π.2.1 π.2.2).all (nnOn T m)

theorem ip_smul3 (k : ℤ) (f : V3) (u : ℝ³) : ip (smul3 k f) u = k * ip f u := by simp [ip, smul3]; ring

theorem perms_ne : ∀ π ∈ perms, π.1 ≠ π.2.1 ∧ π.1 ≠ π.2.2 ∧ π.2.1 ≠ π.2.2 := by decide

theorem zOK_sound {T : Tri} {m : Msk} (h : zOK T m = true) {p q r : ℝ} (hp : Wt m.1 p) (hq : Wt m.2.1 q) (hr : Wt m.2.2 r) :
    Degenerate (22 / 64) edgesM18 (pt T p q r) := by
  have nn : ∀ {f}, nnOn T m f = true → 0 ≤ ip f (pt T p q r) := fun h => nnOn_ip h hp hq hr
  simp only [zOK, List.any_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨i, j, k⟩, hπ, h⟩ := h
  obtain ⟨hij, hik, hjk⟩ := perms_ne _ hπ
  have hu := expand' hij hik hjk (pt T p q r)
  simp only [arcF, mirF, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
  rcases h with (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩) | ⟨h1, h2, h3, h4⟩
  · have h1 := nn h1; have h2 := nn h2; have h3 := nn h3; have h4 := nn h4; have h5 := nn h5
    simp only [ip_neg, ip_smul3, ip_add3] at h1 h2 h3 h4 h5
    push_cast at h1 h2 h3 h4 h5
    exact deg_arc hij hu (by linarith) (Or.inl ⟨by linarith, by linarith, by linarith⟩)
  · have h1 := nn h1; have h2 := nn h2; have h3 := nn h3; have h4 := nn h4; have h5 := nn h5
    simp only [ip_neg, ip_smul3, ip_add3] at h1 h2 h3 h4 h5
    push_cast at h1 h2 h3 h4 h5
    exact deg_arc hij hu (by linarith) (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · have h1 := nn h1; have h2 := nn h2; have h3 := nn h3; have h4 := nn h4
    simp only [ip_neg, ip_add3] at h1 h2 h3 h4
    exact deg_mirror hij hu (by linarith) (by linarith)

/-! ### The view along an edge

At the view `(-6, 8, 21)` the vertices 2 and 4 have the same shadow. In a direction `m` in which they are extreme both have to move outward. The
one that moves less is known from the sign of a linear form of `ω`. There are two such directions, so there are four cases. -/

def eV : V3 := (-6, 8, 21)
def full : Msk := (true, true, true)

/-- The row ends at the vertex `p` with the shadow of `q`, and `q` moves at least as much as `p` if `0 ≤ g · ω` for `g ∈ H`. -/
def pairOK (H : List V3) (p q : Fin 7) (r : Rw) : Bool :=
  decide (r.p = p) && rowOK [q] (eV, eV, eV) full r &&
    H.any fun g => [1, 14, 27].any fun k => veq (cr (sub (vtx q) (vtx p)) (cr r.c eV)) (smul3 k g)

def edgeOK (C : Cell) (H : List V3) : Bool :=
  veq C.a eV && veq C.b eV && veq C.c eV && decide (full ∈ C.ms) && loadsOK tab C &&
    [C.U₀, C.U₁, C.U₂].all (setOK (fun r => rowOK [] (eV, eV, eV) full r || pairOK H 2 4 r || pairOK H 4 2 r) tab)

theorem pair_val (c P Q : V3) (t : ℝ) (ω τ : ℝ³) :
    val c Q (pt (eV, eV, eV) t t t) ω τ - val c P (pt (eV, eV, eV) t t t) ω τ = 3 * t * ip (cr (sub Q P) (cr c eV)) ω := by
  rw [val_eq, val_eq]; simp [ip, sub, cr, toR, pt, eV]; ring

theorem pair_out {H : List V3} {p q : Fin 7} {r : Rw} (h : pairOK H p q r = true) {t : ℝ} (ht : 0 < t) {ω τ : ℝ³}
    (hH : ∀ g ∈ H, 0 ≤ ip g ω) (hv : 0 < val r.c (vtx r.p) (pt (eV, eV, eV) t t t) ω τ) : Out (pt (eV, eV, eV) t t t) ω τ := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨rfl, h1⟩, g, hg, k, hk, h2⟩ := h
  refine rowOK_out h1 (show Wt true t from ht) (show Wt true t from ht) (show Wt true t from ht) hv fun j hj => ?_
  rw [List.mem_singleton.1 hj, ← sub_nonneg, pair_val, veq_eq h2, ip_smul3]
  have hk0 : (0 : ℝ) ≤ k := by
    have : 0 ≤ k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    exact_mod_cast this
  have := mul_nonneg hk0 (hH g hg)
  positivity

theorem edge_out {C : Cell} {H : List V3} (h : edgeOK C H = true) {t : ℝ} (ht : 0 < t) {ω : ℝ³} (h0 : ω ≠ 0)
    (hH : ∀ g ∈ H, 0 ≤ ip g ω) (τ : ℝ³) : Out (pt (eV, eV, eV) t t t) ω τ := by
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

/-- The forms whose signs separate the four cases. -/
def g₀ : V3 := (-379, -216, -26)
def g₁ : V3 := (-457, 429, -294)

theorem edge_ok : all2 (fun σ k => edgeOK (edgeCells.getD k ⟨eV, eV, eV, [], 0, 0, 0, []⟩) [smul3 σ.1 g₀, smul3 σ.2.1 g₁])
    [(1, 1, 0), (-1, 1, 0), (1, -1, 0), (-1, -1, 0)] [0, 1, 2, 3] = true := by decide +kernel

theorem edge_view {t : ℝ} (ht : 0 < t) : RigidAt pts (pt (eV, eV, eV) t t t) := by
  intro ω τ h0
  have key : ∀ s : V3, s ∈ [((1, 1, 0) : V3), (-1, 1, 0), (1, -1, 0), (-1, -1, 0)] → 0 ≤ s.1 * ip g₀ ω → 0 ≤ s.2.1 * ip g₁ ω →
      Out (pt (eV, eV, eV) t t t) ω τ := by
    intro s hs h1 h2
    obtain ⟨k, hk⟩ := all2_sound edge_ok hs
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

/-- The two corners are those of an extra cell, or both are the view along an edge. -/
def extraOK (x : V3 × V3) : Bool :=
  (veq x.1 eV && veq x.2 eV) || (extra0 ++ extra1).any fun C => decide (full ∈ C.ms) && veq C.b C.c &&
    ((veq C.a x.1 && veq C.b x.2) || (veq C.a x.2 && veq C.b x.1))

theorem extraOK_sound {x : V3 × V3} (h : extraOK x = true) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    RigidAt pts (s • toR x.1 + t • toR x.2) := by
  obtain ⟨x, y⟩ := x
  simp only [extraOK, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨C, hC, ⟨hm, hb⟩, h⟩
  · obtain rfl := veq_eq h1
    obtain rfl := veq_eq h2
    have := edge_view (t := (s + t) / 3) (by positivity)
    have e : s • toR eV + t • toR eV = pt (eV, eV, eV) ((s + t) / 3) ((s + t) / 3) ((s + t) / 3) := by rw [pt]; module
    rw [e]; exact this
  · obtain ⟨k1, k2⟩ := extra_ok C hC
    have key : ∀ {s t : ℝ}, 0 < s → 0 < t → RigidAt pts (s • toR C.a + t • toR C.b) := by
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

def leafOK (l : List Cell) (T : Tri) (k : ℕ) : Bool :=
  match getC l k with
  | none => false
  | some C => veq C.a T.1 && veq C.b T.2.1 && veq C.c T.2.2 && msks.all fun m => decide (m ∈ C.ms) || zOK T m ||
      match ends T m with
      | none => false
      | some x => extraOK x

def rot (T : Tri) : ℕ → Tri
  | 0 => T
  | 1 => (T.2.1, T.2.2, T.1)
  | _ => (T.2.2, T.1, T.2.1)

def treeOK (l : List Cell) : Tree → Tri → Bool
  | .leaf k, T => leafOK l T k
  | .cut i m μ β γ t t', T =>
    decide (0 < μ) && decide (0 < β) && decide (0 < γ) &&
      veq (smul3 μ m) (add3 (smul3 β (rot T i).2.1) (smul3 γ (rot T i).2.2)) &&
      treeOK l t ((rot T i).1, (rot T i).2.1, m) && treeOK l t' ((rot T i).1, m, (rot T i).2.2)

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

theorem leafOK_sound {l : List Cell} (hl : ∀ C ∈ l, loadsOK tab C = true ∧ rowsOK tab C = true) {T : Tri} {k : ℕ}
    (h : leafOK l T k = true) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h0 : pt T p q r ≠ 0) : Good (pt T p q r) := by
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
    · exact Or.inr (zOK_sound h wp wq wr)
    · left
      split at h
      · cases h
      · rename_i x hx
        obtain ⟨s, t, hs, ht, e⟩ := ends_sound hx wp wq wr
        rw [e]
        exact extraOK_sound h hs ht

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

theorem treeOK_sound {l : List Cell} (hc : ∀ C ∈ l, loadsOK tab C = true ∧ rowsOK tab C = true) {t : Tree} {T : Tri}
    (h : treeOK l t T = true) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h0 : pt T p q r ≠ 0) : Good (pt T p q r) := by
  induction t generalizing T p q r with
  | leaf k => exact leafOK_sound hc h hp hq hr h0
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

theorem tree_ok : treeOK (cells0 ++ cells1 ++ cells2 ++ cells3) tree ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) = true := by decide +kernel

theorem good_domain {u : ℝ³} (h0 : u ≠ 0) (h1 : u 0 ≤ u 1) (h2 : u 1 ≤ u 2) (h3 : 0 ≤ u 1) : Good u := by
  have e : u = pt ((-1, 0, 0), (0, 0, 1), (1, 1, 1)) (u 1 - u 0) (u 2 - u 1) (u 1) := by
    ext i; fin_cases i <;> simp [pt, toR]
  rw [e] at h0 ⊢
  exact treeOK_sound cells_ok tree_ok (sub_nonneg.2 h1) (sub_nonneg.2 h2) h3 h0

/-! ### Symmetries -/

theorem Good.neg {u : ℝ³} (h : Good (-u)) : Good u := by
  rcases h with h | ⟨i, j, hij, c, h⟩
  · refine Or.inl fun ω τ h0 => ?_
    obtain ⟨m, hm, H⟩ := h ω τ h0
    exact ⟨m, by simpa using hm, H⟩
  · refine Or.inr ⟨i, j, hij, -c, ?_⟩
    rcases h with h | ⟨t, h1, h2, h⟩
    · exact Or.inl (by rw [neg_smul, ← h, neg_neg])
    · exact Or.inr ⟨t, h1, h2, by rw [neg_smul, ← h, neg_neg]⟩

def s₀ (x : ℝ³) : ℝ³ := !₂[x 1, x 0, x 2]
def s₁ (x : ℝ³) : ℝ³ := !₂[x 0, x 2, x 1]

/-- A reflection `s` that permutes the vertices and the edges at the apex keeps the property `Good`. -/
theorem Good.map {s : ℝ³ → ℝ³} (s2 : ∀ x, s (s x) = x) (si : ∀ x y, ⟪s x, y⟫ = ⟪x, s y⟫) (sc : ∀ x y, s (cross (-s x) y) = cross x (s y))
    (sa : ∀ x y, s (x + y) = s x + s y) (sm : ∀ (c : ℝ) x, s (c • x) = c • s x) (hp : ∀ i, ∃ j, s (pts i) = pts j) {π : Equiv.Perm (Fin 3)}
    (he : ∀ i, s (edgesM18 i) = edgesM18 (π i)) {u : ℝ³} (h : Good (s u)) : Good u := by
  have ss : ∀ x y, s (x - y) = s x - s y := fun x y => by
    rw [sub_eq_add_neg, sa, ← neg_one_smul ℝ y, sm, neg_one_smul, ← sub_eq_add_neg]
  rcases h with h | ⟨i, j, hij, c, h⟩
  · refine Or.inl fun ω τ h0 => ?_
    have h0' : -s ω ≠ 0 := by
      intro h
      apply h0
      rw [← s2 ω, neg_eq_zero.1 h, ← zero_smul ℝ (0 : ℝ³), sm, zero_smul, zero_smul]
    obtain ⟨m, hm, H⟩ := h (-s ω) (s τ) h0'
    refine ⟨s m, by rw [si]; exact hm, fun i hi => ?_⟩
    obtain ⟨k, hk⟩ := hp i
    have h1 := H k fun j => by
      obtain ⟨l, hl⟩ := hp j
      have h2 := hi l
      rw [si, si, ← hl, s2, hk] at h2
      exact h2
    have e : s (cross ω (pts i)) = cross (-s ω) (pts k) := by rw [← s2 (cross (-s ω) (pts k)), sc, ← hk, s2]
    rw [si, sa, e]
    exact h1
  · refine Or.inr ⟨π i, π j, fun h => hij (π.injective h), c, ?_⟩
    rcases h with h | ⟨t, h1, h2, h⟩
    · exact Or.inl (by rw [← he, ← he, ← ss, ← sm, ← h, s2])
    · exact Or.inr ⟨t, h1, h2, by rw [← he, ← he, ← sm t, ← ss, ← sm, ← h, s2]⟩

theorem Good.swap₀ {u : ℝ³} (h : Good (s₀ u)) : Good u := by
  refine Good.map (s := s₀) (π := Equiv.swap 0 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x; ext i; fin_cases i <;> simp [s₀]
  · intro x y; simp only [inner3]; simp [s₀]; ring
  · intro x y; ext i; fin_cases i <;> simp [s₀, cross] <;> ring
  · intro x y; ext i; fin_cases i <;> simp [s₀]
  · intro c x; ext i; fin_cases i <;> simp [s₀]
  · intro i
    refine ⟨![1, 0, 2, 4, 3, 5, 6] i, ?_⟩
    fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, pts, vtx, toR]
  · intro i
    fin_cases i <;> ext k <;> fin_cases k <;> simp [s₀, edgesM18, Equiv.swap_apply_def]

theorem Good.swap₁ {u : ℝ³} (h : Good (s₁ u)) : Good u := by
  refine Good.map (s := s₁) (π := Equiv.swap 1 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro x; ext i; fin_cases i <;> simp [s₁]
  · intro x y; simp only [inner3]; simp [s₁]; ring
  · intro x y; ext i; fin_cases i <;> simp [s₁, cross] <;> ring
  · intro x y; ext i; fin_cases i <;> simp [s₁]
  · intro c x; ext i; fin_cases i <;> simp [s₁]
  · intro i
    refine ⟨![0, 2, 1, 3, 5, 4, 6] i, ?_⟩
    fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, pts, vtx, toR]
  · intro i
    fin_cases i <;> ext k <;> fin_cases k <;> simp [s₁, edgesM18, Equiv.swap_apply_def]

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

theorem good_sorted {u : ℝ³} (h0 : u ≠ 0) (h1 : u 0 ≤ u 1) (h2 : u 1 ≤ u 2) : Good u := by
  rcases le_total 0 (u 1) with h | h
  · exact good_domain h0 h1 h2 h
  · -- `-u`, with the coordinates in the opposite order
    refine Good.neg (Good.swap₀ (Good.swap₁ (Good.swap₀ (good_domain ?_ ?_ ?_ ?_))))
    · exact s₀_ne (s₁_ne (s₀_ne (neg_ne_zero.2 h0)))
    · simpa [s₀, s₁] using h2
    · simpa [s₀, s₁] using h1
    · simpa [s₀, s₁] using h

theorem good_half {u : ℝ³} (h0 : u ≠ 0) (h1 : u 0 ≤ u 1) : Good u := by
  rcases le_total (u 1) (u 2) with h2 | h2
  · exact good_sorted h0 h1 h2
  rcases le_total (u 0) (u 2) with h3 | h3
  · exact Good.swap₁ (good_sorted (s₁_ne h0) (by simpa [s₁] using h3) (by simpa [s₁] using h2))
  · exact Good.swap₁ (Good.swap₀ (good_sorted (s₀_ne (s₁_ne h0)) (by simpa [s₀, s₁] using h3) (by simpa [s₀, s₁] using h1)))

theorem good_all {u : ℝ³} (h0 : u ≠ 0) : Good u := by
  rcases le_total (u 0) (u 1) with h | h
  · exact good_half h0 h
  · exact Good.swap₀ (good_half (s₀_ne h0) (by simpa [s₀] using h))

/-! ### The solid `cap` -/

theorem cap_eq (i : Fin 7) : cap (64 / 81) (22 / 81) edgesM18 i = (1 / 27 : ℝ) • pts (![6, 0, 1, 2, 3, 4, 5] i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [cap, ArcCap.capSolid, edgesM18, pts, vtx, toR] <;> norm_num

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

/-- **The SeptopertM18 is rigid to first order at every view**, except the normals of its three mirrors and the views
`q j - t (q i)`, `0 ≤ t ≤ 11 / 32`, for its edges `q i` at the apex. -/
theorem rigidAt_m18 (u : ℝ³) (h0 : u ≠ 0) (h : ¬ Degenerate (22 / 64) edgesM18 u) : RigidAt (cap (64 / 81) (22 / 81) edgesM18) u :=
  rigidAt_scale (by norm_num) (by decide) cap_eq ((good_all h0).resolve_right h)

/-- **Symmetric solids near the SeptopertM18 with angles of at least 90 degrees at the apex are Noperts**, if the SeptopertM18 has only trivial fits,
even with contact. This is `not_isRupert_near_m18` without the hypothesis of rigidity. -/
theorem not_isRupert_near_m18_of_fits
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g s : ℝ) (a : ℝ³) (p : Fin 3 → ℝ³), |x - 64 / 81| < ε → |z - 22 / 81| < ε → |g| < ε → g ≤ 0 → 0 < s →
      Sym g p → (∀ i, ‖p i - edgesM18 i‖ < ε) → ¬ IsRupert (Finset.univ.image fun i => a + s • cap x z p i) :=
  not_isRupert_near_m18 hfit rigidAt_m18

end M18Rigid
