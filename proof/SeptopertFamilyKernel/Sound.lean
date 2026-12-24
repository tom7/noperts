module

public import MathlibSubset
public import SeptopertFamilyKernel.Leaf

/-!
# The kernel checker is correct

`Claim X t x`: if the displacement `x` lies in a leaf of the tree `t` that is not skipped, it opens the solid `X`. The test of a tree proves this
(`claim_of_check`), and the claims of two parts of a tree can be put together (`Claim.merge`).
-/

@[expose] public section

namespace NearSept.Kernel
open DoubleDescription NearSept.Cube Minimality SymOpen SymReq
attribute [local instance] Classical.propDecidable

theorem forceL_eq : ∀ (L : List ℕ) (k : List ℕ → Bool), forceL L k = k L
  | [], _ => rfl
  | n :: L, k => by rw [forceL, fN_eq, forceL_eq L]

theorem forceLL_eq : ∀ (L : List (List ℕ)) (k : List (List ℕ) → Bool), forceLL L k = k L
  | [], _ => rfl
  | n :: L, k => by rw [forceLL, forceL_eq, forceLL_eq L]

/-- What a tree says about the displacement `x`. -/
def Claim (X : Fin 7 → ℝ³) : KTree → (Fin 6 → ℝ) → Prop
  | .l _, x => Served X (-oddD (velA x) (velB x))
  | .skip, _ => True
  | .c D s t, x => ((fm D).form x ≤ 0 → Claim X s x) ∧ (0 ≤ (fm D).form x → Claim X t x)

theorem claim_of_check {M : Mem} (hM : small M = true) {H : List (List KHold)} {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) {x : Fin 6 → ℝ} (h0 : x ≠ 0) :
    ∀ {T : KTree} {K : List V6} {R : List Ra}, GoodK K R → (∀ h ∈ K, 0 ≤ h.form x) → check (packsOf M) H T K.length R = true → Claim (M.pt t) T x
  | .skip, _, _, _, _, _ => trivial
  | .l D, K, R, hG, hx, h => by
    obtain ⟨w, hw, T, hT⟩ := leaf_sound hM hG.good h ht
    obtain ⟨ω, τ, ho⟩ := (opening_of_hull hT (hG.gen.hull x (sat_forms.mpr hx))).resolve_left h0
    exact ⟨w, T, ω, τ, hw, ho⟩
  | .c D s s', K, R, hG, hx, h => by
    rw [check] at h
    simp only [fN_eq] at h
    obtain ⟨⟨R₁, h1, h2⟩, R₂, h3, h4⟩ := cut_spec hG h
    exact ⟨fun hu => claim_of_check hM ht h0 h2 (has_cons hx (by rw [V6.form_neg]; linarith)) h1,
      fun hu => claim_of_check hM ht h0 h4 (has_cons hx hu) h3⟩

/-! ## Parts of a tree -/

/-- Two parts of one tree together. -/
def KTree.merge : KTree → KTree → KTree
  | .skip, t => t
  | .l D, _ => .l D
  | .c D s t, .c D' s' t' => match D.beq D' with
    | true => .c D (merge s s') (merge t t')
    | false => .skip
  | .c D s t, _ => .c D s t

/-- No leaf is skipped. -/
def KTree.full : KTree → Bool
  | .skip => false
  | .l _ => true
  | .c _ s t => full s && full t

theorem Claim.merge {X : Fin 7 → ℝ³} {x : Fin 6 → ℝ} : ∀ {s t : KTree}, Claim X s x → Claim X t x → Claim X (s.merge t) x
  | .skip, _, _, h => by rwa [KTree.merge]
  | .l _, _, h, _ => by rwa [KTree.merge]
  | .c D s t, .c D' s' t', h, h' => by
    rw [KTree.merge]
    split
    · next e =>
      cases Nat.eq_of_beq_eq_true e
      exact ⟨fun hu => (h.1 hu).merge (h'.1 hu), fun hu => (h.2 hu).merge (h'.2 hu)⟩
    · trivial
  | .c _ _ _, .l _, h, _ => by simpa only [KTree.merge] using h
  | .c _ _ _, .skip, h, _ => by simpa only [KTree.merge] using h

theorem Claim.served {X : Fin 7 → ℝ³} {x : Fin 6 → ℝ} : ∀ {t : KTree}, t.full = true → Claim X t x → Served X (-oddD (velA x) (velB x))
  | .skip, h, _ => by simp [KTree.full] at h
  | .l _, _, h => h
  | .c D s t, h, h' => by
    simp only [KTree.full, Bool.and_eq_true] at h
    rcases le_total ((fm D).form x) 0 with hu | hu
    · exact (h'.1 hu).served h.1
    · exact (h'.2 hu).served h.2

/-! ## Orthants -/

/-- `1` or `-1`. -/
def sg (s i : ℕ) : ℤ := if s / 2 ^ i % 2 = 0 then -1 else 1

/-- The rows of an orthant, with the dual rays. -/
def rowsL (s : ℕ) : List (ℤ × V6 × V6) := [⟨sg s 0, 0, 0, 0, 0, 0⟩, ⟨0, sg s 1, 0, 0, 0, 0⟩, ⟨0, 0, sg s 2, 0, 0, 0⟩, ⟨0, 0, 0, sg s 3, 0, 0⟩,
  ⟨0, 0, 0, 0, sg s 4, 0⟩, ⟨0, 0, 0, 0, 0, sg s 5⟩].map fun v => (1, v, v)

def rowsO (s : ℕ) : List V6 := (rowsL s).map fun q => q.2.1

theorem rowsL_ok : ∀ s < 64, basisOK 1 (rowsL s) = true ∧ (orthant s).map rv = (rowsL s).map (fun q => q.2.2) := by decide +kernel

theorem orthant_ok : ∀ s < 64, ∀ r ∈ orthant s, r.p < 2 ^ 1344 ∧ (∀ i < 7, dg r.p i < 2 ^ 62) ∧
    crd r 0 + crd r 1 + crd r 2 + crd r 3 + crd r 4 + crd r 5 + crd r 6 = 0 ∧
    |crd r 0| + |crd r 1| + |crd r 2| + |crd r 3| + |crd r 4| + |crd r 5| ≤ r.s ∧ r.n = nz (rowsO s) (rv r) := by decide +kernel

theorem orthant_good {s : ℕ} (hs : s < 64) : GoodK (rowsO s) (orthant s) := by
  obtain ⟨h1, h2⟩ := rowsL_ok s hs
  refine ⟨?_, fun r hr => ?_⟩
  · have h3 := (basis_good h1).gen
    refine (Set.ext fun x => ?_ : vecs (orthant s) = Cube.rays _) ▸ h3
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.mp (h2 ▸ List.mem_map_of_mem hr : rv r ∈ (rowsL s).map fun q => q.2.2)
      exact ⟨_, List.mem_map_of_mem hq, by rw [← e]⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      obtain ⟨r, hr, e⟩ := List.mem_map.mp (h2 ▸ List.mem_map_of_mem hq : q.2.2 ∈ (orthant s).map rv)
      exact ⟨r, hr, by rw [e]⟩
  · obtain ⟨a, b, c, d, e⟩ := orthant_ok s hs r hr
    exact ⟨a, b, c, d, e⟩

/-- The claim of a tree for all displacements of the orthant `s` and all solids of a cube. -/
def Part (M : Mem) (s : ℕ) (T : KTree) : Prop :=
  ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → ∀ x : Fin 6 → ℝ, x ≠ 0 → (∀ h ∈ rowsO s, 0 ≤ h.form x) → Claim (M.pt t) T x

theorem Part.merge {M : Mem} {s : ℕ} {T T' : KTree} (h : Part M s T) (h' : Part M s T') : Part M s (T.merge T') :=
  fun t ht x h0 hx => (h t ht x h0 hx).merge (h' t ht x h0 hx)

theorem parts_of_orthants {M : Mem} (hM : small M = true) {H : List (List KHold)} : ∀ (L : List KTree) (s : ℕ), s + 2 * L.length ≤ 65 →
    orthants (packsOf M) H L s = true → ∀ i (hi : i < L.length), Part M (s + 2 * i) L[i]
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | T :: L, s, hs, h, i, hi => by
    rw [orthants, Bool.and_eq_true] at h
    rw [List.length_cons] at hs
    cases i with
    | zero => exact fun t ht x h0 hx => claim_of_check hM ht h0 (orthant_good (by omega)) hx h.1
    | succ i =>
      have := parts_of_orthants hM L (s + 2) (by omega) h.2 i (by simpa using hi)
      rwa [show s + 2 + 2 * i = s + 2 * (i + 1) by ring] at this

/-- **The test of a list of trees**, for the orthants `s`, `s + 2`, .. -/
theorem parts_of_cubeOK {c : I3} (hc : c ∈ centres) {H : List (List KHold)} {s : ℕ} {L : List KTree} (hs : s + 2 * L.length ≤ 65)
    (h : cubeOK (member c) H s L = true) : ∀ i (hi : i < L.length), Part (member c) (s + 2 * i) L[i] := by
  refine parts_of_orthants (small_member c hc) L s hs (H := H) ?_
  unfold cubeOK packs at h
  rw [forceL_eq, forceLL_eq] at h
  exact h

/-- What a list of trees, one for each of the 32 orthants with the first coordinate `≥ 0`, says about a cube. -/
def Parts (M : Mem) (L : List KTree) : Prop := L.length = 32 ∧ ∀ i (hi : i < L.length), Part M (1 + 2 * i) L[i]

theorem Parts.of_cubeOK {c : I3} (hc : c ∈ centres) {H : List (List KHold)} {L : List KTree} (hl : L.length = 32) (h : cubeOK (member c) H 1 L = true) :
    Parts (member c) L := ⟨hl, parts_of_cubeOK hc (by omega) h⟩

/-- The parts of all trees together. -/
def mergeL : List KTree → List KTree → List KTree := List.zipWith KTree.merge

theorem Parts.merge {M : Mem} {L L' : List KTree} (h : Parts M L) (h' : Parts M L') : Parts M (mergeL L L') := by
  refine ⟨by simp [mergeL, h.1, h'.1], fun i hi => ?_⟩
  simp only [mergeL, List.length_zipWith, lt_min_iff] at hi
  simp only [mergeL, List.getElem_zipWith]
  exact (h.2 i hi.1).merge (h'.2 i hi.2)

/-- If no leaf is skipped, the cube is done. -/
theorem Parts.all {M : Mem} {L : List KTree} (h : Parts M L) (hf : L.all KTree.full = true) :
    ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part M (1 + 2 * i) T := fun i hi =>
  ⟨L[i]'(h.1 ▸ hi), List.all_eq_true.mp hf _ (List.getElem_mem _), h.2 i (h.1 ▸ hi)⟩

theorem bits_eq {b1 b2 b3 b4 b5 : ℕ} (l1 : b1 < 2) (l2 : b2 < 2) (l3 : b3 < 2) (l4 : b4 < 2) (l5 : b5 < 2) :
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 0 = 1 ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 1 = (if b1 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 2 = (if b2 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 3 = (if b3 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 4 = (if b4 = 0 then -1 else 1) ∧
    sg (1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5)) 5 = (if b5 = 0 then -1 else 1) := by
  interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;> interval_cases b4 <;> interval_cases b5 <;> decide

/-- If all 32 orthants have trees without skipped leaves, every mirror-odd displacement opens every solid of the cube. -/
theorem oddServed_of_parts {M : Mem} (h : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part M (1 + 2 * i) T) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) :
    OddServed (M.pt t) := by
  have bit : ∀ y : ℝ, ∃ b < 2, 0 ≤ (if b = 0 then (-1 : ℝ) else 1) * y := fun y => by
    rcases le_total 0 y with hy | hy
    · exact ⟨1, by norm_num, by simpa using hy⟩
    · exact ⟨0, by norm_num, by simpa using hy⟩
  have main : ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 ≤ x 0 → Served (M.pt t) (-oddD (velA x) (velB x)) := by
    intro x h0 hu
    obtain ⟨b1, l1, h1⟩ := bit (x 1)
    obtain ⟨b2, l2, h2⟩ := bit (x 2)
    obtain ⟨b3, l3, h3⟩ := bit (x 3)
    obtain ⟨b4, l4, h4⟩ := bit (x 4)
    obtain ⟨b5, l5, h5⟩ := bit (x 5)
    obtain ⟨T, hT, hP⟩ := h (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5) (by omega)
    refine (hP t ht x h0 ?_).served hT
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := bits_eq l1 l2 l3 l4 l5
    generalize 1 + 2 * (b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5) = s at e0 e1 e2 e3 e4 e5 ⊢
    clear hP h bit hT h0
    simp only [rowsO, rowsL, List.map_cons, List.map_nil, List.forall_mem_cons, e0, e1, e2, e3, e4, e5, V6.form_apply]
    push_cast
    refine ⟨by simpa using hu, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5, fun _ h => absurd h List.not_mem_nil⟩
  intro a b hab
  let x : Fin 6 → ℝ := ![a 0, a 1, a 2, b 0, b 1, b 2]
  have ha : velA x = a := by ext k; fin_cases k <;> rfl
  have hb : velB x = b := by ext k; fin_cases k <;> rfl
  have ha' : velA (-x) = -a := by ext k; fin_cases k <;> rfl
  have hb' : velB (-x) = -b := by ext k; fin_cases k <;> rfl
  have hx : x ≠ 0 := by
    rintro e
    have e1 : velA (0 : Fin 6 → ℝ) = 0 := by ext k; fin_cases k <;> rfl
    have e2 : velB (0 : Fin 6 → ℝ) = 0 := by ext k; fin_cases k <;> rfl
    rw [e] at ha hb
    exact hab.elim (fun h => h (ha.symm.trans e1)) fun h => h (hb.symm.trans e2)
  rcases le_total 0 (x 0) with hu | hu
  · have h1 := (main x hx hu).neg fun j => by
      rw [M.pt_eq t]
      exact fam_sym12 _ _ _ _ _ j
    rwa [neg_neg, ha, hb] at h1
  · have := main (-x) (neg_ne_zero.mpr hx) (by simpa using hu)
    rw [ha', hb'] at this
    have e : -oddD (-a) (-b) = oddD a b := by
      funext j; ext k
      fin_cases j <;> fin_cases k <;> simp [oddD]
    rwa [e] at this

end NearSept.Kernel
