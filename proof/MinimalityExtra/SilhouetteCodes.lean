module

public import MathlibSubset
public import MinimalityExtra

/-!
# Combinatorial silhouette codes of types 24 and 29

Proof of `MinimalityExtra.SilhouetteCodeCounts`, by kernel `decide`.  A set of faces, of vertices or
of edges is encoded as the bits of a natural number (edge `(a, b)` is bit `7 a + b`), so that the
kernel only does arithmetic.  `isCode` is the definition of `IsSilhouetteCode` in this encoding, and
the counts are taken over the `2^9` face masks.
-/

@[expose] public section

namespace MinimalityExtra

/-- The union of the masks `M i` over the `i` with `p i`. -/
def unionMask {n : ℕ} (p : Fin n → Bool) (M : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldr (fun i a => if p i then M i ||| a else a) 0

theorem testBit_unionMask {n : ℕ} (p : Fin n → Bool) (M : Fin n → ℕ) (k : ℕ) :
    (unionMask p M).testBit k = true ↔ ∃ i, p i = true ∧ (M i).testBit k = true := by
  have h : ∀ l : List (Fin n),
      (l.foldr (fun i a => if p i then M i ||| a else a) 0).testBit k = true ↔
        ∃ i ∈ l, p i = true ∧ (M i).testBit k = true := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      cases hj : p j <;> simp [hj, ih]
  unfold unionMask
  rw [h]
  simp

/-- The mask of the set of `i` with `p i`. -/
def maskOf {n : ℕ} (p : Fin n → Bool) : ℕ := unionMask p fun i => 2 ^ i.val

theorem testBit_maskOf {n : ℕ} (p : Fin n → Bool) (i : Fin n) : (maskOf p).testBit i = p i := by
  rw [Bool.eq_iff_iff, maskOf, testBit_unionMask]
  simp [Nat.testBit_two_pow, Fin.val_inj]

theorem maskOf_and_ne_zero {n : ℕ} (p : Fin n → Bool) (T : ℕ) :
    (maskOf p &&& T != 0) = true ↔ ∃ i : Fin n, p i = true ∧ T.testBit i = true := by
  rw [bne_iff_ne]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true, maskOf, testBit_unionMask] at hk
    obtain ⟨⟨i, hi, hik⟩, hT⟩ := hk
    rw [Nat.testBit_two_pow, decide_eq_true_iff] at hik
    exact ⟨i, hi, hik ▸ hT⟩
  · rintro ⟨i, hi, hT⟩ h0
    have := congrArg (fun m => m.testBit i.val) h0
    simp [testBit_maskOf, hi, hT] at this

/-- `k x`, with `x` evaluated to a numeral first. The kernel substitutes arguments unevaluated, so
without this the iterated steps below would be recomputed at every use. -/
def force {α : Sort*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem force_eq {α : Sort*} (x : ℕ) (k : ℕ → α) : force x k = k x := by
  cases x <;> rfl

/-- The set encoded by the mask `m`. -/
def ofMask (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => m.testBit i

theorem mem_ofMask {n m : ℕ} {i : Fin n} : i ∈ ofMask n m ↔ m.testBit i = true := by
  simp [ofMask]

theorem ofMask_two_pow {n : ℕ} (v : Fin n) : ofMask n (2 ^ v.val) = {v} := by
  ext i
  rw [mem_ofMask, Nat.testBit_two_pow, decide_eq_true_iff, Finset.mem_singleton, Fin.ext_iff,
    eq_comm]

/-- Whether two masks encode the same subset of `Fin n`. -/
def sameSet (n a b : ℕ) : Bool := (List.finRange n).all fun i => a.testBit i == b.testBit i

theorem sameSet_iff (n a b : ℕ) : sameSet n a b = true ↔ ofMask n a = ofMask n b := by
  simp only [sameSet, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq,
    Finset.ext_iff, mem_ofMask]
  exact forall_congr' fun _ => Bool.eq_iff_iff

/-! ### Edges of the faces -/

/-- The bit of the edge `e`. -/
def edgeBit (e : Fin 7 × Fin 7) : ℕ := 7 * e.1.val + e.2.val

theorem edgeBit_inj {e e' : Fin 7 × Fin 7} : edgeBit e = edgeBit e' ↔ e = e' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  unfold edgeBit at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The mask of `polyEdges L`. -/
def faceMask (L : List (Fin 7)) : ℕ :=
  (L.zip (L.rotate 1)).foldr
    (fun (p : Fin 7 × Fin 7) a => 2 ^ edgeBit (min p.1 p.2, max p.1 p.2) ||| a) 0

theorem testBit_faceMask (L : List (Fin 7)) (k : ℕ) :
    (faceMask L).testBit k = true ↔ ∃ e ∈ polyEdges L, edgeBit e = k := by
  have h : ∀ l : List (Fin 7 × Fin 7),
      (l.foldr (fun (p : Fin 7 × Fin 7) a => 2 ^ edgeBit (min p.1 p.2, max p.1 p.2) ||| a)
          0).testBit k = true ↔
        ∃ p ∈ l, edgeBit (min p.1 p.2, max p.1 p.2) = k := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => simp [ih, Nat.testBit_two_pow]
  simp [faceMask, h, polyEdges]

theorem testBit_faceMask_edge (L : List (Fin 7)) (e : Fin 7 × Fin 7) :
    (faceMask L).testBit (edgeBit e) = true ↔ e ∈ polyEdges L := by
  rw [testBit_faceMask]
  simp [edgeBit_inj]

theorem facesAdjacent_eq (F : Fin 9 → List (Fin 7)) (E : Fin 9 → ℕ)
    (hE : ∀ f, faceMask (F f) = E f) (f g : Fin 9) :
    FacesAdjacent F f g = (E f &&& E g != 0) := by
  rw [Bool.eq_iff_iff, FacesAdjacent, decide_eq_true_iff, bne_iff_ne, ← hE, ← hE]
  constructor
  · rintro ⟨e, he⟩ h0
    rw [Finset.mem_inter, ← testBit_faceMask_edge, ← testBit_faceMask_edge] at he
    have := congrArg (fun m => m.testBit (edgeBit e)) h0
    simp [he.1, he.2] at this
  · intro h0
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h0
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_faceMask, testBit_faceMask] at hk
    obtain ⟨⟨e, he, rfl⟩, e', he', hee⟩ := hk
    rw [edgeBit_inj] at hee
    exact ⟨e, Finset.mem_inter.2 ⟨he, hee ▸ he'⟩⟩

/-! ### Connectivity of a set of faces -/

/-- `exploreFaces` on masks; `A g` is the mask of the faces adjacent to the face `g`. -/
def faceStep (A : Fin 9 → ℕ) (m T : ℕ) : ℕ :=
  force T fun T => T ||| maskOf fun g : Fin 9 => m.testBit g && (A g &&& T != 0)

/-- `DualConnected` on masks. -/
def isConnected (A : Fin 9 → ℕ) (m : ℕ) : Bool :=
  (List.finRange 9).any fun f => m.testBit f && sameSet 9 ((faceStep A m)^[8] (2 ^ f.val)) m

theorem isConnected_iff (adj : Fin 9 → Fin 9 → Bool) (A : Fin 9 → ℕ)
    (hA : ∀ g, A g = maskOf fun f => adj f g) (m : ℕ) :
    isConnected A m = true ↔ DualConnected adj (ofMask 9 m) := by
  have h : Function.Semiconj (ofMask 9) (faceStep A m) (exploreFaces adj (ofMask 9 m)) := by
    intro T
    ext g
    have hg : (A g &&& T != 0) = true ↔ ∃ f : Fin 9, T.testBit f = true ∧ adj f g = true := by
      rw [hA, maskOf_and_ne_zero]
      simp only [and_comm]
    simp only [faceStep, force_eq, exploreFaces, mem_ofMask, Nat.testBit_or,
      testBit_maskOf, Bool.or_eq_true,
      Bool.and_eq_true, Finset.mem_union, Finset.mem_filter, hg]
  simp only [isConnected, DualConnected, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, sameSet_iff, (h.iterate_right 8).eq, ofMask_two_pow, mem_ofMask]

/-! ### The boundary is one cycle -/

/-- The edges of `L` whose bits are set in `b`. -/
def edgeList (L : List (Fin 7 × Fin 7)) (b : ℕ) : List (Fin 7 × Fin 7) :=
  L.filter fun e => b.testBit (edgeBit e)

/-- The mask of the vertices on the edges `l`. -/
def touched (l : List (Fin 7 × Fin 7)) : ℕ :=
  maskOf fun w : Fin 7 => l.any fun e => decide (w = e.1 ∨ w = e.2)

/-- `exploreVertices` on masks. -/
def vertexStep (l : List (Fin 7 × Fin 7)) (T : ℕ) : ℕ :=
  force T fun T => T ||| maskOf fun w : Fin 7 =>
    l.any fun e => T.testBit e.1 && decide (w = e.2) || T.testBit e.2 && decide (w = e.1)

/-- `IsSingleCycle` on the edge list. -/
def isCycle (l : List (Fin 7 × Fin 7)) : Bool :=
  !l.isEmpty &&
  ((List.finRange 7).all fun v =>
    let d := (l.filter fun e => decide (v = e.1 ∨ v = e.2)).length
    d == 0 || d == 2) &&
  (List.finRange 7).any fun v =>
    (l.any fun e => decide (v = e.1 ∨ v = e.2)) &&
      sameSet 7 ((vertexStep l)^[6] (2 ^ v.val)) (touched l)

theorem isCycle_iff (l : List (Fin 7 × Fin 7)) (hl : l.Nodup) :
    isCycle l = true ↔ IsSingleCycle l.toFinset := by
  have h : Function.Semiconj (ofMask 7) (vertexStep l) (exploreVertices l.toFinset) := by
    intro T
    ext w
    simp [vertexStep, force_eq, exploreVertices, mem_ofMask, testBit_maskOf]
  have ht : ofMask 7 (touched l) =
      Finset.univ.filter (fun w => ∃ e ∈ l.toFinset, w = e.1 ∨ w = e.2) := by
    ext w
    simp [touched, mem_ofMask, testBit_maskOf]
  have hd : ∀ v : Fin 7, (l.toFinset.filter (fun e => v = e.1 ∨ v = e.2)).card =
      (l.filter fun e => decide (v = e.1 ∨ v = e.2)).length := by
    intro v
    rw [← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
    simp
  have hne : (!l.isEmpty) = true ↔ l.toFinset.Nonempty := by
    cases l <;> simp
  simp only [isCycle, IsSingleCycle, Bool.and_eq_true, hne, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, forall_const, Bool.or_eq_true, beq_iff_eq, sameSet_iff,
    (h.iterate_right 6).eq, ofMask_two_pow, ht, hd, and_assoc]
  simp

/-! ### Silhouette codes -/

/-- The edges between the faces of `m` and the other faces. -/
def boundaryMask (E : Fin 9 → ℕ) (m : ℕ) : ℕ :=
  unionMask (fun f : Fin 9 => m.testBit f) E &&&
    unionMask (fun f : Fin 9 => (511 ^^^ m).testBit f) E

/-- The faces `F` as bit masks: The edges of each face, the faces adjacent to each face, and the
list of all edges. -/
structure Tables (F : Fin 9 → List (Fin 7)) where
  E : Fin 9 → ℕ
  A : Fin 9 → ℕ
  edges : List (Fin 7 × Fin 7)
  hE : ∀ f, faceMask (F f) = E f
  hA : ∀ g, A g = maskOf fun f => E f &&& E g != 0
  nodup : edges.Nodup
  cover : ∀ f, ∀ e ∈ polyEdges (F f), e ∈ edges

/-- `IsSilhouetteCode` on masks; `511 ^^^ m` is the complement. -/
def isCode {F : Fin 9 → List (Fin 7)} (t : Tables F) (m : ℕ) : Bool :=
  (List.finRange 9).any (fun f => m.testBit f) &&
  (List.finRange 9).any (fun f => (511 ^^^ m).testBit f) &&
  force (boundaryMask t.E m) (fun b => isCycle (edgeList t.edges b)) &&
  isConnected t.A m &&
  isConnected t.A (511 ^^^ m)

theorem compl_ofMask (m : ℕ) : (ofMask 9 m)ᶜ = ofMask 9 (511 ^^^ m) := by
  ext i
  have h : Nat.testBit 511 i = true := by
    rw [show (511 : ℕ) = 2 ^ 9 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    simp
  simp [mem_ofMask, h]

theorem isCode_iff {F : Fin 9 → List (Fin 7)} (t : Tables F) (m : ℕ) :
    isCode t m = true ↔ IsSilhouetteCode F (ofMask 9 m) := by
  have hadj : FacesAdjacent F = fun f g => t.E f &&& t.E g != 0 :=
    funext fun f => funext fun g => facesAdjacent_eq F t.E t.hE f g
  have hne : ∀ k, (List.finRange 9).any (fun f => k.testBit f) = true ↔
      (ofMask 9 k).Nonempty := by
    intro k
    simp [Finset.Nonempty, mem_ofMask]
  have hB : silhouetteEdges F (ofMask 9 m) =
      (edgeList t.edges (boundaryMask t.E m)).toFinset := by
    ext e
    have hc : e ∈ silhouetteEdges F (ofMask 9 m) → e ∈ t.edges := by
      intro he
      rw [silhouetteEdges, Finset.mem_inter, Finset.mem_biUnion] at he
      obtain ⟨⟨f, -, hf⟩, -⟩ := he
      exact t.cover f e hf
    have hm : (boundaryMask t.E m).testBit (edgeBit e) = true ↔
        e ∈ silhouetteEdges F (ofMask 9 m) := by
      simp only [silhouetteEdges, compl_ofMask, boundaryMask, Nat.testBit_and, Bool.and_eq_true,
        testBit_unionMask, ← t.hE, testBit_faceMask_edge, Finset.mem_inter, Finset.mem_biUnion,
        mem_ofMask]
    rw [List.mem_toFinset, edgeList, List.mem_filter, hm]
    exact ⟨fun h => ⟨hc h, h⟩, And.right⟩
  have hnd : (edgeList t.edges (boundaryMask t.E m)).Nodup := t.nodup.filter _
  simp only [isCode, force_eq, IsSilhouetteCode, Bool.and_eq_true, hne, isCycle_iff _ hnd,
    isConnected_iff _ t.A t.hA, hadj, compl_ofMask, hB, and_assoc]

/-- Counting sets of faces is counting masks below `2^9`. -/
theorem card_filter_ofMask (P : Finset (Fin 9) → Prop) [DecidablePred P] (c : ℕ → Bool)
    (hc : ∀ m, c m = true ↔ P (ofMask 9 m)) :
    (Finset.univ.filter P).card = ((List.range 512).filter c).length := by
  have hinj : Set.InjOn (ofMask 9) (Finset.range 512) := by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < 9
    · rw [Bool.eq_iff_iff]
      simpa [mem_ofMask] using Finset.ext_iff.1 hab ⟨i, hi⟩
    · have h512 : 512 ≤ 2 ^ i :=
        Nat.pow_le_pow_right (n := 2) (by norm_num) (show 9 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have huniv : (Finset.range 512).image (ofMask 9) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj]
    simp
  rw [← huniv, Finset.filter_image,
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  have h : (Finset.range 512).filter (fun m => P (ofMask 9 m)) =
      (Finset.range 512).filter (fun m => c m = true) :=
    Finset.filter_congr fun m _ => (hc m).symm
  rw [h]
  rfl

/-! ### The counts -/

/-- Exactly half of the silhouette codes contain face `0`: Taking complements preserves codes. -/
private theorem two_mul_half (F : Fin 9 → List (Fin 7)) :
    2 * (Finset.univ.filter fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode F S).card =
      (Finset.univ.filter (IsSilhouetteCode F)).card := by
  have hcompl : ∀ S, IsSilhouetteCode F Sᶜ ↔ IsSilhouetteCode F S := by
    intro S
    have h : silhouetteEdges F Sᶜ = silhouetteEdges F S := by
      rw [silhouetteEdges, silhouetteEdges, compl_compl, Finset.inter_comm]
    simp only [IsSilhouetteCode, h, compl_compl]
    tauto
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (IsSilhouetteCode F)) (fun S => (0 : Fin 9) ∈ S)
  have hbij : ((Finset.univ.filter (IsSilhouetteCode F)).filter fun S => (0 : Fin 9) ∉ S).card =
      ((Finset.univ.filter (IsSilhouetteCode F)).filter fun S => (0 : Fin 9) ∈ S).card :=
    Finset.card_nbij' compl compl (fun S hS => by simp_all) (fun S hS => by simp_all)
      (fun S _ => compl_compl S) (fun S _ => compl_compl S)
  have heq : (Finset.univ.filter fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode F S) =
      (Finset.univ.filter (IsSilhouetteCode F)).filter fun S => (0 : Fin 9) ∈ S := by
    rw [Finset.filter_filter]
    simp only [and_comm]
  rw [heq]
  omega

def tables24 : Tables type24Faces where
  E := ![518, 8258, 524324, 100663344, 17179869264, 1057280, 67764224, 135397376, 17347641344]
  A := ![39, 51, 77, 348, 282, 163, 204, 480, 408]
  edges := [(0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (1, 2), (1, 6),
    (2, 3), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 6)]
  hE := by decide +kernel
  hA := by decide +kernel
  nodup := by decide +kernel
  cover := by decide +kernel

theorem total24 : (Finset.univ.filter (IsSilhouetteCode type24Faces)).card = 174 := by
  rw [card_filter_ofMask _ _ (isCode_iff tables24)]
  decide +kernel

theorem half24 : (Finset.univ.filter
    (fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode type24Faces S)).card
    = 87 := by
  have h := two_mul_half type24Faces
  rw [total24] at h
  omega

def tables29 : Tables type29Faces where
  E := ![518, 4130, 131084, 67108904, 264704, 2216203130880, 33947648, 17347641344, 2199224582144]
  A := ![23, 43, 77, 270, 113, 434, 212, 480, 424]
  edges := [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (1, 5),
    (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 6), (5, 6)]
  hE := by decide +kernel
  hA := by decide +kernel
  nodup := by decide +kernel
  cover := by decide +kernel

theorem total29 : (Finset.univ.filter (IsSilhouetteCode type29Faces)).card = 198 := by
  rw [card_filter_ofMask _ _ (isCode_iff tables29)]
  decide +kernel

theorem half29 : (Finset.univ.filter
    (fun S => (0 : Fin 9) ∈ S ∧ IsSilhouetteCode type29Faces S)).card
    = 99 := by
  have h := two_mul_half type29Faces
  rw [total29] at h
  omega

/-- Sanity: the cyclic vertex lists are genuine face boundaries: each of the 14 edges lies on
exactly two faces (so the face lists form a closed surface with `7 - 14 + 9 = 2`). -/
theorem edges_two_faces24 :
    (Finset.univ.biUnion fun f => polyEdges (type24Faces f)).card = 14 ∧
    ∀ e ∈ (Finset.univ.biUnion fun f => polyEdges (type24Faces f)),
      (Finset.univ.filter fun f => e ∈ polyEdges (type24Faces f)).card = 2 := by
  unfold type24Faces polyEdges; decide +kernel

theorem edges_two_faces29 :
    (Finset.univ.biUnion fun f => polyEdges (type29Faces f)).card = 14 ∧
    ∀ e ∈ (Finset.univ.biUnion fun f => polyEdges (type29Faces f)),
      (Finset.univ.filter fun f => e ∈ polyEdges (type29Faces f)).card = 2 := by
  unfold type29Faces polyEdges; decide +kernel

theorem silhouetteCodeCounts : SilhouetteCodeCounts :=
  ⟨total24, total29, half24, half29⟩

end MinimalityExtra
