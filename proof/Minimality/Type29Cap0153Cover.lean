module

public import Minimality.Type29CapSplitTies
public import Minimality.Type29CapConeHelly

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality.H29

open H29K1 GenericAffineFeas

/-- Compare the bounds of all strict linear rows on an arc. The
extra index supplies the open upper endpoint; the lower endpoint is
part of `PositiveAffineInterval`. -/
noncomputable def CapArcBounds (S : Finset ℝ³) (u v : ℝ³) : Prop :=
  PositiveAffineInterval
    (fun i : Option ↥S => match i with
      | none => -1
      | some n => ⟪(n : ℝ³),v⟫-⟪(n : ℝ³),u⟫)
    (fun i : Option ↥S => match i with
      | none => 1
      | some n => ⟪(n : ℝ³),u⟫)

theorem capArcBounds_iff (S : Finset ℝ³) (u v : ℝ³) :
    CapArcBounds S u v ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n ∈ S, 0 < ⟪n,capArcView u v t⟫ := by
  classical
  unfold CapArcBounds
  rw [positiveAffineInterval_iff]
  have he (n : ℝ³) (t : ℝ) :
      ⟪n,u⟫+t*(⟪n,v⟫-⟪n,u⟫) = ⟪n,capArcView u v t⟫ := by
    simp only [capArcView,inner_add_right,real_inner_smul_right]
    ring
  constructor
  · rintro ⟨t,ht,h⟩
    have h1 : 0 < 1+t*(-1) := h none
    refine ⟨t,⟨ht,by linarith only [h1]⟩,fun n hn => ?_⟩
    rw [← he]
    exact h (some ⟨n,hn⟩)
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht.1,?_⟩
    intro i
    rcases i with _ | n
    · change 0 < 1+t*(-1)
      linarith only [ht.2]
    · change 0 < ⟪(n : ℝ³),u⟫+t*(⟪(n : ℝ³),v⟫-⟪(n : ℝ³),u⟫)
      rw [he]
      exact h _ n.2

private theorem cap0153_screen_det (a b w : ℝ³) :
    ⟪cross a b,w⟫ = Split.det3 a b w := by
  simp only [Split.inner3,Split.det3,Split.cross_0,Split.cross_1,Split.cross_2]

/-- One normal per strict rim orientation for the six-point hull. -/
noncomputable def cap0153RimNormals (x : Fin 7 → ℝ³) : Finset ℝ³ := by
  classical
  let X := capBase29 x
  exact ((univ : Finset (ZMod 4 × Fin 6)).filter
      fun im => im.2 ≠ capRim0153 im.1 ∧ im.2 ≠ capRim0153 (im.1+1)).image
    fun im => cross (X (capRim0153 (im.1+1))-X (capRim0153 im.1))
      (X im.2-X (capRim0153 im.1))

private theorem cap0153_rim_of_normals (x : Fin 7 → ℝ³) (w : ℝ³)
    (h : ∀ n ∈ cap0153RimNormals x, 0 < ⟪n,w⟫) :
    Split.StrictRimN (capBase29 x) w capRim0153 := by
  classical
  intro m i h1 h2
  rw [← cap0153_screen_det]
  exact h _ (by
    unfold cap0153RimNormals
    exact mem_image.2 ⟨(i,m),mem_filter.2 ⟨mem_univ _,h1,h2⟩,rfl⟩)

/-- Oriented triangle containment, expressed by four screen normals. -/
noncomputable def capTriangleNormals (y a b c : ℝ³) : Finset ℝ³ := by
  classical
  exact {cross (b-a) (c-a), cross (b-a) (y-a), cross (c-b) (y-b), cross (a-c) (y-c)}

private theorem capTriangle_of_normals (y a b c w : ℝ³)
    (h : ∀ n ∈ capTriangleNormals y a b c, 0 < ⟪n,w⟫) :
    0 < Split.det3 (b-a) (c-a) w ∧ 0 < Split.det3 (b-a) (y-a) w ∧
      0 < Split.det3 (c-b) (y-b) w ∧ 0 < Split.det3 (a-c) (y-c) w := by
  classical
  simp only [← cap0153_screen_det]
  have hh := h
  unfold capTriangleNormals at hh
  exact ⟨hh _ (by simp),hh _ (by simp),hh _ (by simp),hh _ (by simp)⟩

/-- The finite linear rows for one choice of the two hidden-point triangles. -/
noncomputable def cap0153Normals (x : Fin 7 → ℝ³) (a b c d e g : Fin 6) : Finset ℝ³ := by
  classical
  let X := capBase29 x
  exact cap0153RimNormals x ∪ capTriangleNormals (x 2) (X a) (X b) (X c) ∪
    capTriangleNormals (x 4) (X d) (X e) (X g) ∪
    {x 1-x 0, x 0-x 5, x 0-x 3, cross (x 5-x 1) (x 0-x 3)}

private theorem cap0153RimNormals_card_le (x : Fin 7 → ℝ³) :
    (cap0153RimNormals x).card ≤ 16 := by
  classical
  unfold cap0153RimNormals
  exact card_image_le.trans (show
    ((univ : Finset (ZMod 4 × Fin 6)).filter
      fun im => im.2 ≠ capRim0153 im.1 ∧ im.2 ≠ capRim0153 (im.1+1)).card ≤ 16 by decide)

private theorem fourNormals_card_le (a b c d : ℝ³) :
    ({a,b,c,d} : Finset ℝ³).card ≤ 4 := by
  classical
  have h₁ := card_insert_le a ({b,c,d} : Finset ℝ³)
  have h₂ := card_insert_le b ({c,d} : Finset ℝ³)
  have h₃ := card_insert_le c ({d} : Finset ℝ³)
  rw [card_singleton] at h₃
  omega

/-- A branch with fixed hidden triangles needs at most 28 geometric rows. -/
theorem cap0153Normals_card_le (x : Fin 7 → ℝ³) (a b c d e g : Fin 6) :
    (cap0153Normals x a b c d e g).card ≤ 28 := by
  classical
  unfold cap0153Normals
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (fourNormals_card_le _ _ _ _))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (fourNormals_card_le _ _ _ _))
  exact (card_union_le _ _).trans (Nat.add_le_add (cap0153RimNormals_card_le x)
    (fourNormals_card_le _ _ _ _))

set_option maxHeartbeats 800000 in
private theorem cap0153_geometry_of_normals (x : Fin 7 → ℝ³) (w : ℝ³)
    (a b c d e g : Fin 6)
    (hrow : ∀ n ∈ cap0153Normals x a b c d e g, 0 < ⟪n,w⟫) :
    Split.StrictRimN (capBase29 x) w capRim0153 ∧
    Split.HiddenInTriangles (capBase29 x) w capRim0153 ∧
    ⟪x 0,w⟫ < ⟪x 1,w⟫ ∧ ⟪x 5,w⟫ < ⟪x 0,w⟫ ∧ ⟪x 3,w⟫ < ⟪x 0,w⟫ ∧
    Split.det3 (x 0-x 3) (x 5-x 1) w < 0 := by
  classical
  let X := capBase29 x
  have hR : ∀ n ∈ cap0153RimNormals x, 0 < ⟪n,w⟫ := by
    intro n hn
    apply hrow
    unfold cap0153Normals
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ hn))
  have h2 := capTriangle_of_normals (x 2) (X a) (X b) (X c) w (by
    intro n hn
    apply hrow
    unfold cap0153Normals
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hn)))
  have h4 := capTriangle_of_normals (x 4) (X d) (X e) (X g) w (by
    intro n hn
    apply hrow
    unfold cap0153Normals
    exact mem_union_left _ (mem_union_right _ hn))
  have hH : Split.HiddenInTriangles X w capRim0153 := by
    intro m hm
    have hm' : m = 2 ∨ m = 4 := by
      have hlist : ∀ m : Fin 6, (∀ i : ZMod 4, m ≠ capRim0153 i) → m = 2 ∨ m = 4 := by decide
      exact hlist m hm
    have hmX (i : Fin 6) : X i ∈ univ.image X := mem_image_of_mem X (mem_univ _)
    rcases hm' with rfl | rfl
    · exact ⟨X a,hmX a,X b,hmX b,X c,hmX c,h2⟩
    · exact ⟨X d,hmX d,X e,hmX e,X g,hmX g,h4⟩
  have hS (n : ℝ³)
      (hn : n ∈ ({x 1-x 0, x 0-x 5, x 0-x 3, cross (x 5-x 1) (x 0-x 3)} : Finset ℝ³)) :
      0 < ⟪n,w⟫ := by
    apply hrow
    unfold cap0153Normals
    exact mem_union_right _ hn
  have h1 := hS (x 1-x 0) (by simp)
  have h5 := hS (x 0-x 5) (by simp)
  have h3 := hS (x 0-x 3) (by simp)
  have hopp := hS (cross (x 5-x 1) (x 0-x 3)) (by simp)
  simp only [inner_sub_left] at h1 h5 h3
  rw [cap0153_screen_det] at hopp
  have hswap : Split.det3 (x 0-x 3) (x 5-x 1) w =
      -Split.det3 (x 5-x 1) (x 0-x 3) w := by
    simp only [Split.det3]
    ring
  exact ⟨cap0153_rim_of_normals x w hR,hH,sub_pos.mp h1,sub_pos.mp h5,sub_pos.mp h3,
    hswap.symm ▸ neg_neg_of_pos hopp⟩

set_option maxHeartbeats 800000 in
/-- A finite bound comparison closes the entire 0153 edge-15 sector.
The two triangles are discrete choices. No view or motion is an
assumption of the guard. -/
theorem capSandwichClosedFree29_of_0153Bounds {x : Fin 7 → ℝ³} (N : NF29 x)
    {f : ℝ³} (hf : Cap29Foot x f) (j : Fin 7) (hj : j = 4 ∨ j = 5)
    (a b c d e g : Fin 6)
    (h : CapArcBounds (cap0153Normals x a b c d e g) (x 3-f) (x j-f)) :
    CapSandwichClosedFree29 x := by
  classical
  let X := capBase29 x
  obtain ⟨t,ht,hrow⟩ := (capArcBounds_iff _ _ _).1 h
  let w := capArcView (x 3-f) (x j-f) t
  exact capSandwichClosedFree29_of_0153_edge15 N hf ⟨ht.1.le,ht.2.le⟩ j hj
    (cap0153_geometry_of_normals x w a b c d e g hrow)

/-- The gap normal of the edge 15 split with pivot 0. -/
noncomputable def cap0153GapNormal (x : Fin 7 → ℝ³) : ℝ³ :=
  let E := x 5-x 1
  let C := x 0-x 1
  ⟪E,E⟫ • C - ⟪C,E⟫ • E

/-- The 0153 rows with one strict orientation of the level gap. -/
noncomputable def cap0153ConeNormals (x : Fin 7 → ℝ³) (a b c d e g : Fin 6)
    (sign : Bool) : Finset ℝ³ := by
  classical
  exact insert (if sign then cap0153GapNormal x else -cap0153GapNormal x)
    (cap0153Normals x a b c d e g)

theorem capSandwichClosedFree29_of_0153Cone {x : Fin 7 → ℝ³}
    {f : ℝ³} (hf : Cap29Foot x f) (a b c d e g : Fin 6) (sign : Bool)
    (h : CapConeRows (cap0153ConeNormals x a b c d e g sign) (x 3-f) (x 4-f) (x 5-f)) :
    CapSandwichClosedFree29 x := by
  classical
  obtain ⟨s,hs,t,ht,hrow⟩ := (capConeRows_iff _ _ _ _).mp h
  let w := x 3-f+s • (x 4-f)+t • (x 5-f)
  obtain ⟨hr,hh,h1,h5,h3,hop⟩ := cap0153_geometry_of_normals x w a b c d e g
    (fun n hn => hrow n (mem_insert_of_mem hn))
  have he : ⟪x 5-x 1,w⟫ ≠ 0 := by
    rw [inner_sub_left]
    exact (sub_neg.mpr (h5.trans h1)).ne
  have hgap : ⟪cap0153GapNormal x,w⟫ ≠ 0 := by
    have hg := hrow _ (mem_insert_self
      (if sign then cap0153GapNormal x else -cap0153GapNormal x) (cap0153Normals x a b c d e g))
    cases sign
    · exact (by simpa only [Bool.false_eq_true, ite_false, inner_neg_left, neg_pos] using hg :
        ⟪cap0153GapNormal x,w⟫ < 0).ne
    · exact (by simpa using hg : 0 < ⟪cap0153GapNormal x,w⟫).ne'
  let X := fun i => capBase29 x (capRim0153 i)
  have hgap' :
      ⟪X (1+1)-X 1,X (1+1)-X 1⟫*⟪X 0-X 1,w⟫ -
        ⟪X 0-X 1,X (1+1)-X 1⟫*⟪X (1+1)-X 1,w⟫ ≠ 0 := by
    change ⟪x 5-x 1,x 5-x 1⟫*⟪x 0-x 1,w⟫ - ⟪x 0-x 1,x 5-x 1⟫*⟪x 5-x 1,w⟫ ≠ 0
    simpa only [cap0153GapNormal, inner_sub_left, real_inner_smul_left] using hgap
  have hg := (Split.levelGap_ne_zero_iff X w 1 0 he).2 hgap'
  have hfree := Split.freeAt_of_splitRows (by decide : 3 ≤ 4) (capBase29 x) w capRim0153
    (by decide) hr hh 1 0 1 (capSplitRows0153 hr h1 h5 h3 hop) he hg
  rw [image_capBase29] at hfree
  refine ⟨f,hf,![1,s,t],?_,?_⟩
  · intro i
    fin_cases i <;> simp [hs.le, ht.le]
  · simpa [cap29Ray,w] using hfree

/-- If triangle 012 is nonpositive at every generator, edge 01 cannot
bound a strict 0153 rim anywhere in the closed cap cone. -/
theorem not_strictRim0153_of_012_nonpos {x : Fin 7 → ℝ³} (f : ℝ³) (c : Fin 3 → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (h : let n := cross (x 1-x 0) (x 2-x 0)
      ⟪n,x 3-f⟫ ≤ 0 ∧ ⟪n,x 4-f⟫ ≤ 0 ∧ ⟪n,x 5-f⟫ ≤ 0) :
    ¬ Split.StrictRimN (capBase29 x) (cap29Ray x f c) capRim0153 := by
  intro hr
  have hpos := hr 2 0 (by decide) (by decide)
  change 0 < Split.det3 (x 1-x 0) (x 2-x 0) (cap29Ray x f c) at hpos
  rw [← cap0153_screen_det] at hpos
  let n := cross (x 1-x 0) (x 2-x 0)
  change 0 < ⟪n,cap29Ray x f c⟫ at hpos
  have hnonpos : ⟪n,cap29Ray x f c⟫ ≤ 0 := by
    simp only [cap29Ray,inner_add_right,real_inner_smul_right]
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hc 0) h.1)
      (mul_nonpos_of_nonneg_of_nonpos (hc 1) h.2.1))
      (mul_nonpos_of_nonneg_of_nonpos (hc 2) h.2.2)
  exact hpos.not_ge hnonpos

theorem CapSandwichHole29.obstruction0153Cone {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f)
    (a b c d e g : Fin 6) (sign : Bool) :
    ∃ T ⊆ cap0153ConeNormals x a b c d e g sign,
      T.card ≤ 3 ∧ ¬ CapConeRows T (x 3-f) (x 4-f) (x 5-f) :=
  capConeRows_small_obstruction (fun hc => h.2
    (capSandwichClosedFree29_of_0153Cone hf a b c d e g sign hc))

/-- The two triangle choices seen in the 0153 sector. Vertex 4 is
in 153; vertex 2 is in 053 or 013. -/
noncomputable def Cap0153EndpointCover (x : Fin 7 → ℝ³) : Prop :=
  ∃ f : ℝ³, Cap29Foot x f ∧ ∃ j : Fin 7, (j = 4 ∨ j = 5) ∧
    (CapArcBounds (cap0153Normals x 0 5 3 1 5 3) (x 3-f) (x j-f) ∨
      CapArcBounds (cap0153Normals x 0 1 3 1 5 3) (x 3-f) (x j-f))

theorem capSandwichClosedFree29_of_0153EndpointCover {x : Fin 7 → ℝ³} (N : NF29 x)
    (h : Cap0153EndpointCover x) : CapSandwichClosedFree29 x := by
  obtain ⟨f,hf,j,hj,h | h⟩ := h
  · exact capSandwichClosedFree29_of_0153Bounds N hf j hj 0 5 3 1 5 3 h
  · exact capSandwichClosedFree29_of_0153Bounds N hf j hj 0 1 3 1 5 3 h

/-- A cap-sandwich residue already rules out the finite 0153 guard. -/
theorem CapSandwichHole29.not_endpointCover {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) : ¬ Cap0153EndpointCover x :=
  fun hcover => h.2 (capSandwichClosedFree29_of_0153EndpointCover N hcover)

end Minimality.H29
