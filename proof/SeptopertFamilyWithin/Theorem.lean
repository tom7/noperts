module

public import MathlibSubset
public import MinimalityExtra.FamilyDomain
public import MinimalityExtra.FamilyNeighborhood
public import SeptopertFamilyWithin.Sound
public import SeptopertFamilyWithin.Box0
public import SeptopertFamilyWithin.Box1
public import SeptopertFamilyWithin.Box2
public import SeptopertFamilyWithin.Box3
public import SeptopertFamilyWithin.Box4
public import SeptopertFamilyWithin.Box5
public import SeptopertFamilyWithin.Box6
public import SeptopertFamilyWithin.Box7
public import SeptopertFamilyWithin.Box8
public import SeptopertFamilyWithin.Box9

/-!
# Near a symmetric Nopert with the faces of the Septopert, only symmetric solids can be Noperts

Ten boxes contain the 49 cubes of the family.  The kernel tests the certificates of the boxes, so these theorems need no hypothesis and no compiled program.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-- The boxes that are tested. -/
def boxes : List Box := [⟨⟨0, 0, -32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨32, -32, 32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨-64, 0, -32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨32, -32, 80⟩, ⟨32, 32, 16⟩⟩,
  ⟨⟨-32, 64, -32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨32, 16, 32⟩, ⟨32, 16, 32⟩⟩, ⟨⟨-32, 0, 32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨0, 48, 0⟩, ⟨32, 16, 32⟩⟩, ⟨⟨-16, 0, -80⟩, ⟨16, 32, 16⟩⟩,
  ⟨⟨80, -48, 80⟩, ⟨16, 16, 16⟩⟩]

theorem boxes_ok : ∀ b ∈ boxes, Tested b 65 := by
  simp only [boxes, List.forall_mem_cons]
  exact ⟨box0_ok, box1_ok, box2_ok, box3_ok, box4_ok, box5_ok, box6_ok, box7_ok, box8_ok, box9_ok, fun _ h => absurd h List.not_mem_nil⟩

/-- Each of the 49 cubes lies in one of the boxes. -/
theorem exists_box : ∀ c ∈ centres, ∃ b ∈ boxes, ∀ i, |I3.co c i - I3.co b.c i| + 16 ≤ I3.co b.h i := by decide +kernel

/-- **All solids of the 49 cubes.** -/
theorem halfStrong {c : Cube.I3} (hc : c ∈ centres) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : HalfStrong 800 ((member c).pt t) := by
  obtain ⟨b, hb, h⟩ := exists_box c hc
  have hp : ∀ i, |(I3.co c i + 16 * t i) - I3.co c i| ≤ 16 := fun i => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num)]; linarith [ht i]
  refine ⟨⟨1, 0, 0, 0, 0, 0⟩, fun x h0 hu hn => ?_⟩
  rw [solid_member]
  refine strong_of_tested (boxes_ok b hb) hc (fun i => by linarith [h i]) (fun i => ?_) hp h0 (by simpa [V6.form_apply] using hu) ?_
  · have h1 : (|(I3.co c i : ℝ) - I3.co b.c i| + 16 : ℝ) ≤ I3.co b.h i := by exact_mod_cast h i
    have h2 := abs_add_le (I3.co c i + 16 * t i - I3.co c i) ((I3.co c i : ℝ) - I3.co b.c i)
    rw [sub_add_sub_cancel] at h2
    linarith [hp i]
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [ln_sq, Fin.sum_univ_six]
    norm_num at hn ⊢; exact hn

end NearSept.Within

namespace MinimalityExtra
open NearSept

/-- **The size of the neighborhoods of the family.** -/
theorem septopertFamilyIsUniqueWithin120 : SeptopertFamilyIsUniqueWithin120 :=
  septopertFamilyIsUniqueWithin120_of_strong fun _ hc _ ht => Within.halfStrong hc ht

theorem septopertFamilyIsLocallyUnique : SeptopertFamilyIsLocallyUnique := septopertFamilyIsLocallyUnique_of_within septopertFamilyIsUniqueWithin120

/-- **The size of the neighborhoods of all symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreUniqueWithin : SymmetricNopertsAreUniqueWithin := symmetricNopertsAreUniqueWithin_of_family septopertFamilyIsUniqueWithin120

/-- **All symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreLocallyUnique : SymmetricNopertsAreLocallyUnique := symmetricNopertsAreLocallyUnique_of_within symmetricNopertsAreUniqueWithin

end MinimalityExtra
