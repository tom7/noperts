module

public import SeptopertFamilyKernel.Family
public import SeptopertFamilyKernel.Cubes.C01
public import SeptopertFamilyKernel.Cubes.C02
public import SeptopertFamilyKernel.Cubes.C03
public import SeptopertFamilyKernel.Cubes.C04
public import SeptopertFamilyKernel.Cubes.C05
public import SeptopertFamilyKernel.Cubes.C06
public import SeptopertFamilyKernel.Cubes.C07
public import SeptopertFamilyKernel.Cubes.C08
public import SeptopertFamilyKernel.Cubes.C09
public import SeptopertFamilyKernel.Cubes.C10
public import SeptopertFamilyKernel.Cubes.C11
public import SeptopertFamilyKernel.Cubes.C12
public import SeptopertFamilyKernel.Cubes.C13
public import SeptopertFamilyKernel.Cubes.C14
public import SeptopertFamilyKernel.Cubes.C15
public import SeptopertFamilyKernel.Cubes.C16
public import SeptopertFamilyKernel.Cubes.C17
public import SeptopertFamilyKernel.Cubes.C18
public import SeptopertFamilyKernel.Cubes.C19
public import SeptopertFamilyKernel.Cubes.C20
public import SeptopertFamilyKernel.Cubes.C21
public import SeptopertFamilyKernel.Cubes.C22
public import SeptopertFamilyKernel.Cubes.C23
public import SeptopertFamilyKernel.Cubes.C24
public import SeptopertFamilyKernel.Cubes.C25
public import SeptopertFamilyKernel.Cubes.C26
public import SeptopertFamilyKernel.Cubes.C27
public import SeptopertFamilyKernel.Cubes.C28
public import SeptopertFamilyKernel.Cubes.C29
public import SeptopertFamilyKernel.Cubes.C30
public import SeptopertFamilyKernel.Cubes.C31
public import SeptopertFamilyKernel.Cubes.C32
public import SeptopertFamilyKernel.Cubes.C33
public import SeptopertFamilyKernel.Cubes.C34
public import SeptopertFamilyKernel.Cubes.C35a
public import SeptopertFamilyKernel.Cubes.C35b
public import SeptopertFamilyKernel.Cubes.C36a
public import SeptopertFamilyKernel.Cubes.C36b
public import SeptopertFamilyKernel.Cubes.C37
public import SeptopertFamilyKernel.Cubes.C38
public import SeptopertFamilyKernel.Cubes.C39
public import SeptopertFamilyKernel.Cubes.C40
public import SeptopertFamilyKernel.Cubes.C41
public import SeptopertFamilyKernel.Cubes.C42
public import SeptopertFamilyKernel.Cubes.C43
public import SeptopertFamilyKernel.Cubes.C44a
public import SeptopertFamilyKernel.Cubes.C44b
public import SeptopertFamilyKernel.Cubes.C45
public import SeptopertFamilyKernel.Cubes.C46
public import SeptopertFamilyKernel.Cubes.C47a
public import SeptopertFamilyKernel.Cubes.C47b
public import SeptopertFamilyKernel.Cubes.C47c
public import SeptopertFamilyKernel.Cubes.C48a
public import SeptopertFamilyKernel.Cubes.C48b
public import SeptopertFamilyKernel.Cubes.C49

/-!
# Near a symmetric Nopert with the faces of the Septopert, only symmetric solids can be Noperts

The trees of the 49 cubes are tested by the kernel, so this theorem needs no hypothesis and no compiled program.
-/

@[expose] public section

namespace NearSept.Kernel
open NearSept.Cube
set_option maxRecDepth 100000

theorem C01.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-80, -16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C01.ok).all (by decide +kernel)
theorem C02.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-80, -16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C02.ok).all (by decide +kernel)
theorem C03.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-80, 16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C03.ok).all (by decide +kernel)
theorem C04.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-80, 16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C04.ok).all (by decide +kernel)
theorem C05.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, -16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C05.ok).all (by decide +kernel)
theorem C06.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, -16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C06.ok).all (by decide +kernel)
theorem C07.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, -16, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C07.ok).all (by decide +kernel)
theorem C08.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, 16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C08.ok).all (by decide +kernel)
theorem C09.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, 16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C09.ok).all (by decide +kernel)
theorem C10.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, 16, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C10.ok).all (by decide +kernel)
theorem C11.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, 48, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C11.ok).all (by decide +kernel)
theorem C12.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-48, 48, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C12.ok).all (by decide +kernel)
theorem C13.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, -16, -80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C13.ok).all (by decide +kernel)
theorem C14.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, -16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C14.ok).all (by decide +kernel)
theorem C15.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, -16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C15.ok).all (by decide +kernel)
theorem C16.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, -16, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C16.ok).all (by decide +kernel)
theorem C17.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, -16, 48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C17.ok).all (by decide +kernel)
theorem C18.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 16, -80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C18.ok).all (by decide +kernel)
theorem C19.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C19.ok).all (by decide +kernel)
theorem C20.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C20.ok).all (by decide +kernel)
theorem C21.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 16, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C21.ok).all (by decide +kernel)
theorem C22.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 48, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C22.ok).all (by decide +kernel)
theorem C23.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 48, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C23.ok).all (by decide +kernel)
theorem C24.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 48, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C24.ok).all (by decide +kernel)
theorem C25.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 80, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C25.ok).all (by decide +kernel)
theorem C26.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨-16, 80, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C26.ok).all (by decide +kernel)
theorem C27.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -48, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C27.ok).all (by decide +kernel)
theorem C28.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -48, 48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C28.ok).all (by decide +kernel)
theorem C29.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -48, 80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C29.ok).all (by decide +kernel)
theorem C30.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -16, -48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C30.ok).all (by decide +kernel)
theorem C31.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -16, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C31.ok).all (by decide +kernel)
theorem C32.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -16, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C32.ok).all (by decide +kernel)
theorem C33.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -16, 48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C33.ok).all (by decide +kernel)
theorem C34.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, -16, 80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C34.ok).all (by decide +kernel)
theorem C35.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, 16, -48⟩) (1 + 2 * i) T :=
  ((Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C35a.ok).merge
    (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C35b.ok)).all (by decide +kernel)
theorem C36.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, 16, -16⟩) (1 + 2 * i) T :=
  ((Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C36a.ok).merge
    (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C36b.ok)).all (by decide +kernel)
theorem C37.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, 16, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C37.ok).all (by decide +kernel)
theorem C38.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, 16, 48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C38.ok).all (by decide +kernel)
theorem C39.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, 48, -16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C39.ok).all (by decide +kernel)
theorem C40.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨16, 48, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C40.ok).all (by decide +kernel)
theorem C41.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, -48, 16⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C41.ok).all (by decide +kernel)
theorem C42.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, -48, 48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C42.ok).all (by decide +kernel)
theorem C43.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, -48, 80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C43.ok).all (by decide +kernel)
theorem C44.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, -16, 16⟩) (1 + 2 * i) T :=
  ((Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C44a.ok).merge
    (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C44b.ok)).all (by decide +kernel)
theorem C45.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, -16, 48⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C45.ok).all (by decide +kernel)
theorem C46.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, -16, 80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C46.ok).all (by decide +kernel)
theorem C47.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, 16, 16⟩) (1 + 2 * i) T :=
  (((Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C47a.ok).merge
    (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C47b.ok)).merge
    (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C47c.ok)).all (by decide +kernel)
theorem C48.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨48, 16, 48⟩) (1 + 2 * i) T :=
  ((Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C48a.ok).merge
    (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C48b.ok)).all (by decide +kernel)
theorem C49.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ Part (member ⟨80, -48, 80⟩) (1 + 2 * i) T :=
  (Parts.of_cubeOK (by decide +kernel) (by decide +kernel) C49.ok).all (by decide +kernel)

end NearSept.Kernel

namespace MinimalityExtra
open NearSept NearSept.Cube

theorem septopertFamilyCubes_have_trees : ∀ c ∈ centres, ∀ i < 32, ∃ T : Kernel.KTree, T.full = true ∧ Kernel.Part (member c) (1 + 2 * i) T := by
  unfold centres
  simp only [List.forall_mem_cons]
  exact ⟨Kernel.C01.all, Kernel.C02.all, Kernel.C03.all, Kernel.C04.all, Kernel.C05.all, Kernel.C06.all, Kernel.C07.all, Kernel.C08.all, Kernel.C09.all, Kernel.C10.all, Kernel.C11.all, Kernel.C12.all, Kernel.C13.all, Kernel.C14.all, Kernel.C15.all, Kernel.C16.all, Kernel.C17.all, Kernel.C18.all, Kernel.C19.all, Kernel.C20.all, Kernel.C21.all, Kernel.C22.all, Kernel.C23.all, Kernel.C24.all, Kernel.C25.all, Kernel.C26.all, Kernel.C27.all, Kernel.C28.all, Kernel.C29.all, Kernel.C30.all, Kernel.C31.all, Kernel.C32.all, Kernel.C33.all, Kernel.C34.all, Kernel.C35.all, Kernel.C36.all, Kernel.C37.all, Kernel.C38.all, Kernel.C39.all, Kernel.C40.all, Kernel.C41.all, Kernel.C42.all, Kernel.C43.all, Kernel.C44.all, Kernel.C45.all, Kernel.C46.all, Kernel.C47.all, Kernel.C48.all, Kernel.C49.all,
    fun _ h => absurd h List.not_mem_nil⟩

theorem septopertFamilyIsLocallyUnique : SeptopertFamilyIsLocallyUnique :=
  septopertFamilyIsLocallyUnique_of_served fun c hc _ ht => Kernel.oddServed_of_parts (septopertFamilyCubes_have_trees c hc) ht

/-- **All symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreLocallyUnique : SymmetricNopertsAreLocallyUnique :=
  symmetricNopertsAreLocallyUnique_of_parts septopertFamilyCubes_have_trees

end MinimalityExtra
