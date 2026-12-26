module

public import Compact.Similar
public import CompactPentagonalHexecontahedron.Cert
public import CompactSnubDodecahedron.Final
public import PentagonalHexecontahedron.Poles

@[expose] public section

/-!
# The pentagonal hexecontahedron

This is the polar dual of the snub dodecahedron. Its vertices are the images of three points, `basePole o`, under the 60 rotations (`mem_phPoles`). A combination of the six lists in
`Solid.lean` is exactly 31 times this solid. Its box is covered (`Cert.lean`), so it is a nopert, and so are all solids that are similar to it.
-/

namespace CompactPentagonalHexecontahedron

open Compact Noperts.Pipeline.WikipediaSnub PentagonalHexecontahedron
open scoped Matrix RealInnerProductSpace

/-- The weights of the six lists. -/
def weights : List Num :=
  [⟨-4111534, 11258225, 13346321, 2023438, -10246506, -14358040⟩, ⟨-7995158, -2945717, -2188175, 7237616, 6564525, -1430633⟩, ⟨6322972, 966640, -4500569, -855763, 13501707, -9967778⟩,
   ⟨-799662, 14598879, -3198648, 18597189, -20196513, -20996175⟩, ⟨14493450, -22549020, -1611114, -5638899, 4833342, 19326792⟩, ⟨-7910063, -1328912, -1847795, -21363511, 5543385, 27425779⟩]

/-- The combination of the lists is this multiple of the solid `realVert`. -/
def factor : ℤ := 4805235

theorem isExact : solid.IsExact weights factor := by
  constructor <;> decide +kernel

/-- `31 • basePole o` -/
def base : ℕ → Vec
  | 0 => (⟨0, 0, 0, 0, 0, 0⟩, ⟨5, 2, -104, 70, -60, 38⟩, ⟨2, 7, 70, -34, 38, -22⟩)
  | 1 => (⟨31, 0, 31, -31, 0, 0⟩, ⟨0, -31, -124, 93, -62, 62⟩, ⟨0, 0, 31, 0, 0, 0⟩)
  | _ => (⟨62, -31, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨31, 0, 0, 0, 0, 0⟩)

/-- The three vertices of the snub dodecahedron that define `basePole o` are in the plane that belongs to `base o`. -/
theorem level : ∀ o < 3, ∀ i < 3, ((CompactSnubDodecahedron.point.turn (fv o i)).dot (base o)) = ⟨20 * 31, 0, 0, 0, 0, 0⟩ := by decide +kernel

theorem base_eq {o : ℕ} (ho : o < 3) : basePole o = (1 / 31 : ℝ) • WithLp.toLp 2 (base o).val := by
  have h : ∀ i < 3, ⟪snubV (fv o i), (1 / 31 : ℝ) • WithLp.toLp 2 (base o).val⟫ = 1 := fun i hi => by
    have e := congrArg Num.val (level o ho i hi)
    rw [Vec.val_dot, Vec.val_turn (fv_lt ho hi), smul_dotProduct] at e
    have e' : snubV (fv o i) = WithLp.toLp 2 (wiki (fv o i) *ᵥ CompactSnubDodecahedron.point.val) := by rw [snubV, ← CompactSnubDodecahedron.val_point]; rfl
    rw [inner_smul_right, e', inner_eq3]
    simp only [dotProduct, Fin.sum_univ_three, smul_eq_mul] at e
    have r : (⟨20 * 31, 0, 0, 0, 0, 0⟩ : Num).val = 620 := by norm_num [Num.val]
    rw [r] at e
    linarith
  obtain ⟨h0, h1, h2⟩ := pole_level (baseDet_ne ho)
  exact eq_of_level (baseDet_ne ho) h0 h1 h2 (h 0 (by norm_num)) (h 1 (by norm_num)) (h 2 (by norm_num))

/-- The vertices are the images of the three points under the 60 rotations. -/
theorem orbit : (∀ g < 60, ∀ o < 3, ∃ v ∈ solid.exact weights factor, (base o).turn g = v.smul 20) ∧
    ∀ v ∈ solid.exact weights factor, ∃ g < 60, ∃ o < 3, (base o).turn g = v.smul 20 := by
  constructor <;> decide +kernel

theorem verts_eq : (verts (solid.realVert weights factor)).image (fun v => (1 / 31 : ℝ) • v) = phPoles := by
  have e : ∀ g < 60, ∀ o < 3, ∀ v : Vec, (base o).turn g = v.smul 20 → (wiki g).toEuclideanLin (basePole o) = (1 / 31 : ℝ) • WithLp.toLp 2 v.val := fun g hg o ho v h => by
    rw [base_eq ho, map_smul, ← Vec.turn_eq hg h]; rfl
  ext x
  simp only [verts, mem_phPoles, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨v, hv, h⟩ := Solid.mem_realVert.mp ⟨j, rfl⟩
    obtain ⟨g, hg, o, ho, h'⟩ := orbit.2 v hv
    exact ⟨g, hg, o, ho, by rw [e g hg o ho v h', h]⟩
  · rintro ⟨g, hg, o, ho, rfl⟩
    obtain ⟨v, hv, h⟩ := orbit.1 g hg o ho
    obtain ⟨j, hj⟩ := Solid.mem_realVert.mpr ⟨v, hv, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, by rw [e g hg o ho v h, hj]⟩

theorem isNopert_phPoles : IsNopert phPoles := by
  rw [← verts_eq]
  simpa using isNopert_image (isExact.isNopert (covered isExact.between)) 0 (show (1 / 31 : ℝ) ≠ 0 by norm_num) (one_mem _)

/-- **Every pentagonal hexecontahedron is a nopert.** `IsPentagonalHexecontahedron` covers all sizes and positions, and both mirror images. -/
theorem isNopert (V : Finset ℝ³) (hV : IsPentagonalHexecontahedron V) : IsNopert V := by
  obtain ⟨c, s, M, hs, hM, h⟩ := hV
  have e : V = phPoles.image fun x => c + s • M.toEuclideanLin x := by
    rw [← Finset.coe_inj, h, pentagonalHexecontahedron_eq, Finset.coe_image]
  exact e ▸ isNopert_image isNopert_phPoles c hs.ne' hM

/-- The polar dual of Wikipedia's snub dodecahedron is itself a pentagonal hexecontahedron. -/
theorem isPentagonalHexecontahedron_phPoles : IsPentagonalHexecontahedron phPoles :=
  ⟨0, 1, 1, one_pos, one_mem _, by simp [pentagonalHexecontahedron_eq]⟩

end CompactPentagonalHexecontahedron

end

/-- info: 'CompactPentagonalHexecontahedron.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactPentagonalHexecontahedron.isNopert
