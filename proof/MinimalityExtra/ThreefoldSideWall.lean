module

public import MinimalityExtra.ThreefoldSideArc
public import MinimalityExtra.ThreefoldSideForces
public import MinimalityExtra.ThreefoldSideLimit
import Mathlib.Tactic

/-!
# Solids with three faces parallel to the axis that are not locally Rupert

In `cap x z p` with `x - z = 1 / 2` the vertices opposite to `p 0`, `p 1`, `p 2` lie over the middles of the sides of the triangle `p 0`, `p 1`, `p 2`, seen along the axis.
The tetrahedron `InT1` has a face in the plane `x - z = 1 / 2`.

* `not_isLocallyRupert_face`: the solids in the relative interior of this face (`InFace`) are not locally Rupert.
* `not_isLocallyRupert_edge`: the same on the open edge where the angles at the apex are right angles: `x = z + 1 / 2`, `g = 0`, `.7768 < x < .7883`. The Septopert and
  the SeptopertM12 are among them.

At the views `l (p 0 + p 1 + p 2) + m (2 p 0 + p 1)` a vertex lies on a side of the shadow, and `RigidWithSides` replaces `RigidAt` (`rigidWithSides_segment`,
`rigidWithSides_axis`). At the other views the matrices of `ThreefoldForcesWide` give strict forces, as inside the tetrahedron. The cones `O H U` and `H Z U` of `cover` are
degenerate here, and `cover_side` is the cover without them.
-/

@[expose] public section

open Filter Topology Finset
open scoped RealInnerProductSpace Matrix

namespace ThreefoldRigid

open MinimalityExtra Robust ThreefoldNear MirrorCap

/-! ### The test of the forces, with `x - z = 1 / 2` allowed -/

theorem exists_quad_le {x z g : ℝ} (h : Rough x z g) (h2 : 1 / 2 ≤ x - z) {I : List (Fin 7)} (hI : quadOK I = true) :
    ∃ a ∈ I.toFinset, ∃ b ∈ I.toFinset, ∃ c ∈ I.toFinset, ∃ d ∈ I.toFinset,
      dt (cr (vt x z b - vt x z a) (vt x z c - vt x z a)) (vt x z d - vt x z a) ≠ 0 := by
  obtain ⟨hx, hx1, hz, hz1, -, -⟩ := h
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by linarith
  have hs : 1 < 2 * x + z := by linarith
  simp only [quadOK, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hI
  simp only [List.mem_toFinset]
  rcases hI with ((⟨⟨⟨i, j⟩, k⟩, l⟩ | ⟨⟨⟨i, j⟩, k⟩, l⟩) | ⟨⟨⟨i, j⟩, k⟩, l⟩) | ⟨⟨⟨i, j⟩, k⟩, l⟩ <;> refine ⟨_, i, _, j, _, k, _, l, ?_⟩ <;>
    simp [dt, cr, vt] <;> intro h0 <;> nlinarith

/-- `Simplex.Good` with `x - z = 1 / 2` allowed. -/
def Simplex.GoodLe (T : Simplex) (x z g : ℝ) : Prop := T.In x z g ∧ Rough x z g ∧ 1 / 2 ≤ x - z

/-- **Soundness.** `Cell.loaded` with `x - z = 1 / 2` allowed. -/
theorem Cell.loaded_le {T : Simplex} {C : Cell} (hC : C.ok T = true) {x z g : ℝ} (h : T.GoodLe x z g) {m0 m1 m2 : Bool} (hF : (m0, m1, m2) ∈ C.faces) {w0 w1 w2 : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (p0 : m0 = true → 0 < w0) (p1 : m1 = true → 0 < w1) (p2 : m2 = true → 0 < w2) :
    Loaded x z g ((envP x z g w0 w1 w2 0).view C.c0 C.c1 C.c2).fn := by
  obtain ⟨a, b, c, d, hQ, ha, hb, hc, hd, hs, hx, hz, hg⟩ := h.1
  simp only [Cell.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨hb0, hq⟩, hall⟩ := hC
  let ρ : Fin 7 → ℝ := ![w0, w1, w2, a / T.Q, b / T.Q, c / T.Q, d / T.Q]
  have hE : envR T ρ = envP x z g w0 w1 w2 (envR T ρ).fac := by
    simp only [envR, envP, ρ, L4.R, Env.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · simp; field_simp; linarith
    · simp; field_simp; linarith
    · simp; field_simp; linarith
    · simp; field_simp; linarith
    · simp
  have hρ : ∀ i, 0 ≤ ρ i := by
    intro i; fin_cases i <;> simp [ρ] <;> first | assumption | positivity
  have R := envRep T C.b ρ
  rw [hE] at R
  set E := envP x z g w0 w1 w2 (envR T ρ).fac with hE'
  have Rf := fun i => R.force C.form (R.view C.c0 C.c1 C.c2) i (slots C.tets)
  have test : ∀ i, forceOK C (envK T C.b) (2 ^ (C.b - 1) * ((2 ^ (C.b * 8320) - 1) / (2 ^ C.b - 1))) (2 ^ (C.b * 640)) i
      ((envK T C.b).force C.form ((envK T C.b).view C.c0 C.c1 C.c2) i (slots C.tets)) = true := by
    intro i
    have := hall i (by fin_cases i <;> simp)
    simpa only [Cell.check, fn_eq, V3.fc_eq, partsK_eq, Env.force] using this
  have hdeg : deg C.form + 1 + 1 ≤ 8 := by cases C.form <;> decide
  have strict : ∀ i ∈ C.I.toFinset, ∀ j, j ≠ i → 0 < (E.force C.form (E.view C.c0 C.c1 C.c2) i (slots C.tets)).dot ((E.vtx i).sub (E.vtx j)) := by
    intro i hi j hj
    have ht := test i
    rw [forceOK, show C.I.contains i = true by simpa using hi, Bool.cond_true, List.all_eq_true] at ht
    have hr := ht j (by fin_cases j <;> simp)
    rw [Kr.fc_eq, show (i == j) = false by simpa using hj.symm, Bool.false_or] at hr
    refine pos_of_rowOK (ρ := ρ) hdeg ((Rf i).dot ((R.vtx i).sub (R.vtx j))) hb0 hr hF hρ p0 p1 p2 ?_ ?_ ?_ ?_ <;> simp [ρ] <;> positivity
  have zero : ∀ i, i ∉ C.I.toFinset → (E.force C.form (E.view C.c0 C.c1 C.c2) i (slots C.tets)).fn = 0 := by
    intro i hi
    have ht := test i
    rw [forceOK, show C.I.contains i = false by simpa using hi, Bool.cond_false, decide_eq_true_eq] at ht
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
    have hd' : deg C.form + 1 ≤ 8 := by omega
    obtain ⟨r1, r2, r3⟩ := Rf i
    rw [Rk, t1] at r1; rw [Rk, t2] at r2; rw [Rk, t3] at r3
    rw [V3.fn, r1.eq_zero hb0 (separates hd') t4, r2.eq_zero hb0 (separates hd') t5, r3.eq_zero hb0 (separates hd') t6]
    ext k; fin_cases k <;> rfl
  have ev : ∀ i, vt x z i = (E.vtx i).fn := by intro i; fin_cases i <;> rfl
  have ec : ∀ v : V3 ℝ, cog g v.fn = (E.cogr v).fn := by
    intro v; ext k; fin_cases k
    · show (1 + 2 * g) * v.x - g * (v.x + v.y + v.z) = (1 + (g + g)) * v.x - g * (v.x + v.y + v.z); ring
    · show (1 + 2 * g) * v.y - g * (v.x + v.y + v.z) = (1 + (g + g)) * v.y - g * (v.x + v.y + v.z); ring
    · show (1 + 2 * g) * v.z - g * (v.x + v.y + v.z) = (1 + (g + g)) * v.z - g * (v.x + v.y + v.z); ring
  have ex : ∀ v w : V3 ℝ, cr v.fn w.fn = (v.cross w).fn := by intro v w; ext k; fin_cases k <;> simp [cr, V3.fn, V3.cross]
  change Loaded x z g (E.view C.c0 C.c1 C.c2).fn
  refine ⟨C.I.toFinset, fun i => (E.force C.form (E.view C.c0 C.c1 C.c2) i (slots C.tets)).fn, fun i _ => ?_, fun i hi j hj => ?_, ?_, ?_, exists_quad_le h.2.1 h.2.2 hq⟩
  · simp only [dt, V3.fn, Env.force, V3.cross]; simp; ring
  · have := strict i hi j hj
    rw [ev, ev]
    simp only [V3.dot, V3.sub] at this
    simp [dt, V3.fn]; linarith
  · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => zero i hi]
    ext k; rw [Finset.sum_apply]
    fin_cases k
    exacts [force_x E C.form _ C.tets, force_y E C.form _ C.tets, force_z E C.form _ C.tets]
  · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp only [zero i hi]; ext k; fin_cases k <;> simp [cr, cog]]
    ext k; rw [Finset.sum_apply]
    simp only [ev, ec, ex]
    fin_cases k
    exacts [torque_x E C.form _ C.tets, torque_y E C.form _ C.tets, torque_z E C.form _ C.tets]

section
variable {T : Simplex} {C : Cell} {x z g : ℝ} (hC : C.ok T = true)
include hC

theorem on3_le (hF : (true, true, true) ∈ C.faces) (h : T.GoodLe x z g) : On3 (Loaded x z g) (corF x z C.c0) (corF x z C.c1) (corF x z C.c2) := by
  intro l m n hl hm hn
  have := C.loaded_le hC h hF hl.le hm.le hn.le (fun _ => hl) (fun _ => hm) fun _ => hn
  rwa [view_fn] at this
theorem on01_le (hF : (true, true, false) ∈ C.faces) (h : T.GoodLe x z g) : On2 (Loaded x z g) (corF x z C.c0) (corF x z C.c1) := by
  intro l m hl hm
  have := C.loaded_le hC h hF hl.le hm.le le_rfl (fun _ => hl) (fun _ => hm) (by simp)
  rwa [view_fn, zero_smul, add_zero] at this
theorem on02_le (hF : (true, false, true) ∈ C.faces) (h : T.GoodLe x z g) : On2 (Loaded x z g) (corF x z C.c0) (corF x z C.c2) := by
  intro l m hl hm
  have := C.loaded_le hC h hF hl.le le_rfl hm.le (fun _ => hl) (by simp) fun _ => hm
  rwa [view_fn, zero_smul, add_zero] at this
theorem on12_le (hF : (false, true, true) ∈ C.faces) (h : T.GoodLe x z g) : On2 (Loaded x z g) (corF x z C.c1) (corF x z C.c2) := by
  intro l m hl hm
  have := C.loaded_le hC h hF le_rfl hl.le hm.le (by simp) (fun _ => hl) fun _ => hm
  rwa [view_fn, zero_smul, zero_add] at this
theorem on0c_le (hF : (true, false, false) ∈ C.faces) (h : T.GoodLe x z g) : On1 (Loaded x z g) (corF x z C.c0) := by
  intro l hl
  have := C.loaded_le hC h hF hl.le le_rfl le_rfl (fun _ => hl) (by simp) (by simp)
  rwa [view_fn, zero_smul, zero_smul, add_zero, add_zero] at this
theorem on1c_le (hF : (false, true, false) ∈ C.faces) (h : T.GoodLe x z g) : On1 (Loaded x z g) (corF x z C.c1) := by
  intro l hl
  have := C.loaded_le hC h hF le_rfl hl.le le_rfl (by simp) (fun _ => hl) (by simp)
  rwa [view_fn, zero_smul, zero_smul, add_zero, zero_add] at this
theorem on2c_le (hF : (false, false, true) ∈ C.faces) (h : T.GoodLe x z g) : On1 (Loaded x z g) (corF x z C.c2) := by
  intro l hl
  have := C.loaded_le hC h hF le_rfl le_rfl hl.le (by simp) (by simp) fun _ => hl
  rwa [view_fn, zero_smul, zero_smul, zero_add, zero_add] at this
end

/-! ### The cover -/

section cover
variable {G : (Fin 3 → ℝ) → Prop}

/-- The property holds on the cone, with the corners in any order. -/
local macro "tri " h:term : tactic =>
  `(tactic| first | exact $h | exact Tri.rot $h | exact Tri.rot (Tri.rot $h) | exact Tri.swap $h | exact Tri.rot (Tri.swap $h) | exact Tri.rot (Tri.rot (Tri.swap $h)))

/-- An identity between combinations of the corners. -/
local macro "corner" : tactic => `(tactic| (ext i; fin_cases i <;> simp <;> ring))

/-- **The cover for `x - z = 1 / 2`.** The letters are as in `cover`. The corners `H` and `U` lie on the ray of `O`. -/
theorem cover_side {x z : ℝ} (hz : 0 < z) (hx : x < 1) (h : x - z = 1 / 2) (hW : 14 * z < 9 * (2 * x - 1)) {O A K N Q R W Z C B M P : Fin 3 → ℝ}
    (eO : O = ![1, 1, 1]) (eA : A = ![1, 0, 0]) (eK : K = ![1, 1, 0]) (eN : N = ![1, 0, -1]) (eQ : Q = ![2, -1, -1]) (eR : R = ![1, 1, -2])
    (eW : W = ![14, 9, 0]) (eZ : Z = ![2 * x - 1, z, 0])
    (eC : C = ![x, z, x - 1]) (eB : B = ![x + z, 0, x - 1]) (eM : M = ![x + z, x + z, 2 * (x - 1)]) (eP : P = ![1 + z, x - 1, x - 1])
    (AOZ : Tri G A O Z) (OZW : Tri G O Z W) (WKO : Tri G W K O) (BNC : Tri G B N C) (ABC : Tri G A B C)
    (ACZ : Tri G A C Z) (NRM : Tri G N R M) (NMC : Tri G N M C) (MKZ : Tri G M K Z) (MZC : Tri G M Z C) (PQN : Tri G P Q N) (PNB : Tri G P N B)
    (APB : Tri G A P B) : Tri G O Q R := by
  have p2 : 0 < 2 * x - 1 - z := by linarith
  have p3 : 0 < 9 * (2 * x - 1) - 14 * z := sub_pos.2 hW
  have p4 : 0 < x - z := by linarith
  have p5 : 0 < 2 * x + z - 1 := by linarith
  have p6 : 0 < 1 - x := by linarith
  have p7 : 0 < x + z := by linarith
  have p9 : 0 < (x - z) * (2 * x - 1 + z) := mul_pos p4 (by linarith)
  have p10 : 0 < (1 - x) * (x - z) := mul_pos p6 p4
  have p11 : 0 < (x - z) * (2 * x + z - 1) := mul_pos p4 p5
  have two : (0 : ℝ) < 2 := two_pos
  have three : (0 : ℝ) < 3 := three_pos
  have five : (0 : ℝ) < 5 := by norm_num
  have ZKO : Tri G Z K O := Tri.split p2 five p3 (by subst eW eZ eK; corner) (by tri OZW) WKO
  have AKO : Tri G A K O := Tri.split (D := Z) one_pos p2 hz (by subst eA eK eZ; corner) (by tri AOZ) ZKO
  obtain ⟨AMC, AMZ⟩ : Tri G A M C ∧ Tri G A M Z := Tri.flip p9 hz (mul_pos two hz) p4 (by subst eA eM eC eZ; corner) ACZ (by tri MZC)
  have AKM : Tri G A K M := Tri.split (D := Z) one_pos p2 hz (by subst eA eK eZ; corner) (by tri AMZ) (by tri MKZ)
  have ANC : Tri G A N C := Tri.split (D := B) one_pos p5 p6 (by subst eA eN eB; corner) ABC BNC
  have ANM : Tri G A N M := Tri.fan (D := C) p7 p11 p10 hz (by subst eA eN eM eC; corner) ANC NMC AMC
  obtain ⟨ARN, ARM⟩ : Tri G A R N ∧ Tri G A R M :=
    Tri.flip (mul_pos two p5) p7 (mul_pos two p5) one_pos (by subst eA eR eN eM; corner) ANM (by tri NRM)
  have KRA : Tri G K R A := Tri.split (D := M) one_pos p5 p6 (by subst eK eR eM; corner) (by tri AKM) (by tri ARM)
  have ANP : Tri G A N P := Tri.split (D := B) one_pos p5 p6 (by subst eA eN eB; corner) (by tri APB) (by tri PNB)
  have AQN : Tri G A Q N := Tri.split (D := P) one_pos p5 p6 (by subst eA eQ eP; corner) (by tri ANP) PQN
  have QRA : Tri G Q R A := Tri.split (D := N) three one_pos one_pos (by subst eQ eR eN; corner) (by tri AQN) (by tri ARN)
  have ORA : Tri G O R A := Tri.split (D := K) three two one_pos (by subst eO eR eK; corner) (by tri AKO) KRA
  exact Tri.split (D := A) three one_pos one_pos (by subst eO eQ eA; corner) (by tri ORA) (by tri QRA)

end cover

/-! ### The cells -/

/-- Replace the matrices at the corners of the parameters by those at other corners. -/
def Cell.sub (C : Cell) (μ : Tet → List Tet) : Cell := { C with tets := C.tets.flatMap μ }

/- The cells of `ThreefoldForcesWide` with the faces where the forces are strict for `x - z = 1 / 2` (and also for `g = 0`). -/
def sideABC : Cell := { wideABC with faces := [(true, false, true), (false, true, true), (true, true, true)] }
def sideACZ : Cell := { wideACZ with faces := [(false, true, true), (true, true, true)] }
def sideAHZ : Cell := { wideAHZ with faces := [(true, true, false), (true, false, true), (true, true, true)] }
def sideAPB : Cell := { wideAPB with faces := [(false, true, false), (true, true, false), (false, true, true), (true, true, true)] }
def sideBNC : Cell := { wideBNC with faces := [(true, true, true)] }
def sideC : Cell := { wideC with faces := [(true, false, false)] }
def sideHZW : Cell := { wideHZW with faces := [(false, true, true), (true, false, true), (true, true, true)] }
def sideMKZ : Cell := { wideMKZ with faces := [(true, true, false), (true, false, true), (true, true, true)] }
def sideMZC : Cell := { wideMZC with faces := [(true, true, true)] }
def sideNMC : Cell := { wideNMC with faces := [(false, true, false), (true, true, false), (true, false, true), (false, true, true), (true, true, true)] }
def sideNRM : Cell := { wideNRM with faces := [(false, true, false), (true, true, false), (false, true, true), (true, true, true)] }
def sidePNB : Cell := { widePNB with faces := [(true, true, false), (true, true, true)] }
def sidePQN : Cell := { widePQN with faces := [(true, true, false), (true, true, true)] }
def sidePQN2 : Cell := { widePQN2 with faces := [(false, true, true)] }
def sideQ : Cell := { wideQ with faces := [(true, false, false)] }
def sideWKU : Cell := { wideWKU with faces := [(true, false, false), (false, true, false), (true, true, false), (false, true, true), (true, true, true)] }

/-- The cells of the cover. -/
def sideCells : List Cell := [sideABC, sideACZ, sideAHZ, sideAPB, sideBNC, sideC, sideHZW, sideMKZ, sideMZC, sideNMC, sideNRM, sidePNB, sidePQN, sidePQN2, sideQ, sideWKU]

/-- The face `x - z = 1 / 2` of the tetrahedron `simplex1`, as a tetrahedron with a double corner. -/
def face2 : Simplex := ⟨10000, ⟨7768, 7883, 8011, 8011⟩, ⟨2768, 2883, 3011, 3011⟩, ⟨0, 0, -283, -283⟩⟩
/-- The matrices of the fourth corner are used at the double corner. -/
def subFace (t : Tet) : List Tet := if t.k = 2 then [] else if t.k = 3 then [{ t with k := 2 }, t] else [t]

/-- The edge `x - z = 1 / 2`, `g = 0` of the tetrahedron, as a tetrahedron with two double corners. -/
def edge12 : Simplex := ⟨10000, ⟨7768, 7883, 7768, 7883⟩, ⟨2768, 2883, 2768, 2883⟩, ⟨0, 0, 0, 0⟩⟩
/-- The matrices of the first two corners are used twice. -/
def subEdge (t : Tet) : List Tet :=
  if t.k = 2 then [] else if t.k = 3 then [] else if t.k = 0 then [t, { t with k := 2 }] else if t.k = 1 then [t, { t with k := 3 }] else [t]

theorem faceABC_ok : (sideABC.sub subFace).ok face2 = true := by decide +kernel
theorem faceACZ_ok : (sideACZ.sub subFace).ok face2 = true := by decide +kernel
theorem faceAHZ_ok : (sideAHZ.sub subFace).ok face2 = true := by decide +kernel
theorem faceAPB_ok : (sideAPB.sub subFace).ok face2 = true := by decide +kernel
theorem faceBNC_ok : (sideBNC.sub subFace).ok face2 = true := by decide +kernel
theorem faceC_ok : (sideC.sub subFace).ok face2 = true := by decide +kernel
theorem faceHZW_ok : (sideHZW.sub subFace).ok face2 = true := by decide +kernel
theorem faceMKZ_ok : (sideMKZ.sub subFace).ok face2 = true := by decide +kernel
theorem faceMZC_ok : (sideMZC.sub subFace).ok face2 = true := by decide +kernel
theorem faceNMC_ok : (sideNMC.sub subFace).ok face2 = true := by decide +kernel
theorem faceNRM_ok : (sideNRM.sub subFace).ok face2 = true := by decide +kernel
theorem facePNB_ok : (sidePNB.sub subFace).ok face2 = true := by decide +kernel
theorem facePQN_ok : (sidePQN.sub subFace).ok face2 = true := by decide +kernel
theorem facePQN2_ok : (sidePQN2.sub subFace).ok face2 = true := by decide +kernel
theorem faceQ_ok : (sideQ.sub subFace).ok face2 = true := by decide +kernel
theorem faceWKU_ok : (sideWKU.sub subFace).ok face2 = true := by decide +kernel

theorem face_ok : ∀ C ∈ sideCells, (C.sub subFace).ok face2 = true := by
  simp only [sideCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨faceABC_ok, faceACZ_ok, faceAHZ_ok, faceAPB_ok, faceBNC_ok, faceC_ok, faceHZW_ok, faceMKZ_ok, faceMZC_ok, faceNMC_ok, faceNRM_ok, facePNB_ok, facePQN_ok, facePQN2_ok, faceQ_ok, faceWKU_ok⟩

theorem edgeABC_ok : (sideABC.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeACZ_ok : (sideACZ.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeAHZ_ok : (sideAHZ.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeAPB_ok : (sideAPB.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeBNC_ok : (sideBNC.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeC_ok : (sideC.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeHZW_ok : (sideHZW.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeMKZ_ok : (sideMKZ.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeMZC_ok : (sideMZC.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeNMC_ok : (sideNMC.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeNRM_ok : (sideNRM.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgePNB_ok : (sidePNB.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgePQN_ok : (sidePQN.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgePQN2_ok : (sidePQN2.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeQ_ok : (sideQ.sub subEdge).ok edge12 = true := by decide +kernel
theorem edgeWKU_ok : (sideWKU.sub subEdge).ok edge12 = true := by decide +kernel

theorem edge_ok : ∀ C ∈ sideCells, (C.sub subEdge).ok edge12 = true := by
  simp only [sideCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨edgeABC_ok, edgeACZ_ok, edgeAHZ_ok, edgeAPB_ok, edgeBNC_ok, edgeC_ok, edgeHZW_ok, edgeMKZ_ok, edgeMZC_ok, edgeNMC_ok, edgeNRM_ok, edgePNB_ok, edgePQN_ok, edgePQN2_ok, edgeQ_ok, edgeWKU_ok⟩

/-- On the face, the forces of the cell `A, P, B` are also strict on its side `A B`, and those of `P, N, B` on `N B`. -/
def fullAPB : Cell := { wideAPB with faces := [(false, false, true), (true, false, true)] }
def fullPNB : Cell := { widePNB with faces := [(false, true, true)] }
theorem faceAPB'_ok : (fullAPB.sub subFace).ok face2 = true := by decide +kernel
theorem facePNB'_ok : (fullPNB.sub subFace).ok face2 = true := by decide +kernel

variable {x z g : ℝ}

/-! ### All views -/

section views
variable {G : (Fin 3 → ℝ) → Prop} {X Y Z : Fin 3 → ℝ} {s : ℝ}

theorem On2.unscale (hs : 0 < s) (h : On2 G X (s • Y)) : On2 G X Y := fun l m hl hm => by
  convert h l (m / s) hl (by positivity) using 1
  rw [smul_smul, div_mul_cancel₀ _ hs.ne']

theorem On3.unscale (hs : 0 < s) (h : On3 G X Y (s • Z)) : On3 G X Y Z := fun l m n hl hm hn => by
  convert h l m (n / s) hl hm (by positivity) using 1
  rw [smul_smul, div_mul_cancel₀ _ hs.ne']

theorem On3.rot (h : On3 G X Y Z) : On3 G Y Z X := fun l m n hl hm hn => by
  convert h n l m hn hl hm using 1; module

/-- **From the cells to all views.** `G` holds at all views with forces, on the segment from `O` to `Z`, and at the rays and plane angles of `A`, `N`, `B`. -/
theorem tri_of_cells {T : Simplex} {μ : Tet → List Tet} (ok : ∀ C ∈ sideCells, (C.sub μ).ok T = true) (h : T.GoodLe x z g) (hxz : x - z = 1 / 2)
    (hL : ∀ u, Loaded x z g u → G u) (h0 : G 0) (hseg : ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → 0 < l + m → G (l • ![1, 1, 1] + m • ![2 * x - 1, z, 0]))
    (hA : On1 G ![1, 0, 0]) (hN : On1 G ![1, 0, -1]) (hB : On1 G ![x + z, 0, x - 1]) (AB : On2 G ![1, 0, 0] ![x + z, 0, x - 1])
    (NB : On2 G ![1, 0, -1] ![x + z, 0, x - 1]) : Tri G ![1, 1, 1] ![2, -1, -1] ![1, 1, -2] := by
  obtain ⟨x0, x1, z0, z1, g0, g1⟩ := id h.2.1
  have hz : 0 < z := by linarith
  have hW' : 14 * z < 9 * (2 * x - 1) := by linarith only [hxz, hz]
  have AC : On2 G ![1, 0, 0] ![x, z, x - 1] := by
    rw [atA x z, atC x z]; exact (On2.mono hL (on02_le (C := sideABC.sub μ) (ok _ (by simp [sideCells])) (show (true, false, true) ∈ sideABC.faces by decide) h))
  have BC : On2 G ![x + z, 0, x - 1] ![x, z, x - 1] := by
    rw [atB x z, atC x z]; exact (On2.mono hL (on12_le (C := sideABC.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideABC.faces by decide) h))
  have ABC : On3 G ![1, 0, 0] ![x + z, 0, x - 1] ![x, z, x - 1] := by
    rw [atA x z, atB x z, atC x z]; exact (On3.mono hL (on3_le (C := sideABC.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideABC.faces by decide) h))
  have CZ : On2 G ![x, z, x - 1] ![2 * x - 1, z, 0] := by
    rw [atC x z, atZ x z]; exact (On2.mono hL (on12_le (C := sideACZ.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideACZ.faces by decide) h))
  have ACZ : On3 G ![1, 0, 0] ![x, z, x - 1] ![2 * x - 1, z, 0] := by
    rw [atA x z, atC x z, atZ x z]; exact (On3.mono hL (on3_le (C := sideACZ.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideACZ.faces by decide) h))
  have AH : On2 G ![1, 0, 0] ![2 * x - 1 - z, z, z] := by
    rw [atA x z, atH x z]; exact (On2.mono hL (on01_le (C := sideAHZ.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sideAHZ.faces by decide) h))
  have AZ : On2 G ![1, 0, 0] ![2 * x - 1, z, 0] := by
    rw [atA x z, atZ x z]; exact (On2.mono hL (on02_le (C := sideAHZ.sub μ) (ok _ (by simp [sideCells])) (show (true, false, true) ∈ sideAHZ.faces by decide) h))
  have AHZ : On3 G ![1, 0, 0] ![2 * x - 1 - z, z, z] ![2 * x - 1, z, 0] := by
    rw [atA x z, atH x z, atZ x z]; exact (On3.mono hL (on3_le (C := sideAHZ.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideAHZ.faces by decide) h))
  have hP : On1 G ![1 + z, x - 1, x - 1] := by
    rw [atP x z]; exact (On1.mono hL (on1c_le (C := sideAPB.sub μ) (ok _ (by simp [sideCells])) (show (false, true, false) ∈ sideAPB.faces by decide) h))
  have AP : On2 G ![1, 0, 0] ![1 + z, x - 1, x - 1] := by
    rw [atA x z, atP x z]; exact (On2.mono hL (on01_le (C := sideAPB.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sideAPB.faces by decide) h))
  have PB : On2 G ![1 + z, x - 1, x - 1] ![x + z, 0, x - 1] := by
    rw [atP x z, atB x z]; exact (On2.mono hL (on12_le (C := sideAPB.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideAPB.faces by decide) h))
  have APB : On3 G ![1, 0, 0] ![1 + z, x - 1, x - 1] ![x + z, 0, x - 1] := by
    rw [atA x z, atP x z, atB x z]; exact (On3.mono hL (on3_le (C := sideAPB.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideAPB.faces by decide) h))
  have BNC : On3 G ![x + z, 0, x - 1] ![1, 0, -1] ![x, z, x - 1] := by
    rw [atB x z, atN x z, atC x z]; exact (On3.mono hL (on3_le (C := sideBNC.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideBNC.faces by decide) h))
  have ZW : On2 G ![2 * x - 1, z, 0] ![14, 9, 0] := by
    rw [atZ x z, atW x z]; exact (On2.mono hL (on12_le (C := sideHZW.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideHZW.faces by decide) h))
  have HW : On2 G ![2 * x - 1 - z, z, z] ![14, 9, 0] := by
    rw [atH x z, atW x z]; exact (On2.mono hL (on02_le (C := sideHZW.sub μ) (ok _ (by simp [sideCells])) (show (true, false, true) ∈ sideHZW.faces by decide) h))
  have HZW : On3 G ![2 * x - 1 - z, z, z] ![2 * x - 1, z, 0] ![14, 9, 0] := by
    rw [atH x z, atZ x z, atW x z]; exact (On3.mono hL (on3_le (C := sideHZW.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideHZW.faces by decide) h))
  have MK : On2 G ![x + z, x + z, 2 * (x - 1)] ![1, 1, 0] := by
    rw [atM x z, atK x z]; exact (On2.mono hL (on01_le (C := sideMKZ.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sideMKZ.faces by decide) h))
  have MZ : On2 G ![x + z, x + z, 2 * (x - 1)] ![2 * x - 1, z, 0] := by
    rw [atM x z, atZ x z]; exact (On2.mono hL (on02_le (C := sideMKZ.sub μ) (ok _ (by simp [sideCells])) (show (true, false, true) ∈ sideMKZ.faces by decide) h))
  have MKZ : On3 G ![x + z, x + z, 2 * (x - 1)] ![1, 1, 0] ![2 * x - 1, z, 0] := by
    rw [atM x z, atK x z, atZ x z]; exact (On3.mono hL (on3_le (C := sideMKZ.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideMKZ.faces by decide) h))
  have MZC : On3 G ![x + z, x + z, 2 * (x - 1)] ![2 * x - 1, z, 0] ![x, z, x - 1] := by
    rw [atM x z, atZ x z, atC x z]; exact (On3.mono hL (on3_le (C := sideMZC.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideMZC.faces by decide) h))
  have hM : On1 G ![x + z, x + z, 2 * (x - 1)] := by
    rw [atM x z]; exact (On1.mono hL (on1c_le (C := sideNMC.sub μ) (ok _ (by simp [sideCells])) (show (false, true, false) ∈ sideNMC.faces by decide) h))
  have hC : On1 G ![x, z, x - 1] := by
    rw [atC x z]; exact (On1.mono hL (on0c_le (C := sideC.sub μ) (ok _ (by simp [sideCells])) (show (true, false, false) ∈ sideC.faces by decide) h))
  have NM : On2 G ![1, 0, -1] ![x + z, x + z, 2 * (x - 1)] := by
    rw [atN x z, atM x z]; exact (On2.mono hL (on01_le (C := sideNMC.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sideNMC.faces by decide) h))
  have NC : On2 G ![1, 0, -1] ![x, z, x - 1] := by
    rw [atN x z, atC x z]; exact (On2.mono hL (on02_le (C := sideNMC.sub μ) (ok _ (by simp [sideCells])) (show (true, false, true) ∈ sideNMC.faces by decide) h))
  have MC : On2 G ![x + z, x + z, 2 * (x - 1)] ![x, z, x - 1] := by
    rw [atM x z, atC x z]; exact (On2.mono hL (on12_le (C := sideNMC.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideNMC.faces by decide) h))
  have NMC : On3 G ![1, 0, -1] ![x + z, x + z, 2 * (x - 1)] ![x, z, x - 1] := by
    rw [atN x z, atM x z, atC x z]; exact (On3.mono hL (on3_le (C := sideNMC.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideNMC.faces by decide) h))
  have hR : On1 G ![1, 1, -2] := by
    rw [atR x z]; exact (On1.mono hL (on1c_le (C := sideNRM.sub μ) (ok _ (by simp [sideCells])) (show (false, true, false) ∈ sideNRM.faces by decide) h))
  have NR : On2 G ![1, 0, -1] ![1, 1, -2] := by
    rw [atN x z, atR x z]; exact (On2.mono hL (on01_le (C := sideNRM.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sideNRM.faces by decide) h))
  have RM : On2 G ![1, 1, -2] ![x + z, x + z, 2 * (x - 1)] := by
    rw [atR x z, atM x z]; exact (On2.mono hL (on12_le (C := sideNRM.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideNRM.faces by decide) h))
  have NRM : On3 G ![1, 0, -1] ![1, 1, -2] ![x + z, x + z, 2 * (x - 1)] := by
    rw [atN x z, atR x z, atM x z]; exact (On3.mono hL (on3_le (C := sideNRM.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideNRM.faces by decide) h))
  have PN : On2 G ![1 + z, x - 1, x - 1] ![1, 0, -1] := by
    rw [atP x z, atN x z]; exact (On2.mono hL (on01_le (C := sidePNB.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sidePNB.faces by decide) h))
  have PNB : On3 G ![1 + z, x - 1, x - 1] ![1, 0, -1] ![x + z, 0, x - 1] := by
    rw [atP x z, atN x z, atB x z]; exact (On3.mono hL (on3_le (C := sidePNB.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sidePNB.faces by decide) h))
  have hQ : On1 G ![2, -1, -1] := by
    rw [atQ x z]; exact (On1.mono hL (on0c_le (C := sideQ.sub μ) (ok _ (by simp [sideCells])) (show (true, false, false) ∈ sideQ.faces by decide) h))
  have PQ : On2 G ![1 + z, x - 1, x - 1] ![2, -1, -1] := by
    rw [atP x z, atQ x z]; exact (On2.mono hL (on01_le (C := sidePQN.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sidePQN.faces by decide) h))
  have PQN : On3 G ![1 + z, x - 1, x - 1] ![2, -1, -1] ![1, 0, -1] := by
    rw [atP x z, atQ x z, atN x z]; exact (On3.mono hL (on3_le (C := sidePQN.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sidePQN.faces by decide) h))
  have QN : On2 G ![2, -1, -1] ![1, 0, -1] := by
    rw [atQ x z, atN x z]; exact (On2.mono hL (on12_le (C := sidePQN2.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sidePQN2.faces by decide) h))
  have hW : On1 G ![14, 9, 0] := by
    rw [atW x z]; exact (On1.mono hL (on0c_le (C := sideWKU.sub μ) (ok _ (by simp [sideCells])) (show (true, false, false) ∈ sideWKU.faces by decide) h))
  have hK : On1 G ![1, 1, 0] := by
    rw [atK x z]; exact (On1.mono hL (on1c_le (C := sideWKU.sub μ) (ok _ (by simp [sideCells])) (show (false, true, false) ∈ sideWKU.faces by decide) h))
  have WK : On2 G ![14, 9, 0] ![1, 1, 0] := by
    rw [atW x z, atK x z]; exact (On2.mono hL (on01_le (C := sideWKU.sub μ) (ok _ (by simp [sideCells])) (show (true, true, false) ∈ sideWKU.faces by decide) h))
  have KU : On2 G ![1, 1, 0] ![2 * x - 1, 2 * x - 1, 2 * z] := by
    rw [atK x z, atU x z]; exact (On2.mono hL (on12_le (C := sideWKU.sub μ) (ok _ (by simp [sideCells])) (show (false, true, true) ∈ sideWKU.faces by decide) h))
  have WKU : On3 G ![14, 9, 0] ![1, 1, 0] ![2 * x - 1, 2 * x - 1, 2 * z] := by
    rw [atW x z, atK x z, atU x z]; exact (On3.mono hL (on3_le (C := sideWKU.sub μ) (ok _ (by simp [sideCells])) (show (true, true, true) ∈ sideWKU.faces by decide) h))
  have eH : ![2 * x - 1 - z, z, z] = z • (![1, 1, 1] : Fin 3 → ℝ) := by ext i; fin_cases i <;> simp; linarith only [hxz]
  have eU : ![2 * x - 1, 2 * x - 1, 2 * z] = (2 * z) • (![1, 1, 1] : Fin 3 → ℝ) := by ext i; fin_cases i <;> simp <;> linarith only [hxz]
  rw [eH] at AH AHZ HW HZW
  rw [eU] at KU WKU
  have hO : On1 G ![1, 1, 1] := fun l hl => by simpa using hseg l 0 hl.le le_rfl (by linarith only [hl])
  have hZ : On1 G ![2 * x - 1, z, 0] := fun m hm => by simpa using hseg 0 m le_rfl hm.le (by linarith only [hm])
  have OZ : On2 G ![1, 1, 1] ![2 * x - 1, z, 0] := fun l m hl hm => hseg l m hl.le hm.le (by linarith only [hl, hm])
  have KZ : On2 G ![1, 1, 0] ![2 * x - 1, z, 0] := by
    refine On2.join (D := ![14, 9, 0]) (s := 2 * x - 1 - z) (a := 9 * (2 * x - 1) - 14 * z) (b := 5) (by linarith only [hxz, hz])
      (by linarith only [hxz, hz]) (by norm_num) ?_ hW WK.swap ZW.swap
    ext i; fin_cases i <;> simp <;> ring
  exact cover_side hz (by linarith only [hxz, z1, hz]) hxz hW' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (tri_of_on h0 hA hO hZ (AH.unscale hz) OZ AZ (On3.unscale hz AHZ.rot.rot).rot) (tri_of_on h0 hO hZ hW OZ ZW (HW.swap.unscale hz).swap (On3.unscale hz HZW.rot).rot.rot)
    (tri_of_on h0 hW hK hO WK (KU.unscale (by linarith only [hz])) (HW.swap.unscale hz) (On3.unscale (by linarith only [hz]) WKU))
    (tri_of_on h0 hB hN hC NB.swap NC BC BNC) (tri_of_on h0 hA hB hC AB BC AC ABC) (tri_of_on h0 hA hC hZ AC CZ AZ ACZ)
    (tri_of_on h0 hN hR hM NR RM NM NRM) (tri_of_on h0 hN hM hC NM MC NC NMC) (tri_of_on h0 hM hK hZ MK KZ MZ MKZ) (tri_of_on h0 hM hZ hC MZ CZ.swap MC MZC)
    (tri_of_on h0 hP hQ hN PQ QN PN PQN) (tri_of_on h0 hP hN hB PN NB PB PNB) (tri_of_on h0 hA hP hB AP PB AB APB)

end views

variable {p : Fin 3 → ℝ³}

theorem rigidWithSides_perm {u : ℝ³} (π : Equiv.Perm (Fin 3)) (h : RigidWithSides x z (p ∘ π) u) : RigidWithSides x z p u := by
  intro ω τ hω
  rcases h ω τ hω with ⟨m, hm, H⟩ | ⟨k, h1, h2⟩
  · refine Or.inl ⟨m, hm, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := cap_perm' x z p π i
    rw [hj]
    refine H j fun k => ?_
    obtain ⟨l, hl⟩ := cap_perm x z p π k
    rw [hl, ← hj]; exact hi l
  · rw [sideNormal_perm] at h1 h2
    rw [sideVertex_perm] at h2
    exact Or.inr ⟨π k, h1, h2⟩

theorem rigidWithSides_smul {u : ℝ³} (h : RigidWithSides x z p u) (c : ℝ) : RigidWithSides x z p (c • u) := by
  intro ω τ hω
  rcases h ω τ hω with ⟨m, hm, H⟩ | ⟨k, h1, h2⟩
  · exact Or.inl ⟨m, by rw [real_inner_smul_right, hm, mul_zero], H⟩
  · exact Or.inr ⟨k, by rw [real_inner_smul_right, h1, mul_zero], h2⟩

/-- **From the cone to all views.** A property of views that does not depend on the sign holds everywhere if it holds on the cone, for any order of the edges. -/
theorem of_tri (hp : Sym g p) (g0 : -(1 / 2) < g) (g1 : g < 1) {P : ℝ³ → Prop} (hneg : ∀ u, P (-u) → P u)
    (T : ∀ π : Equiv.Perm (Fin 3), Tri (fun c => comb (p ∘ π) c ≠ 0 → P (comb (p ∘ π) c)) ![1, 1, 1] ![2, -1, -1] ![1, 1, -2]) {u : ℝ³} (hu : u ≠ 0) : P u := by
  have key : ∀ c : Fin 3 → ℝ, comb p c ≠ 0 → 0 ≤ c 0 + c 1 + c 2 → P (comb p c) := by
    intro c hc hsum
    obtain ⟨π, s1, s2⟩ := exists_sorted c
    have hs : c (π 0) + c (π 1) + c (π 2) = c 0 + c 1 + c 2 := by
      rw [← Fin.sum_univ_three fun i => c (π i), Equiv.sum_comp π c, Fin.sum_univ_three]
    have e : c ∘ π = ((c 0 + c 1 + c 2) / 3) • ![1, 1, 1] + ((c (π 0) - c (π 1)) / 3) • ![2, -1, -1] + ((c (π 1) - c (π 2)) / 3) • ![1, 1, -2] := by
      rw [← hs]; ext i; fin_cases i <;> simp <;> ring
    have T' := T π _ _ _ (by linarith only [hsum] : 0 ≤ (c 0 + c 1 + c 2) / 3) (by linarith only [s1] : 0 ≤ (c (π 0) - c (π 1)) / 3)
      (by linarith : 0 ≤ (c (π 1) - c (π 2)) / 3)
    rw [← e, comb_perm] at T'
    exact T' hc
  obtain ⟨c, rfl⟩ := exists_comb hp g0 g1 u
  rcases le_total 0 (c 0 + c 1 + c 2) with hs | hs
  · exact key c hu hs
  · have e : -comb p c = comb p ((-1 : ℝ) • c) := by rw [comb_smul, neg_one_smul]
    refine hneg _ ?_
    rw [e]
    exact key _ (by rw [← e]; exact neg_ne_zero.2 hu) (by simp only [Pi.smul_apply, smul_eq_mul]; linarith)

/-- The views on the segment. -/
theorem rigidWithSides_seg (hp : Sym g p) (R : Rough x z g) (hxz : x - z = 1 / 2) {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hlm : 0 < l + m) :
    RigidWithSides x z p (comb p (l • ![1, 1, 1] + m • ![2 * x - 1, z, 0])) := by
  obtain ⟨x0, x1, z0, z1, g0, g1⟩ := R
  rcases hm.eq_or_lt with rfl | hm
  · rw [zero_smul, add_zero, comb_smul]
    exact rigidWithSides_smul (rigidWithSides_axis hp (by linarith) (by linarith only [z0, z1, g1]) (by linarith only [z0, z1])
      (by linarith) (by linarith) (by linarith only [hxz, z0, z1])) _
  · obtain rfl : x = z + 1 / 2 := by linarith only [hxz]
    have hm' : 0 < m * z := mul_pos hm (by linarith only [z0, z1])
    have e : l • ![1, 1, 1] + m • ![2 * (z + 1 / 2) - 1, z, 0] = ![l + 2 * (m * z), l + m * z, l] := by
      ext i; fin_cases i <;> simp; ring
    rw [e]
    refine rigidWithSides_segment hp (by linarith only [z0, z1, g0]) (by linarith only [z0, z1, g1]) (by linarith only [z0, z1])
      (by linarith only [z0, z1]) hl hm' ?_
    have a1 : 0 ≤ l * (z * (1 + 2 * g)) := mul_nonneg hl (mul_nonneg (by linarith only [z0, z1]) (by linarith))
    have a2 : 1 / 5 * (9 / 10) < z * (1 + 2 * g) := mul_lt_mul'' z0 (by linarith only [g0]) (by norm_num) (by norm_num)
    have a3 : 0 < m * z * (18 * (z * (1 + 2 * g)) - 3 * (1 - g)) := mul_pos hm' (by linarith)
    unfold segK; linarith only [a1, a3]

/-- If the view is not the normal of a mirror, it is not parallel to a side. -/
theorem side_ne {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (hp : Sym g p) (g1 : g < 1) (hM : ¬ MirrorNormal p (view R)) (i j : Fin 3) (hij : i ≠ j) :
    sh R (p i - p j) ≠ 0 := by
  intro h0
  have hv := view_ne hR
  have hvv : ⟪view R, view R⟫ ≠ 0 := inner_self_ne_zero.2 hv
  have sv : sh R (view R) = 0 := sh_eq_zero_of_view hR (c := 1) (one_smul _ _).symm
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪p i - p j, view R⟫ / ⟪view R, view R⟫ := ⟨_, rfl⟩
  have o : ⟪p i - p j - t • view R, view R⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, ht, div_mul_cancel₀ _ hvv, sub_self]
  have e := inner_sh_of_view hR o (p i - p j - t • view R)
  rw [sh_sub_right, h0, ArcCap.sh_smul_right, sv, smul_zero, sub_zero, inner_zero_left, eq_comm, inner_self_eq_zero, sub_eq_zero] at e
  have hne : p i - p j ≠ 0 := by
    intro h1
    have h2 : ⟪p i - p j, p i⟫ = 1 - g := by rw [inner_sub_left, hp i i, hp j i, ite_eq_left rfl, ite_eq_right hij.symm]
    rw [h1, inner_zero_left] at h2
    linarith
  have t0 : t ≠ 0 := by rintro rfl; exact hne (by rw [e, zero_smul])
  exact hM ⟨i, j, hij, t⁻¹, by rw [e, inv_smul_smul₀ t0]⟩

/-- **The limit views.** Solids with `x - z = 1 / 2` whose views are rigid with the rows of the sides do not have passages with this limit. -/
theorem no_limit_side (hp : Sym g p) (R' : Rough x z g) (hxz : x - z = 1 / 2) {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (hM : ¬ MirrorNormal p (view R))
    (h : RigidWithSides x z p (view R)) {Ri Ro : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (lRi : Tendsto Ri atTop (𝓝 R)) (lRo : Tendsto Ro atTop (𝓝 R)) (hP : ∀ k, Pass (cap x z p) (Ri k) (o k) (Ro k)) : False := by
  obtain ⟨x0, x1, z0, z1, g0, g1⟩ := R'
  exact h.no_limit_of_sym (by linarith only [z0, z1, g0]) (by linarith only [z0, z1, g1]) (by linarith only [hxz, z0, z1])
    (by linarith only [z0, z1]) hxz.ge hp tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (fun _ => tendsto_const_nhds) (fun _ => hp) (fun _ => hxz.ge) hR (side_ne hR hp (by linarith only [z0, z1, g1]) hM) hRi hRo lRi lRo hP

/-! ### The face -/

/-- The relative interior of the face `x - z = 1 / 2` of the tetrahedron: the triangle with the corners `(7768, 2768, 0)`, `(7883, 2883, 0)`, `(8011, 3011, -283)`, divided
by `10000`. -/
def InFace (x z g : ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ 10000 * x = 7768 * a + 7883 * b + 8011 * c ∧ 10000 * z = 2768 * a + 2883 * b + 3011 * c ∧ 10000 * g = -283 * c

theorem inFace_iff : InFace x z g ↔ x - z = 1 / 2 ∧ 206590000 * x + 107540000 * z + 142080000 * g < 193858679 ∧
    24927489 < 20871250 * x + 31483750 * z + 44955000 * g ∧ g < 0 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, hx, hz, hg⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(193858679 - 206590000 * x - 107540000 * z - 142080000 * g) / 3612495, 2 * (20871250 * x + 31483750 * z + 44955000 * g - 24927489) / 1204165,
      -10000 * g / 283, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem InFace.good (h : InFace x z g) : face2.GoodLe x z g ∧ x - z = 1 / 2 ∧ g < 0 := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hx, hz, hg⟩ := h
  refine ⟨⟨⟨a, b, c / 2, c / 2, ?_, ha, hb, half_pos hc, half_pos hc, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> (try simp only [face2]) <;>
    (try push_cast) <;> linarith

/-- An instance. -/
theorem inFace_example : InFace (393 / 500) (143 / 500) (-1 / 200) := by rw [inFace_iff]; norm_num

/-- Every view is rigid with the rows of the sides, or the normal of a mirror. -/
theorem rigidWithSides_face (h : InFace x z g) (hp : Sym g p) {u : ℝ³} (hu : u ≠ 0) : RigidWithSides x z p u ∨ MirrorNormal p u := by
  obtain ⟨h, hxz, hg⟩ := h.good
  have g0 : -(1 / 2) < g := by linarith [h.2.1.g0]
  have g1 : g < 1 := by linarith
  refine of_tri hp g0 g1 (P := fun u => RigidWithSides x z p u ∨ MirrorNormal p u) (fun u => ?_) (fun π => ?_) hu
  · rintro (h1 | ⟨i, j, hij, c, h1⟩)
    · left; simpa using rigidWithSides_smul h1 (-1)
    · right; exact ⟨i, j, hij, -c, by rw [neg_smul, ← h1, neg_neg]⟩
  · have hq := hp.perm π
    have hL : ∀ c, Loaded x z g c → comb (p ∘ π) c ≠ 0 → RigidWithSides x z p (comb (p ∘ π) c) ∨ MirrorNormal p (comb (p ∘ π) c) :=
      fun c hc h0 => Or.inl (rigidAt_perm π (rigidAt_cap (rigidAt_of_loaded hq g0 g1 h0 hc))).withSides
    refine tri_of_cells face_ok h hxz hL (fun h0 => absurd (by simp [comb]) h0) (fun l m hl hm hlm _ => Or.inl (rigidWithSides_perm π (rigidWithSides_seg hq h.2.1 hxz hl hm hlm)))
      (fun l _ _ => Or.inl ?_) (fun l _ _ => Or.inr ⟨π 0, π 2, fun h4 => by simpa using π.injective h4, l, ?_⟩) ?_ ?_ ?_
    · rw [comb_smul]
      exact (rigidAt_perm π (rigidAt_cap ((rigidAt_edge hq h.2.1 hg).smul l))).withSides
    · rw [comb_smul, comb_eq]; simp [sub_eq_add_neg]
    · rw [atB x z]; exact On1.mono hL (on2c_le (C := fullAPB.sub subFace) faceAPB'_ok (show (false, false, true) ∈ fullAPB.faces by decide) h)
    · rw [atA x z, atB x z]; exact On2.mono hL (on02_le (C := fullAPB.sub subFace) faceAPB'_ok (show (true, false, true) ∈ fullAPB.faces by decide) h)
    · rw [atN x z, atB x z]; exact On2.mono hL (on12_le (C := fullPNB.sub subFace) facePNB'_ok (show (false, true, true) ∈ fullPNB.faces by decide) h)

/-- **Solids with obtuse angles at the apex and three faces parallel to the axis that are not locally Rupert.** They may be scaled and shifted. -/
theorem not_isLocallyRupert_face (h : InFace x z g) (hp : Sym g p) {s : ℝ} (hs : 0 < s) (a : ℝ³) :
    ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  obtain ⟨h', hxz, hg⟩ := h.good
  obtain ⟨x0, x1, z0, z1, g0, -⟩ := id h'.2.1
  have h1 : 0 < (g + 1 / 20) * z := mul_pos (by linarith only [g0]) (by linarith only [hxz, hg, x0, g0])
  have h2 : 0 < (g + 1 / 20) * (2 * x - 1) := mul_pos (by linarith only [g0]) (by linarith only [hg, x0, g0])
  exact not_isLocallyRupert_of_limits (by linarith only [hxz, hg, x0, g0]) (by linarith) (by linarith only [hxz, hg, z1, g0])
    (by linarith only [hxz, hg, x0, g0]) (abs_lt.2 ⟨by linarith only [hg, g0], by linarith only [hg, g0]⟩)
    (Or.inr ⟨hg, by linarith only [hg, x0, g0], by linarith, by linarith⟩) hp
    (fun R hR hM Ri Ro o hRi hRo lRi lRo hP => no_limit_side hp h'.2.1 hxz hR hM ((rigidWithSides_face h hp (view_ne hR)).resolve_right hM) hRi hRo lRi lRo hP) hs a

/-- The same in rational coordinates. -/
theorem not_isLocallyRupert_solidC_face {c : ℝ} (h : InFace x z ((c ^ 2 - 2 * c) / (1 + 2 * c ^ 2))) : ¬ IsLocallyRupert (Finset.univ.image (solidC x z c)) := by
  rw [solidC_eq]
  exact not_isLocallyRupert_face h (sym_edgesC c) (Real.sqrt_pos.2 (by positivity)) 0

/-! ### The edge with right angles at the apex -/

/-- The open edge `x - z = 1 / 2`, `g = 0` of the tetrahedron. -/
def InEdge (x z : ℝ) : Prop := x - z = 1 / 2 ∧ 7768 / 10000 < x ∧ x < 7883 / 10000

theorem InEdge.good (h : InEdge x z) : edge12.GoodLe x z 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨(7883 - 10000 * x) / 230, (10000 * x - 7768) / 230, (7883 - 10000 * x) / 230, (10000 * x - 7768) / 230, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (try simp only [edge12]) <;> (try push_cast) <;> linarith

theorem InEdge.box (h : InEdge x z) {t : ℝ} (h0 : z / x < t) (h1 : t < 1) : ArcBoxLe x z t := by
  obtain ⟨h2, h3, h4⟩ := h
  have : z < t * x := (div_lt_iff₀ (by linarith)).1 h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h1⟩ <;> linarith

/-- The Septopert is one of these solids. -/
theorem inEdge_m7 : InEdge (11 / 14) (2 / 7) := by unfold InEdge; norm_num

/-- The SeptopertM12 is another one. -/
theorem inEdge_m12 : InEdge (7 / 9) (5 / 18) := by unfold InEdge; norm_num

/-- Every view is rigid with the rows of the sides, or the normal of a mirror, or on an arc `p j - t p i` with `0 ≤ t ≤ z / x`. -/
theorem rigidWithSides_edge (h : InEdge x z) (hp : Sym 0 p) {u : ℝ³} (hu : u ≠ 0) : RigidWithSides x z p u ∨ Degenerate (z / x) p u := by
  have hE := h
  have hxz := h.1
  replace h := h.good
  have g0 : -(1 / 2) < (0 : ℝ) := by norm_num
  have g1 : (0 : ℝ) < 1 := one_pos
  obtain ⟨x0, x1, z0, z1, -, -⟩ := id h.2.1
  refine of_tri hp g0 g1 (P := fun u => RigidWithSides x z p u ∨ Degenerate (z / x) p u) (fun u => ?_) (fun π => ?_) hu
  · rintro (h1 | ⟨i, j, hij, c, h1⟩)
    · left; simpa using rigidWithSides_smul h1 (-1)
    · refine Or.inr ⟨i, j, hij, -c, ?_⟩
      rcases h1 with h1 | ⟨t, t0, t1, h1⟩
      · left; rw [neg_smul, ← h1, neg_neg]
      · right; exact ⟨t, t0, t1, by rw [neg_smul, ← h1, neg_neg]⟩
  · have hq := hp.perm π
    have h02 : π 2 ≠ π 0 := fun h4 => by simpa using π.injective h4
    have hL : ∀ c, Loaded x z 0 c → comb (p ∘ π) c ≠ 0 → RigidWithSides x z p (comb (p ∘ π) c) ∨ Degenerate (z / x) p (comb (p ∘ π) c) :=
      fun c hc h0 => Or.inl (rigidAt_perm π (rigidAt_cap (rigidAt_of_loaded hq g0 g1 h0 hc))).withSides
    have arc : ∀ c, OnArc c → comb (p ∘ π) c ≠ 0 → RigidWithSides x z p (comb (p ∘ π) c) ∨ Degenerate (z / x) p (comb (p ∘ π) c) := by
      rintro c ⟨k, t, t0, t1, rfl⟩ hc
      have e2 : comb (p ∘ π) (k • ![1, 0, -t]) = k • (p (π 0) - t • p (π 2)) := by rw [comb_smul, comb_eq]; simp [sub_eq_add_neg]
      rcases le_or_gt t (z / x) with h4 | h4
      · exact Or.inr ⟨π 2, π 0, h02, k, Or.inr ⟨t, t0, h4, e2⟩⟩
      · rcases t1.eq_or_lt with rfl | t1
        · exact Or.inr ⟨π 0, π 2, h02.symm, k, Or.inl (by rw [e2, one_smul])⟩
        · left
          have hne : comb (p ∘ π) ![1, 0, -t] ≠ 0 := fun h5 => hc (by rw [comb_smul, h5, smul_zero])
          rw [comb_smul]
          exact (rigidAt_perm π (rigidAt_cap ((rigidAt_of_loaded hq g0 g1 hne (arc_loaded_le (hE.box h4 t1))).smul k))).withSides
    refine tri_of_cells edge_ok h hxz hL (fun h0 => absurd (by simp [comb]) h0) (fun l m hl hm hlm _ => Or.inl (rigidWithSides_perm π (rigidWithSides_seg hq h.2.1 hxz hl hm hlm)))
      (fun l _ => arc _ ⟨l, 0, le_rfl, zero_le_one, by simp⟩) (fun l _ => arc _ ⟨l, 1, zero_le_one, le_rfl, rfl⟩) (fun l hl => ?_) (fun l m hl hm => ?_) (fun l m hl hm => ?_)
    · have := onArc_of (a := l * (x + z)) (c := l * (1 - x)) (by nlinarith only [hxz, x0, hl]) (by nlinarith only [x1, hl])
        (by nlinarith only [hxz, x0, hl])
      refine arc _ ?_
      convert this using 1; ext i; fin_cases i <;> simp; ring
    · have := onArc_of (a := l + m * (x + z)) (c := m * (1 - x)) (by nlinarith only [hxz, x0, hl, hm]) (by nlinarith only [x1, hm])
        (by nlinarith only [hxz, x0, hl, hm])
      refine arc _ ?_
      convert this using 1; ext i; fin_cases i <;> simp; ring
    · have := onArc_of (a := l + m * (x + z)) (c := l + m * (1 - x)) (by nlinarith only [hxz, x0, hl, hm])
        (by nlinarith only [x1, hl, hm]) (by nlinarith only [hxz, x0, hm])
      refine arc _ ?_
      convert this using 1; ext i; fin_cases i <;> simp; ring

/-- **Solids with right angles at the apex and three faces parallel to the axis that are not locally Rupert.** They may be scaled and shifted. -/
theorem not_isLocallyRupert_edge (h : InEdge x z) (hp : Sym 0 p) {s : ℝ} (hs : 0 < s) (a : ℝ³) :
    ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have R' := h.good.2.1
  obtain ⟨h1, h2, h3⟩ := id h
  refine not_isLocallyRupert_of_limits (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (Or.inl rfl) hp
    (fun R hR hM Ri Ro o hRi hRo lRi lRo hP => ?_) hs a
  rcases rigidWithSides_edge h hp (view_ne hR) with h4 | ⟨i, j, hij, k, h4 | ⟨t, t0, t1, h4⟩⟩
  · exact no_limit_side hp R' h1 hR hM h4 hRi hRo lRi lRo hP
  · exact hM ⟨i, j, hij, k, h4⟩
  · exact arc_no_limit (by linarith only [h2]) (by linarith) (by linarith) (by nlinarith only [h1, h2]) (by nlinarith)
      (by nlinarith only [h1, h2, h3, mul_pos (by linarith : 0 < z) (by linarith : 0 < z)]) hp hR hij t0 t1 h4
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (fun _ => tendsto_const_nhds) (fun _ => hp) (fun _ => le_rfl) hRi hRo lRi lRo hP

/-- **Both cases together, in rational coordinates.** The parameters lie on the plane `x - z = 1 / 2`, and the product `g` of two edges at the apex is at most `0`. -/
theorem not_isLocallyRupert_solidC_side {c : ℝ} (h : x - z = 1 / 2 ∧
    206590000 * x + 107540000 * z + 142080000 * ((c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)) < 193858679 ∧
    24927489 < 20871250 * x + 31483750 * z + 44955000 * ((c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)) ∧ (c ^ 2 - 2 * c) / (1 + 2 * c ^ 2) ≤ 0) :
    ¬ IsLocallyRupert (Finset.univ.image (solidC x z c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4.lt_or_eq with h4 | h4
  · exact not_isLocallyRupert_solidC_face (inFace_iff.2 ⟨h1, h2, h3, h4⟩)
  · rw [solidC_eq]
    have hp := sym_edgesC c
    rw [h4] at h2 h3 hp
    exact not_isLocallyRupert_edge ⟨h1, by linarith, by linarith⟩ hp (Real.sqrt_pos.2 (by positivity)) 0

end ThreefoldRigid
