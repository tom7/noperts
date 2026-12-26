module

public import Compact.FieldRep
public import Compact.LocalLeaf

@[expose] public section

/-!
# The numbers of a leaf over a number field stand for the conditions

The conditions of a leaf as functions of the real point `x` of the box, and the proof that the integers of the checker stand for them.
-/

namespace Compact.Field

open Compact.Local
open scoped Matrix

/-! ### The conditions -/

variable (θ : ℝ)

/-- The vertex with the number `j`. -/
noncomputable def vN (vs : List Pt) (j : ℕ) : Fin 3 → ℝ := Pt.val θ (vs.getD j default)

namespace Chart
variable (C : Chart)

/-- The view. -/
noncomputable def nR (x : V5 ℝ) : Fin 3 → ℝ := ![evR θ x C.n0, evR θ x C.n1, evR θ x C.n2]
/-- The scalar part and the vector part of the quaternion. -/
noncomputable def qR (x : V5 ℝ) : ℝ := evR θ x C.q
noncomputable def uR (x : V5 ℝ) : Fin 3 → ℝ := ![evR θ x C.u0, evR θ x C.u1, evR θ x C.u2]

/-- The combination of the basis. -/
noncomputable def vecR (c0 c1 c2 : ℤ) : Fin 3 → ℝ := (c0 : ℝ) • Pt.val θ C.b0 + (c1 : ℝ) • Pt.val θ C.b1 + (c2 : ℝ) • Pt.val θ C.b2

/-- The vector of a contact. -/
noncomputable def cR (t : Contact) : Fin 3 → ℝ := C.vecR θ t.c0 t.c1 t.c2

end Chart

/-- `h · (N v_i - D v_j)`. -/
noncomputable def cvR (vs : List Pt) (h : Fin 3 → ℝ) (Q : ℝ) (u : Fin 3 → ℝ) (t : Contact) : ℝ := h ⬝ᵥ turn Q u (vN θ vs t.i) - qsq Q u * (h ⬝ᵥ vN θ vs t.j)

/-- The condition of the cell for a mirror. -/
noncomputable def gR (m n : Fin 3 → ℝ) (Q : ℝ) (u : Fin 3 → ℝ) : ℝ := (m ⬝ᵥ m) * Q ^ 2 * (n ⬝ᵥ n) - (Q * (n ⬝ᵥ m) + u ⬝ᵥ (m ⨯₃ n)) ^ 2

/-- The multipliers times the condition of the cell. -/
noncomputable def Chart.gpartR (C : Chart) (l0 l1 : ℕ) (x : V5 ℝ) : ℝ :=
  match C.mir with
  | none => 0
  | some m => (l0 + l1 * mon x C.dv) * gR (Pt.val θ m) (C.nR θ x) (C.qR θ x) (C.uR θ x)

/-- The sum over the contacts minus the multipliers. -/
noncomputable def Chart.ineqR (C : Chart) (l0 l1 : ℕ) (L : List (List Contact)) (x : V5 ℝ) : ℝ :=
  psumR (fun t => cvR θ C.vs (C.nR θ x ⨯₃ C.cR θ t) (C.qR θ x) (C.uR θ x) t) x.x0 0 L - C.gpartR θ l0 l1 x

/-! ### The sum over the contacts -/

variable {θ} {K : Ctx} {F : Fld} (hF : F.Is θ) {d d' D E : Deg} {vs : List Pt} {vm : ℕ}

theorem smallV_iff : ∀ {l : List Pt}, Chart.smallV vm l = true → ∀ v ∈ l, v.size ≤ vm
  | [], _, _, h => absurd h List.not_mem_nil
  | v :: l, h, w, h' => by
    simp only [Chart.smallV, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact smallV_iff h.2 _ h'

theorem getD_size (hv : Chart.smallV vm vs = true) (j : ℕ) : (vs.getD j default).size ≤ vm := by
  rcases lt_or_ge j vs.length with h | h
  · rw [← List.getElem_eq_getD (h := h)]; exact smallV_iff hv _ (List.getElem_mem h)
  · rw [List.getD, List.getElem?_eq_none h]; exact Nat.zero_le _

/-- The coordinates of a rotated vector. -/
theorem turn_apply (q : ℝ) (u v : Fin 3 → ℝ) (i : Fin 3) : turn q u v i = (q ^ 2 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) * v i + 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u i +
    2 * q * ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] i := by
  simp only [turn, cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Rp.csum {f : Contact → Num} {G : Contact → ℝ} (h : ∀ t, Rp θ K d (f t) (G t)) : ∀ l, Rp θ K d (Field.csum f l) (csumR G l)
  | [] => Rp.zero
  | t :: l => (h t).add (Rp.csum h l)

theorem Rp.psum {f : Contact → Num} {G : Contact → ℝ} (h : ∀ t, Rp θ K d (f t) (G t)) {S : ℕ → ℤ} {s : ℝ} {n : ℕ} (hS : ∀ e ≤ n, Rep K d' 1 (S e) (s ^ e)) :
    ∀ {L : List (List Contact)} {e : ℕ}, L.length + e ≤ n + 1 → Rp θ K (d'.add d) (Field.psum f S e L) (psumR G s e L)
  | [], _, _ => Rp.zero
  | l :: L, e, he => by
    rw [List.length_cons] at he
    exact ((Rp.csum h l).scale (hS e (by omega))).add (Rp.psum h hS (by omega))

include hF in
theorem Rp.val (hv : Chart.smallV vm vs = true) {B0 B1 B2 : Vec} {β0 β1 β2 : Fin 3 → ℝ} (h0 : RpV θ K d B0 β0) (h1 : RpV θ K d B1 β1) (h2 : RpV θ K d B2 β2)
    {Q : Num} {q : ℝ} (hq : Rp θ K d' Q q) {U : Vec} {u : Fin 3 → ℝ} (hu : RpV θ K d' U u) {S : ℕ → ℤ} {s : ℝ} {n : ℕ} (hS : ∀ e ≤ n, Rep K D 1 (S e) (s ^ e))
    {L : List (List Contact)} (hL : L.length ≤ n + 1) :
    Rp θ K (D.add (d.add (d'.add d'))) (Field.val F vs vm B0 B1 B2 Q U S L)
      (psumR (fun t => cvR θ vs ((t.c0 : ℝ) • β0 + (t.c1 : ℝ) • β1 + (t.c2 : ℝ) • β2) q u t) s 0 L) := by
  obtain ⟨u0, u1, u2⟩ := hu
  have qq := hq.mul hF hq
  have u00 := u0.mul hF u0
  have u11 := u1.mul hF u1
  have u22 := u2.mul hF u2
  have u01 := u0.mul hF u1
  have u02 := u0.mul hF u2
  have u12 := u1.mul hF u2
  have q0 := hq.mul hF u0
  have q1 := hq.mul hF u1
  have q2 := hq.mul hF u2
  have N0 : RpV θ K (d'.add d') ⟨_, _, _⟩ (turn q u ![1, 0, 0]) :=
    ⟨((qq.add u00).sub (u11.add u22)).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring),
      ((u01.add q2).smul 2).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring),
      ((u02.sub q1).smul 2).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring)⟩
  have N1 : RpV θ K (d'.add d') ⟨_, _, _⟩ (turn q u ![0, 1, 0]) :=
    ⟨((u01.sub q2).smul 2).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring),
      ((qq.add u11).sub (u00.add u22)).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring),
      ((u12.add q0).smul 2).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring)⟩
  have N2 : RpV θ K (d'.add d') ⟨_, _, _⟩ (turn q u ![0, 0, 1]) :=
    ⟨((u02.add q1).smul 2).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring),
      ((u12.sub q0).smul 2).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring),
      ((qq.add u22).sub (u00.add u11)).of_eq (by simp only [turn_apply, Matrix.cons_val]; ring)⟩
  have D' : Rp θ K (d'.add d') _ (qsq q u) := ((qq.add u00).add (u11.add u22)).of_eq (by simp only [qsq, dotProduct, Fin.sum_univ_three]; ring)
  have T := fun {B β} (h : RpV θ K d B β) => (⟨h.dot hF N0, h.dot hF N1, h.dot hF N2⟩ : RpV θ K (d.add (d'.add d')) (tmul F _ _ _ B)
    ![β ⬝ᵥ turn q u ![1, 0, 0], β ⬝ᵥ turn q u ![0, 1, 0], β ⬝ᵥ turn q u ![0, 0, 1]])
  have e : (d'.add d').add d = d.add (d'.add d') := Deg.ext' fun i => by simp only [Deg.at_add]; omega
  have M := fun {B β} (h : RpV θ K d B β) => (e ▸ RpV.mul hF D' h : RpV θ K (d.add (d'.add d')) (Vec.mul F _ B) (qsq q u • β))
  refine Rp.psum (fun t => ?_) hS (by omega)
  have a := (RpV.lin t.c0 t.c1 t.c2 (T h0) (T h1) (T h2)).dot hF (RpV.vec (getD_size hv t.i))
  have b := (RpV.lin t.c0 t.c1 t.c2 (M h0) (M h1) (M h2)).dot hF (RpV.vec (getD_size hv t.j))
  refine (a.sub b).of_eq ?_
  simp only [cvR, vN]
  generalize Pt.val θ (vs.getD t.i default) = v
  generalize Pt.val θ (vs.getD t.j default) = w
  simp only [dotProduct, Fin.sum_univ_three, turn_apply, qsq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  ring

include hF in
theorem Rp.gc {m n U : Vec} {Q : Num} {μ ν u : Fin 3 → ℝ} {q : ℝ} (hm : RpV θ K ⟨0, 0, 0, 0, 0⟩ m μ) (hn : RpV θ K d n ν) (hq : Rp θ K d' Q q) (hu : RpV θ K d' U u) :
    Rp θ K ((d'.add d).add (d'.add d)) (Field.gc F m n Q U) (gR μ ν q u) := by
  have z : ∀ d : Deg, Deg.add ⟨0, 0, 0, 0, 0⟩ d = d := fun d => Deg.ext' fun i => by rw [Deg.at_add]; fin_cases i <;> exact Nat.zero_add _
  have a := (((hm.dot hF hm).mul hF (hq.mul hF hq)).mul hF (hn.dot hF hn)).of_deg (d' := (d'.add d).add (d'.add d))
    (Deg.ext' fun i => by simp only [Deg.at_add]; fin_cases i <;> simp [V5.at] <;> omega)
  have b := (hq.mul hF (hn.dot hF hm)).add ((hu.dot hF (hm.cross hF hn)).of_deg (d' := d'.add d) (by rw [z]))
  refine (a.sub (b.mul hF b)).of_eq ?_
  rw [gR]; ring

/-! ### The supports -/

theorem sums_spec (z : ℤ) (h : Vec) : ∀ (l : List Pt) (g : Num → ℤ) (_ : g = Num.a ∨ g = Num.b ∨ g = Num.c),
    g (h.dot F (sums z l)) = ∑ k ∈ Finset.range l.length, z ^ k * g (h.dot F ((l.getD k default).vec vm))
  | [], g, hg => by rcases hg with rfl | rfl | rfl <;> simp [sums, Vec.dot, Vec.zero, Num.zero, Num.mul, Num.red, Num.add]
  | v :: l, g, hg => by
    have ih := sums_spec z h l g hg
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ', mul_assoc, ← Finset.mul_sum, ← ih, pow_zero, one_mul]
    rcases hg with rfl | rfl | rfl <;>
      simp only [sums, Vec.dot, Num.mul, Num.red, Num.add, Num.scale, Pt.vec, Elt.num, Int.add_def, Int.mul_def] <;> ring

theorem ones_spec (z : ℤ) : ∀ l : List Pt, ones z l = ∑ k ∈ Finset.range l.length, z ^ k
  | [] => rfl
  | v :: l => by
    rw [List.length_cons, Finset.sum_range_succ', pow_zero, add_comm]
    simp only [pow_succ', ← Finset.mul_sum, ← ones_spec z l]; rfl

/-- **The supports.** -/
theorem support_nonneg (hF : F.Is θ) {b n : ℕ} (hb : 0 < b) (h3 : d.x3 = 0) (h4 : d.x4 = 0) (hY : K.Y = ys b ⟨d.x0, d.x1, d.x2, vs.length - 1, 0⟩) (hv : Chart.smallV vm vs = true)
    {h : Vec} {η : Fin 3 → ℝ} (hh : RpV θ K d h η) {j : ℕ} (hn : vs.length * K.m d = n)
    (hp : nonneg F b (mask b (Deg.size ⟨d.x0, d.x1, d.x2, vs.length - 1, 0⟩)) n (dif (ones K.Y.x3 vs) (sums K.Y.x3 vs) h ((vs.getD j default).vec vm) F) = true)
    {k : ℕ} (hk : k < vs.length) : 0 ≤ η ⬝ᵥ (vN θ vs j - vN θ vs k) := by
  have r : ∀ i, Rp θ K d _ _ := fun i => hh.dot hF (RpV.vec (θ := θ) (K := K) (getD_size hv i))
  -- the difference for each `k`
  have r2 := fun k => (r j).sub (r k)
  choose A B C a b' c e using r2
  set M := (h.dot F ((vs.getD j default).vec vm)).m with hM
  have m : ∀ {k N X}, Rep K d (Num.sub (h.dot F ((vs.getD j default).vec vm)) (h.dot F ((vs.getD k default).vec vm))).m N X → Rep K d (2 * M) N X :=
    fun r => r.mono (two_mul M).ge
  rw [dotProduct_sub, show η ⬝ᵥ vN θ vs j - η ⬝ᵥ vN θ vs k = A k + B k * θ + C k * θ ^ 2 from e k]
  refine hF.pos _ _ _ ?_
  unfold nonneg at hp
  generalize F.corners = l at hp
  induction l with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons w l ih =>
    simp only [nonneg.all, Bool.and_eq_true, Nat.blt_eq] at hp
    obtain ⟨⟨h1, h2⟩, h5⟩ := hp
    refine List.forall_mem_cons.mpr ⟨?_, ih h5⟩
    refine Rep.digits (K := K) (d := d) hb h3 h4 hY (fun k => (((m (a k)).smul w.1).add ((m (b' k)).smul w.2.1)).add ((m (c k)).smul w.2.2)) ?_ ?_ hk
    · refine lt_of_eq_of_lt ?_ h1
      rw [← hn]
      show _ = (w.1.natAbs + (w.2.1.natAbs + w.2.2.natAbs)) * (2 * M) * (vs.length * K.m d)
      ring
    · convert h2 using 2
      have s := fun g hg => sums_spec (F := F) (vm := vm) K.Y.x3 h vs g hg
      have e : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
      simp only [dif, s _ (Or.inl rfl), s _ (Or.inr (Or.inl rfl)), s _ (Or.inr (Or.inr rfl)), ones_spec, Num.sub, Int.add_def, Int.mul_def, e, Finset.sum_mul, Finset.mul_sum, mul_sub,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring

end Compact.Field

end
