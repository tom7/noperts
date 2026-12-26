module

public import Compact.PolyRep
public import Compact.FieldCheck
public import Compact.Defs

@[expose] public section

/-!
# Large integers that stand for polynomials with coefficients in a number field

`Rp K θ d x F`: the three integers of the number `x` stand for three polynomials (`Rep`), and `F` is the value of `a + b θ + c θ²`. The rules follow the arithmetic of the checker.
At the end, `Rp.nonneg`: if `x` passes the test then `F ≥ 0`.
-/

namespace Compact.Field

open Compact.Local
open scoped Matrix

/-- The equation is true for `θ`, and `(1, θ, θ²)` is between the corners. -/
structure Fld.Is (F : Fld) (θ : ℝ) : Prop where
  eq : θ ^ 3 = F.r0 + F.r1 * θ + F.r2 * θ ^ 2
  pos : ∀ a b c : ℝ, (∀ w ∈ F.corners, 0 ≤ (w.1 : ℝ) * a + w.2.1 * b + w.2.2 * c) → 0 ≤ a + b * θ + c * θ ^ 2
  k0 : 1 + F.r0.natAbs * (2 + F.r2.natAbs) ≤ F.k
  k1 : 2 + (F.r1.natAbs * (2 + F.r2.natAbs) + F.r0.natAbs) ≤ F.k
  k2 : 3 + (F.r2.natAbs * (2 + F.r2.natAbs) + F.r1.natAbs) ≤ F.k

/-! ### Values -/

variable (θ : ℝ)

/-- The real values of an element and of a point. -/
def Elt.val (x : Elt) : ℝ := x.1 + x.2.1 * θ + x.2.2 * θ ^ 2
def Pt.val (v : Pt) : Fin 3 → ℝ := ![Elt.val θ v.1, Elt.val θ v.2.1, Elt.val θ v.2.2]

/-- The value of a polynomial. -/
def evR (x : V5 ℝ) : List FTerm → ℝ
  | [] => 0
  | t :: l => mon x t.e * Elt.val θ t.a + evR x l

/-! ### The rules -/

variable (K : Ctx)

/-- The real number `F` is `A + B θ + C θ²`, and the coefficients of `x` stand for `A`, `B`, `C`, with the degree `d` (`Local.Rep`). -/
def Rp (d : Deg) (x : Num) (F : ℝ) : Prop := ∃ A B C : ℝ, Rep K d x.m x.a A ∧ Rep K d x.m x.b B ∧ Rep K d x.m x.c C ∧ F = A + B * θ + C * θ ^ 2

/-- The same for the coordinates of a vector. -/
def RpV (d : Deg) (v : Vec) (f : Fin 3 → ℝ) : Prop := Rp θ K d v.x (f 0) ∧ Rp θ K d v.y (f 1) ∧ Rp θ K d v.z (f 2)

variable {θ K} {d d' : Deg} {x y : Num} {G H : ℝ} {v w : Vec} {f g : Fin 3 → ℝ}

theorem Rp.of_eq (h : Rp θ K d x G) (e : G = H) : Rp θ K d x H := e ▸ h

theorem Rp.of_deg (h : Rp θ K d x G) (e : d = d') : Rp θ K d' x G := e ▸ h

theorem Rp.zero : Rp θ K d Num.zero 0 := ⟨0, 0, 0, Rep.zero, Rep.zero, Rep.zero, by ring⟩

theorem Rp.add (h : Rp θ K d x G) (h' : Rp θ K d y H) : Rp θ K d (x.add y) (G + H) := by
  obtain ⟨A, B, C, a, b, c, rfl⟩ := h
  obtain ⟨A', B', C', a', b', c', rfl⟩ := h'
  exact ⟨_, _, _, a.add a', b.add b', c.add c', by ring⟩

theorem Rp.sub (h : Rp θ K d x G) (h' : Rp θ K d y H) : Rp θ K d (x.sub y) (G - H) := by
  obtain ⟨A, B, C, a, b, c, rfl⟩ := h
  obtain ⟨A', B', C', a', b', c', rfl⟩ := h'
  exact ⟨_, _, _, a.sub a', b.sub b', c.sub c', by ring⟩

theorem Rp.smul (k : ℤ) (h : Rp θ K d x G) : Rp θ K d (x.smul k) (k * G) := by
  obtain ⟨A, B, C, a, b, c, rfl⟩ := h
  exact ⟨_, _, _, a.smul k, b.smul k, c.smul k, by ring⟩

theorem Rp.scale {n : ℤ} (h' : Rep K d' 1 n H) (h : Rp θ K d x G) : Rp θ K (d'.add d) (x.scale n) (H * G) := by
  obtain ⟨A, B, C, a, b, c, rfl⟩ := h
  have m := fun {N F} (r : Rep K d x.m N F) => (h'.mul r).mono (one_mul x.m).le
  exact ⟨_, _, _, m a, m b, m c, by ring⟩

theorem Rp.mul {F : Fld} (hF : F.Is θ) (h : Rp θ K d x G) (h' : Rp θ K d' y H) : Rp θ K (d.add d') (x.mul F y) (G * H) := by
  obtain ⟨A, B, C, a, b, c, rfl⟩ := h
  obtain ⟨A', B', C', a', b', c', rfl⟩ := h'
  have p3 := ((b.mul c').add (c.mul b')).add ((c.mul c').smul F.r2)
  have m := fun {j s N X} (hs : j ≤ F.k) (e : s = j * (x.m * y.m)) (r : Rep K (d.add d') s N X) => r.mono (e.trans_le (Nat.mul_le_mul_right _ hs))
  refine ⟨_, _, _, m hF.k0 (by ring) ((a.mul a').add (p3.smul F.r0)), m hF.k1 (by ring) (((a.mul b').add (b.mul a')).add ((p3.smul F.r1).add ((c.mul c').smul F.r0))),
    m hF.k2 (by ring) (((a.mul c').add ((b.mul b').add (c.mul a'))).add ((p3.smul F.r2).add ((c.mul c').smul F.r1))), ?_⟩
  linear_combination (B * C' + C * B' + F.r2 * (C * C') + C * C' * θ) * hF.eq

/-- Constants have the degree 0, so multiplication doesn't change the degree. -/
theorem Rp.num {m : ℕ} {a : Elt} (h : a.size ≤ m) : Rp θ K ⟨0, 0, 0, 0, 0⟩ (a.num m) (a.val θ) := by
  have h : a.1.natAbs + (a.2.1.natAbs + a.2.2.natAbs) ≤ m := h
  have r : ∀ k : ℤ, k.natAbs ≤ m → Rep K ⟨0, 0, 0, 0, 0⟩ m k k := fun k hk => by
    have := (Rep.one (K := K)).smul' hk
    rw [mul_one, mul_one] at this
    rwa [show Int.mul k 1 = k from mul_one k] at this
  exact ⟨_, _, _, r a.1 (by omega), r a.2.1 (by omega), r a.2.2 (by omega), rfl⟩

/-- **The end.** -/
theorem Rp.nonneg {F : Fld} (hF : F.Is θ) {b n : ℕ} (hb : 0 < b) (hd : d.le d' = true) (hY : K.Y = ys b d') (h : Rp θ K d x G) (hn : K.m d = n)
    (hp : Field.nonneg F b (mask b d'.size) n x = true) : 0 ≤ G := by
  obtain ⟨A, B, C, a, b', c, rfl⟩ := h
  refine hF.pos A B C ?_
  unfold Field.nonneg at hp
  generalize F.corners = l at hp
  induction l with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons w l ih =>
    simp only [nonneg.all, Bool.and_eq_true, Nat.blt_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine List.forall_mem_cons.mpr ⟨?_, ih h3⟩
    refine Rep.nonneg hb hd hY (((a.smul w.1).add (b'.smul w.2.1)).add (c.smul w.2.2)) ?_ h2
    rw [hn]
    refine lt_of_eq_of_lt ?_ h1
    show _ = (w.1.natAbs + (w.2.1.natAbs + w.2.2.natAbs)) * x.m * n
    ring

/-! ### Vectors -/

theorem RpV.add (h : RpV θ K d v f) (h' : RpV θ K d w g) : RpV θ K d (v.add w) (f + g) := ⟨h.1.add h'.1, h.2.1.add h'.2.1, h.2.2.add h'.2.2⟩

theorem RpV.smul (k : ℤ) (h : RpV θ K d v f) : RpV θ K d (v.smul k) ((k : ℝ) • f) := ⟨h.1.smul k, h.2.1.smul k, h.2.2.smul k⟩

theorem RpV.lin {v' v'' : Vec} {f' f'' : Fin 3 → ℝ} (c0 c1 c2 : ℤ) (h : RpV θ K d v f) (h' : RpV θ K d v' f') (h'' : RpV θ K d v'' f'') :
    RpV θ K d (Vec.lin c0 c1 c2 v v' v'') ((c0 : ℝ) • f + (c1 : ℝ) • f' + (c2 : ℝ) • f'') := ((h.smul c0).add (h'.smul c1)).add (h''.smul c2)

theorem RpV.dot {F : Fld} (hF : F.Is θ) (h : RpV θ K d v f) (h' : RpV θ K d' w g) : Rp θ K (d.add d') (v.dot F w) (f ⬝ᵥ g) :=
  (((h.1.mul hF h'.1).add (h.2.1.mul hF h'.2.1)).add (h.2.2.mul hF h'.2.2)).of_eq (by simp only [dotProduct, Fin.sum_univ_three])

theorem RpV.cross {F : Fld} (hF : F.Is θ) (h : RpV θ K d v f) (h' : RpV θ K d' w g) : RpV θ K (d.add d') (v.cross F w) (f ⨯₃ g) :=
  ⟨((h.2.1.mul hF h'.2.2).sub (h.2.2.mul hF h'.2.1)).of_eq (by simp [cross_apply]), ((h.2.2.mul hF h'.1).sub (h.1.mul hF h'.2.2)).of_eq (by simp [cross_apply]),
    ((h.1.mul hF h'.2.1).sub (h.2.1.mul hF h'.1)).of_eq (by simp [cross_apply])⟩

theorem RpV.mul {F : Fld} (hF : F.Is θ) (h : Rp θ K d x G) (h' : RpV θ K d' v f) : RpV θ K (d.add d') (Vec.mul F x v) (G • f) :=
  ⟨h.mul hF h'.1, h.mul hF h'.2.1, h.mul hF h'.2.2⟩

theorem RpV.vec {m : ℕ} {p : Pt} (h : p.size ≤ m) : RpV θ K ⟨0, 0, 0, 0, 0⟩ (p.vec m) (p.val θ) := by
  have h : p.1.size + (p.2.1.size + p.2.2.size) ≤ m := h
  exact ⟨Rp.num (by omega), Rp.num (by omega), Rp.num (by omega)⟩

theorem RpV.vec' {p : Pt} : RpV θ K ⟨0, 0, 0, 0, 0⟩ p.vec' (p.val θ) := RpV.vec le_rfl

/-! ### Polynomials -/

theorem Rp.evP : ∀ {l : List FTerm}, Chart.degs d l = true → Rp θ K d (evP K.P K.Q d l) (evR θ K.x l)
  | [], _ => Rp.zero
  | t :: l, h => by
    simp only [Chart.degs, Bool.and_eq_true] at h
    exact ((Rp.num le_rfl).scale (Rep.hom h.1)).add (Rp.evP h.2)

end Compact.Field

end
