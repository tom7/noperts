module

public import Compact.Region

@[expose] public section

/-!
# Shifted coordinates

There are three view charts for the views `(1, p, q)`, `(q, 1, p)` and `(p, q, 1)`. In chart `i` the checker sees the solid with the coordinates shifted `i` times (`Solid.chart`), and
the views `(1, p, q)`. `Covered.of_chart` is the result for the solid itself.
-/

namespace Compact

/-- The shift by `i` places. -/
def shift (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight i

theorem vec_shift (v : Pt) (i : Fin 3) : vec v ∘ shift i = vec (Compact.cyc^[i] v) := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

theorem Solid.chart_lists (P : Solid) (i : ℕ) : (P.chart i).lists = P.lists.map (List.map Compact.cyc^[i]) := by
  induction i with
  | zero => simp [Solid.chart]
  | succ i ih =>
    change (P.chart i).lists.map (List.map Compact.cyc) = _
    rw [ih, List.map_map]
    rw [Function.iterate_succ']
    exact List.map_congr_left fun l _ => List.map_map

theorem Solid.chart_pts (P : Solid) (i : ℕ) : (P.chart i).pts = P.pts.map Compact.cyc^[i] := (List.cons.inj (P.chart_lists i)).1

theorem Solid.chart_length (P : Solid) (i : ℕ) : (P.chart i).pts.length = P.pts.length := by rw [P.chart_pts, List.length_map]

theorem pick_map (i : ℕ) : ∀ (l : List Pt) (j : ℕ), pick (l.map Compact.cyc^[i]) j = Compact.cyc^[i] (pick l j)
  | [], _ => (Function.iterate_fixed rfl i).symm
  | [_], _ => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: w :: l, j + 1 => pick_map i (w :: l) j

/-- If a solid is between the lists of `P`, it is the same with shifted coordinates. -/
theorem Solid.Between.chart {P : Solid} {V : Fin P.pts.length → Fin 3 → ℝ} (h : P.Between V) (i : Fin 3) :
    (P.chart i).Between fun j => V (j.cast (P.chart_length i)) ∘ shift i := by
  obtain ⟨w, h0, h1, h⟩ := h
  have hl : (P.chart i).lists.length = P.lists.length := by rw [P.chart_lists, List.length_map]
  refine ⟨fun k => w (k.cast hl), fun k => h0 _, h1.trans_eq (Equiv.sum_comp (finCongr hl) w).symm, fun j => ?_⟩
  dsimp only
  rw [h, ← Equiv.sum_comp (finCongr hl)]
  funext a
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, finCongr_apply, Fin.val_cast]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (P.chart i).lists[k] = P.lists[k.cast hl].map Compact.cyc^[i] := by simp [P.chart_lists]
  rw [e, pick_map, ← vec_shift]
  rfl

/-- The claim for the solid itself, from the one for the solid with shifted coordinates. -/
theorem Covered.of_chart {P : Solid} {i : Fin 3} {S : Symmetry} {T : List Region} {c : ℕ} {b : Box} (h : Covered (P.chart i).vert S T c b) :
    Covered (fun j => P.vert j ∘ shift i) S T c b := by
  have e : ∀ j, (P.chart i).vert j = P.vert (j.cast (P.chart_length i)) ∘ shift i := fun j => by
    rw [Solid.vert_eq, congrArg (pick · j) (P.chart_pts i), pick_map, ← vec_shift, Solid.vert_eq]; rfl
  exact h.congr (finCongr (P.chart_length i).symm) fun j => e _

end Compact

end
