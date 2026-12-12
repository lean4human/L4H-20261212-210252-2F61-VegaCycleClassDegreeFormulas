import Target

private def cycle_vertex {i : ℕ} (xSide : Bool) (c : VegaColor) : VegaVertex i :=
  if xSide then .cycleX c else .cycleY c

private def side_center {i : ℕ} (xSide : Bool) : VegaVertex i :=
  if xSide then .apexY else .apexX

private def fibre {n i : ℕ} (f : Fin n → VegaVertex i) (v : VegaVertex i) : Set (Fin n) :=
  {u | f u = v}

private theorem fibres_disjoint {n i : ℕ} {f : Fin n → VegaVertex i} {v w : VegaVertex i}
    (hne : v ≠ w) : Disjoint (fibre f v) (fibre f w) :=
  Set.disjoint_left.mpr fun _ hv hw => hne (hv.symm.trans hw)

private theorem core_degree {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (allowed : ∀ u, VegaAllowed dY dR (f u)) (xSide : Bool) (c : VegaColor) :
    VegaDegree dY dR f (cycle_vertex (!xSide) c) = VegaBorderSize f c +
      (VegaClassSize f (side_center xSide) +
        VegaClassSize f (cycle_vertex xSide .red) +
        VegaClassSize f (cycle_vertex xSide .blue) +
        VegaClassSize f (cycle_vertex xSide .green) -
        VegaClassSize f (cycle_vertex xSide c)) := by
  let R := fibre f (cycle_vertex xSide .red)
  let B := fibre f (cycle_vertex xSide .blue)
  let G := fibre f (cycle_vertex xSide .green)
  let Z := fibre f (side_center xSide)
  let U := ((Z ∪ R) ∪ B) ∪ G
  let V := fibre f (cycle_vertex xSide c)
  let W : Set (Fin n) := {u | VegaBorderColor (f u) = some c}
  have hZR : Disjoint Z R := fibres_disjoint (by cases xSide <;> simp [side_center, cycle_vertex])
  have hZRB : Disjoint (Z ∪ R) B :=
    Set.disjoint_union_left.mpr
      ⟨fibres_disjoint (by cases xSide <;> simp [side_center, cycle_vertex]), fibres_disjoint (by cases xSide <;> simp [cycle_vertex])⟩
  have hZRGB : Disjoint ((Z ∪ R) ∪ B) G :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr
        ⟨fibres_disjoint (by cases xSide <;> simp [side_center, cycle_vertex]), fibres_disjoint (by cases xSide <;> simp [cycle_vertex])⟩,
        fibres_disjoint (by cases xSide <;> simp [cycle_vertex])⟩
  have hUc : U.ncard = Z.ncard + R.ncard + B.ncard + G.ncard := by
    dsimp [U]
    rw [Set.ncard_union_eq hZRGB, Set.ncard_union_eq hZRB, Set.ncard_union_eq hZR]
  have hsub : V ⊆ U := by
    intro u hu
    cases c
    · exact Or.inl (Or.inl (Or.inr hu))
    · exact Or.inl (Or.inr hu)
    · exact Or.inr hu
  have hdis : Disjoint W (U \ V) := by
    apply Set.disjoint_left.mpr
    intro u hu hside
    have h := hside.1
    change ((f u = side_center xSide ∨ f u = cycle_vertex xSide .red) ∨
      f u = cycle_vertex xSide .blue) ∨ f u = cycle_vertex xSide .green at h
    change VegaBorderColor (f u) = some c at hu
    rcases h with ((h | h) | h) | h <;>
      rw [h] at hu <;> cases xSide <;> simp [side_center, cycle_vertex, VegaBorderColor] at hu
  have result : {u | VegaAdj dY dR (cycle_vertex (!xSide) c) (f u)} = W ∪ (U \ V) := by
    ext u
    unfold W U V Z R B G fibre
    have ha := allowed u
    cases xSide <;> cases c <;> cases hv : f u <;>
      simp_all [VegaAdj, VegaAllowed, VegaForward, cycle_vertex, side_center, VegaBorderColor]
    all_goals (rename_i col; cases col <;> simp_all)
  unfold VegaDegree
  rw [result, Set.ncard_union_eq hdis, Set.ncard_sdiff hsub, hUc]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i _ dY dR f h
  dsimp only
  intro c
  exact ⟨core_degree dY dR f h.1 true c, core_degree dY dR f h.1 false c⟩
