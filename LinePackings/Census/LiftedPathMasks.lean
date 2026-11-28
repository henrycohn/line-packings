module

public import LinePackings.Census.LiftedNeighborhoodsCorrect
public import LinePackings.Census.Peeling

/-! # Relating the neighborhood masks to the literal signed path test -/

public section

namespace LinePackings.Census
namespace LiftedNeighborhoods

@[expose] def liftIndex (v : ℕ × Bool) : ℕ :=
  2 * v.1 + v.2.toNat

@[expose] def indexLift (i : ℕ) : ℕ × Bool :=
  (i / 2, i % 2 == 1)

@[simp] theorem indexLift_liftIndex (v : ℕ × Bool) : indexLift (liftIndex v) = v := by
  obtain ⟨v, sign⟩ := v
  have h : 2 * v % 2 = 0 := by omega
  have h' : (2 * v + 1) % 2 = 1 := by omega
  cases sign <;> simp [indexLift, liftIndex, Bool.toNat, h, h']
  omega

@[simp] theorem liftIndex_indexLift (i : ℕ) : liftIndex (indexLift i) = i := by
  simp only [liftIndex, indexLift]
  by_cases hi : i % 2 = 1
  · simp only [hi, beq_self_eq_true, Bool.toNat_true]
    omega
  · have hz : i % 2 = 0 := by omega
    simp only [hz]
    change 2 * (i / 2) + 0 = i
    omega

theorem liftIndex_eq_iff {u v : ℕ × Bool} : liftIndex u = liftIndex v ↔ u = v :=
  ⟨fun h => by simpa only [indexLift_liftIndex] using congrArg indexLift h, congrArg liftIndex⟩

theorem liftIndex_lt {v : ℕ × Bool} {order : ℕ} :
    liftIndex v < 2 * order ↔ v.1 < order := by
  obtain ⟨v, sign⟩ := v
  cases sign <;> simp only [liftIndex, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem mem_liftNeighbors_iff {edges : List SignedEdge} {u v : ℕ × Bool} :
    v ∈ liftNeighbors edges u ↔ ∃ e ∈ edges,
      ((u.1 = e.first ∧ v.1 = e.second) ∨ (u.1 = e.second ∧ v.1 = e.first)) ∧
        v.2 = u.2.xor e.negative := by
  simp only [liftNeighbors, List.mem_flatMap, List.mem_append, beq_iff_eq]
  refine exists_congr (fun e => and_congr_right (fun _ => ?_))
  cases u
  cases v
  grind

@[expose] def closedAdj (edges : List SignedEdge) (i j : ℕ) : Prop :=
  i = j ∨ indexLift j ∈ liftNeighbors edges (indexLift i)

theorem closedAdj_symm (edges : List SignedEdge) ⦃i j : ℕ⦄ :
    closedAdj edges i j → closedAdj edges j i := by
  rintro (h | h)
  · exact Or.inl h.symm
  · obtain ⟨e, he, hEnds, hSign⟩ := mem_liftNeighbors_iff.mp h
    refine Or.inr (mem_liftNeighbors_iff.mpr ⟨e, he, ?_, ?_⟩)
    · rcases hEnds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₂, h₁⟩
      · exact Or.inl ⟨h₂, h₁⟩
    · rw [hSign, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem models_empty_signed (order : ℕ) : Models (empty (2 * order)) (2 * order) (closedAdj []) := by
  have h : closedAdj [] = Eq := by
    funext x y
    simp [closedAdj, liftNeighbors]
  rw [h]
  exact models_empty _

private theorem closedAdj_append_signedEdge (edges : List SignedEdge) (a b : ℕ) (sign : Bool) :
    closedAdj (edges ++ [signedEdge a b sign]) =
      withEdge (withEdge (closedAdj edges) (2 * a) (2 * b + sign.toNat))
        (2 * a + 1) (2 * b + (1 - sign.toNat)) := by
  funext i j
  rw [← liftIndex_indexLift i, ← liftIndex_indexLift j]
  generalize indexLift i = u, indexLift j = v
  obtain ⟨u, s⟩ := u
  obtain ⟨v, t⟩ := v
  have h (e : SignedEdge) :
      closedAdj (edges ++ [e]) (liftIndex (u, s)) (liftIndex (v, t)) ↔
        closedAdj edges (liftIndex (u, s)) (liftIndex (v, t)) ∨
          (((u = e.first ∧ v = e.second) ∨ (u = e.second ∧ v = e.first)) ∧
            t = s.xor e.negative) := by
    simp only [closedAdj, indexLift_liftIndex, mem_liftNeighbors_iff, List.mem_append,
      List.mem_singleton]
    grind
  rw [propext (h (signedEdge a b sign))]
  have hmin :
      ((u = min a b ∧ v = max a b) ∨ (u = max a b ∧ v = min a b)) ↔
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    rcases Nat.le_total a b with hab | hba
    · simp only [Nat.min_eq_left hab, Nat.max_eq_right hab]
    · simp only [Nat.min_eq_right hba, Nat.max_eq_left hba, or_comm]
  apply propext
  simp only [signedEdge, hmin, withEdge]
  have h₀₀ (x y : ℕ) : (2 * x = 2 * y) ↔ x = y := by omega
  have h₀₁ (x y : ℕ) : ¬ (2 * x = 2 * y + 1) := by omega
  have h₁₀ (x y : ℕ) : ¬ (2 * x + 1 = 2 * y) := by omega
  have h₁₁ (x y : ℕ) : (2 * x + 1 = 2 * y + 1) ↔ x = y := by omega
  cases s <;> cases t <;> cases sign <;>
    simp only [liftIndex, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Nat.sub_zero,
      Nat.sub_self, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, h₀₀,
      h₀₁, h₁₀, h₁₁, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
      false_and, or_false, false_or] <;> grind

/-- Inserting a projective contact adds exactly the two antipodal lifted edges. -/
theorem Models.insert_signed {graph : LiftedNeighborhoods} {edges : List SignedEdge}
    {order a b : ℕ} (h : Models graph (2 * order) (closedAdj edges))
    (ha : a < order) (hb : b < order) (sign : Bool) :
    Models (graph.insert a b sign) (2 * order) (closedAdj (edges ++ [signedEdge a b sign])) := by
  rw [closedAdj_append_signedEdge]
  have hb₀ : 2 * b + sign.toNat < 2 * order := by
    cases sign <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hb₁ : 2 * b + (1 - sign.toNat) < 2 * order := by
    cases sign <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have h' := h.insert_lifted (a := 2 * a)
    (fun _ _ => Or.inl rfl) (closedAdj_symm edges) (by omega) hb₀
  exact h'.insert_lifted (a := 2 * a + 1) (fun _ _ => Or.inl (Or.inl rfl))
    (withEdge_symmetric (closedAdj_symm edges) _ _) (by omega) hb₁

private theorem pathWithin_succ_of_true {edges : List SignedEdge} {depth : ℕ}
    {u v : ℕ × Bool} (h : pathWithin edges depth u v = true) :
    pathWithin edges (depth + 1) u v = true := by
  induction depth generalizing u with
  | zero =>
    rw [pathWithin, Bool.or_eq_true]
    exact Or.inl h
  | succ depth ih =>
    rw [pathWithin, Bool.or_eq_true, List.any_eq_true] at h ⊢
    exact h.imp id fun ⟨w, hw, hp⟩ => ⟨w, hw, ih hp⟩

private theorem walk_refl (edges : List SignedEdge) {order i : ℕ} (hi : i < 2 * order)
    (d : ℕ) : Walk (closedAdj edges) (2 * order) d i i := by
  induction d with
  | zero => rfl
  | succ d ih => exact ⟨i, hi, ih, Or.inl rfl⟩

theorem pathWithin_iff_walk {edges : List SignedEdge} {order : ℕ}
    (he : ∀ e ∈ edges, e.first < order ∧ e.second < order)
    (d : ℕ) {u v : ℕ × Bool} (hu : u.1 < order) (hv : v.1 < order) :
    pathWithin edges d u v = true ↔
      Walk (closedAdj edges) (2 * order) d (liftIndex u) (liftIndex v) := by
  induction d generalizing u with
  | zero => simp only [pathWithin, beq_iff_eq, Walk, liftIndex_eq_iff]
  | succ d ih =>
    have hu' := liftIndex_lt.mpr hu
    have hv' := liftIndex_lt.mpr hv
    rw [Nat.add_comm d 1, walk_add 1 d hv']
    simp only [walk_one hu', closedAdj, indexLift_liftIndex, ← Nat.succ_eq_add_one,
      Nat.add_comm 1 d, pathWithin, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro (rfl | ⟨w, hw, hp⟩)
      · exact ⟨liftIndex u, hu', Or.inl rfl, walk_refl edges hu' d⟩
      · obtain ⟨e, hmem, hEnds, _⟩ := mem_liftNeighbors_iff.mp hw
        have hbound : w.1 < order := hEnds.elim
          (fun h => h.2.symm ▸ (he e hmem).2) (fun h => h.2.symm ▸ (he e hmem).1)
        refine ⟨liftIndex w, liftIndex_lt.mpr hbound, Or.inr ?_, (ih hbound).mp hp⟩
        simpa only [indexLift_liftIndex] using hw
    · rintro ⟨w, hw, (rfl | hw'), hp⟩
      · have htrue := pathWithin_succ_of_true ((ih hu).mpr hp)
        rwa [pathWithin, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at htrue
      · have hbound : (indexLift w).1 < order :=
          liftIndex_lt.mp (by simpa only [liftIndex_indexLift] using hw)
        exact Or.inr ⟨indexLift w, hw', (ih hbound).mpr
          (by simpa only [liftIndex_indexLift] using hp)⟩

theorem Models.within_eq_pathWithin {graph : LiftedNeighborhoods} {edges : List SignedEdge}
    {order : ℕ} (h : Models graph (2 * order) (closedAdj edges))
    (he : ∀ e ∈ edges, e.first < order ∧ e.second < order)
    (d : ℕ) {u v : ℕ × Bool} (hu : u.1 < order) (hv : v.1 < order) :
    graph.within d (liftIndex u) (liftIndex v) = pathWithin edges d u v := by
  have hiff := (h.within_iff (closedAdj_symm edges)
    (liftIndex_lt.mpr hu) (liftIndex_lt.mpr hv) d).trans (pathWithin_iff_walk he d hu hv).symm
  exact Bool.eq_iff_iff.mpr hiff

end LiftedNeighborhoods
end LinePackings.Census
