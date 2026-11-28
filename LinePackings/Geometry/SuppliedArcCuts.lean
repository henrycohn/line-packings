module

public import LinePackings.Geometry.Topology.FilledArcSplits
import Mathlib.Tactic.NormNum

/-! # The complete arc cut in the already selected actual bounded region

The supplied U is retained by comparing actual components at an interior
point of the given proper arc. The full preceding disk, boundary and clock
payload is preserved in one invocation, with no equality of opaque choices
assumed and no child-disk or valid-cut certificate supplied.
-/

public section

namespace LinePackings

theorem exists_clocked_polygon_arc_cut_in_region {n l : ℕ} (hn : 3 ≤ n) (hl : 0 < l)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (j k : Fin n) (A : unitInterval → ℂ) (hA : Topology.IsClosedEmbedding A)
    (hA0 : A 0 = c (cyclicIntervalPoint j 0)) (hA1 : A 1 = c (cyclicIntervalPoint k 0))
    (hAseg : ∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
      segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1)))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U)
    (hAinside : ∀ t, t ≠ 0 → t ≠ 1 → A t ∈ U) :
    IsOpen U ∧ U.Nonempty ∧ IsConnected U ∧
      IsCompact (closure U) ∧ frontier U = Set.range c ∧ interior (closure U) = U ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      (∀ t, t ≠ 0 → t ≠ 1 → A t ∈ U) ∧ Set.range A ⊆ closure U ∧
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      E '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      E '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
      (∀ x, (E (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = c x) ∧
    ∃ m q : ℕ, m = cyclicIndexDistance j k ∧ m+q = n ∧ 0 < m ∧ 0 < q ∧
      3 ≤ m+l ∧ 3 ≤ q+l ∧
    ∃ F : AddCircle ((m+l : ℕ) : ℝ) → ℂ, ∃ G : AddCircle ((q+l : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), G (x : AddCircle ((q+l : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      (∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = A (unitInterval.symm t)) ∧
      (∀ t : unitInterval,
        G (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) = A t) ∧
      (∀ i : Fin l, ∀ t, F (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
        A (arcIntervalPoint hl i.rev (unitInterval.symm t))) ∧
      (∀ i : Fin l, ∀ t, G (cyclicIntervalPoint (⟨q+i.val,by omega⟩ : Fin (q+l)) t) =
        A (arcIntervalPoint hl i t)) ∧
      (∀ i, Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
        segment ℝ (F (cyclicIntervalPoint i 0)) (F (cyclicIntervalPoint (finRotate (m+l) i) 0))) ∧
      (∀ i, Set.range (fun t : unitInterval => G (cyclicIntervalPoint i t)) =
        segment ℝ (G (cyclicIntervalPoint i 0)) (G (cyclicIntervalPoint (finRotate (q+l) i) 0))) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc 0 (m : ℝ) ∪ Set.range A ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc (m : ℝ) (n : ℝ) ∪ Set.range A ∧
      Set.range F ∩ Set.range G = Set.range A ∧
      Set.range F ∪ Set.range G = Set.range c ∪ Set.range A ∧
      Set.range A ∩ Set.range c = {c (cyclicIntervalPoint j 0),c (cyclicIntervalPoint k 0)} ∧
      (∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) =
          G (((q : ℝ)+(l : ℝ)*(unitInterval.symm t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ))) ∧
      (∃ x ∈ Set.range F ∩ Set.range c, x ∉ Set.range A) ∧
    ∃ U₁ U₂ : Set ℂ, IsOpen U₁ ∧ IsOpen U₂ ∧ U₁.Nonempty ∧ U₂.Nonempty ∧
      IsConnected U₁ ∧ IsConnected U₂ ∧ IsCompact (closure U₁) ∧ IsCompact (closure U₂) ∧
      frontier U₁ = Set.range F ∧ frontier U₂ = Set.range G ∧
      interior (closure U₁) = U₁ ∧ interior (closure U₂) = U₂ ∧
      (∀ x ∈ U₁, connectedComponentIn (Set.range F)ᶜ x = U₁) ∧
      (∀ x ∈ U₂, connectedComponentIn (Set.range G)ᶜ x = U₂) ∧
      (∀ x, x ∉ Set.range F →
        (Bornology.IsBounded (connectedComponentIn (Set.range F)ᶜ x) ↔ x ∈ U₁)) ∧
      (∀ x, x ∉ Set.range G →
        (Bornology.IsBounded (connectedComponentIn (Set.range G)ᶜ x) ↔ x ∈ U₂)) ∧
      U₁ ⊆ U ∧ U₂ ⊆ U ∧ closure U₁ ⊆ closure U ∧ closure U₂ ⊆ closure U ∧
      Disjoint U₁ U₂ ∧ closure U₁ ∩ closure U₂ = Set.range A ∧
      closure U₁ ∪ closure U₂ = closure U ∧ U₁ ∪ U₂ = U \ Set.range A ∧
      (∀ x ∈ U₁, connectedComponentIn (U \ Set.range A) x = U₁) ∧
      (∀ x ∈ U₂, connectedComponentIn (U \ Set.range A) x = U₂) ∧
    ∃ E₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U₁,
      E₁ '' {z | ‖z.val‖ < 1} = {z : closure U₁ | z.val ∈ U₁} ∧
      E₁ '' {z | ‖z.val‖ = 1} = {z : closure U₁ | z.val ∈ Set.range F} ∧
      (∀ x, (E₁ (standardDiskBoundaryPoint ((m+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m+l))) x)).val = F x) ∧
      (∀ t : unitInterval, (E₁ (standardDiskBoundaryPoint ((m+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m+l)))
        (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)))).val = A (unitInterval.symm t)) ∧
    ∃ E₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U₂,
      E₂ '' {z | ‖z.val‖ < 1} = {z : closure U₂ | z.val ∈ U₂} ∧
      E₂ '' {z | ‖z.val‖ = 1} = {z : closure U₂ | z.val ∈ Set.range G} ∧
      (∀ x, (E₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l))) x)).val = G x) ∧
      ∀ t : unitInterval, (E₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l)))
        (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)))).val = A t := by
  have hproper (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : A t ∉ Set.range c ∧
      Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ (A t)) := by
    have htU := hAinside t ht0 ht1
    exact ⟨hUoff htU,(hUcomponent (A t) htU).symm ▸ hUbounded⟩
  obtain ⟨W,ho,hne,hconn,hcompact,hfront,hint,hcomponent,hcharacterization,hinside,hAcl,hrest⟩ :=
    exists_clocked_polygon_arc_cut hn hl c hc hseg j k A hA hA0 hA1 hAseg hproper
  let t : unitInterval := ⟨1/2,by norm_num⟩
  have ht0 : t ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have ht1 : t ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [t] at hv
  have hWU : W = U := (hcomponent (A t) (hinside t ht0 ht1)).symm.trans
    (hUcomponent (A t) (hAinside t ht0 ht1))
  subst W
  exact ⟨ho,hne,hconn,hcompact,hfront,hint,hcomponent,hcharacterization,hinside,hAcl,hrest⟩

end LinePackings
