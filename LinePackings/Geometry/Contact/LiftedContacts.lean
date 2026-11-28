module

public import LinePackings.Coherence
public import LinePackings.Geometry.Spherical.SphericalArcTopology
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith

/-!
# The antipodal contact graph of a line packing

The vertices are the actual two signed representatives of each line. Edges
join lifted points with inner product equal to the coherence. At coherence
below one, vertices are distinct, every edge is an embedded short spherical
arc, and two edges meet precisely at their common endpoints.
-/

@[expose] public section

namespace LinePackings

abbrev LiftedVertex (N : ℕ) := Fin N × Bool

def liftedAntipode {N : ℕ} (i : LiftedVertex N) : LiftedVertex N := (i.1, !i.2)

noncomputable def liftedPoint {d N : ℕ} (X : Configuration d N)
    (i : LiftedVertex N) : Space d := if i.2 then -X i.1 else X i.1

theorem liftedAntipode_involutive {N : ℕ} :
    Function.Involutive (liftedAntipode (N := N)) := by
  intro i
  simp [liftedAntipode]

theorem liftedAntipode_ne {N : ℕ} (i : LiftedVertex N) : liftedAntipode i ≠ i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [liftedAntipode]

theorem liftedPoint_antipode {d N : ℕ} (X : Configuration d N) (i : LiftedVertex N) :
    liftedPoint X (liftedAntipode i) = -liftedPoint X i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [liftedAntipode, liftedPoint]

theorem norm_liftedPoint {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (i : LiftedVertex N) : ‖liftedPoint X i‖ = 1 := by
  simp only [liftedPoint]
  split <;> simp [hunit]

theorem liftedPoint_injective {d N : ℕ} {X : Configuration d N} (hX : IsLinePacking X) :
    Function.Injective (liftedPoint X) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  by_cases hij : i = j
  · subst j
    cases a <;> cases b
    · rfl
    · have h := congrArg (inner ℝ (X i)) heq
      norm_num [liftedPoint, real_inner_self_eq_norm_sq, hX.1] at h
    · have h := congrArg (inner ℝ (X i)) heq
      norm_num [liftedPoint, real_inner_self_eq_norm_sq, hX.1] at h
    · rfl
  · obtain ⟨he, hn⟩ := hX.2 i j hij
    cases a <;> cases b <;> dsimp [liftedPoint] at heq
    · exact (he heq).elim
    · exact (hn heq).elim
    · exact (hn (neg_eq_iff_eq_neg.mp heq)).elim
    · exact (he (neg_injective heq)).elim

/-- Distinct lifted vertices are separated, including the antipodes of one line. -/
theorem liftedPoint_inner_le_coherence {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u v : LiftedVertex N} (huv : u ≠ v) :
    inner ℝ (liftedPoint X u) (liftedPoint X v) ≤ coherence X := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    have hc := coherence_nonneg X
    cases a <;> cases b
    · exact (huv rfl).elim
    · simpa [liftedPoint, real_inner_self_eq_norm_sq, hunit] using
        (by linarith : (-1 : ℝ) ≤ coherence X)
    · simpa [liftedPoint, real_inner_self_eq_norm_sq, hunit] using
        (by linarith : (-1 : ℝ) ≤ coherence X)
    · exact (huv rfl).elim
  · have hp := (le_abs_self _).trans (abs_inner_le_coherence X hij)
    have hn := (neg_le_abs _).trans (abs_inner_le_coherence X hij)
    cases a <;> cases b
    · exact hp
    · simpa [liftedPoint] using hn
    · simpa [liftedPoint] using hn
    · simpa [liftedPoint] using hp

noncomputable def liftedContactGraph {d N : ℕ} (X : Configuration d N) :
    SimpleGraph (LiftedVertex N) where
  Adj u v := u ≠ v ∧ inner ℝ (liftedPoint X u) (liftedPoint X v) = coherence X
  symm := ⟨fun _ _ h => ⟨h.1.symm, (real_inner_comm _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem liftedContactGraph_adj_iff {d N : ℕ} (X : Configuration d N)
    (u v : LiftedVertex N) :
    (liftedContactGraph X).Adj u v ↔
      u ≠ v ∧ inner ℝ (liftedPoint X u) (liftedPoint X v) = coherence X := Iff.rfl

theorem liftedContactGraph_antipodal_iff {d N : ℕ} (X : Configuration d N)
    (u v : LiftedVertex N) :
    (liftedContactGraph X).Adj (liftedAntipode u) (liftedAntipode v) ↔
      (liftedContactGraph X).Adj u v := by
  simp only [liftedContactGraph_adj_iff, liftedPoint_antipode, inner_neg_neg,
    liftedAntipode_involutive.injective.ne_iff]

theorem liftedContactGraph_not_adj_antipode {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (u : LiftedVertex N) :
    ¬ (liftedContactGraph X).Adj u (liftedAntipode u) := by
  intro h
  have heq := h.2
  rw [liftedPoint_antipode, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_liftedPoint hunit, one_pow] at heq
  have hc := coherence_nonneg X
  linarith

/-- No lifted packing point other than the endpoints lies on an edge. -/
theorem liftedPoint_mem_contact_arc_iff {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    {u v : LiftedVertex N} (huv : (liftedContactGraph X).Adj u v)
    (w : LiftedVertex N) :
    liftedPoint X w ∈ sphericalSegment (liftedPoint X u) (liftedPoint X v) ↔
      w = u ∨ w = v := by
  constructor
  · intro hw
    by_contra! h
    exact not_mem_sphericalSegment_of_inner_le (coherence_nonneg X) hc
      (norm_liftedPoint hunit u) (norm_liftedPoint hunit v) (norm_liftedPoint hunit w)
      huv.2.ge (liftedPoint_inner_le_coherence hunit h.1.symm)
      (liftedPoint_inner_le_coherence hunit h.2.symm) hw
  · rintro (rfl | rfl)
    · exact left_mem_sphericalSegment (norm_liftedPoint hunit _)
    · exact right_mem_sphericalSegment (norm_liftedPoint hunit _)

theorem disjoint_lifted_contact_arcs {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    {u v r s : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) (hrs : (liftedContactGraph X).Adj r s)
    (hur : u ≠ r) (hus : u ≠ s) (hvr : v ≠ r) (hvs : v ≠ s) :
    Disjoint (sphericalSegment (liftedPoint X u) (liftedPoint X v))
      (sphericalSegment (liftedPoint X r) (liftedPoint X s)) :=
  disjoint_sphericalSegments (coherence_nonneg X) hc
    (norm_liftedPoint hunit u) (norm_liftedPoint hunit v)
    (norm_liftedPoint hunit r) (norm_liftedPoint hunit s) huv.2.ge hrs.2.ge
    (liftedPoint_inner_le_coherence hunit hur) (liftedPoint_inner_le_coherence hunit hus)
    (liftedPoint_inner_le_coherence hunit hvr) (liftedPoint_inner_le_coherence hunit hvs)

theorem lifted_contact_arcs_inter_eq_singleton {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    {u v w : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) (huw : (liftedContactGraph X).Adj u w)
    (hvw : v ≠ w) :
    sphericalSegment (liftedPoint X u) (liftedPoint X v) ∩
      sphericalSegment (liftedPoint X u) (liftedPoint X w) = {liftedPoint X u} :=
  sphericalSegments_inter_eq_singleton (coherence_nonneg X) hc
    (norm_liftedPoint hunit u) (norm_liftedPoint hunit v) (norm_liftedPoint hunit w)
    huv.2 huw.2 (liftedPoint_inner_le_coherence hunit hvw)

theorem lifted_contact_arcs_meet_iff {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    {u v r s : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) (hrs : (liftedContactGraph X).Adj r s) :
    (sphericalSegment (liftedPoint X u) (liftedPoint X v) ∩
      sphericalSegment (liftedPoint X r) (liftedPoint X s)).Nonempty ↔
        u = r ∨ u = s ∨ v = r ∨ v = s := by
  constructor
  · intro h
    by_contra! hn
    exact h.ne_empty (Set.disjoint_iff_inter_eq_empty.mp
      (disjoint_lifted_contact_arcs hunit hc huv hrs hn.1 hn.2.1 hn.2.2.1 hn.2.2.2))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨liftedPoint X u, left_mem_sphericalSegment (norm_liftedPoint hunit u),
        left_mem_sphericalSegment (norm_liftedPoint hunit u)⟩
    · exact ⟨liftedPoint X u, left_mem_sphericalSegment (norm_liftedPoint hunit u),
        right_mem_sphericalSegment (norm_liftedPoint hunit u)⟩
    · exact ⟨liftedPoint X v, right_mem_sphericalSegment (norm_liftedPoint hunit v),
        left_mem_sphericalSegment (norm_liftedPoint hunit v)⟩
    · exact ⟨liftedPoint X v, right_mem_sphericalSegment (norm_liftedPoint hunit v),
        right_mem_sphericalSegment (norm_liftedPoint hunit v)⟩

theorem isCompact_lifted_contact_arc {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1)
    {u v : LiftedVertex N} (huv : (liftedContactGraph X).Adj u v) :
    IsCompact (sphericalSegment (liftedPoint X u) (liftedPoint X v)) := by
  apply isCompact_sphericalSegment (norm_liftedPoint hunit u) (norm_liftedPoint hunit v)
  rw [huv.2]
  linarith [coherence_nonneg X]

theorem isClosedEmbedding_lifted_contact_arc {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    {u v : LiftedVertex N} (huv : (liftedContactGraph X).Adj u v) :
    Topology.IsClosedEmbedding (fun t : Set.Icc (0 : ℝ) 1 =>
      sphericalArc (liftedPoint X u) (liftedPoint X v) t) := by
  apply isClosedEmbedding_sphericalArc (norm_liftedPoint hunit u) (norm_liftedPoint hunit v)
  · rw [huv.2]
    linarith [coherence_nonneg X]
  · rwa [huv.2]

end LinePackings
