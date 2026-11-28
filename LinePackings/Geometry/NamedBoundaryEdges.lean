module

public import LinePackings.Geometry.Contact.ContactPeelingEdges
public import LinePackings.Census.BoundaryEdgeWords
import LinePackings.Geometry.Contact.LiftedContactStars

/-! # Exact raw and projective pairs on actual named contact boundaries -/

public section

namespace LinePackings

theorem named_boundaryEdge_iff {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (hhead : ∀ i, (d i).snd = (d (finRotate n i)).fst)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (name : LiftedVertex N → ℕ) (used : Set (LiftedVertex N)) (hinj : Set.InjOn name used)
    (hBoundary : ∀ j, (d j).fst ∈ used)
    (e : ContactDart P) (hefst : e.fst ∈ used) (hesnd : e.snd ∈ used) :
    Census.orderedPair (name e.fst) (name e.snd) ∈
        Census.boundaryEdges (List.ofFn (fun j => name (d j).fst)) ↔
      sphereContactArc P e ⊆ Set.range Φ := by
  rw [Census.mem_boundaryEdges_ofFn]
  constructor
  · rintro ⟨j,hj⟩
    have hSnd : (d j).snd ∈ used := (hhead j).symm ▸ hBoundary (finRotate n j)
    have hPair : Census.orderedPair (name (d j).fst) (name (d j).snd) =
        Census.orderedPair (name e.fst) (name e.snd) := by
      rw [hhead j]
      exact hj
    have hDart := contactDart_eq_or_symm_of_name_pair P name used hinj (d j) e
      (hBoundary j) hSnd hefst hesnd hPair
    exact (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark e).mpr ⟨j,hDart⟩
  · intro hArc
    obtain ⟨j,hj⟩ := (sphereContactArc_subset_marked_curve_iff P hn d Φ hmark e).mp hArc
    refine ⟨j,?_⟩
    rw [← hhead j]
    rcases hj with h | h
    · rw [h]
    · rw [h]
      exact Census.orderedPair_comm _ _

theorem named_projective_pair_eq_iff {N cycle : ℕ} (ν : Equiv.Perm (Fin N))
    (name : LiftedVertex N → ℕ)
    (hQuotient : ∀ v, Census.quotient cycle (name v) = (ν v.1).val)
    (u v w z : LiftedVertex N) :
    Census.orderedPair (Census.quotient cycle (name u)) (Census.quotient cycle (name v)) =
        Census.orderedPair (Census.quotient cycle (name w)) (Census.quotient cycle (name z)) ↔
      (u.1 = w.1 ∧ v.1 = z.1) ∨ (u.1 = z.1 ∧ v.1 = w.1) := by
  have hinj : Function.Injective (fun a : Fin N => (ν a).val) :=
    fun a b h => ν.injective (Fin.ext h)
  rw [hQuotient,hQuotient,hQuotient,hQuotient]
  exact Census.orderedPair_eq_iff_of_injective (fun a : Fin N => (ν a).val) hinj _ _ _ _

theorem named_contactEdge_quotient_ne {N cycle : ℕ} (P : LinePacking 3 N)
    (ν : Equiv.Perm (Fin N)) (name : LiftedVertex N → ℕ)
    (hQuotient : ∀ v, Census.quotient cycle (name v) = (ν v.1).val)
    (e : ContactDart P) : Census.quotient cycle (name e.fst) ≠ Census.quotient cycle (name e.snd) := by
  rw [hQuotient,hQuotient]
  intro h
  exact liftedContactGraph_adj_fst_ne P.property.1 e.adj (ν.injective (Fin.ext h))

end LinePackings
