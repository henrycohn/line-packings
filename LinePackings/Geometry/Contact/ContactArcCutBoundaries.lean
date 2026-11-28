module

public import LinePackings.Geometry.Contact.ContactBoundaryTrace
public import LinePackings.Geometry.Topology.CyclicFirstReturn
import LinePackings.Geometry.Contact.LiftedContacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual contact darts of a constructed child boundary

The old prefix and the closing edge family determine the entire child dart
sequence. Its full pointwise circle realization proves both endpoint
incidence and distinct original lifted vertices. No graph-cycle or boundary
validity certificate is assumed for the child.
-/

public section

namespace LinePackings

theorem contact_marked_curve_incidence {N n : ℕ} (P : LinePacking 3 N) (hn : 0 < n)
    (d : Fin n → ContactDart P) (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hF : Topology.IsClosedEmbedding F)
    (hmark : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (d i) t) :
    (∀ i, (d i).snd = (d (finRotate n i)).fst) ∧
      Function.Injective (fun i => (d i).fst) ∧
      Set.range F = ⋃ i, sphereContactArc P (d i) ∧
      ∀ u : LiftedVertex N, liftedSpherePoint P u ∈ Set.range F ↔ ∃ i, (d i).fst = u := by
  have hhead (i : Fin n) : (d i).snd = (d (finRotate n i)).fst := by
    have hp : liftedSpherePoint P (d i).snd = liftedSpherePoint P (d (finRotate n i)).fst :=
      (contactArcParam_one P (d i)).symm.trans ((hmark i 1).symm.trans
        ((congrArg F (cyclicIntervalPoint_seam i)).trans
          ((hmark (finRotate n i) 0).trans (contactArcParam_zero P (d (finRotate n i))))))
    exact liftedPoint_injective P.property (congrArg Subtype.val hp)
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  have hinj : Function.Injective (fun i => (d i).fst) := by
    intro i j hij
    have hp : F (cyclicIntervalPoint i 0) = F (cyclicIntervalPoint j 0) :=
      (hmark i 0).trans ((contactArcParam_zero P (d i)).trans
        ((congrArg (liftedSpherePoint P) hij).trans ((hmark j 0).trans (contactArcParam_zero P (d j))).symm))
    rcases (cyclicIntervalPoint_eq_iff i j 0 0).mp (hF.injective hp) with
      ⟨heq,_⟩ | ⟨hbad,_,_⟩ | ⟨_,hbad,_⟩
    · exact heq
    · exact False.elim (h01 hbad)
    · exact False.elim (h01 hbad)
  exact ⟨hhead,hinj,range_contact_marked_curve P hn d F hmark,
    fun u => liftedSpherePoint_mem_marked_curve_iff P hn d hhead F hmark u⟩

theorem prefix_curve_old_edge {E : Type*} {n m l : ℕ} (hmn : m < n)
    (F : AddCircle (n : ℝ) → E) (j : Fin n) (G : AddCircle ((m+l : ℕ) : ℝ) → E)
    (hold : ∀ x ∈ Set.Icc 0 (m : ℝ), G (x : AddCircle ((m+l : ℕ) : ℝ)) =
      F ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (i : Fin (m+l)) (hi : i.val < m) (t : unitInterval) :
    G (cyclicIntervalPoint i t) = F (cyclicIntervalPoint (finCycle j ⟨i.val,hi.trans hmn⟩) t) := by
  have hbound : (i.val : ℝ)+(t : ℝ) ∈ Set.Icc 0 (m : ℝ) := by
    have hiR : (i.val : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    exact ⟨add_nonneg (Nat.cast_nonneg _) t.property.1,by linarith only [hiR,t.property.2]⟩
  have h := hold ((i.val : ℝ)+(t : ℝ)) hbound
  rw [cyclicIntervalPoint_zero] at h
  exact h.trans (congrArg F (cyclicIntervalPoint_finCycle j ⟨i.val,hi.trans hmn⟩ t)).symm

theorem exists_contact_prefix_boundary_darts {N n m l : ℕ} (P : LinePacking 3 N)
    (hl : 0 < l) (hmn : m < n) (d : Fin n → ContactDart P)
    (Φ : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (j : Fin n) (b : Fin l → ContactDart P)
    (Ψ : AddCircle ((m+l : ℕ) : ℝ) → UnitSphere (Space 3)) (hΨ : Topology.IsClosedEmbedding Ψ)
    (hold : ∀ x ∈ Set.Icc 0 (m : ℝ), Ψ (x : AddCircle ((m+l : ℕ) : ℝ)) =
      Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (hclose : ∀ i : Fin l, ∀ t, Ψ (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
      contactArcParam P (b i) t) :
    ∃ g : Fin (m+l) → ContactDart P,
      (∀ i (hi : i.val < m), g i = d (finCycle j ⟨i.val,hi.trans hmn⟩)) ∧
      (∀ i : Fin l, g ⟨m+i.val,by omega⟩ = b i) ∧
      (∀ i t, Ψ (cyclicIntervalPoint i t) = contactArcParam P (g i) t) ∧
      (∀ i, (g i).snd = (g (finRotate (m+l) i)).fst) ∧
      Function.Injective (fun i => (g i).fst) ∧
      Set.range Ψ = ⋃ i, sphereContactArc P (g i) ∧
      ∀ u : LiftedVertex N, liftedSpherePoint P u ∈ Set.range Ψ ↔ ∃ i, (g i).fst = u := by
  let g (i : Fin (m+l)) : ContactDart P :=
    if hi : i.val < m then d (finCycle j ⟨i.val,hi.trans hmn⟩)
    else b ⟨i.val-m,by omega⟩
  have hgold (i : Fin (m+l)) (hi : i.val < m) : g i = d (finCycle j ⟨i.val,hi.trans hmn⟩) := by
    dsimp only [g]
    rw [dite_eq_left hi]
  have hgclose (i : Fin l) : g ⟨m+i.val,by omega⟩ = b i := by
    have hnot : ¬ m+i.val < m := by omega
    dsimp only [g]
    rw [dite_eq_right hnot]
    have hidx : (⟨m+i.val-m,by omega⟩ : Fin l) = i := Fin.ext (by
      change m+i.val-m = i.val
      omega)
    rw [hidx]
  have hgmark (i : Fin (m+l)) (t : unitInterval) : Ψ (cyclicIntervalPoint i t) = contactArcParam P (g i) t := by
    by_cases hi : i.val < m
    · rw [hgold i hi]
      exact (prefix_curve_old_edge hmn Φ j Ψ hold i hi t).trans (hmark _ _)
    · let k : Fin l := ⟨i.val-m,by omega⟩
      have hik : i = (⟨m+k.val,by omega⟩ : Fin (m+l)) := Fin.ext (by dsimp [k]; omega)
      rw [hik,hgclose]
      exact hclose k t
  obtain ⟨hhead,hinj,hrange,hvertices⟩ := contact_marked_curve_incidence P (by omega : 0 < m+l) g Ψ hΨ hgmark
  exact ⟨g,hgold,hgclose,hgmark,hhead,hinj,hrange,hvertices⟩

end LinePackings
