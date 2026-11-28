module

public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Geometry.SphericalStressResolved
import LinePackings.DimensionThree.Twelve.ContactGirth

/-! # The selected packing cannot realize a row covered by the stress bank -/

@[expose] public section
namespace LinePackings.Certificates.Schur
open LinePackings.Certificates.Map Census Census.PackedDisk

theorem Routed.impossible {N cap t : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    {P : Programs} (route : Routed N t P) (checked : P.check N t = true)
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hl : 1/2 < coherence s.packing.val) (hu : coherence s.packing.val < 3/4)
    {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true) : False := by
  obtain ⟨src,ok⟩ := route
  cases src with
  | positive src =>
    exact impossible_of_positive_schur_program s hm hn ((by norm_num : (0:ℝ) < 1/2).trans hl)
      rotation geometry src P checked ok
  | support hint src =>
    by_cases h12 : N = 12
    · subst N
      exact impossible_of_twoRegular_schur_programs s hm hn hl hu
        (twelve_coherence_sq_gt_half _ s.packing.property.1).ne' rotation geometry src P checked
        (by simpa only [Source.accepts, ite_true] using ok)
    · exact impossible_of_schur_programs s hm hn hl hu rotation geometry src P checked
        (by simpa only [Source.accepts, ite_eq_right h12] using ok)

structure Bank (N : ℕ) [NeZero N] (tab : List ℕ) where
  rows : List (ℕ × Programs)
  checks : ∀ r ∈ rows, r.2.check N (entry tab r.1) = true
  routes : ∀ r ∈ rows, Routed N (entry tab r.1) r.2

def covered {N : ℕ} [NeZero N] {tab : List ℕ} (bank : List (Bank N tab)) (i : ℕ) : Bool :=
  bank.any fun block => block.rows.any fun row => row.1 == i

theorem covered_iff_mem_indices {N : ℕ} [NeZero N] {tab : List ℕ} (bank : List (Bank N tab))
    (i : ℕ) : covered bank i = true ↔ i ∈ bank.flatMap (fun block => block.rows.map Prod.fst) := by
  simp only [covered, List.any_eq_true, List.mem_flatMap, List.mem_map, beq_iff_eq]

theorem impossible_of_covered {N cap i : ℕ} [NeZero N] {tab : List ℕ}
    {r : ℝ} {K : Set (Configuration 3 N)} (bank : List (Bank N tab)) (hit : covered bank i = true)
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hl : 1/2 < coherence s.packing.val) (hu : coherence s.packing.val < 3/4)
    {hN : 0 < N} (rotation : checkRotation N (entry tab i) e = true)
    (geometry : (packedSectorsCheck hN (entry tab i) e && e.checkFaceConnectivity e.directedJoinTree) = true) : False := by
  obtain ⟨block,_,h⟩ := List.any_eq_true.mp hit
  obtain ⟨⟨j,p⟩,hr,hi⟩ := List.any_eq_true.mp h
  obtain rfl : j = i := beq_iff_eq.mp hi
  exact (block.routes _ hr).impossible (block.checks _ hr) s hm hn hl hu rotation geometry

end LinePackings.Certificates.Schur
