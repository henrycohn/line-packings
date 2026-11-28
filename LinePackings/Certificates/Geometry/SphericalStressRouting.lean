module

public import LinePackings.Certificates.Geometry.SphericalStressResolutionCheck
public import LinePackings.Certificates.Geometry.SphericalStressSupports

/-! # Routing a complete map to its checked stress supports

Each source hint retains its original numerical map index. The evaluator
checks that index against its Schur record and reuses the established
trivalent classes. Twelve-line records may discharge every degree-two
support by the strict lower bound on the squared coherence.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur
open LinePackings.Certificates.Map Census.PackedDisk

inductive Source (t : ℕ) where
  | positive (h : PosStress t)
  | support (hint : ℕ) (h : supportB t hint = true)

noncomputable def Source.accepts {t : ℕ} (source : Source t) (N : ℕ) (P : Programs) : Bool :=
  match source with
  | .positive _ => P.resolves t (dmask t)
  | .support hint _ =>
    if N = 12 then SupportMask.check t hint (fun m => SupportMask.twoRegularB m || P.resolves t m)
    else SupportMask.routedSupportB t hint (P.resolves t)

/-- A concrete checked original row, paired with its complete routing verdict. -/
def Routed (N t : ℕ) (P : Programs) : Prop := ∃ src : Source t, src.accepts N P = true

noncomputable def checkRoutes (N : ℕ) (tab : List ℕ) :
    List (ℕ × Programs) → List ((i : ℕ) × Source (entry tab i)) → Bool
  | [], [] => true
  | (i,P)::rs, ⟨j,src⟩::ss => (i == j && src.accepts N P) && checkRoutes N tab rs ss
  | _, _ => false

theorem checkRoutes_sound {N : ℕ} {tab : List ℕ} (rs : List (ℕ × Programs))
    (ss : List ((i : ℕ) × Source (entry tab i))) (ok : checkRoutes N tab rs ss = true) :
    ∀ r ∈ rs, Routed N (entry tab r.1) r.2 := by
  induction rs generalizing ss with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨i,P⟩ := r
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨j,src⟩ := s
      simp only [checkRoutes, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨rfl,hs⟩,tail⟩ := ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨src,hs⟩
      · exact ih ss tail r hr

end LinePackings.Certificates.Schur
