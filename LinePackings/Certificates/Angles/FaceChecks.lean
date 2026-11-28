module

public import LinePackings.Certificates.Angles.FaceGeometry
public import LinePackings.Certificates.Geometry.RotationFaceOrbits
import Mathlib.Tactic.FinCases

/-! # Local face incidences used in angle proofs

The checker identifies both edges at a corner and reads the contact status
of the diagonal. For a quadrilateral it also identifies its four lifts in
cyclic order. A simultaneous antipodal change at a corner preserves its
diagonal inner product.
-/

@[expose] public section
namespace LinePackings.Certificates.PackedCorners
open Census LinePackings.Certificates.Map InnerProductGeometry Real
variable {N t : ℕ}

noncomputable def quadVertex (hN : 0 < N) (f : List ℕ) (i : Fin 4) : Fin (2*N) :=
  packedLabel hN (tailLabel (f.getD i.val 0))

noncomputable def quadCorner (hN : 0 < N) (t : ℕ) (f : List ℕ) (i : Fin 4) : Corner N :=
  corner hN t ((cornersOf f).getD i.val 0)

noncomputable def quadOk (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) (f : List ℕ) : Bool :=
  let v := quadVertex hN f
  decide (∀ i j : Fin 4, v i = v j → i = j) &&
    (List.finRange 4).all fun i =>
      let z := quadCorner hN t f i
      decide (z.valid e ∧ e.LiftedContact (v i) (v (i+1)) ∧ ¬ e.LiftedContact (v i) (v (i+2)) ∧
        samePair z.left z.right (v (i-1)) (v (i+1)))

noncomputable def checkFace (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) (f : List ℕ) : Bool :=
  ((cornersOf f).all fun d =>
    let z := corner hN t d
    dartB t d && decide (z.valid e ∧ z.left ≠ z.right ∧ (e.LiftedContact z.left z.right ↔ f.length = 3))) &&
    (f.length != 4 || quadOk hN t e f)

noncomputable def checkFaceStarts (hN : 0 < N) (t : ℕ) (e : CatalogueRotation N) (fs : List (List ℕ)) : Bool :=
  fs.all (fun f => f.cyclicPermutations.all (checkFace hN t e))

theorem checkFace_of_mem {hN : 0 < N} {e : CatalogueRotation N} {fs : List (List ℕ)}
    (hfaces : FaceOrbits t fs) (hchecks : checkFaceStarts hN t e fs = true) {f : List ℕ} (hf : Face t f) : checkFace hN t e f = true := by
  obtain ⟨g,⟨hg,hfg⟩,_⟩ := (hfaces.face_iff f).mp hf
  exact List.all_eq_true.mp (List.all_eq_true.mp hchecks _ hg) _ (List.mem_cyclicPermutations_iff.mpr hfg)

theorem checkFace_corner {hN : 0 < N} {e : CatalogueRotation N} {f : List ℕ}
    (h : checkFace hN t e f = true) {d : ℕ} (hd : d ∈ cornersOf f) :
    let z := corner hN t d
    Dart t d ∧ z.valid e ∧ z.left ≠ z.right ∧ (e.LiftedContact z.left z.right ↔ f.length = 3) := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 d hd
  simpa only [Dart, Bool.and_eq_true, decide_eq_true_eq] using ok

theorem checkFace_quad {hN : 0 < N} {X : Configuration 3 N} {c : ℝ} {e : CatalogueRotation N}
    (H : Realization X c e) {f : List ℕ} (h : checkFace hN t e f = true) (h4 : f.length = 4) :
    let v := quadVertex hN f
    let Q : Configuration 3 4 := point X ∘ v
    SphericalRhombus.IsRhombus Q c ∧ inner ℝ (Q 1) (Q 3) < c ∧ inner ℝ (Q 0) (Q 2) < c ∧
      ∀ i : Fin 4, (quadCorner hN t f i).angle X c = SphericalRhombus.corner Q c i / π := by
  let v := quadVertex hN f
  let Q : Configuration 3 4 := point X ∘ v
  have hh : quadOk hN t e f = true := by
    simpa only [h4, bne_self_eq_false, Bool.false_or] using (Bool.and_eq_true_iff.mp h).2
  obtain ⟨inj, cert⟩ := Bool.and_eq_true_iff.mp hh
  have hi : ∀ i j : Fin 4, quadVertex hN f i = quadVertex hN f j → i = j := of_decide_eq_true inj
  have hinj : Function.Injective v := fun i j => hi i j
  have data (i : Fin 4) := of_decide_eq_true (List.all_eq_true.mp cert i (List.mem_finRange i))
  have rh : SphericalRhombus.IsRhombus Q c :=
    ⟨fun i => H.norm_point (v i), fun i => ((H.contacts ..).mp (data i).2.1).2, H.injective.comp hinj⟩
  refine ⟨rh, H.noncontact (hinj.ne (by decide : (1 : Fin 4) ≠ 3)) (data 1).2.2.1,
    H.noncontact (hinj.ne (by decide : (0 : Fin 4) ≠ 2)) (data 0).2.2.1, ?_⟩
  intro i
  apply congrArg (· / π)
  apply strictAntiOn_cos.injOn ⟨angle_nonneg _ _,angle_le_pi _ _⟩ ⟨angle_nonneg _ _,angle_le_pi _ _⟩
  change cos ((quadCorner hN t f i).radians X c) = cos (SphericalRhombus.corner Q c i)
  rw [Corner.cos_radians H (data i).1, rh.cos_corner, inner_of_samePair X (data i).2.2.2]
  rfl

end LinePackings.Certificates.PackedCorners
