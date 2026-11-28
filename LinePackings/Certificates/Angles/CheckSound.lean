module

public import LinePackings.Certificates.Angles.Checks
public import LinePackings.Certificates.Angles.FaceChecks
public import LinePackings.Certificates.Geometry.RotationDartCheck
import LinePackings.Certificates.Map.AngleSound

/-! # Soundness of direct dart-mask checks for the local angle proof -/

public section
namespace LinePackings.Certificates.PackedCorners
open Census LinePackings.Certificates.Map
variable {N t : ℕ} {e : CatalogueRotation N} {hN : 0 < N}

private theorem contact_iff (ht : PackedDartsAgree N t e) (a b : Fin (2*N)) :
    AngleChecks.contact t a.val b.val = true ↔ e.LiftedContact a b :=
  ht.dart_iff (decodeRotationVertex a).1 (decodeRotationVertex b).1
    ((decodeRotationVertex a).2.xor (decodeRotationVertex b).2)

private theorem opp_eq {a b : Fin (2*N)} (h : AngleChecks.opposite a.val b.val) :
    decodeRotationVertex a = liftedAntipode (decodeRotationVertex b) :=
  Prod.ext (Fin.ext h.1) h.2

private theorem same_of_signature {a b u v : Fin (2*N)}
    (h : AngleChecks.sameDiagonal a.val b.val u.val v.val) : samePair a b u v := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨Fin.ext h₁,Fin.ext h₂⟩
  · exact Or.inr (Or.inl ⟨Fin.ext h₁,Fin.ext h₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨opp_eq h₁,opp_eq h₂⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨opp_eq h₁,opp_eq h₂⟩))

private theorem valid_corner_of_check (ht : PackedDartsAgree N t e) (d : ℕ)
    (hb : AngleChecks.cornerB N t d = true) : (corner hN t d).valid e :=
  ⟨(contact_iff ht ..).mp (Bool.and_eq_true_iff.mp hb).1,
   (contact_iff ht ..).mp (Bool.and_eq_true_iff.mp hb).2⟩

private theorem quad_of_check (ht : PackedDartsAgree N t e) {f : List ℕ}
    (h : AngleChecks.quad N t f (cornersOf f) = true) : quadOk hN t e f = true := by
  let v := quadVertex hN f
  obtain ⟨hi,hc⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    intro i j hij
    have hi' : ∀ i j : Fin 4, AngleChecks.tail N (f.getD i.val 0) =
        AngleChecks.tail N (f.getD j.val 0) → i = j := of_decide_eq_true hi
    exact hi' i j (congrArg Fin.val hij)
  · apply List.all_eq_true.mpr
    intro i hm
    let d := (cornersOf f).getD i.val 0
    have hg := List.all_eq_true.mp hc i hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨hz,hs⟩,hn⟩,hp⟩ := hg
    apply decide_eq_true
    refine ⟨valid_corner_of_check ht d hz, (contact_iff ht (v i) (v (i+1))).mp hs, ?_, same_of_signature hp⟩
    intro he
    have hyes := (contact_iff ht (v i) (v (i+2))).mpr he
    change (!AngleChecks.contact t (v i).val (v (i+2)).val) = true at hn
    simp only [hyes,Bool.not_true,Bool.false_eq_true] at hn

private theorem face_of_check (ht : PackedDartsAgree N t e) {f : List ℕ}
    (h : AngleChecks.face N t f = true) : checkFace hN t e f = true := by
  have hcs : cornersB f (lastN f) = cornersOf f := cornersB_eq f (lastN f)
  simp only [AngleChecks.face, hcs, Bool.and_eq_true] at h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro d hd
    have hh := List.all_eq_true.mp h.1 d hd
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hh
    obtain ⟨⟨⟨hd',hz⟩,hne⟩,htyp⟩ := hh
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hd', decide_eq_true ⟨valid_corner_of_check ht d hz, ?_, ?_⟩⟩
    · exact fun he => hne (congrArg Fin.val he)
    · rw [← contact_iff ht]
      change AngleChecks.contact t (AngleChecks.left N d) (AngleChecks.right N t d) = true ↔ f.length = 3
      rw [htyp,beq_iff_eq]
  · rcases Bool.or_eq_true_iff.mp h.2 with hn | hb
    · exact Bool.or_eq_true_iff.mpr (Or.inl hn)
    · exact Bool.or_eq_true_iff.mpr (Or.inr (quad_of_check ht hb))

/-- The numerical module only reads the packed dart masks. The checked
correspondence recovers the incidences of the rotation used in the proof. -/
theorem checkFaceStarts_of_kernel (ht : PackedDartsAgree N t e) {fs : List (List ℕ)}
    (ho : FaceOrbits t fs) (h : AngleChecks.starts N t fs = true) : checkFaceStarts hN t e fs = true := by
  apply List.all_eq_true.mpr
  intro g hg
  apply List.all_eq_true.mpr
  intro f hf
  obtain ⟨n,hn⟩ := (List.mem_cyclicPermutations_iff.mp hf).symm
  have hpos : 0 < g.length := lt_of_lt_of_le (by decide : 0 < 3) (ho.faces g hg).1
  have hmod := Nat.mod_lt n hpos
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h g hg) _ (List.mem_range.mpr hmod)
  change AngleChecks.face N t (g.drop (n % g.length) ++ g.take (n % g.length)) = true at hh
  rw [← List.rotate_eq_drop_append_take hmod.le, List.rotate_mod, hn] at hh
  exact face_of_check ht hh

end LinePackings.Certificates.PackedCorners
