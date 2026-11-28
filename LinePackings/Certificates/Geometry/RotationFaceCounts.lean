module

public import LinePackings.Certificates.Geometry.RotationDecode
import Mathlib.Data.List.Nodup

/-! # Face counts from a partition of the lifted darts

The length sum counts each lifted dart exactly once. Two copies of the
same cyclically marked vertex word would contain a common directed dart,
contrary to disjointness of the face orbits.
-/

public section

namespace LinePackings.Certificates.Map

private theorem FaceOrbits.mem_darts {t : ℕ} {fs : List (List ℕ)} (h : FaceOrbits t fs) (d : ℕ) :
    d ∈ fs.flatten ↔ LDart t d := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨f,hf,hd⟩
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hd
    have hr : (p ++ d :: q).IsRotated (d :: (q ++ p)) := List.isRotated_append
    exact (fstep_iff.mp ((h.faces _ hf).of_isRotated hr).2.1.1).2.1
  · exact h.cover d

theorem FaceOrbits.sum_face_lengths {t : ℕ} {fs : List (List ℕ)} (h : FaceOrbits t fs) :
    (fs.map List.length).sum = 2 * ((List.range 288).filter (dartB t)).length := by
  let ds := (List.range 288).filter (dartB t)
  have mem (d : ℕ) : d ∈ ds ↔ Dart t d := by
    simp only [ds,List.mem_filter,List.mem_range,Dart]
    exact ⟨And.right,fun hd => ⟨(dart_iff.mp hd).1,hd⟩⟩
  have low {d : ℕ} (hm : d ∈ ds) := (dart_iff.mp ((mem d).mp hm)).1
  have hn : ds.Nodup := List.nodup_range.filter _
  have sep : ds.Disjoint (ds.map (·+288)) := by
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
    have := low ha
    omega
  have n₂ : (ds ++ ds.map (·+288)).Nodup :=
    List.nodup_append.mpr ⟨hn,hn.map (fun _ _ eqn => Nat.add_right_cancel eqn),
      fun _ ha _ hb eqn => sep ha (eqn.symm ▸ hb)⟩
  have n₁ : fs.flatten.Nodup := List.nodup_flatten.mpr ⟨fun f hf => (h.faces f hf).2.2,h.disjoint⟩
  have eqv : fs.flatten.Perm (ds ++ ds.map (·+288)) := by
    apply (List.perm_ext_iff_of_nodup n₁ n₂).mpr
    intro d
    rw [h.mem_darts,ldart_iff,List.mem_append,List.mem_map]
    constructor
    · rintro ⟨hb,hd⟩
      by_cases hl : d < 288
      · exact Or.inl ((mem d).mpr (Nat.mod_eq_of_lt hl ▸ hd))
      · exact Or.inr ⟨d%288,(mem _).mpr hd,by omega⟩
    · rintro (hd | ⟨p,hp,rfl⟩)
      · have hb := low hd
        exact ⟨by omega,by rwa [Nat.mod_eq_of_lt hb,← mem]⟩
      · have hb := low hp
        exact ⟨by omega,by rwa [Nat.add_mod_right,Nat.mod_eq_of_lt hb,← mem]⟩
  have lengths := eqv.length_eq
  simpa only [List.length_flatten,List.length_append,List.length_map,two_mul] using lengths

end LinePackings.Certificates.Map

namespace LinePackings.Census
open PackedDisk LinePackings.Certificates.Map

private def darts {N : ℕ} (f : List (Fin (2*N))) : List ℕ :=
  faceDarts (fun i => (f.get i).val)

private theorem start_rotated (word : List ℕ) : word.IsRotated (startAtLeast word) := by
  unfold startAtLeast
  split
  · rfl
  · exact ⟨_,rfl⟩

private theorem next_mod {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  let : NeZero n := i.neZero
  rw [finRotate_apply]
  simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

private theorem share_dart {N : ℕ} {f g : List (Fin (2*N))} (hf : 0 < f.length)
    (hr : (f.map Fin.val).IsRotated (g.map Fin.val)) : ∃ d ∈ darts f, d ∈ darts g := by
  obtain ⟨s,he⟩ := hr
  have e : f.rotate s = g := List.map_injective_iff.mpr Fin.val_injective (by
    rw [List.map_rotate]; exact he)
  subst g
  let i : Fin f.length := ⟨s%f.length,Nat.mod_lt _ hf⟩
  let j : Fin (f.rotate s).length := ⟨0, by rwa [List.length_rotate]⟩
  let d := liftBetween (f.get i).val (f.get (finRotate f.length i)).val
  refine ⟨d,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,?_⟩⟩
  dsimp only [d]
  congr 1
  · simp [j,i,List.get_eq_getElem,List.getElem_rotate]
  · simp only [List.get_eq_getElem,List.getElem_rotate,next_mod,j,i,List.length_rotate,
      Nat.zero_add,Nat.mod_add_mod,Nat.add_comm 1 s]

/-- A checked list of face orbits certifies distinct least-start words and
the incidence count on the two sheets. -/
theorem CatalogueRotation.face_counts {N t : ℕ} (e : CatalogueRotation N) (ho : FaceOrbits t e.dartFaces) :
    ((e.faces.map (List.map Fin.val)).map startAtLeast).Nodup ∧
      (e.faces.map List.length).sum = 2 * ((List.range 288).filter (dartB t)).length := by
  constructor
  · have hd : e.faces.Pairwise (fun f g => (darts f).Disjoint (darts g)) := List.pairwise_map.mp ho.disjoint
    rw [List.map_map]
    apply List.pairwise_map.mpr
    apply hd.imp_of_mem
    intro f g hf _ hdisjoint heq
    have h := (ho.faces _ (List.mem_map_of_mem (f := darts) hf)).1
    change 3 ≤ (darts f).length at h
    simp only [darts,faceDarts,List.length_ofFn] at h
    change startAtLeast (f.map Fin.val) = startAtLeast (g.map Fin.val) at heq
    have hstart := start_rotated (f.map Fin.val)
    rw [heq] at hstart
    have hr := hstart.trans (start_rotated (g.map Fin.val)).symm
    obtain ⟨d,ha,hb⟩ := share_dart (by omega) hr
    exact hdisjoint ha hb
  · simpa only [CatalogueRotation.dartFaces,faceDarts,List.map_map,Function.comp_def,List.length_ofFn] using
      ho.sum_face_lengths

/-- Recover the original Boolean validation without enumerating labels or
rechecking the face names and their lengths. -/
theorem PackedDisk.checkRotation_of_orbits {N t : ℕ} {e : CatalogueRotation N}
    (hd : PackedDartsAgree.check N t e = true)
    (hf : checkFaceOrbits t e.dartFaces = true) : checkRotation N t e = true := by
  obtain ⟨hn,hs⟩ := e.face_counts (faceOrbits_of_check hf)
  simp only [checkRotation,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨hd,hf⟩,hn,hs⟩

end LinePackings.Census
