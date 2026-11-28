module

public import LinePackings.Census.CatalogueRotation
public import LinePackings.Certificates.Geometry.RotationFaceNormalization

/-! # Composition of signed catalogue relabellings

An isomorphism of two catalogue rows preserves their active vertices, signed
edges and all face cycles. Composing its switches and orientation with a
match sends the second row onto exactly the same geometric disk.
-/

@[expose] public section
namespace LinePackings.Census

/-- Apply a signed relabelling to a lifted vertex code. It fixes codes
outside the range of the packing. -/
def RotationWitness.mapCode {N : ℕ} (w : RotationWitness N) (code : ℕ) : ℕ :=
  if h : code/2 < N then
    let i : Fin N := ⟨code/2,h⟩
    2*(w.permutation i).val + ((decide (code%2=1)).xor (w.switches i)).toNat
  else code

theorem RotationWitness.mapCode_signed {N : ℕ} (w : RotationWitness N) (i : Fin N) (s : Bool) :
    w.mapCode (2*i.val+s.toNat) = 2*(w.permutation i).val + (s.xor (w.switches i)).toNat := by
  have hb := Bool.toNat_le s
  have hv : (2*i.val+s.toNat)/2 = i.val := by omega
  have hbit : decide ((2*i.val+s.toNat)%2=1) = s := by cases s <;> simp
  simp only [mapCode,hv,dite_eq_left i.isLt,hbit,Fin.eta]

private theorem encode_number (x : ℕ) :
    x = 2*(x/2) + (decide (x%2=1)).toNat := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h] <;> omega

/-- First change from the right input row to the left input row, then
apply the match into the original disk. -/
def RotationWitness.after {N : ℕ} (w v : RotationWitness N) : RotationWitness N :=
  ⟨w.which,v.permutation.trans w.permutation,
    fun i => (v.switches i).xor (w.switches (v.permutation i)), v.reverse.xor w.reverse⟩

private theorem mapCode_after {N : ℕ} (w v : RotationWitness N) (a : ℕ) :
    (w.after v).mapCode a = w.mapCode (v.mapCode a) := by
  by_cases hi : a/2 < N
  · let i : Fin N := ⟨a/2,hi⟩
    let b := decide (a%2=1)
    have eqn (j : Fin N) (s : Bool) :
        (w.after v).mapCode (2*j.val+s.toNat) = w.mapCode (v.mapCode (2*j.val+s.toNat)) := by
      rw [RotationWitness.mapCode_signed,RotationWitness.mapCode_signed,RotationWitness.mapCode_signed]
      simp only [RotationWitness.after, Equiv.trans_apply, Bool.xor_assoc]
    exact (encode_number a).symm ▸ eqn i b
  · simp only [RotationWitness.mapCode, hi, dite_false]

private theorem mapCode_injective {N : ℕ} (w : RotationWitness N) : Function.Injective w.mapCode := by
  let inv : RotationWitness N := ⟨w.which,w.permutation.symm,fun j => w.switches (w.permutation.symm j),false⟩
  apply Function.LeftInverse.injective (g := inv.mapCode)
  intro a
  by_cases hi : a/2 < N
  · let i : Fin N := ⟨a/2,hi⟩
    have key (j : Fin N) (b : Bool) :
        inv.mapCode (w.mapCode (2*j.val+b.toNat)) = 2*j.val+b.toNat := by
      rw [RotationWitness.mapCode_signed,RotationWitness.mapCode_signed]
      simp only [inv,Equiv.symm_apply_apply,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact (encode_number a).symm ▸ key i (decide (a%2=1))
  · simp only [RotationWitness.mapCode, hi, dite_false]

private def mapFace {N : ℕ} (w : RotationWitness N) (f : List ℕ) : List ℕ :=
  if w.reverse then (f.map w.mapCode).reverse else f.map w.mapCode

private theorem mapFace_after {N : ℕ} (w v : RotationWitness N) (f : List ℕ) :
    mapFace (w.after v) f = mapFace w (mapFace v f) := by
  cases hv : v.reverse <;> cases hw : w.reverse <;>
    simp only [mapFace, RotationWitness.after, hv, hw, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def] <;>
    first | exact List.map_congr_left (fun x _ => mapCode_after w v x)
          | exact congrArg List.reverse (List.map_congr_left (fun x _ => mapCode_after w v x))

private theorem mapFace_simple {N : ℕ} (w : RotationWitness N) {f : List ℕ} (h : f.Nodup) :
    (mapFace w f).Nodup := by
  have hm := h.map (mapCode_injective w)
  cases hh : w.reverse <;> simpa only [mapFace,hh,Bool.false_eq_true,ite_true,ite_false,List.nodup_reverse] using hm

private theorem mappedFaces_mapFace {N : ℕ} (w : RotationWitness N) (e : CatalogueRotation N) :
    w.mappedFaces e = (e.faces.map (List.map Fin.val)).map (mapFace w) := by
  rw [List.map_map, RotationWitness.mappedFaces]
  apply List.map_congr_left
  intro f _
  have hmap : (f.map Fin.val).map w.mapCode =
      f.map (fun v => 2*(w.permutation ⟨v.val/2,by have := v.isLt; omega⟩).val +
        ((decide (v.val%2=1)).xor (w.switches ⟨v.val/2,by have := v.isLt; omega⟩)).toNat) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    have hi : v.val/2 < N := by have := v.isLt; omega
    simp only [Function.comp_apply, RotationWitness.mapCode, hi, dite_true]
  simp only [Function.comp_apply, mapFace, hmap]

private theorem reindex_normalized {N : ℕ} {fs gs : List (List ℕ)}
    (w : RotationWitness N) (hf : ∀ f ∈ fs, f.Nodup) (hg : ∀ g ∈ gs, g.Nodup)
    (hp : (fs.map startAtLeast).Perm (gs.map startAtLeast)) :
    ((fs.map (mapFace w)).map startAtLeast).Perm ((gs.map (mapFace w)).map startAtLeast) := by
  let T (f : List ℕ) := startAtLeast (mapFace w f)
  have norm (xs : List (List ℕ)) (hx : ∀ f ∈ xs, f.Nodup) :
      (xs.map startAtLeast).map T = (xs.map (mapFace w)).map startAtLeast := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro f h
    have hr := (rotated_startAtLeast f).map w.mapCode
    apply Eq.symm
    apply startAtLeast_eq_of_isRotated (mapFace_simple w (hx f h))
    cases hh : w.reverse
    · simpa only [mapFace,hh,Bool.false_eq_true,ite_false] using hr
    · simpa only [mapFace,hh,ite_true] using hr.reverse
  rw [← norm fs hf, ← norm gs hg]
  exact hp.map T

/-- All data of a catalogue isomorphism, in the direction from `target` to
`source`. The map uses every ambient label, including isolated lines. -/
def RotationWitness.Relabels {N : ℕ} (v : RotationWitness N) (source target : CatalogueRotation N) : Prop :=
  source.order = target.order ∧
  (∀ i, (v.permutation i).val < source.order ↔ i.val < target.order) ∧
  (∀ i j, source.pattern (v.permutation i) (v.permutation j) =
    (target.pattern i j).map (fun b => (b.xor (v.switches i)).xor (v.switches j))) ∧
  (∀ f ∈ source.faces, f.Nodup) ∧ (∀ f ∈ target.faces, f.Nodup) ∧
  ((source.faces.map (List.map Fin.val)).map startAtLeast).Perm ((v.mappedFaces target).map startAtLeast)

instance {N : ℕ} (v : RotationWitness N) (source target : CatalogueRotation N) :
    Decidable (v.Relabels source target) := by unfold RotationWitness.Relabels; infer_instance

/-- A checked relabelling preserves the complete match to the geometric
state, including all nonedges and the full oriented list of face cycles. -/
theorem RotationWitness.Matches.relabel {N K : ℕ} {state : RawState} {source target : CatalogueRotation N}
    {w v : RotationWitness N} (h : w.Matches source K state) (rel : v.Relabels source target) :
    (w.after v).Matches target K state := by
  obtain ⟨ho,ha,he,hs,ht,hf⟩ := rel
  refine ⟨h.1.trans ho,fun i => (h.2.1 (v.permutation i)).trans (ha i),?_,?_⟩
  · intro i j
    change edgeSign state (w.permutation (v.permutation i)) (w.permutation (v.permutation j)) = _
    rw [h.2.2.1,he,Option.map_map]
    cases hp : target.pattern i j with
    | none => rfl
    | some b =>
      simp only [Function.comp_apply,Option.map_some,Option.some.injEq,RotationWitness.after,Bool.xor_assoc]
      rw [Bool.xor_left_comm (v.switches j) (w.switches (v.permutation i))]
  · apply h.2.2.2.trans
    rw [mappedFaces_mapFace v] at hf
    rw [mappedFaces_mapFace,mappedFaces_mapFace]
    have base (e : CatalogueRotation N) (hh : ∀ f ∈ e.faces, f.Nodup) :
        ∀ g ∈ e.faces.map (List.map Fin.val), g.Nodup := by
      intro g hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact (hh _ hf).map Fin.val_injective
    have dest : ∀ g ∈ (target.faces.map (List.map Fin.val)).map (mapFace v), g.Nodup := by
      intro g hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
      exact mapFace_simple v (base target ht _ hf)
    have hp := reindex_normalized w (base source hs) dest hf
    simpa only [List.map_map,Function.comp_def,mapFace_after] using hp

end LinePackings.Census
