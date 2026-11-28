module

public import LinePackings.Certificates.Geometry.RotationCatalogueFaces
public import LinePackings.Certificates.Geometry.RotationFaceOrbits

/-! # Recover a signed spherical rotation from one packed table entry

Start each face at the least unused ordered pair of lifted vertex labels.
On the positive sheet the face uses the predecessor of the incoming edge,
and on the negative sheet it uses the successor. This is the ordering of
`SignedMap.lifted_faces`. The visited mask is shared by all face walks.
The decimal map word is the catalogue key.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk
open LinePackings.Certificates.Map

namespace Decoder

/-- Advance one lifted edge according to the rotation at its head. -/
noncomputable def faceNext? (t d : ℕ) : Option ℕ := do
  let back := rev (d % 288)
  let sheet := (d/288+d)%2
  let next ← if sheet = 0 then
    let base := 24*(back/24)
    ((List.range 24).find? (fun z => dartB t (base+z) && nxt t (base+z) == back)).map (base+·)
    else some (nxt t back)
  let e := 288*sheet+next
  if stepB t d e then some e else none

/-- Trace one new facial orbit, stopping at its initial dart. A repeated
dart elsewhere, an out-of-range vertex, or an overlong orbit rejects. -/
noncomputable def traceFace? (N t start : ℕ) :
    ℕ → ℕ → ℕ → List (Fin (2*N)) → Option (ℕ × List (Fin (2*N)))
  | 0, _, _, _ => none
  | fuel+1, d, seen, reverseWord => do
    if seen.testBit d then none else
      let u := tailLabel d
      if hu : u < 2*N then
        let v := ⟨u,hu⟩ :: reverseWord
        let seen' := seen ||| (1 <<< d)
        let next ← faceNext? t d
        if next = start then
          if v.length < 3 then none else some (seen',v.reverse)
        else traceFace? N t start fuel next seen' v
      else none

/-- Read the upper triangle of the signed edge mask. -/
noncomputable def signedEdges? (n t : ℕ) : Option (List SignedEdge) := do
  let pairs := (List.range n).flatMap (fun i => ((List.range n).drop (i+1)).map (i,·))
  let edges ← pairs.mapM fun (i,j) =>
    let d := 24*i+2*j
    match dartB t d,dartB t (d+1) with
    | true, true => none
    | true, false => some (some (SignedEdge.mk i j false))
    | false, true => some (some (SignedEdge.mk i j true))
    | false, false => some none
  return edges.reduceOption

end Decoder

/-- Decode the vertices, signed edges and oriented faces once from the
packed rotation. Every used dart is visited exactly once. -/
noncomputable def decodeRotation? (N t : ℕ) : Option (CatalogueRotation N) := do
  let n := nv t
  if 12 < N || N < n then none else
    let edges ← Decoder.signedEdges? n t
    let width := 2*n
    let (seen,fs) ← (List.range (width*width)).foldlM
      (fun (visited,faces) j => do
        let start := liftBetween (j/width) (j%width)
        if visited.testBit start || !(ldartB t start) then some (visited,faces) else
          let (used,f) ← Decoder.traceFace? N t start n start visited []
          some (used,f::faces))
      (0,[])
    if seen == (dmask t ||| (dmask t <<< 288)) then
      some ⟨toString t,n,edges,fs.reverse⟩
    else none

/-- The exact comparison used by rules requiring the entire face system. -/
noncomputable def checkRotation (N t : ℕ) (e : CatalogueRotation N) : Bool :=
  (PackedDartsAgree.check N t e && checkFaceOrbits t e.dartFaces) &&
    (decide (((e.faces.map (List.map Fin.val)).map startAtLeast).Nodup) &&
      ((e.faces.map List.length).sum == 2 * ((List.range 288).filter (dartB t)).length))

theorem checkRotation_sound {N t : ℕ} {e : CatalogueRotation N} (h : checkRotation N t e = true) :
    PackedDartsAgree N t e ∧ FaceOrbits t e.dartFaces := by
  obtain ⟨hd,hf⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  exact ⟨PackedDartsAgree.of_check hd,faceOrbits_of_check hf⟩

theorem checkRotation_faces {N t : ℕ} {e : CatalogueRotation N} (h : checkRotation N t e = true) :
    ((e.faces.map (List.map Fin.val)).map startAtLeast).Nodup ∧
    (e.faces.map List.length).sum = 2 * ((List.range 288).filter (dartB t)).length := by
  obtain ⟨hu,hm⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  exact ⟨of_decide_eq_true hu,beq_iff_eq.mp hm⟩

end LinePackings.Census.PackedDisk
