module

public import LinePackings.Certificates.Terminal.Faces
public import LinePackings.Certificates.Terminal.IncidenceMatrix
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Certificates.Geometry.RotationFaceOrbits
import Mathlib.Algebra.BigOperators.Fin

/-! # Canonical packed darts of the rhombicuboctahedral terminal row -/

@[expose] public section
namespace LinePackings.Certificates.Terminal.Twelve
open LinePackings.Certificates.Map
open Census.PackedDisk (entry tab12)

theorem entry_eq : entry tab12 index = row := by decide +kernel
theorem order_eq : nv row = 12 := by decide +kernel

theorem signed_edges : ∀ (i j : Fin 12) (s : Bool),
    dartB row (signedDart (vertex i) (vertex j) ((flip i).xor ((flip j).xor s))) = true ↔
      rotation.pattern i j = some s := by decide +kernel

theorem tri_isFace (j : Fin 4) : Face row (List.ofFn (triFace j)) :=
  face_of_check ((by decide +kernel : ∀ k : Fin 4, faceB row (List.ofFn (triFace k)) = true) j)

theorem quad_isFace (j : Fin 9) : Face row (List.ofFn (quadFace j)) :=
  face_of_check ((by decide +kernel : ∀ k : Fin 9, faceB row (List.ofFn (quadFace k)) = true) j)

theorem tri_labels : ∀ (j : Fin 4) (k : Fin 3),
    tailLabel (triFace j k) = rowLabel (triWord j k) := by decide +kernel

theorem quad_labels : ∀ (j : Fin 9) (k : Fin 4),
    tailLabel (quadFace j k) = rowLabel (quadWord j k) := by decide +kernel

/-- Each dart is a corner of exactly one of the thirteen listed faces. -/
noncomputable def allCorners : List ℕ :=
  ((List.ofFn fun j => cornersOf (List.ofFn (triFace j))) ++
    (List.ofFn fun j => cornersOf (List.ofFn (quadFace j)))).flatten

theorem nodup_corners : allCorners.Nodup := by decide +kernel

theorem mem_corners_iff (d : ℕ) : d ∈ allCorners ↔ Dart row d :=
  mem_iff_dart_of_bounded (by decide +kernel) (by decide +kernel) d

theorem triangle_partition :
    ((List.ofFn fun j => List.ofFn fun k => (triWord j k).val / 2).flatten).Perm
      (List.range 12) := by decide +kernel

end LinePackings.Certificates.Terminal.Twelve
