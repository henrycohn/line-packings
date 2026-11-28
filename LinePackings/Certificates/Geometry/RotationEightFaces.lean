module

public import LinePackings.Certificates.Geometry.RotationEightRows
public import LinePackings.Certificates.Geometry.RotationCatalogueFaces
public import LinePackings.Certificates.Geometry.RotationFaceOrbits

/-! # The oriented face words of the eight-line table

Each word of the existing catalogue gives a closed packed face with the
prescribed orientation. Together these cycles partition all lifted darts.
-/

@[expose] public section
namespace LinePackings.Census
open PackedDisk LinePackings.Certificates.Map

namespace EightPackedRows

private theorem check_faces : ∀ i : Fin ntab8,
    checkFaceOrbits (entry tab8 i.val) (rotation i).dartFaces = true := by
  decide +kernel

theorem faces (i : Fin ntab8) : FaceOrbits (entry tab8 i.val) (rotation i).dartFaces :=
  faceOrbits_of_check (check_faces i)

end EightPackedRows
end LinePackings.Census
