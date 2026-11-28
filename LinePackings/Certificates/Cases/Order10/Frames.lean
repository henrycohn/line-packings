module

public import LinePackings.Certificates.Cases.Order10.NearData
public import LinePackings.Certificates.Cases.FrameBounds
public import LinePackings.DimensionThree.Ten.CoreFrameEnclosures

/-! # Candidate enclosures in the prescribed frame for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings

theorem enc10  : NearEnc nd10 (frameCoords (core10Frame)) :=
  nearEnc_of_frame_bounds rfl _ TenCoreFrameBounds.pointInterval (TenCoreFrameBounds.point_mem)
    (by decide +kernel)

end LinePackings.Certificates.Map
