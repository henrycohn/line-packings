module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram22_right.bind (run row18909Orientation.signs 31 0x7631762163212130321021966194649372936193725391536392539143916390321043957195937592539153215390535491539195319031937591539351))).map Grid.toRows)
private def box18909_10_gram50_run0 : Option (Grid 12) := box18909_10_gram50_run0Rows.map Grid.ofRows
private theorem box18909_10_gram50_run0_eq : (box18909_10_gram22_right.bind (run row18909Orientation.signs 31 0x7631762163212130321021966194649372936193725391536392539143916390321043957195937592539153215390535491539195319031937591539351)) = box18909_10_gram50_run0 := by decide +kernel

private theorem box18909_10_gram50_run : box18909_10_gram22_right.bind (run row18909Orientation.signs 31 0x7631762163212130321021966194649372936193725391536392539143916390321043957195937592539153215390535491539195319031937591539351) = box18909_10_gram50_run0 :=
  box18909_10_gram50_run0_eq

def box18909_10_gram50 : Tree 12 := .close 31 0x7631762163212130321021966194649372936193725391536392539143916390321043957195937592539153215390535491539195319031937591539351
theorem box18909_10_gram50_checked : box18909_10_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram50_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
