module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram26_right.bind (run row18909Orientation.signs 32 0x6532637176212130321071956594619464937293619392537253915321536392539143516390213032109375925321539053549153919531903121303210937591752153759153919351))).map Grid.toRows)
private def box18909_14_gram56_run0 : Option (Grid 12) := box18909_14_gram56_run0Rows.map Grid.ofRows
private theorem box18909_14_gram56_run0_eq : (box18909_14_gram26_right.bind (run row18909Orientation.signs 32 0x6532637176212130321071956594619464937293619392537253915321536392539143516390213032109375925321539053549153919531903121303210937591752153759153919351)) = box18909_14_gram56_run0 := by decide +kernel

private def box18909_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram56_run0.bind (run row18909Orientation.signs 5 0x65326371762121303210))).map Grid.toRows)
private def box18909_14_gram56_run32 : Option (Grid 12) := box18909_14_gram56_run32Rows.map Grid.ofRows
private theorem box18909_14_gram56_run32_eq : (box18909_14_gram56_run0.bind (run row18909Orientation.signs 5 0x65326371762121303210)) = box18909_14_gram56_run32 := by decide +kernel

private theorem box18909_14_gram56_run : box18909_14_gram26_right.bind (run row18909Orientation.signs 37 0x6532637176212130321071956594619464937293619392537253915321536392539143516390213032109375925321539053549153919531903121303210937591752153759153919351) = box18909_14_gram56_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6532637176212130321071956594619464937293619392537253915321536392539143516390213032109375925321539053549153919531903121303210937591752153759153919351 box18909_14_gram56_run0_eq (box18909_14_gram56_run32_eq)

def box18909_14_gram56 : Tree 12 := .close 37 0x6532637176212130321071956594619464937293619392537253915321536392539143516390213032109375925321539053549153919531903121303210937591752153759153919351
theorem box18909_14_gram56_checked : box18909_14_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram56_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
