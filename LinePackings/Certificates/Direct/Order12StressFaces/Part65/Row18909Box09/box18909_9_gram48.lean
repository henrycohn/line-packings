module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram20_right.bind (run row18909Orientation.signs 26 0x76317621632121303210219671956194649372936193725391536392639032104395937592532153905354915391935190519531))).map Grid.toRows)
private def box18909_9_gram48_run0 : Option (Grid 12) := box18909_9_gram48_run0Rows.map Grid.ofRows
private theorem box18909_9_gram48_run0_eq : (box18909_9_gram20_right.bind (run row18909Orientation.signs 26 0x76317621632121303210219671956194649372936193725391536392639032104395937592532153905354915391935190519531)) = box18909_9_gram48_run0 := by decide +kernel

private theorem box18909_9_gram48_run : box18909_9_gram20_right.bind (run row18909Orientation.signs 26 0x76317621632121303210219671956194649372936193725391536392639032104395937592532153905354915391935190519531) = box18909_9_gram48_run0 :=
  box18909_9_gram48_run0_eq

def box18909_9_gram48 : Tree 12 := .close 26 0x76317621632121303210219671956194649372936193725391536392639032104395937592532153905354915391935190519531
theorem box18909_9_gram48_checked : box18909_9_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram48_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
