module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds

/-! # Gram checks for row 17457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17457_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_15_gram0_left.bind (run row17457Orientation.signs 26 0xba75a5b4ba74b583b543b3827562764265426532743242b1b2413241b321432121304320321053b821b4b2544253b54373522130))).map Grid.toRows)
private def box17457_15_gram1_run0 : Option (Grid 12) := box17457_15_gram1_run0Rows.map Grid.ofRows
private theorem box17457_15_gram1_run0_eq : (box17457_15_gram0_left.bind (run row17457Orientation.signs 26 0xba75a5b4ba74b583b543b3827562764265426532743242b1b2413241b321432121304320321053b821b4b2544253b54373522130)) = box17457_15_gram1_run0 := by decide +kernel

private theorem box17457_15_gram1_run : box17457_15_gram0_left.bind (run row17457Orientation.signs 26 0xba75a5b4ba74b583b543b3827562764265426532743242b1b2413241b321432121304320321053b821b4b2544253b54373522130) = box17457_15_gram1_run0 :=
  box17457_15_gram1_run0_eq

def box17457_15_gram1 : Tree 12 := .close 26 0xba75a5b4ba74b583b543b3827562764265426532743242b1b2413241b321432121304320321053b821b4b2544253b54373522130
theorem box17457_15_gram1_checked : box17457_15_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_15_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
