module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box15.Bounds

/-! # Gram checks for row 17479 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_15_gram6_left.bind (run row17479Orientation.signs 23 0x52612130512032106193914363526152532143219460215021305320321042534251405150212130532032102150))).map Grid.toRows)
private def box17479_15_gram7_run0 : Option (Grid 12) := box17479_15_gram7_run0Rows.map Grid.ofRows
private theorem box17479_15_gram7_run0_eq : (box17479_15_gram6_left.bind (run row17479Orientation.signs 23 0x52612130512032106193914363526152532143219460215021305320321042534251405150212130532032102150)) = box17479_15_gram7_run0 := by decide +kernel

private theorem box17479_15_gram7_run : box17479_15_gram6_left.bind (run row17479Orientation.signs 23 0x52612130512032106193914363526152532143219460215021305320321042534251405150212130532032102150) = box17479_15_gram7_run0 :=
  box17479_15_gram7_run0_eq

def box17479_15_gram7 : Tree 12 := .close 23 0x52612130512032106193914363526152532143219460215021305320321042534251405150212130532032102150
theorem box17479_15_gram7_checked : box17479_15_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box17479_15_gram7_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
