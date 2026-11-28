module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box30388_1_start : Option (Grid 12) := box30388_1_startRows.map Grid.ofRows
private theorem box30388_1_start_eq : (some (angleStart row30388Pattern row30388Cuts (205265626766245, 206743370393976))) = box30388_1_start := by decide +kernel

private def box30388_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_1_start.bind (run row30388Orientation.signs 20 0x327070a3a762a21042952195a0434081a2979276a1949184318476b943a943a891a8a793a0839273))).map Grid.toRows)
private def box30388_1_gram0_run0 : Option (Grid 12) := box30388_1_gram0_run0Rows.map Grid.ofRows
private theorem box30388_1_gram0_run0_eq : (box30388_1_start.bind (run row30388Orientation.signs 20 0x327070a3a762a21042952195a0434081a2979276a1949184318476b943a943a891a8a793a0839273)) = box30388_1_gram0_run0 := by decide +kernel

private theorem box30388_1_gram0_run : box30388_1_start.bind (run row30388Orientation.signs 20 0x327070a3a762a21042952195a0434081a2979276a1949184318476b943a943a891a8a793a0839273) = box30388_1_gram0_run0 :=
  box30388_1_gram0_run0_eq

private def box30388_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_1_gram0_run0 0 0 2 10 (-153744828457824) false).map Grid.toRows)
private def box30388_1_gram0_left : Option (Grid 12) := box30388_1_gram0_leftRows.map Grid.ofRows
private theorem box30388_1_gram0_left_eq : splitChild? row30388Orientation.signs box30388_1_gram0_run0 0 0 2 10 (-153744828457824) false = box30388_1_gram0_left := by decide +kernel

private def box30388_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_1_gram0_run0 0 0 2 10 (-153744828457824) true).map Grid.toRows)
private def box30388_1_gram0_right : Option (Grid 12) := box30388_1_gram0_rightRows.map Grid.ofRows
private theorem box30388_1_gram0_right_eq : splitChild? row30388Orientation.signs box30388_1_gram0_run0 0 0 2 10 (-153744828457824) true = box30388_1_gram0_right := by decide +kernel

private def box30388_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_1_gram0_left.bind (run row30388Orientation.signs 1 0xa762))).map Grid.toRows)
private def box30388_1_gram1_run0 : Option (Grid 12) := box30388_1_gram1_run0Rows.map Grid.ofRows
private theorem box30388_1_gram1_run0_eq : (box30388_1_gram0_left.bind (run row30388Orientation.signs 1 0xa762)) = box30388_1_gram1_run0 := by decide +kernel

private theorem box30388_1_gram1_run : box30388_1_gram0_left.bind (run row30388Orientation.signs 1 0xa762) = box30388_1_gram1_run0 :=
  box30388_1_gram1_run0_eq

def box30388_1_gram1 : Tree 12 := .close 1 0xa762
private theorem box30388_1_gram1_checked : box30388_1_gram1.checkToFrom row30388Orientation.signs (fun _ => false) box30388_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30388_1_gram1_run (by decide +kernel)

private def box30388_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_1_gram0_right.bind (run row30388Orientation.signs 16 0x218582a321a3a2438243814331a232a1423132a03240a2104210a27642a321a3))).map Grid.toRows)
private def box30388_1_gram2_run0 : Option (Grid 12) := box30388_1_gram2_run0Rows.map Grid.ofRows
private theorem box30388_1_gram2_run0_eq : (box30388_1_gram0_right.bind (run row30388Orientation.signs 16 0x218582a321a3a2438243814331a232a1423132a03240a2104210a27642a321a3)) = box30388_1_gram2_run0 := by decide +kernel

private theorem box30388_1_gram2_run : box30388_1_gram0_right.bind (run row30388Orientation.signs 16 0x218582a321a3a2438243814331a232a1423132a03240a2104210a27642a321a3) = box30388_1_gram2_run0 :=
  box30388_1_gram2_run0_eq

def box30388_1_gram2 : Tree 12 := .close 16 0x218582a321a3a2438243814331a232a1423132a03240a2104210a27642a321a3
private theorem box30388_1_gram2_checked : box30388_1_gram2.checkToFrom row30388Orientation.signs (fun _ => false) box30388_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box30388_1_gram2_run (by decide +kernel)

def box30388_1_gram0 : Tree 12 := .split 20 0x327070a3a762a21042952195a0434081a2979276a1949184318476b943a943a891a8a793a0839273 2 10 (-153744828457824) box30388_1_gram1 box30388_1_gram2
private theorem box30388_1_gram0_checked : box30388_1_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_1_start = true :=
  Tree.checkToFrom_split_eq box30388_1_gram0_run box30388_1_gram0_left_eq box30388_1_gram0_right_eq box30388_1_gram1_checked box30388_1_gram2_checked

def box30388_1 : CoherenceTree 12 := .box box30388_1_gram0

theorem box30388_1_checked : box30388_1.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box30388_1_gram0)
    box30388_1_start_eq box30388_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
