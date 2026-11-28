module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28423 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28423_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28423Pattern row28423Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box28423_1_start : Option (Grid 12) := box28423_1_startRows.map Grid.ofRows
private theorem box28423_1_start_eq : (some (angleStart row28423Pattern row28423Cuts (205265626766245, 206743370393976))) = box28423_1_start := by decide +kernel

private def box28423_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_1_start.bind (run row28423Orientation.signs 32 0xa9747480709171a4a1b5b198b9a35261219032809276a194a974a65376928291219074802130619842979276a6b5b4a5718486b365b36193b483b063ba538143a043904380437692))).map Grid.toRows)
private def box28423_1_gram0_run0 : Option (Grid 12) := box28423_1_gram0_run0Rows.map Grid.ofRows
private theorem box28423_1_gram0_run0_eq : (box28423_1_start.bind (run row28423Orientation.signs 32 0xa9747480709171a4a1b5b198b9a35261219032809276a194a974a65376928291219074802130619842979276a6b5b4a5718486b365b36193b483b063ba538143a043904380437692)) = box28423_1_gram0_run0 := by decide +kernel

private def box28423_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_1_gram0_run0.bind (run row28423Orientation.signs 4 0xa9747480709171a4))).map Grid.toRows)
private def box28423_1_gram0_run32 : Option (Grid 12) := box28423_1_gram0_run32Rows.map Grid.ofRows
private theorem box28423_1_gram0_run32_eq : (box28423_1_gram0_run0.bind (run row28423Orientation.signs 4 0xa9747480709171a4)) = box28423_1_gram0_run32 := by decide +kernel

private theorem box28423_1_gram0_run : box28423_1_start.bind (run row28423Orientation.signs 36 0xa9747480709171a4a1b5b198b9a35261219032809276a194a974a65376928291219074802130619842979276a6b5b4a5718486b365b36193b483b063ba538143a043904380437692) = box28423_1_gram0_run32 :=
  run_from_eq row28423Orientation.signs 32 4 0xa9747480709171a4a1b5b198b9a35261219032809276a194a974a65376928291219074802130619842979276a6b5b4a5718486b365b36193b483b063ba538143a043904380437692 box28423_1_gram0_run0_eq (box28423_1_gram0_run32_eq)

private def box28423_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_1_gram0_run32 0 0 2 5 (-40997783236354) false).map Grid.toRows)
private def box28423_1_gram0_left : Option (Grid 12) := box28423_1_gram0_leftRows.map Grid.ofRows
private theorem box28423_1_gram0_left_eq : splitChild? row28423Orientation.signs box28423_1_gram0_run32 0 0 2 5 (-40997783236354) false = box28423_1_gram0_left := by decide +kernel

private def box28423_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_1_gram0_run32 0 0 2 5 (-40997783236354) true).map Grid.toRows)
private def box28423_1_gram0_right : Option (Grid 12) := box28423_1_gram0_rightRows.map Grid.ofRows
private theorem box28423_1_gram0_right_eq : splitChild? row28423Orientation.signs box28423_1_gram0_run32 0 0 2 5 (-40997783236354) true = box28423_1_gram0_right := by decide +kernel

private def box28423_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_1_gram0_left.bind (run row28423Orientation.signs 9 0xb098a1b571a4a1947480b198b9a3709171a4))).map Grid.toRows)
private def box28423_1_gram1_run0 : Option (Grid 12) := box28423_1_gram1_run0Rows.map Grid.ofRows
private theorem box28423_1_gram1_run0_eq : (box28423_1_gram0_left.bind (run row28423Orientation.signs 9 0xb098a1b571a4a1947480b198b9a3709171a4)) = box28423_1_gram1_run0 := by decide +kernel

private theorem box28423_1_gram1_run : box28423_1_gram0_left.bind (run row28423Orientation.signs 9 0xb098a1b571a4a1947480b198b9a3709171a4) = box28423_1_gram1_run0 :=
  box28423_1_gram1_run0_eq

private def box28423_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_1_gram1_run0 0 0 1 7 (-49104900963558) false).map Grid.toRows)
private def box28423_1_gram1_left : Option (Grid 12) := box28423_1_gram1_leftRows.map Grid.ofRows
private theorem box28423_1_gram1_left_eq : splitChild? row28423Orientation.signs box28423_1_gram1_run0 0 0 1 7 (-49104900963558) false = box28423_1_gram1_left := by decide +kernel

private def box28423_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28423Orientation.signs box28423_1_gram1_run0 0 0 1 7 (-49104900963558) true).map Grid.toRows)
private def box28423_1_gram1_right : Option (Grid 12) := box28423_1_gram1_rightRows.map Grid.ofRows
private theorem box28423_1_gram1_right_eq : splitChild? row28423Orientation.signs box28423_1_gram1_run0 0 0 1 7 (-49104900963558) true = box28423_1_gram1_right := by decide +kernel

private def box28423_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_1_gram1_left.bind (run row28423Orientation.signs 7 0x97a47480a970a087a0b47091a841))).map Grid.toRows)
private def box28423_1_gram2_run0 : Option (Grid 12) := box28423_1_gram2_run0Rows.map Grid.ofRows
private theorem box28423_1_gram2_run0_eq : (box28423_1_gram1_left.bind (run row28423Orientation.signs 7 0x97a47480a970a087a0b47091a841)) = box28423_1_gram2_run0 := by decide +kernel

private theorem box28423_1_gram2_run : box28423_1_gram1_left.bind (run row28423Orientation.signs 7 0x97a47480a970a087a0b47091a841) = box28423_1_gram2_run0 :=
  box28423_1_gram2_run0_eq

def box28423_1_gram2 : Tree 12 := .close 7 0x97a47480a970a087a0b47091a841
private theorem box28423_1_gram2_checked : box28423_1_gram2.checkToFrom row28423Orientation.signs (fun _ => false) box28423_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box28423_1_gram2_run (by decide +kernel)

private def box28423_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_1_gram1_right.bind (run row28423Orientation.signs 28 0xa094a072a962a6327091928182718290219032802180a6979276a2b3b2637692978192818271829021903280b29692767692928182717190))).map Grid.toRows)
private def box28423_1_gram3_run0 : Option (Grid 12) := box28423_1_gram3_run0Rows.map Grid.ofRows
private theorem box28423_1_gram3_run0_eq : (box28423_1_gram1_right.bind (run row28423Orientation.signs 28 0xa094a072a962a6327091928182718290219032802180a6979276a2b3b2637692978192818271829021903280b29692767692928182717190)) = box28423_1_gram3_run0 := by decide +kernel

private theorem box28423_1_gram3_run : box28423_1_gram1_right.bind (run row28423Orientation.signs 28 0xa094a072a962a6327091928182718290219032802180a6979276a2b3b2637692978192818271829021903280b29692767692928182717190) = box28423_1_gram3_run0 :=
  box28423_1_gram3_run0_eq

def box28423_1_gram3 : Tree 12 := .close 28 0xa094a072a962a6327091928182718290219032802180a6979276a2b3b2637692978192818271829021903280b29692767692928182717190
private theorem box28423_1_gram3_checked : box28423_1_gram3.checkToFrom row28423Orientation.signs (fun _ => false) box28423_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box28423_1_gram3_run (by decide +kernel)

def box28423_1_gram1 : Tree 12 := .split 9 0xb098a1b571a4a1947480b198b9a3709171a4 1 7 (-49104900963558) box28423_1_gram2 box28423_1_gram3
private theorem box28423_1_gram1_checked : box28423_1_gram1.checkToFrom row28423Orientation.signs (fun _ => false) box28423_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box28423_1_gram1_run box28423_1_gram1_left_eq box28423_1_gram1_right_eq box28423_1_gram2_checked box28423_1_gram3_checked

private def box28423_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28423_1_gram0_right.bind (run row28423Orientation.signs 20 0xb0844083806360b2b482b062869182916091b281b251428082302130b498b198b0983265b9a36152))).map Grid.toRows)
private def box28423_1_gram4_run0 : Option (Grid 12) := box28423_1_gram4_run0Rows.map Grid.ofRows
private theorem box28423_1_gram4_run0_eq : (box28423_1_gram0_right.bind (run row28423Orientation.signs 20 0xb0844083806360b2b482b062869182916091b281b251428082302130b498b198b0983265b9a36152)) = box28423_1_gram4_run0 := by decide +kernel

private theorem box28423_1_gram4_run : box28423_1_gram0_right.bind (run row28423Orientation.signs 20 0xb0844083806360b2b482b062869182916091b281b251428082302130b498b198b0983265b9a36152) = box28423_1_gram4_run0 :=
  box28423_1_gram4_run0_eq

def box28423_1_gram4 : Tree 12 := .close 20 0xb0844083806360b2b482b062869182916091b281b251428082302130b498b198b0983265b9a36152
private theorem box28423_1_gram4_checked : box28423_1_gram4.checkToFrom row28423Orientation.signs (fun _ => false) box28423_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box28423_1_gram4_run (by decide +kernel)

def box28423_1_gram0 : Tree 12 := .split 36 0xa9747480709171a4a1b5b198b9a35261219032809276a194a974a65376928291219074802130619842979276a6b5b4a5718486b365b36193b483b063ba538143a043904380437692 2 5 (-40997783236354) box28423_1_gram1 box28423_1_gram4
private theorem box28423_1_gram0_checked : box28423_1_gram0.checkToFrom row28423Orientation.signs (fun _ => false) box28423_1_start = true :=
  Tree.checkToFrom_split_eq box28423_1_gram0_run box28423_1_gram0_left_eq box28423_1_gram0_right_eq box28423_1_gram1_checked box28423_1_gram4_checked

def box28423_1 : CoherenceTree 12 := .box box28423_1_gram0

theorem box28423_1_checked : box28423_1.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28423Pattern) (s := row28423Orientation.signs) (cuts := row28423Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box28423_1_gram0)
    box28423_1_start_eq box28423_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
