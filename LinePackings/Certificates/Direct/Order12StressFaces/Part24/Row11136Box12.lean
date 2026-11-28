module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11136_12_start : Option (Grid 12) := box11136_12_startRows.map Grid.ofRows
private theorem box11136_12_start_eq : (some (angleStart row11136Pattern row11136Cuts (209329421742506, 209698857649439))) = box11136_12_start := by decide +kernel

private def box11136_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_start.bind (run row11136Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box11136_12_gram0_run0 : Option (Grid 12) := box11136_12_gram0_run0Rows.map Grid.ofRows
private theorem box11136_12_gram0_run0_eq : (box11136_12_start.bind (run row11136Orientation.signs 1 0x86b9)) = box11136_12_gram0_run0 := by decide +kernel

private theorem box11136_12_gram0_run : box11136_12_start.bind (run row11136Orientation.signs 1 0x86b9) = box11136_12_gram0_run0 :=
  box11136_12_gram0_run0_eq

private def box11136_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram0_run0 0 0 4 7 (-141372396302504) false).map Grid.toRows)
private def box11136_12_gram0_left : Option (Grid 12) := box11136_12_gram0_leftRows.map Grid.ofRows
private theorem box11136_12_gram0_left_eq : splitChild? row11136Orientation.signs box11136_12_gram0_run0 0 0 4 7 (-141372396302504) false = box11136_12_gram0_left := by decide +kernel

private def box11136_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram0_run0 0 0 4 7 (-141372396302504) true).map Grid.toRows)
private def box11136_12_gram0_right : Option (Grid 12) := box11136_12_gram0_rightRows.map Grid.ofRows
private theorem box11136_12_gram0_right_eq : splitChild? row11136Orientation.signs box11136_12_gram0_run0 0 0 4 7 (-141372396302504) true = box11136_12_gram0_right := by decide +kernel

private theorem box11136_12_gram1_run : box11136_12_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_12_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_12_gram0_left

private def box11136_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram0_left 0 0 4 7 (-175535626975972) false).map Grid.toRows)
private def box11136_12_gram1_left : Option (Grid 12) := box11136_12_gram1_leftRows.map Grid.ofRows
private theorem box11136_12_gram1_left_eq : splitChild? row11136Orientation.signs box11136_12_gram0_left 0 0 4 7 (-175535626975972) false = box11136_12_gram1_left := by decide +kernel

private def box11136_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram0_left 0 0 4 7 (-175535626975972) true).map Grid.toRows)
private def box11136_12_gram1_right : Option (Grid 12) := box11136_12_gram1_rightRows.map Grid.ofRows
private theorem box11136_12_gram1_right_eq : splitChild? row11136Orientation.signs box11136_12_gram0_left 0 0 4 7 (-175535626975972) true = box11136_12_gram1_right := by decide +kernel

private def box11136_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram1_left.bind (run row11136Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11136_12_gram2_run0 : Option (Grid 12) := box11136_12_gram2_run0Rows.map Grid.ofRows
private theorem box11136_12_gram2_run0_eq : (box11136_12_gram1_left.bind (run row11136Orientation.signs 1 0x7041)) = box11136_12_gram2_run0 := by decide +kernel

private theorem box11136_12_gram2_run : box11136_12_gram1_left.bind (run row11136Orientation.signs 1 0x7041) = box11136_12_gram2_run0 :=
  box11136_12_gram2_run0_eq

def box11136_12_gram2 : Tree 12 := .close 1 0x7041
private theorem box11136_12_gram2_checked : box11136_12_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_12_gram2_run (by decide +kernel)

private def box11136_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram1_right.bind (run row11136Orientation.signs 8 0x819393a8a964b4a7a697a67491749764))).map Grid.toRows)
private def box11136_12_gram3_run0 : Option (Grid 12) := box11136_12_gram3_run0Rows.map Grid.ofRows
private theorem box11136_12_gram3_run0_eq : (box11136_12_gram1_right.bind (run row11136Orientation.signs 8 0x819393a8a964b4a7a697a67491749764)) = box11136_12_gram3_run0 := by decide +kernel

private theorem box11136_12_gram3_run : box11136_12_gram1_right.bind (run row11136Orientation.signs 8 0x819393a8a964b4a7a697a67491749764) = box11136_12_gram3_run0 :=
  box11136_12_gram3_run0_eq

private def box11136_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram3_run0 0 0 4 7 (-158454011639238) false).map Grid.toRows)
private def box11136_12_gram3_left : Option (Grid 12) := box11136_12_gram3_leftRows.map Grid.ofRows
private theorem box11136_12_gram3_left_eq : splitChild? row11136Orientation.signs box11136_12_gram3_run0 0 0 4 7 (-158454011639238) false = box11136_12_gram3_left := by decide +kernel

private def box11136_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram3_run0 0 0 4 7 (-158454011639238) true).map Grid.toRows)
private def box11136_12_gram3_right : Option (Grid 12) := box11136_12_gram3_rightRows.map Grid.ofRows
private theorem box11136_12_gram3_right_eq : splitChild? row11136Orientation.signs box11136_12_gram3_run0 0 0 4 7 (-158454011639238) true = box11136_12_gram3_right := by decide +kernel

private def box11136_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram3_left.bind (run row11136Orientation.signs 6 0xb398b9a7b374937497644371))).map Grid.toRows)
private def box11136_12_gram4_run0 : Option (Grid 12) := box11136_12_gram4_run0Rows.map Grid.ofRows
private theorem box11136_12_gram4_run0_eq : (box11136_12_gram3_left.bind (run row11136Orientation.signs 6 0xb398b9a7b374937497644371)) = box11136_12_gram4_run0 := by decide +kernel

private theorem box11136_12_gram4_run : box11136_12_gram3_left.bind (run row11136Orientation.signs 6 0xb398b9a7b374937497644371) = box11136_12_gram4_run0 :=
  box11136_12_gram4_run0_eq

def box11136_12_gram4 : Tree 12 := .close 6 0xb398b9a7b374937497644371
private theorem box11136_12_gram4_checked : box11136_12_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11136_12_gram4_run (by decide +kernel)

private def box11136_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram3_right.bind (run row11136Orientation.signs 32 0x321032a8a397a8b682b621b6b1866194b25481939143213086a993b832a8b698b39843b782b642b6b374b964a964b254a254b18386a9b39843b7b9a7b6a7b4a754a7a397a974a67491749764))).map Grid.toRows)
private def box11136_12_gram5_run0 : Option (Grid 12) := box11136_12_gram5_run0Rows.map Grid.ofRows
private theorem box11136_12_gram5_run0_eq : (box11136_12_gram3_right.bind (run row11136Orientation.signs 32 0x321032a8a397a8b682b621b6b1866194b25481939143213086a993b832a8b698b39843b782b642b6b374b964a964b254a254b18386a9b39843b7b9a7b6a7b4a754a7a397a974a67491749764)) = box11136_12_gram5_run0 := by decide +kernel

private def box11136_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram5_run0.bind (run row11136Orientation.signs 6 0x321032a8a397a8b682b621b6))).map Grid.toRows)
private def box11136_12_gram5_run32 : Option (Grid 12) := box11136_12_gram5_run32Rows.map Grid.ofRows
private theorem box11136_12_gram5_run32_eq : (box11136_12_gram5_run0.bind (run row11136Orientation.signs 6 0x321032a8a397a8b682b621b6)) = box11136_12_gram5_run32 := by decide +kernel

private theorem box11136_12_gram5_run : box11136_12_gram3_right.bind (run row11136Orientation.signs 38 0x321032a8a397a8b682b621b6b1866194b25481939143213086a993b832a8b698b39843b782b642b6b374b964a964b254a254b18386a9b39843b7b9a7b6a7b4a754a7a397a974a67491749764) = box11136_12_gram5_run32 :=
  run_from_eq row11136Orientation.signs 32 6 0x321032a8a397a8b682b621b6b1866194b25481939143213086a993b832a8b698b39843b782b642b6b374b964a964b254a254b18386a9b39843b7b9a7b6a7b4a754a7a397a974a67491749764 box11136_12_gram5_run0_eq (box11136_12_gram5_run32_eq)

def box11136_12_gram5 : Tree 12 := .close 38 0x321032a8a397a8b682b621b6b1866194b25481939143213086a993b832a8b698b39843b782b642b6b374b964a964b254a254b18386a9b39843b7b9a7b6a7b4a754a7a397a974a67491749764
private theorem box11136_12_gram5_checked : box11136_12_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box11136_12_gram5_run (by decide +kernel)

def box11136_12_gram3 : Tree 12 := .split 8 0x819393a8a964b4a7a697a67491749764 4 7 (-158454011639238) box11136_12_gram4 box11136_12_gram5
private theorem box11136_12_gram3_checked : box11136_12_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11136_12_gram3_run box11136_12_gram3_left_eq box11136_12_gram3_right_eq box11136_12_gram4_checked box11136_12_gram5_checked

def box11136_12_gram1 : Tree 12 := .split 0 0x0 4 7 (-175535626975972) box11136_12_gram2 box11136_12_gram3
private theorem box11136_12_gram1_checked : box11136_12_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_12_gram1_run box11136_12_gram1_left_eq box11136_12_gram1_right_eq box11136_12_gram2_checked box11136_12_gram3_checked

private def box11136_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram0_right.bind (run row11136Orientation.signs 9 0xa964a675a67465a77465a67454a7746554a7))).map Grid.toRows)
private def box11136_12_gram6_run0 : Option (Grid 12) := box11136_12_gram6_run0Rows.map Grid.ofRows
private theorem box11136_12_gram6_run0_eq : (box11136_12_gram0_right.bind (run row11136Orientation.signs 9 0xa964a675a67465a77465a67454a7746554a7)) = box11136_12_gram6_run0 := by decide +kernel

private theorem box11136_12_gram6_run : box11136_12_gram0_right.bind (run row11136Orientation.signs 9 0xa964a675a67465a77465a67454a7746554a7) = box11136_12_gram6_run0 :=
  box11136_12_gram6_run0_eq

private def box11136_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram6_run0 0 0 4 7 (-112015187086522) false).map Grid.toRows)
private def box11136_12_gram6_left : Option (Grid 12) := box11136_12_gram6_leftRows.map Grid.ofRows
private theorem box11136_12_gram6_left_eq : splitChild? row11136Orientation.signs box11136_12_gram6_run0 0 0 4 7 (-112015187086522) false = box11136_12_gram6_left := by decide +kernel

private def box11136_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_12_gram6_run0 0 0 4 7 (-112015187086522) true).map Grid.toRows)
private def box11136_12_gram6_right : Option (Grid 12) := box11136_12_gram6_rightRows.map Grid.ofRows
private theorem box11136_12_gram6_right_eq : splitChild? row11136Orientation.signs box11136_12_gram6_run0 0 0 4 7 (-112015187086522) true = box11136_12_gram6_right := by decide +kernel

private def box11136_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram6_left.bind (run row11136Orientation.signs 28 0x64b9b698b4a774b6b496b986b96486b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b964b698b9a7b4a7a6749764))).map Grid.toRows)
private def box11136_12_gram7_run0 : Option (Grid 12) := box11136_12_gram7_run0Rows.map Grid.ofRows
private theorem box11136_12_gram7_run0_eq : (box11136_12_gram6_left.bind (run row11136Orientation.signs 28 0x64b9b698b4a774b6b496b986b96486b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b964b698b9a7b4a7a6749764)) = box11136_12_gram7_run0 := by decide +kernel

private theorem box11136_12_gram7_run : box11136_12_gram6_left.bind (run row11136Orientation.signs 28 0x64b9b698b4a774b6b496b986b96486b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b964b698b9a7b4a7a6749764) = box11136_12_gram7_run0 :=
  box11136_12_gram7_run0_eq

def box11136_12_gram7 : Tree 12 := .close 28 0x64b9b698b4a774b6b496b986b96486b9b698b4a774b6b986b96486a9b698a6b7b964a964b698a6b7b964b698b964b698b9a7b4a7a6749764
private theorem box11136_12_gram7_checked : box11136_12_gram7.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box11136_12_gram7_run (by decide +kernel)

private def box11136_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_12_gram6_right.bind (run row11136Orientation.signs 8 0xb476b698b9a797a4a964a675a6746574))).map Grid.toRows)
private def box11136_12_gram8_run0 : Option (Grid 12) := box11136_12_gram8_run0Rows.map Grid.ofRows
private theorem box11136_12_gram8_run0_eq : (box11136_12_gram6_right.bind (run row11136Orientation.signs 8 0xb476b698b9a797a4a964a675a6746574)) = box11136_12_gram8_run0 := by decide +kernel

private theorem box11136_12_gram8_run : box11136_12_gram6_right.bind (run row11136Orientation.signs 8 0xb476b698b9a797a4a964a675a6746574) = box11136_12_gram8_run0 :=
  box11136_12_gram8_run0_eq

def box11136_12_gram8 : Tree 12 := .close 8 0xb476b698b9a797a4a964a675a6746574
private theorem box11136_12_gram8_checked : box11136_12_gram8.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box11136_12_gram8_run (by decide +kernel)

def box11136_12_gram6 : Tree 12 := .split 9 0xa964a675a67465a77465a67454a7746554a7 4 7 (-112015187086522) box11136_12_gram7 box11136_12_gram8
private theorem box11136_12_gram6_checked : box11136_12_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_12_gram6_run box11136_12_gram6_left_eq box11136_12_gram6_right_eq box11136_12_gram7_checked box11136_12_gram8_checked

def box11136_12_gram0 : Tree 12 := .split 1 0x86b9 4 7 (-141372396302504) box11136_12_gram1 box11136_12_gram6
private theorem box11136_12_gram0_checked : box11136_12_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_12_start = true :=
  Tree.checkToFrom_split_eq box11136_12_gram0_run box11136_12_gram0_left_eq box11136_12_gram0_right_eq box11136_12_gram1_checked box11136_12_gram6_checked

def box11136_12 : CoherenceTree 12 := .box box11136_12_gram0

theorem box11136_12_checked : box11136_12.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11136_12_gram0)
    box11136_12_start_eq box11136_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
