module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_10_gram85_run0 : Option (Grid 12) := box30129_10_gram85_run0Rows.map Grid.ofRows
private theorem box30129_10_gram85_run0_eq : (box30129_10_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_10_gram85_run0 := by decide +kernel

private theorem box30129_10_gram85_run : box30129_10_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_10_gram85_run0 :=
  box30129_10_gram85_run0_eq

private def box30129_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram85_run0 0 0 2 8 (-136429311912781) false).map Grid.toRows)
private def box30129_10_gram85_left : Option (Grid 12) := box30129_10_gram85_leftRows.map Grid.ofRows
private theorem box30129_10_gram85_left_eq : splitChild? row30129Orientation.signs box30129_10_gram85_run0 0 0 2 8 (-136429311912781) false = box30129_10_gram85_left := by decide +kernel

private def box30129_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram85_run0 0 0 2 8 (-136429311912781) true).map Grid.toRows)
private def box30129_10_gram85_right : Option (Grid 12) := box30129_10_gram85_rightRows.map Grid.ofRows
private theorem box30129_10_gram85_right_eq : splitChild? row30129Orientation.signs box30129_10_gram85_run0 0 0 2 8 (-136429311912781) true = box30129_10_gram85_right := by decide +kernel

private theorem box30129_10_gram86_run : box30129_10_gram85_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram85_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram85_left

private def box30129_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram85_left 0 0 5 8 (-84802342849890) false).map Grid.toRows)
private def box30129_10_gram86_left : Option (Grid 12) := box30129_10_gram86_leftRows.map Grid.ofRows
private theorem box30129_10_gram86_left_eq : splitChild? row30129Orientation.signs box30129_10_gram85_left 0 0 5 8 (-84802342849890) false = box30129_10_gram86_left := by decide +kernel

private def box30129_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram85_left 0 0 5 8 (-84802342849890) true).map Grid.toRows)
private def box30129_10_gram86_right : Option (Grid 12) := box30129_10_gram86_rightRows.map Grid.ofRows
private theorem box30129_10_gram86_right_eq : splitChild? row30129Orientation.signs box30129_10_gram85_left 0 0 5 8 (-84802342849890) true = box30129_10_gram86_right := by decide +kernel

private def box30129_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram86_left.bind (run row30129Orientation.signs 14 0x64b854b8b594865254b8b594859454b87598729898b485b454b8b485))).map Grid.toRows)
private def box30129_10_gram87_run0 : Option (Grid 12) := box30129_10_gram87_run0Rows.map Grid.ofRows
private theorem box30129_10_gram87_run0_eq : (box30129_10_gram86_left.bind (run row30129Orientation.signs 14 0x64b854b8b594865254b8b594859454b87598729898b485b454b8b485)) = box30129_10_gram87_run0 := by decide +kernel

private theorem box30129_10_gram87_run : box30129_10_gram86_left.bind (run row30129Orientation.signs 14 0x64b854b8b594865254b8b594859454b87598729898b485b454b8b485) = box30129_10_gram87_run0 :=
  box30129_10_gram87_run0_eq

private def box30129_10_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram87_run0 0 0 2 8 (-172140495013778) false).map Grid.toRows)
private def box30129_10_gram87_left : Option (Grid 12) := box30129_10_gram87_leftRows.map Grid.ofRows
private theorem box30129_10_gram87_left_eq : splitChild? row30129Orientation.signs box30129_10_gram87_run0 0 0 2 8 (-172140495013778) false = box30129_10_gram87_left := by decide +kernel

private def box30129_10_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram87_run0 0 0 2 8 (-172140495013778) true).map Grid.toRows)
private def box30129_10_gram87_right : Option (Grid 12) := box30129_10_gram87_rightRows.map Grid.ofRows
private theorem box30129_10_gram87_right_eq : splitChild? row30129Orientation.signs box30129_10_gram87_run0 0 0 2 8 (-172140495013778) true = box30129_10_gram87_right := by decide +kernel

private def box30129_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram87_left.bind (run row30129Orientation.signs 22 0x86b5b594b19491546582865254b886b5b5946582865254b8b5946582865254b8918561b4b5948594b1949154))).map Grid.toRows)
private def box30129_10_gram88_run0 : Option (Grid 12) := box30129_10_gram88_run0Rows.map Grid.ofRows
private theorem box30129_10_gram88_run0_eq : (box30129_10_gram87_left.bind (run row30129Orientation.signs 22 0x86b5b594b19491546582865254b886b5b5946582865254b8b5946582865254b8918561b4b5948594b1949154)) = box30129_10_gram88_run0 := by decide +kernel

private theorem box30129_10_gram88_run : box30129_10_gram87_left.bind (run row30129Orientation.signs 22 0x86b5b594b19491546582865254b886b5b5946582865254b8b5946582865254b8918561b4b5948594b1949154) = box30129_10_gram88_run0 :=
  box30129_10_gram88_run0_eq

private def box30129_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram88_run0 0 0 2 8 (-189996086564276) false).map Grid.toRows)
private def box30129_10_gram88_left : Option (Grid 12) := box30129_10_gram88_leftRows.map Grid.ofRows
private theorem box30129_10_gram88_left_eq : splitChild? row30129Orientation.signs box30129_10_gram88_run0 0 0 2 8 (-189996086564276) false = box30129_10_gram88_left := by decide +kernel

private def box30129_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram88_run0 0 0 2 8 (-189996086564276) true).map Grid.toRows)
private def box30129_10_gram88_right : Option (Grid 12) := box30129_10_gram88_rightRows.map Grid.ofRows
private theorem box30129_10_gram88_right_eq : splitChild? row30129Orientation.signs box30129_10_gram88_run0 0 0 2 8 (-189996086564276) true = box30129_10_gram88_right := by decide +kernel

private def box30129_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram88_left.bind (run row30129Orientation.signs 4 0x8054856286b56582))).map Grid.toRows)
private def box30129_10_gram89_run0 : Option (Grid 12) := box30129_10_gram89_run0Rows.map Grid.ofRows
private theorem box30129_10_gram89_run0_eq : (box30129_10_gram88_left.bind (run row30129Orientation.signs 4 0x8054856286b56582)) = box30129_10_gram89_run0 := by decide +kernel

private theorem box30129_10_gram89_run : box30129_10_gram88_left.bind (run row30129Orientation.signs 4 0x8054856286b56582) = box30129_10_gram89_run0 :=
  box30129_10_gram89_run0_eq

def box30129_10_gram89 : Tree 12 := .close 4 0x8054856286b56582
private theorem box30129_10_gram89_checked : box30129_10_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram89_run (by decide +kernel)

private def box30129_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram88_right.bind (run row30129Orientation.signs 15 0x21b5b265b16521656194658465828652615296b864b886b5648565828652))).map Grid.toRows)
private def box30129_10_gram90_run0 : Option (Grid 12) := box30129_10_gram90_run0Rows.map Grid.ofRows
private theorem box30129_10_gram90_run0_eq : (box30129_10_gram88_right.bind (run row30129Orientation.signs 15 0x21b5b265b16521656194658465828652615296b864b886b5648565828652)) = box30129_10_gram90_run0 := by decide +kernel

private theorem box30129_10_gram90_run : box30129_10_gram88_right.bind (run row30129Orientation.signs 15 0x21b5b265b16521656194658465828652615296b864b886b5648565828652) = box30129_10_gram90_run0 :=
  box30129_10_gram90_run0_eq

def box30129_10_gram90 : Tree 12 := .close 15 0x21b5b265b16521656194658465828652615296b864b886b5648565828652
private theorem box30129_10_gram90_checked : box30129_10_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram90_run (by decide +kernel)

def box30129_10_gram88 : Tree 12 := .split 22 0x86b5b594b19491546582865254b886b5b5946582865254b8b5946582865254b8918561b4b5948594b1949154 2 8 (-189996086564276) box30129_10_gram89 box30129_10_gram90
private theorem box30129_10_gram88_checked : box30129_10_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram87_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram88_run box30129_10_gram88_left_eq box30129_10_gram88_right_eq box30129_10_gram89_checked box30129_10_gram90_checked

private def box30129_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram87_right.bind (run row30129Orientation.signs 32 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b821b886b561b4b594b2946582425154b842b821b886b564b581b5b594b294b19465828652425154b842b8219886b581b5b2859185b265b5948594b19491546582))).map Grid.toRows)
private def box30129_10_gram91_run0 : Option (Grid 12) := box30129_10_gram91_run0Rows.map Grid.ofRows
private theorem box30129_10_gram91_run0_eq : (box30129_10_gram87_right.bind (run row30129Orientation.signs 32 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b821b886b561b4b594b2946582425154b842b821b886b564b581b5b594b294b19465828652425154b842b8219886b581b5b2859185b265b5948594b19491546582)) = box30129_10_gram91_run0 := by decide +kernel

private def box30129_10_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram91_run0.bind (run row30129Orientation.signs 31 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b8))).map Grid.toRows)
private def box30129_10_gram91_run32 : Option (Grid 12) := box30129_10_gram91_run32Rows.map Grid.ofRows
private theorem box30129_10_gram91_run32_eq : (box30129_10_gram91_run0.bind (run row30129Orientation.signs 31 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b8)) = box30129_10_gram91_run32 := by decide +kernel

private theorem box30129_10_gram91_run : box30129_10_gram87_right.bind (run row30129Orientation.signs 63 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b821b886b561b4b594b2946582425154b842b821b886b564b581b5b594b294b19465828652425154b842b8219886b581b5b2859185b265b5948594b19491546582) = box30129_10_gram91_run32 :=
  run_from_eq row30129Orientation.signs 32 31 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b821b886b561b4b594b2946582425154b842b821b886b564b581b5b594b294b19465828652425154b842b8219886b581b5b2859185b265b5948594b19491546582 box30129_10_gram91_run0_eq (box30129_10_gram91_run32_eq)

private def box30129_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram91_run32 0 0 2 8 (-154284903463280) false).map Grid.toRows)
private def box30129_10_gram91_left : Option (Grid 12) := box30129_10_gram91_leftRows.map Grid.ofRows
private theorem box30129_10_gram91_left_eq : splitChild? row30129Orientation.signs box30129_10_gram91_run32 0 0 2 8 (-154284903463280) false = box30129_10_gram91_left := by decide +kernel

private def box30129_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram91_run32 0 0 2 8 (-154284903463280) true).map Grid.toRows)
private def box30129_10_gram91_right : Option (Grid 12) := box30129_10_gram91_rightRows.map Grid.ofRows
private theorem box30129_10_gram91_right_eq : splitChild? row30129Orientation.signs box30129_10_gram91_run32 0 0 2 8 (-154284903463280) true = box30129_10_gram91_right := by decide +kernel

private def box30129_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram91_left.bind (run row30129Orientation.signs 12 0x864164b861b881b686b561b56485b16586b4658286526451))).map Grid.toRows)
private def box30129_10_gram92_run0 : Option (Grid 12) := box30129_10_gram92_run0Rows.map Grid.ofRows
private theorem box30129_10_gram92_run0_eq : (box30129_10_gram91_left.bind (run row30129Orientation.signs 12 0x864164b861b881b686b561b56485b16586b4658286526451)) = box30129_10_gram92_run0 := by decide +kernel

private theorem box30129_10_gram92_run : box30129_10_gram91_left.bind (run row30129Orientation.signs 12 0x864164b861b881b686b561b56485b16586b4658286526451) = box30129_10_gram92_run0 :=
  box30129_10_gram92_run0_eq

def box30129_10_gram92 : Tree 12 := .close 12 0x864164b861b881b686b561b56485b16586b4658286526451
private theorem box30129_10_gram92_checked : box30129_10_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram91_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram92_run (by decide +kernel)

private def box30129_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram91_right.bind (run row30129Orientation.signs 21 0x7410706340626052764265b1b56150616451502142b821b864b561b572a5a285b265b165b29465826152))).map Grid.toRows)
private def box30129_10_gram93_run0 : Option (Grid 12) := box30129_10_gram93_run0Rows.map Grid.ofRows
private theorem box30129_10_gram93_run0_eq : (box30129_10_gram91_right.bind (run row30129Orientation.signs 21 0x7410706340626052764265b1b56150616451502142b821b864b561b572a5a285b265b165b29465826152)) = box30129_10_gram93_run0 := by decide +kernel

private theorem box30129_10_gram93_run : box30129_10_gram91_right.bind (run row30129Orientation.signs 21 0x7410706340626052764265b1b56150616451502142b821b864b561b572a5a285b265b165b29465826152) = box30129_10_gram93_run0 :=
  box30129_10_gram93_run0_eq

def box30129_10_gram93 : Tree 12 := .close 21 0x7410706340626052764265b1b56150616451502142b821b864b561b572a5a285b265b165b29465826152
private theorem box30129_10_gram93_checked : box30129_10_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram91_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram93_run (by decide +kernel)

def box30129_10_gram91 : Tree 12 := .split 63 0x42b8b2946582615286b5658286b5658286b564b5658286b5658286b5658286b5658286b5658254b886b581b57195b265b594b19491546582425154b861b821b886b561b4b594b2946582425154b842b821b886b564b581b5b594b294b19465828652425154b842b8219886b581b5b2859185b265b5948594b19491546582 2 8 (-154284903463280) box30129_10_gram92 box30129_10_gram93
private theorem box30129_10_gram91_checked : box30129_10_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram87_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram91_run box30129_10_gram91_left_eq box30129_10_gram91_right_eq box30129_10_gram92_checked box30129_10_gram93_checked

def box30129_10_gram87 : Tree 12 := .split 14 0x64b854b8b594865254b8b594859454b87598729898b485b454b8b485 2 8 (-172140495013778) box30129_10_gram88 box30129_10_gram91
private theorem box30129_10_gram87_checked : box30129_10_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram86_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram87_run box30129_10_gram87_left_eq box30129_10_gram87_right_eq box30129_10_gram88_checked box30129_10_gram91_checked

private theorem box30129_10_gram94_run : box30129_10_gram86_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram86_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram86_right

private def box30129_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram86_right 0 0 4 5 (161293030364916) false).map Grid.toRows)
private def box30129_10_gram94_left : Option (Grid 12) := box30129_10_gram94_leftRows.map Grid.ofRows
private theorem box30129_10_gram94_left_eq : splitChild? row30129Orientation.signs box30129_10_gram86_right 0 0 4 5 (161293030364916) false = box30129_10_gram94_left := by decide +kernel

private def box30129_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram86_right 0 0 4 5 (161293030364916) true).map Grid.toRows)
private def box30129_10_gram94_right : Option (Grid 12) := box30129_10_gram94_rightRows.map Grid.ofRows
private theorem box30129_10_gram94_right_eq : splitChild? row30129Orientation.signs box30129_10_gram86_right 0 0 4 5 (161293030364916) true = box30129_10_gram94_right := by decide +kernel

private theorem box30129_10_gram95_run : box30129_10_gram94_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram94_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram94_left

private def box30129_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram94_left 0 0 2 8 (-172140495013778) false).map Grid.toRows)
private def box30129_10_gram95_left : Option (Grid 12) := box30129_10_gram95_leftRows.map Grid.ofRows
private theorem box30129_10_gram95_left_eq : splitChild? row30129Orientation.signs box30129_10_gram94_left 0 0 2 8 (-172140495013778) false = box30129_10_gram95_left := by decide +kernel

private def box30129_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram94_left 0 0 2 8 (-172140495013778) true).map Grid.toRows)
private def box30129_10_gram95_right : Option (Grid 12) := box30129_10_gram95_rightRows.map Grid.ofRows
private theorem box30129_10_gram95_right_eq : splitChild? row30129Orientation.signs box30129_10_gram94_left 0 0 2 8 (-172140495013778) true = box30129_10_gram95_right := by decide +kernel

private def box30129_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram95_left.bind (run row30129Orientation.signs 6 0x865265828652658285628652))).map Grid.toRows)
private def box30129_10_gram96_run0 : Option (Grid 12) := box30129_10_gram96_run0Rows.map Grid.ofRows
private theorem box30129_10_gram96_run0_eq : (box30129_10_gram95_left.bind (run row30129Orientation.signs 6 0x865265828652658285628652)) = box30129_10_gram96_run0 := by decide +kernel

private theorem box30129_10_gram96_run : box30129_10_gram95_left.bind (run row30129Orientation.signs 6 0x865265828652658285628652) = box30129_10_gram96_run0 :=
  box30129_10_gram96_run0_eq

private def box30129_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram96_run0 0 0 4 5 (139177222037487) false).map Grid.toRows)
private def box30129_10_gram96_left : Option (Grid 12) := box30129_10_gram96_leftRows.map Grid.ofRows
private theorem box30129_10_gram96_left_eq : splitChild? row30129Orientation.signs box30129_10_gram96_run0 0 0 4 5 (139177222037487) false = box30129_10_gram96_left := by decide +kernel

private def box30129_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram96_run0 0 0 4 5 (139177222037487) true).map Grid.toRows)
private def box30129_10_gram96_right : Option (Grid 12) := box30129_10_gram96_rightRows.map Grid.ofRows
private theorem box30129_10_gram96_right_eq : splitChild? row30129Orientation.signs box30129_10_gram96_run0 0 0 4 5 (139177222037487) true = box30129_10_gram96_right := by decide +kernel

private theorem box30129_10_gram97_run : box30129_10_gram96_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram96_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram96_left

private def box30129_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram96_left 0 0 5 8 (-65019563286482) false).map Grid.toRows)
private def box30129_10_gram97_left : Option (Grid 12) := box30129_10_gram97_leftRows.map Grid.ofRows
private theorem box30129_10_gram97_left_eq : splitChild? row30129Orientation.signs box30129_10_gram96_left 0 0 5 8 (-65019563286482) false = box30129_10_gram97_left := by decide +kernel

private def box30129_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram96_left 0 0 5 8 (-65019563286482) true).map Grid.toRows)
private def box30129_10_gram97_right : Option (Grid 12) := box30129_10_gram97_rightRows.map Grid.ofRows
private theorem box30129_10_gram97_right_eq : splitChild? row30129Orientation.signs box30129_10_gram96_left 0 0 5 8 (-65019563286482) true = box30129_10_gram97_right := by decide +kernel

private def box30129_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram97_left.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_10_gram98_run0 : Option (Grid 12) := box30129_10_gram98_run0Rows.map Grid.ofRows
private theorem box30129_10_gram98_run0_eq : (box30129_10_gram97_left.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_10_gram98_run0 := by decide +kernel

private theorem box30129_10_gram98_run : box30129_10_gram97_left.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_10_gram98_run0 :=
  box30129_10_gram98_run0_eq

def box30129_10_gram98 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_10_gram98_checked : box30129_10_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram97_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram98_run (by decide +kernel)

private def box30129_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_10_gram99_run0 : Option (Grid 12) := box30129_10_gram99_run0Rows.map Grid.ofRows
private theorem box30129_10_gram99_run0_eq : (box30129_10_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_10_gram99_run0 := by decide +kernel

private theorem box30129_10_gram99_run : box30129_10_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_10_gram99_run0 :=
  box30129_10_gram99_run0_eq

def box30129_10_gram99 : Tree 12 := .close 2 0x856265b8
private theorem box30129_10_gram99_checked : box30129_10_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram97_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram99_run (by decide +kernel)

def box30129_10_gram97 : Tree 12 := .split 0 0x0 5 8 (-65019563286482) box30129_10_gram98 box30129_10_gram99
private theorem box30129_10_gram97_checked : box30129_10_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram97_run box30129_10_gram97_left_eq box30129_10_gram97_right_eq box30129_10_gram98_checked box30129_10_gram99_checked

private theorem box30129_10_gram100_run : box30129_10_gram96_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram96_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram96_right

private def box30129_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram96_right 0 0 5 8 (-65019563286482) false).map Grid.toRows)
private def box30129_10_gram100_left : Option (Grid 12) := box30129_10_gram100_leftRows.map Grid.ofRows
private theorem box30129_10_gram100_left_eq : splitChild? row30129Orientation.signs box30129_10_gram96_right 0 0 5 8 (-65019563286482) false = box30129_10_gram100_left := by decide +kernel

private def box30129_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram96_right 0 0 5 8 (-65019563286482) true).map Grid.toRows)
private def box30129_10_gram100_right : Option (Grid 12) := box30129_10_gram100_rightRows.map Grid.ofRows
private theorem box30129_10_gram100_right_eq : splitChild? row30129Orientation.signs box30129_10_gram96_right 0 0 5 8 (-65019563286482) true = box30129_10_gram100_right := by decide +kernel

private def box30129_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram100_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_10_gram101_run0 : Option (Grid 12) := box30129_10_gram101_run0Rows.map Grid.ofRows
private theorem box30129_10_gram101_run0_eq : (box30129_10_gram100_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_10_gram101_run0 := by decide +kernel

private theorem box30129_10_gram101_run : box30129_10_gram100_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_10_gram101_run0 :=
  box30129_10_gram101_run0_eq

def box30129_10_gram101 : Tree 12 := .close 1 0x8054
private theorem box30129_10_gram101_checked : box30129_10_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram101_run (by decide +kernel)

private def box30129_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_10_gram102_run0 : Option (Grid 12) := box30129_10_gram102_run0Rows.map Grid.ofRows
private theorem box30129_10_gram102_run0_eq : (box30129_10_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_10_gram102_run0 := by decide +kernel

private theorem box30129_10_gram102_run : box30129_10_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_10_gram102_run0 :=
  box30129_10_gram102_run0_eq

def box30129_10_gram102 : Tree 12 := .close 2 0x856265b8
private theorem box30129_10_gram102_checked : box30129_10_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram102_run (by decide +kernel)

def box30129_10_gram100 : Tree 12 := .split 0 0x0 5 8 (-65019563286482) box30129_10_gram101 box30129_10_gram102
private theorem box30129_10_gram100_checked : box30129_10_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram100_run box30129_10_gram100_left_eq box30129_10_gram100_right_eq box30129_10_gram101_checked box30129_10_gram102_checked

def box30129_10_gram96 : Tree 12 := .split 6 0x865265828652658285628652 4 5 (139177222037487) box30129_10_gram97 box30129_10_gram100
private theorem box30129_10_gram96_checked : box30129_10_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram96_run box30129_10_gram96_left_eq box30129_10_gram96_right_eq box30129_10_gram97_checked box30129_10_gram100_checked

private def box30129_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram95_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_10_gram103_run0 : Option (Grid 12) := box30129_10_gram103_run0Rows.map Grid.ofRows
private theorem box30129_10_gram103_run0_eq : (box30129_10_gram95_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_10_gram103_run0 := by decide +kernel

private theorem box30129_10_gram103_run : box30129_10_gram95_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_10_gram103_run0 :=
  box30129_10_gram103_run0_eq

private def box30129_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram103_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram103_left : Option (Grid 12) := box30129_10_gram103_leftRows.map Grid.ofRows
private theorem box30129_10_gram103_left_eq : splitChild? row30129Orientation.signs box30129_10_gram103_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram103_left := by decide +kernel

private def box30129_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram103_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram103_right : Option (Grid 12) := box30129_10_gram103_rightRows.map Grid.ofRows
private theorem box30129_10_gram103_right_eq : splitChild? row30129Orientation.signs box30129_10_gram103_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram103_right := by decide +kernel

private def box30129_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram103_left.bind (run row30129Orientation.signs 14 0x42b886b5b2656582865286b5658286b56582865286b5b485b2856582))).map Grid.toRows)
private def box30129_10_gram104_run0 : Option (Grid 12) := box30129_10_gram104_run0Rows.map Grid.ofRows
private theorem box30129_10_gram104_run0_eq : (box30129_10_gram103_left.bind (run row30129Orientation.signs 14 0x42b886b5b2656582865286b5658286b56582865286b5b485b2856582)) = box30129_10_gram104_run0 := by decide +kernel

private theorem box30129_10_gram104_run : box30129_10_gram103_left.bind (run row30129Orientation.signs 14 0x42b886b5b2656582865286b5658286b56582865286b5b485b2856582) = box30129_10_gram104_run0 :=
  box30129_10_gram104_run0_eq

private def box30129_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram104_run0 0 0 4 5 (139177222037487) false).map Grid.toRows)
private def box30129_10_gram104_left : Option (Grid 12) := box30129_10_gram104_leftRows.map Grid.ofRows
private theorem box30129_10_gram104_left_eq : splitChild? row30129Orientation.signs box30129_10_gram104_run0 0 0 4 5 (139177222037487) false = box30129_10_gram104_left := by decide +kernel

private def box30129_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram104_run0 0 0 4 5 (139177222037487) true).map Grid.toRows)
private def box30129_10_gram104_right : Option (Grid 12) := box30129_10_gram104_rightRows.map Grid.ofRows
private theorem box30129_10_gram104_right_eq : splitChild? row30129Orientation.signs box30129_10_gram104_run0 0 0 4 5 (139177222037487) true = box30129_10_gram104_right := by decide +kernel

private def box30129_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram104_left.bind (run row30129Orientation.signs 24 0x654164506150612060858065406280526052504250414062648560548652405164b865825042425186b5219491546582))).map Grid.toRows)
private def box30129_10_gram105_run0 : Option (Grid 12) := box30129_10_gram105_run0Rows.map Grid.ofRows
private theorem box30129_10_gram105_run0_eq : (box30129_10_gram104_left.bind (run row30129Orientation.signs 24 0x654164506150612060858065406280526052504250414062648560548652405164b865825042425186b5219491546582)) = box30129_10_gram105_run0 := by decide +kernel

private theorem box30129_10_gram105_run : box30129_10_gram104_left.bind (run row30129Orientation.signs 24 0x654164506150612060858065406280526052504250414062648560548652405164b865825042425186b5219491546582) = box30129_10_gram105_run0 :=
  box30129_10_gram105_run0_eq

def box30129_10_gram105 : Tree 12 := .close 24 0x654164506150612060858065406280526052504250414062648560548652405164b865825042425186b5219491546582
private theorem box30129_10_gram105_checked : box30129_10_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram105_run (by decide +kernel)

private def box30129_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram104_right.bind (run row30129Orientation.signs 22 0x654161506120608580658052504250414062425164b886b5b485608521949154658280628652805260525041))).map Grid.toRows)
private def box30129_10_gram106_run0 : Option (Grid 12) := box30129_10_gram106_run0Rows.map Grid.ofRows
private theorem box30129_10_gram106_run0_eq : (box30129_10_gram104_right.bind (run row30129Orientation.signs 22 0x654161506120608580658052504250414062425164b886b5b485608521949154658280628652805260525041)) = box30129_10_gram106_run0 := by decide +kernel

private theorem box30129_10_gram106_run : box30129_10_gram104_right.bind (run row30129Orientation.signs 22 0x654161506120608580658052504250414062425164b886b5b485608521949154658280628652805260525041) = box30129_10_gram106_run0 :=
  box30129_10_gram106_run0_eq

def box30129_10_gram106 : Tree 12 := .close 22 0x654161506120608580658052504250414062425164b886b5b485608521949154658280628652805260525041
private theorem box30129_10_gram106_checked : box30129_10_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram106_run (by decide +kernel)

def box30129_10_gram104 : Tree 12 := .split 14 0x42b886b5b2656582865286b5658286b56582865286b5b485b2856582 4 5 (139177222037487) box30129_10_gram105 box30129_10_gram106
private theorem box30129_10_gram104_checked : box30129_10_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram104_run box30129_10_gram104_left_eq box30129_10_gram104_right_eq box30129_10_gram105_checked box30129_10_gram106_checked

private def box30129_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram103_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_10_gram107_run0 : Option (Grid 12) := box30129_10_gram107_run0Rows.map Grid.ofRows
private theorem box30129_10_gram107_run0_eq : (box30129_10_gram103_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_10_gram107_run0 := by decide +kernel

private theorem box30129_10_gram107_run : box30129_10_gram103_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_10_gram107_run0 :=
  box30129_10_gram107_run0_eq

def box30129_10_gram107 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_10_gram107_checked : box30129_10_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram107_run (by decide +kernel)

def box30129_10_gram103 : Tree 12 := .split 2 0x65828652 5 8 (-54604030857070) box30129_10_gram104 box30129_10_gram107
private theorem box30129_10_gram103_checked : box30129_10_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram103_run box30129_10_gram103_left_eq box30129_10_gram103_right_eq box30129_10_gram104_checked box30129_10_gram107_checked

def box30129_10_gram95 : Tree 12 := .split 0 0x0 2 8 (-172140495013778) box30129_10_gram96 box30129_10_gram103
private theorem box30129_10_gram95_checked : box30129_10_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram95_run box30129_10_gram95_left_eq box30129_10_gram95_right_eq box30129_10_gram96_checked box30129_10_gram103_checked

private theorem box30129_10_gram108_run : box30129_10_gram94_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram94_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram94_right

private def box30129_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram94_right 0 0 2 8 (-172140495013778) false).map Grid.toRows)
private def box30129_10_gram108_left : Option (Grid 12) := box30129_10_gram108_leftRows.map Grid.ofRows
private theorem box30129_10_gram108_left_eq : splitChild? row30129Orientation.signs box30129_10_gram94_right 0 0 2 8 (-172140495013778) false = box30129_10_gram108_left := by decide +kernel

private def box30129_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram94_right 0 0 2 8 (-172140495013778) true).map Grid.toRows)
private def box30129_10_gram108_right : Option (Grid 12) := box30129_10_gram108_rightRows.map Grid.ofRows
private theorem box30129_10_gram108_right_eq : splitChild? row30129Orientation.signs box30129_10_gram94_right 0 0 2 8 (-172140495013778) true = box30129_10_gram108_right := by decide +kernel

private def box30129_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram108_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_10_gram109_run0 : Option (Grid 12) := box30129_10_gram109_run0Rows.map Grid.ofRows
private theorem box30129_10_gram109_run0_eq : (box30129_10_gram108_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_10_gram109_run0 := by decide +kernel

private theorem box30129_10_gram109_run : box30129_10_gram108_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_10_gram109_run0 :=
  box30129_10_gram109_run0_eq

def box30129_10_gram109 : Tree 12 := .close 2 0x80548562
private theorem box30129_10_gram109_checked : box30129_10_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram109_run (by decide +kernel)

private def box30129_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram108_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_10_gram110_run0 : Option (Grid 12) := box30129_10_gram110_run0Rows.map Grid.ofRows
private theorem box30129_10_gram110_run0_eq : (box30129_10_gram108_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_10_gram110_run0 := by decide +kernel

private theorem box30129_10_gram110_run : box30129_10_gram108_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_10_gram110_run0 :=
  box30129_10_gram110_run0_eq

private def box30129_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram110_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram110_left : Option (Grid 12) := box30129_10_gram110_leftRows.map Grid.ofRows
private theorem box30129_10_gram110_left_eq : splitChild? row30129Orientation.signs box30129_10_gram110_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram110_left := by decide +kernel

private def box30129_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram110_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram110_right : Option (Grid 12) := box30129_10_gram110_rightRows.map Grid.ofRows
private theorem box30129_10_gram110_right_eq : splitChild? row30129Orientation.signs box30129_10_gram110_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram110_right := by decide +kernel

private def box30129_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram110_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_10_gram111_run0 : Option (Grid 12) := box30129_10_gram111_run0Rows.map Grid.ofRows
private theorem box30129_10_gram111_run0_eq : (box30129_10_gram110_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_10_gram111_run0 := by decide +kernel

private theorem box30129_10_gram111_run : box30129_10_gram110_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_10_gram111_run0 :=
  box30129_10_gram111_run0_eq

def box30129_10_gram111 : Tree 12 := .close 1 0x8054
private theorem box30129_10_gram111_checked : box30129_10_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram111_run (by decide +kernel)

private def box30129_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram110_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_10_gram112_run0 : Option (Grid 12) := box30129_10_gram112_run0Rows.map Grid.ofRows
private theorem box30129_10_gram112_run0_eq : (box30129_10_gram110_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_10_gram112_run0 := by decide +kernel

private theorem box30129_10_gram112_run : box30129_10_gram110_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_10_gram112_run0 :=
  box30129_10_gram112_run0_eq

def box30129_10_gram112 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_10_gram112_checked : box30129_10_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram112_run (by decide +kernel)

def box30129_10_gram110 : Tree 12 := .split 2 0x65828652 5 8 (-54604030857070) box30129_10_gram111 box30129_10_gram112
private theorem box30129_10_gram110_checked : box30129_10_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram110_run box30129_10_gram110_left_eq box30129_10_gram110_right_eq box30129_10_gram111_checked box30129_10_gram112_checked

def box30129_10_gram108 : Tree 12 := .split 0 0x0 2 8 (-172140495013778) box30129_10_gram109 box30129_10_gram110
private theorem box30129_10_gram108_checked : box30129_10_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram108_run box30129_10_gram108_left_eq box30129_10_gram108_right_eq box30129_10_gram109_checked box30129_10_gram110_checked

def box30129_10_gram94 : Tree 12 := .split 0 0x0 4 5 (161293030364916) box30129_10_gram95 box30129_10_gram108
private theorem box30129_10_gram94_checked : box30129_10_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram94_run box30129_10_gram94_left_eq box30129_10_gram94_right_eq box30129_10_gram95_checked box30129_10_gram108_checked

def box30129_10_gram86 : Tree 12 := .split 0 0x0 5 8 (-84802342849890) box30129_10_gram87 box30129_10_gram94
private theorem box30129_10_gram86_checked : box30129_10_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram86_run box30129_10_gram86_left_eq box30129_10_gram86_right_eq box30129_10_gram87_checked box30129_10_gram94_checked

private theorem box30129_10_gram113_run : box30129_10_gram85_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram85_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram85_right

private def box30129_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram85_right 0 0 5 8 (-84802342849890) false).map Grid.toRows)
private def box30129_10_gram113_left : Option (Grid 12) := box30129_10_gram113_leftRows.map Grid.ofRows
private theorem box30129_10_gram113_left_eq : splitChild? row30129Orientation.signs box30129_10_gram85_right 0 0 5 8 (-84802342849890) false = box30129_10_gram113_left := by decide +kernel

private def box30129_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram85_right 0 0 5 8 (-84802342849890) true).map Grid.toRows)
private def box30129_10_gram113_right : Option (Grid 12) := box30129_10_gram113_rightRows.map Grid.ofRows
private theorem box30129_10_gram113_right_eq : splitChild? row30129Orientation.signs box30129_10_gram85_right 0 0 5 8 (-84802342849890) true = box30129_10_gram113_right := by decide +kernel

private def box30129_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram113_left.bind (run row30129Orientation.signs 17 0x54b8219881b5a2854285b594b194915454b8b594859454b898b485b454b886b5b485))).map Grid.toRows)
private def box30129_10_gram114_run0 : Option (Grid 12) := box30129_10_gram114_run0Rows.map Grid.ofRows
private theorem box30129_10_gram114_run0_eq : (box30129_10_gram113_left.bind (run row30129Orientation.signs 17 0x54b8219881b5a2854285b594b194915454b8b594859454b898b485b454b886b5b485)) = box30129_10_gram114_run0 := by decide +kernel

private theorem box30129_10_gram114_run : box30129_10_gram113_left.bind (run row30129Orientation.signs 17 0x54b8219881b5a2854285b594b194915454b8b594859454b898b485b454b886b5b485) = box30129_10_gram114_run0 :=
  box30129_10_gram114_run0_eq

private def box30129_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram114_run0 0 0 2 8 (-111305809033701) false).map Grid.toRows)
private def box30129_10_gram114_left : Option (Grid 12) := box30129_10_gram114_leftRows.map Grid.ofRows
private theorem box30129_10_gram114_left_eq : splitChild? row30129Orientation.signs box30129_10_gram114_run0 0 0 2 8 (-111305809033701) false = box30129_10_gram114_left := by decide +kernel

private def box30129_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram114_run0 0 0 2 8 (-111305809033701) true).map Grid.toRows)
private def box30129_10_gram114_right : Option (Grid 12) := box30129_10_gram114_rightRows.map Grid.ofRows
private theorem box30129_10_gram114_right_eq : splitChild? row30129Orientation.signs box30129_10_gram114_run0 0 0 2 8 (-111305809033701) true = box30129_10_gram114_right := by decide +kernel

private def box30129_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram114_left.bind (run row30129Orientation.signs 32 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b265826152a64264b5a2b5ba85b265b29486b2a6826582425164b854b842b8a6b5b265b594b294b194915486b26582a45254b842b886b59185b265b594b28465824251))).map Grid.toRows)
private def box30129_10_gram115_run0 : Option (Grid 12) := box30129_10_gram115_run0Rows.map Grid.ofRows
private theorem box30129_10_gram115_run0_eq : (box30129_10_gram114_left.bind (run row30129Orientation.signs 32 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b265826152a64264b5a2b5ba85b265b29486b2a6826582425164b854b842b8a6b5b265b594b294b194915486b26582a45254b842b886b59185b265b594b28465824251)) = box30129_10_gram115_run0 := by decide +kernel

private def box30129_10_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram115_run0.bind (run row30129Orientation.signs 18 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b26582))).map Grid.toRows)
private def box30129_10_gram115_run32 : Option (Grid 12) := box30129_10_gram115_run32Rows.map Grid.ofRows
private theorem box30129_10_gram115_run32_eq : (box30129_10_gram115_run0.bind (run row30129Orientation.signs 18 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b26582)) = box30129_10_gram115_run32 := by decide +kernel

private theorem box30129_10_gram115_run : box30129_10_gram114_left.bind (run row30129Orientation.signs 50 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b265826152a64264b5a2b5ba85b265b29486b2a6826582425164b854b842b8a6b5b265b594b294b194915486b26582a45254b842b886b59185b265b594b28465824251) = box30129_10_gram115_run32 :=
  run_from_eq row30129Orientation.signs 32 18 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b265826152a64264b5a2b5ba85b265b29486b2a6826582425164b854b842b8a6b5b265b594b294b194915486b26582a45254b842b886b59185b265b594b28465824251 box30129_10_gram115_run0_eq (box30129_10_gram115_run32_eq)

def box30129_10_gram115 : Tree 12 := .close 50 0x42b664b5b26565b465b1b561645161b5b165615465826152645161ba61b4b59486b265826152a64264b5a2b5ba85b265b29486b2a6826582425164b854b842b8a6b5b265b594b294b194915486b26582a45254b842b886b59185b265b594b28465824251
private theorem box30129_10_gram115_checked : box30129_10_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram114_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram115_run (by decide +kernel)

private def box30129_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram114_right.bind (run row30129Orientation.signs 32 0x6054607350b265825482b0624062605276426542704250424251405164b854b842b882b5b2a5a28572a4b28486b2b562a4528542504242b8a2b5b2a572a5a285b28482544251))).map Grid.toRows)
private def box30129_10_gram116_run0 : Option (Grid 12) := box30129_10_gram116_run0Rows.map Grid.ofRows
private theorem box30129_10_gram116_run0_eq : (box30129_10_gram114_right.bind (run row30129Orientation.signs 32 0x6054607350b265825482b0624062605276426542704250424251405164b854b842b882b5b2a5a28572a4b28486b2b562a4528542504242b8a2b5b2a572a5a285b28482544251)) = box30129_10_gram116_run0 := by decide +kernel

private def box30129_10_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram116_run0.bind (run row30129Orientation.signs 3 0x6054607350b2))).map Grid.toRows)
private def box30129_10_gram116_run32 : Option (Grid 12) := box30129_10_gram116_run32Rows.map Grid.ofRows
private theorem box30129_10_gram116_run32_eq : (box30129_10_gram116_run0.bind (run row30129Orientation.signs 3 0x6054607350b2)) = box30129_10_gram116_run32 := by decide +kernel

private theorem box30129_10_gram116_run : box30129_10_gram114_right.bind (run row30129Orientation.signs 35 0x6054607350b265825482b0624062605276426542704250424251405164b854b842b882b5b2a5a28572a4b28486b2b562a4528542504242b8a2b5b2a572a5a285b28482544251) = box30129_10_gram116_run32 :=
  run_from_eq row30129Orientation.signs 32 3 0x6054607350b265825482b0624062605276426542704250424251405164b854b842b882b5b2a5a28572a4b28486b2b562a4528542504242b8a2b5b2a572a5a285b28482544251 box30129_10_gram116_run0_eq (box30129_10_gram116_run32_eq)

def box30129_10_gram116 : Tree 12 := .close 35 0x6054607350b265825482b0624062605276426542704250424251405164b854b842b882b5b2a5a28572a4b28486b2b562a4528542504242b8a2b5b2a572a5a285b28482544251
private theorem box30129_10_gram116_checked : box30129_10_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram114_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram116_run (by decide +kernel)

def box30129_10_gram114 : Tree 12 := .split 17 0x54b8219881b5a2854285b594b194915454b8b594859454b898b485b454b886b5b485 2 8 (-111305809033701) box30129_10_gram115 box30129_10_gram116
private theorem box30129_10_gram114_checked : box30129_10_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram113_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram114_run box30129_10_gram114_left_eq box30129_10_gram114_right_eq box30129_10_gram115_checked box30129_10_gram116_checked

private theorem box30129_10_gram117_run : box30129_10_gram113_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram113_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram113_right

private def box30129_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram113_right 0 0 4 5 (161293030364916) false).map Grid.toRows)
private def box30129_10_gram117_left : Option (Grid 12) := box30129_10_gram117_leftRows.map Grid.ofRows
private theorem box30129_10_gram117_left_eq : splitChild? row30129Orientation.signs box30129_10_gram113_right 0 0 4 5 (161293030364916) false = box30129_10_gram117_left := by decide +kernel

private def box30129_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram113_right 0 0 4 5 (161293030364916) true).map Grid.toRows)
private def box30129_10_gram117_right : Option (Grid 12) := box30129_10_gram117_rightRows.map Grid.ofRows
private theorem box30129_10_gram117_right_eq : splitChild? row30129Orientation.signs box30129_10_gram113_right 0 0 4 5 (161293030364916) true = box30129_10_gram117_right := by decide +kernel

private def box30129_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram117_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_10_gram118_run0 : Option (Grid 12) := box30129_10_gram118_run0Rows.map Grid.ofRows
private theorem box30129_10_gram118_run0_eq : (box30129_10_gram117_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_10_gram118_run0 := by decide +kernel

private theorem box30129_10_gram118_run : box30129_10_gram117_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_10_gram118_run0 :=
  box30129_10_gram118_run0_eq

private def box30129_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram118_run0 0 0 2 8 (-100718128811785) false).map Grid.toRows)
private def box30129_10_gram118_left : Option (Grid 12) := box30129_10_gram118_leftRows.map Grid.ofRows
private theorem box30129_10_gram118_left_eq : splitChild? row30129Orientation.signs box30129_10_gram118_run0 0 0 2 8 (-100718128811785) false = box30129_10_gram118_left := by decide +kernel

private def box30129_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram118_run0 0 0 2 8 (-100718128811785) true).map Grid.toRows)
private def box30129_10_gram118_right : Option (Grid 12) := box30129_10_gram118_rightRows.map Grid.ofRows
private theorem box30129_10_gram118_right_eq : splitChild? row30129Orientation.signs box30129_10_gram118_run0 0 0 2 8 (-100718128811785) true = box30129_10_gram118_right := by decide +kernel

private def box30129_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram118_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_10_gram119_run0 : Option (Grid 12) := box30129_10_gram119_run0Rows.map Grid.ofRows
private theorem box30129_10_gram119_run0_eq : (box30129_10_gram118_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652)) = box30129_10_gram119_run0 := by decide +kernel

private theorem box30129_10_gram119_run : box30129_10_gram118_left.bind (run row30129Orientation.signs 11 0x86b5658286b5658286b5658286b5658286b565828652) = box30129_10_gram119_run0 :=
  box30129_10_gram119_run0_eq

private def box30129_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram119_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram119_left : Option (Grid 12) := box30129_10_gram119_leftRows.map Grid.ofRows
private theorem box30129_10_gram119_left_eq : splitChild? row30129Orientation.signs box30129_10_gram119_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram119_left := by decide +kernel

private def box30129_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram119_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram119_right : Option (Grid 12) := box30129_10_gram119_rightRows.map Grid.ofRows
private theorem box30129_10_gram119_right_eq : splitChild? row30129Orientation.signs box30129_10_gram119_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram119_right := by decide +kernel

private def box30129_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram119_left.bind (run row30129Orientation.signs 25 0xb2942194425164b842b886b5b265b29421946582425186b52194658242b886b5b265658286b5658286b521a5b485a2856582))).map Grid.toRows)
private def box30129_10_gram120_run0 : Option (Grid 12) := box30129_10_gram120_run0Rows.map Grid.ofRows
private theorem box30129_10_gram120_run0_eq : (box30129_10_gram119_left.bind (run row30129Orientation.signs 25 0xb2942194425164b842b886b5b265b29421946582425186b52194658242b886b5b265658286b5658286b521a5b485a2856582)) = box30129_10_gram120_run0 := by decide +kernel

private theorem box30129_10_gram120_run : box30129_10_gram119_left.bind (run row30129Orientation.signs 25 0xb2942194425164b842b886b5b265b29421946582425186b52194658242b886b5b265658286b5658286b521a5b485a2856582) = box30129_10_gram120_run0 :=
  box30129_10_gram120_run0_eq

private def box30129_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram120_run0 0 0 4 5 (139177222037487) false).map Grid.toRows)
private def box30129_10_gram120_left : Option (Grid 12) := box30129_10_gram120_leftRows.map Grid.ofRows
private theorem box30129_10_gram120_left_eq : splitChild? row30129Orientation.signs box30129_10_gram120_run0 0 0 4 5 (139177222037487) false = box30129_10_gram120_left := by decide +kernel

private def box30129_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram120_run0 0 0 4 5 (139177222037487) true).map Grid.toRows)
private def box30129_10_gram120_right : Option (Grid 12) := box30129_10_gram120_rightRows.map Grid.ofRows
private theorem box30129_10_gram120_right_eq : splitChild? row30129Orientation.signs box30129_10_gram120_run0 0 0 4 5 (139177222037487) true = box30129_10_gram120_right := by decide +kernel

private def box30129_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram120_left.bind (run row30129Orientation.signs 27 0xb054b062406260524052504250b1b12064b5b265b194b054b482b562b06240626452b05260525042405164b5b2849154658250424251))).map Grid.toRows)
private def box30129_10_gram121_run0 : Option (Grid 12) := box30129_10_gram121_run0Rows.map Grid.ofRows
private theorem box30129_10_gram121_run0_eq : (box30129_10_gram120_left.bind (run row30129Orientation.signs 27 0xb054b062406260524052504250b1b12064b5b265b194b054b482b562b06240626452b05260525042405164b5b2849154658250424251)) = box30129_10_gram121_run0 := by decide +kernel

private theorem box30129_10_gram121_run : box30129_10_gram120_left.bind (run row30129Orientation.signs 27 0xb054b062406260524052504250b1b12064b5b265b194b054b482b562b06240626452b05260525042405164b5b2849154658250424251) = box30129_10_gram121_run0 :=
  box30129_10_gram121_run0_eq

def box30129_10_gram121 : Tree 12 := .close 27 0xb054b062406260524052504250b1b12064b5b265b194b054b482b562b06240626452b05260525042405164b5b2849154658250424251
private theorem box30129_10_gram121_checked : box30129_10_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram121_run (by decide +kernel)

private def box30129_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram120_right.bind (run row30129Orientation.signs 32 0x6451612060b5b065b0546054607340627642704250b164514051612072a5b185b084a25421546054b062806281528052605250424251405164b5b485a485648575a4b294b1949154215450424251))).map Grid.toRows)
private def box30129_10_gram122_run0 : Option (Grid 12) := box30129_10_gram122_run0Rows.map Grid.ofRows
private theorem box30129_10_gram122_run0_eq : (box30129_10_gram120_right.bind (run row30129Orientation.signs 32 0x6451612060b5b065b0546054607340627642704250b164514051612072a5b185b084a25421546054b062806281528052605250424251405164b5b485a485648575a4b294b1949154215450424251)) = box30129_10_gram122_run0 := by decide +kernel

private def box30129_10_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram122_run0.bind (run row30129Orientation.signs 7 0x6451612060b5b065b05460546073))).map Grid.toRows)
private def box30129_10_gram122_run32 : Option (Grid 12) := box30129_10_gram122_run32Rows.map Grid.ofRows
private theorem box30129_10_gram122_run32_eq : (box30129_10_gram122_run0.bind (run row30129Orientation.signs 7 0x6451612060b5b065b05460546073)) = box30129_10_gram122_run32 := by decide +kernel

private theorem box30129_10_gram122_run : box30129_10_gram120_right.bind (run row30129Orientation.signs 39 0x6451612060b5b065b0546054607340627642704250b164514051612072a5b185b084a25421546054b062806281528052605250424251405164b5b485a485648575a4b294b1949154215450424251) = box30129_10_gram122_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0x6451612060b5b065b0546054607340627642704250b164514051612072a5b185b084a25421546054b062806281528052605250424251405164b5b485a485648575a4b294b1949154215450424251 box30129_10_gram122_run0_eq (box30129_10_gram122_run32_eq)

def box30129_10_gram122 : Tree 12 := .close 39 0x6451612060b5b065b0546054607340627642704250b164514051612072a5b185b084a25421546054b062806281528052605250424251405164b5b485a485648575a4b294b1949154215450424251
private theorem box30129_10_gram122_checked : box30129_10_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram122_run (by decide +kernel)

def box30129_10_gram120 : Tree 12 := .split 25 0xb2942194425164b842b886b5b265b29421946582425186b52194658242b886b5b265658286b5658286b521a5b485a2856582 4 5 (139177222037487) box30129_10_gram121 box30129_10_gram122
private theorem box30129_10_gram120_checked : box30129_10_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram120_run box30129_10_gram120_left_eq box30129_10_gram120_right_eq box30129_10_gram121_checked box30129_10_gram122_checked

private def box30129_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram119_right.bind (run row30129Orientation.signs 32 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b28686b5b485218581a421946582856286528152425142b8b28686b5b485a485219465828562865242b8b28686b5b48565828562865286b56582865286b565828652))).map Grid.toRows)
private def box30129_10_gram123_run0 : Option (Grid 12) := box30129_10_gram123_run0Rows.map Grid.ofRows
private theorem box30129_10_gram123_run0_eq : (box30129_10_gram119_right.bind (run row30129Orientation.signs 32 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b28686b5b485218581a421946582856286528152425142b8b28686b5b485a485219465828562865242b8b28686b5b48565828562865286b56582865286b565828652)) = box30129_10_gram123_run0 := by decide +kernel

private def box30129_10_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram123_run0.bind (run row30129Orientation.signs 32 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b286))).map Grid.toRows)
private def box30129_10_gram123_run32 : Option (Grid 12) := box30129_10_gram123_run32Rows.map Grid.ofRows
private theorem box30129_10_gram123_run32_eq : (box30129_10_gram123_run0.bind (run row30129Orientation.signs 32 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b286)) = box30129_10_gram123_run32 := by decide +kernel

private def box30129_10_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram123_run32.bind (run row30129Orientation.signs 9 0x5041508686b5608565828562806240628052))).map Grid.toRows)
private def box30129_10_gram123_run64 : Option (Grid 12) := box30129_10_gram123_run64Rows.map Grid.ofRows
private theorem box30129_10_gram123_run64_eq : (box30129_10_gram123_run32.bind (run row30129Orientation.signs 9 0x5041508686b5608565828562806240628052)) = box30129_10_gram123_run64 := by decide +kernel

private theorem box30129_10_gram123_run : box30129_10_gram119_right.bind (run row30129Orientation.signs 73 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b28686b5b485218581a421946582856286528152425142b8b28686b5b485a485219465828562865242b8b28686b5b48565828562865286b56582865286b565828652) = box30129_10_gram123_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b28686b5b485218581a421946582856286528152425142b8b28686b5b485a485219465828562865242b8b28686b5b48565828562865286b56582865286b565828652 box30129_10_gram123_run0_eq (run_from_eq row30129Orientation.signs 32 9 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b286 box30129_10_gram123_run32_eq (box30129_10_gram123_run64_eq))

def box30129_10_gram123 : Tree 12 := .close 73 0x5041508686b560856582856280624062805260524052504140626052504164b842b8b286b485406286526452425164b842b8b586b28686b5b48560852154658285628062865280525042425142b8b586b28686b5b485218581a421946582856286528152425142b8b28686b5b485a485219465828562865242b8b28686b5b48565828562865286b56582865286b565828652
private theorem box30129_10_gram123_checked : box30129_10_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram119_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram123_run (by decide +kernel)

def box30129_10_gram119 : Tree 12 := .split 11 0x86b5658286b5658286b5658286b5658286b565828652 5 8 (-54604030857070) box30129_10_gram120 box30129_10_gram123
private theorem box30129_10_gram119_checked : box30129_10_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram119_run box30129_10_gram119_left_eq box30129_10_gram119_right_eq box30129_10_gram120_checked box30129_10_gram123_checked

private theorem box30129_10_gram124_run : box30129_10_gram118_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram118_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram118_right

private def box30129_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram118_right 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram124_left : Option (Grid 12) := box30129_10_gram124_leftRows.map Grid.ofRows
private theorem box30129_10_gram124_left_eq : splitChild? row30129Orientation.signs box30129_10_gram118_right 0 0 5 8 (-54604030857070) false = box30129_10_gram124_left := by decide +kernel

private def box30129_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram118_right 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram124_right : Option (Grid 12) := box30129_10_gram124_rightRows.map Grid.ofRows
private theorem box30129_10_gram124_right_eq : splitChild? row30129Orientation.signs box30129_10_gram118_right 0 0 5 8 (-54604030857070) true = box30129_10_gram124_right := by decide +kernel

private def box30129_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram124_left.bind (run row30129Orientation.signs 32 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4b284215486b26582a48242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485a485b285a285b1859854))).map Grid.toRows)
private def box30129_10_gram125_run0 : Option (Grid 12) := box30129_10_gram125_run0Rows.map Grid.ofRows
private theorem box30129_10_gram125_run0_eq : (box30129_10_gram124_left.bind (run row30129Orientation.signs 32 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4b284215486b26582a48242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485a485b285a285b1859854)) = box30129_10_gram125_run0 := by decide +kernel

private def box30129_10_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram125_run0.bind (run row30129Orientation.signs 32 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4))).map Grid.toRows)
private def box30129_10_gram125_run32 : Option (Grid 12) := box30129_10_gram125_run32Rows.map Grid.ofRows
private theorem box30129_10_gram125_run32_eq : (box30129_10_gram125_run0.bind (run row30129Orientation.signs 32 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4)) = box30129_10_gram125_run32 := by decide +kernel

private def box30129_10_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram125_run32.bind (run row30129Orientation.signs 9 0xb541542142b821b5b265b165b184816464b2))).map Grid.toRows)
private def box30129_10_gram125_run64 : Option (Grid 12) := box30129_10_gram125_run64Rows.map Grid.ofRows
private theorem box30129_10_gram125_run64_eq : (box30129_10_gram125_run32.bind (run row30129Orientation.signs 9 0xb541542142b821b5b265b165b184816464b2)) = box30129_10_gram125_run64 := by decide +kernel

private theorem box30129_10_gram125_run : box30129_10_gram124_left.bind (run row30129Orientation.signs 73 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4b284215486b26582a48242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485a485b285a285b1859854) = box30129_10_gram125_run64 :=
  run_from_eq row30129Orientation.signs 32 41 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4b284215486b26582a48242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485a485b285a285b1859854 box30129_10_gram125_run0_eq (run_from_eq row30129Orientation.signs 32 9 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4 box30129_10_gram125_run32_eq (box30129_10_gram125_run64_eq))

def box30129_10_gram125 : Tree 12 := .close 73 0xb541542142b821b5b265b165b184816464b26582b56261528642645161ba42b8b4986198a6b596b564b581b5ba85a685b185b265b284b18486b2a68296826582b562815261529842425164b842b8b26581a4b284215486b26582a48242b8b265b28486b26582b56242512194b28486b2425142b82194b28442512194425121ba42b886b5ba85b485a485b285a285b1859854
private theorem box30129_10_gram125_checked : box30129_10_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram125_run (by decide +kernel)

private def box30129_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram124_right.bind (run row30129Orientation.signs 9 0x42b8b265658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_10_gram126_run0 : Option (Grid 12) := box30129_10_gram126_run0Rows.map Grid.ofRows
private theorem box30129_10_gram126_run0_eq : (box30129_10_gram124_right.bind (run row30129Orientation.signs 9 0x42b8b265658286b5658286b5658286b56582)) = box30129_10_gram126_run0 := by decide +kernel

private theorem box30129_10_gram126_run : box30129_10_gram124_right.bind (run row30129Orientation.signs 9 0x42b8b265658286b5658286b5658286b56582) = box30129_10_gram126_run0 :=
  box30129_10_gram126_run0_eq

private def box30129_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram126_run0 0 0 4 5 (139177222037487) false).map Grid.toRows)
private def box30129_10_gram126_left : Option (Grid 12) := box30129_10_gram126_leftRows.map Grid.ofRows
private theorem box30129_10_gram126_left_eq : splitChild? row30129Orientation.signs box30129_10_gram126_run0 0 0 4 5 (139177222037487) false = box30129_10_gram126_left := by decide +kernel

private def box30129_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram126_run0 0 0 4 5 (139177222037487) true).map Grid.toRows)
private def box30129_10_gram126_right : Option (Grid 12) := box30129_10_gram126_rightRows.map Grid.ofRows
private theorem box30129_10_gram126_right_eq : splitChild? row30129Orientation.signs box30129_10_gram126_run0 0 0 4 5 (139177222037487) true = box30129_10_gram126_right := by decide +kernel

private def box30129_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram126_left.bind (run row30129Orientation.signs 7 0xb842b498b2849842425121944251))).map Grid.toRows)
private def box30129_10_gram127_run0 : Option (Grid 12) := box30129_10_gram127_run0Rows.map Grid.ofRows
private theorem box30129_10_gram127_run0_eq : (box30129_10_gram126_left.bind (run row30129Orientation.signs 7 0xb842b498b2849842425121944251)) = box30129_10_gram127_run0 := by decide +kernel

private theorem box30129_10_gram127_run : box30129_10_gram126_left.bind (run row30129Orientation.signs 7 0xb842b498b2849842425121944251) = box30129_10_gram127_run0 :=
  box30129_10_gram127_run0_eq

def box30129_10_gram127 : Tree 12 := .close 7 0xb842b498b2849842425121944251
private theorem box30129_10_gram127_checked : box30129_10_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram127_run (by decide +kernel)

private def box30129_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram126_right.bind (run row30129Orientation.signs 11 0xb84242b8b498b28498424251b4852194985491544251))).map Grid.toRows)
private def box30129_10_gram128_run0 : Option (Grid 12) := box30129_10_gram128_run0Rows.map Grid.ofRows
private theorem box30129_10_gram128_run0_eq : (box30129_10_gram126_right.bind (run row30129Orientation.signs 11 0xb84242b8b498b28498424251b4852194985491544251)) = box30129_10_gram128_run0 := by decide +kernel

private theorem box30129_10_gram128_run : box30129_10_gram126_right.bind (run row30129Orientation.signs 11 0xb84242b8b498b28498424251b4852194985491544251) = box30129_10_gram128_run0 :=
  box30129_10_gram128_run0_eq

def box30129_10_gram128 : Tree 12 := .close 11 0xb84242b8b498b28498424251b4852194985491544251
private theorem box30129_10_gram128_checked : box30129_10_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram126_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram128_run (by decide +kernel)

def box30129_10_gram126 : Tree 12 := .split 9 0x42b8b265658286b5658286b5658286b56582 4 5 (139177222037487) box30129_10_gram127 box30129_10_gram128
private theorem box30129_10_gram126_checked : box30129_10_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram124_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram126_run box30129_10_gram126_left_eq box30129_10_gram126_right_eq box30129_10_gram127_checked box30129_10_gram128_checked

def box30129_10_gram124 : Tree 12 := .split 0 0x0 5 8 (-54604030857070) box30129_10_gram125 box30129_10_gram126
private theorem box30129_10_gram124_checked : box30129_10_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram124_run box30129_10_gram124_left_eq box30129_10_gram124_right_eq box30129_10_gram125_checked box30129_10_gram126_checked

def box30129_10_gram118 : Tree 12 := .split 2 0xb1949154 2 8 (-100718128811785) box30129_10_gram119 box30129_10_gram124
private theorem box30129_10_gram118_checked : box30129_10_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram117_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram118_run box30129_10_gram118_left_eq box30129_10_gram118_right_eq box30129_10_gram119_checked box30129_10_gram124_checked

private def box30129_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram117_right.bind (run row30129Orientation.signs 12 0x504121504051504140515041b48581a49854a45140515041))).map Grid.toRows)
private def box30129_10_gram129_run0 : Option (Grid 12) := box30129_10_gram129_run0Rows.map Grid.ofRows
private theorem box30129_10_gram129_run0_eq : (box30129_10_gram117_right.bind (run row30129Orientation.signs 12 0x504121504051504140515041b48581a49854a45140515041)) = box30129_10_gram129_run0 := by decide +kernel

private theorem box30129_10_gram129_run : box30129_10_gram117_right.bind (run row30129Orientation.signs 12 0x504121504051504140515041b48581a49854a45140515041) = box30129_10_gram129_run0 :=
  box30129_10_gram129_run0_eq

private def box30129_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram129_run0 0 0 2 8 (-100718128811785) false).map Grid.toRows)
private def box30129_10_gram129_left : Option (Grid 12) := box30129_10_gram129_leftRows.map Grid.ofRows
private theorem box30129_10_gram129_left_eq : splitChild? row30129Orientation.signs box30129_10_gram129_run0 0 0 2 8 (-100718128811785) false = box30129_10_gram129_left := by decide +kernel

private def box30129_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram129_run0 0 0 2 8 (-100718128811785) true).map Grid.toRows)
private def box30129_10_gram129_right : Option (Grid 12) := box30129_10_gram129_rightRows.map Grid.ofRows
private theorem box30129_10_gram129_right_eq : splitChild? row30129Orientation.signs box30129_10_gram129_run0 0 0 2 8 (-100718128811785) true = box30129_10_gram129_right := by decide +kernel

private def box30129_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram129_left.bind (run row30129Orientation.signs 15 0x86b5658286b5658286b5658286b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_10_gram130_run0 : Option (Grid 12) := box30129_10_gram130_run0Rows.map Grid.ofRows
private theorem box30129_10_gram130_run0_eq : (box30129_10_gram129_left.bind (run row30129Orientation.signs 15 0x86b5658286b5658286b5658286b5658286b5658286b5658286b565828652)) = box30129_10_gram130_run0 := by decide +kernel

private theorem box30129_10_gram130_run : box30129_10_gram129_left.bind (run row30129Orientation.signs 15 0x86b5658286b5658286b5658286b5658286b5658286b5658286b565828652) = box30129_10_gram130_run0 :=
  box30129_10_gram130_run0_eq

private def box30129_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram130_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram130_left : Option (Grid 12) := box30129_10_gram130_leftRows.map Grid.ofRows
private theorem box30129_10_gram130_left_eq : splitChild? row30129Orientation.signs box30129_10_gram130_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram130_left := by decide +kernel

private def box30129_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram130_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram130_right : Option (Grid 12) := box30129_10_gram130_rightRows.map Grid.ofRows
private theorem box30129_10_gram130_right_eq : splitChild? row30129Orientation.signs box30129_10_gram130_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram130_right := by decide +kernel

private def box30129_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram130_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_10_gram131_run0 : Option (Grid 12) := box30129_10_gram131_run0Rows.map Grid.ofRows
private theorem box30129_10_gram131_run0_eq : (box30129_10_gram130_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_10_gram131_run0 := by decide +kernel

private theorem box30129_10_gram131_run : box30129_10_gram130_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_10_gram131_run0 :=
  box30129_10_gram131_run0_eq

def box30129_10_gram131 : Tree 12 := .close 1 0x8054
private theorem box30129_10_gram131_checked : box30129_10_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram131_run (by decide +kernel)

private def box30129_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram130_right.bind (run row30129Orientation.signs 32 0x642042104062604240515041428064b842b840b8b28686b56085b084658250828562b062806286524051b28686b5b2856582508285628062865286b5608565828062865286b5658286528052))).map Grid.toRows)
private def box30129_10_gram132_run0 : Option (Grid 12) := box30129_10_gram132_run0Rows.map Grid.ofRows
private theorem box30129_10_gram132_run0_eq : (box30129_10_gram130_right.bind (run row30129Orientation.signs 32 0x642042104062604240515041428064b842b840b8b28686b56085b084658250828562b062806286524051b28686b5b2856582508285628062865286b5608565828062865286b5658286528052)) = box30129_10_gram132_run0 := by decide +kernel

private def box30129_10_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram132_run0.bind (run row30129Orientation.signs 6 0x642042104062604240515041))).map Grid.toRows)
private def box30129_10_gram132_run32 : Option (Grid 12) := box30129_10_gram132_run32Rows.map Grid.ofRows
private theorem box30129_10_gram132_run32_eq : (box30129_10_gram132_run0.bind (run row30129Orientation.signs 6 0x642042104062604240515041)) = box30129_10_gram132_run32 := by decide +kernel

private theorem box30129_10_gram132_run : box30129_10_gram130_right.bind (run row30129Orientation.signs 38 0x642042104062604240515041428064b842b840b8b28686b56085b084658250828562b062806286524051b28686b5b2856582508285628062865286b5608565828062865286b5658286528052) = box30129_10_gram132_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x642042104062604240515041428064b842b840b8b28686b56085b084658250828562b062806286524051b28686b5b2856582508285628062865286b5608565828062865286b5658286528052 box30129_10_gram132_run0_eq (box30129_10_gram132_run32_eq)

def box30129_10_gram132 : Tree 12 := .close 38 0x642042104062604240515041428064b842b840b8b28686b56085b084658250828562b062806286524051b28686b5b2856582508285628062865286b5608565828062865286b5658286528052
private theorem box30129_10_gram132_checked : box30129_10_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram130_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram132_run (by decide +kernel)

def box30129_10_gram130 : Tree 12 := .split 15 0x86b5658286b5658286b5658286b5658286b5658286b5658286b565828652 5 8 (-54604030857070) box30129_10_gram131 box30129_10_gram132
private theorem box30129_10_gram130_checked : box30129_10_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram129_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram130_run box30129_10_gram130_left_eq box30129_10_gram130_right_eq box30129_10_gram131_checked box30129_10_gram132_checked

private theorem box30129_10_gram133_run : box30129_10_gram129_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram129_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram129_right

private def box30129_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram129_right 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram133_left : Option (Grid 12) := box30129_10_gram133_leftRows.map Grid.ofRows
private theorem box30129_10_gram133_left_eq : splitChild? row30129Orientation.signs box30129_10_gram129_right 0 0 5 8 (-54604030857070) false = box30129_10_gram133_left := by decide +kernel

private def box30129_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram129_right 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram133_right : Option (Grid 12) := box30129_10_gram133_rightRows.map Grid.ofRows
private theorem box30129_10_gram133_right_eq : splitChild? row30129Orientation.signs box30129_10_gram129_right 0 0 5 8 (-54604030857070) true = box30129_10_gram133_right := by decide +kernel

private def box30129_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram133_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_10_gram134_run0 : Option (Grid 12) := box30129_10_gram134_run0Rows.map Grid.ofRows
private theorem box30129_10_gram134_run0_eq : (box30129_10_gram133_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_10_gram134_run0 := by decide +kernel

private theorem box30129_10_gram134_run : box30129_10_gram133_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_10_gram134_run0 :=
  box30129_10_gram134_run0_eq

def box30129_10_gram134 : Tree 12 := .close 1 0x8054
private theorem box30129_10_gram134_checked : box30129_10_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram133_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram134_run (by decide +kernel)

private def box30129_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram133_right.bind (run row30129Orientation.signs 12 0x42b886b5b265658286b5658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_10_gram135_run0 : Option (Grid 12) := box30129_10_gram135_run0Rows.map Grid.ofRows
private theorem box30129_10_gram135_run0_eq : (box30129_10_gram133_right.bind (run row30129Orientation.signs 12 0x42b886b5b265658286b5658286b5658286b5b28565828652)) = box30129_10_gram135_run0 := by decide +kernel

private theorem box30129_10_gram135_run : box30129_10_gram133_right.bind (run row30129Orientation.signs 12 0x42b886b5b265658286b5658286b5658286b5b28565828652) = box30129_10_gram135_run0 :=
  box30129_10_gram135_run0_eq

private def box30129_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram135_run0 0 0 4 5 (183408838692345) false).map Grid.toRows)
private def box30129_10_gram135_left : Option (Grid 12) := box30129_10_gram135_leftRows.map Grid.ofRows
private theorem box30129_10_gram135_left_eq : splitChild? row30129Orientation.signs box30129_10_gram135_run0 0 0 4 5 (183408838692345) false = box30129_10_gram135_left := by decide +kernel

private def box30129_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram135_run0 0 0 4 5 (183408838692345) true).map Grid.toRows)
private def box30129_10_gram135_right : Option (Grid 12) := box30129_10_gram135_rightRows.map Grid.ofRows
private theorem box30129_10_gram135_right_eq : splitChild? row30129Orientation.signs box30129_10_gram135_run0 0 0 4 5 (183408838692345) true = box30129_10_gram135_right := by decide +kernel

private def box30129_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram135_left.bind (run row30129Orientation.signs 19 0xb56161b5b165b184615464516198b185815261529842425164b8648521852194915465824251))).map Grid.toRows)
private def box30129_10_gram136_run0 : Option (Grid 12) := box30129_10_gram136_run0Rows.map Grid.ofRows
private theorem box30129_10_gram136_run0_eq : (box30129_10_gram135_left.bind (run row30129Orientation.signs 19 0xb56161b5b165b184615464516198b185815261529842425164b8648521852194915465824251)) = box30129_10_gram136_run0 := by decide +kernel

private theorem box30129_10_gram136_run : box30129_10_gram135_left.bind (run row30129Orientation.signs 19 0xb56161b5b165b184615464516198b185815261529842425164b8648521852194915465824251) = box30129_10_gram136_run0 :=
  box30129_10_gram136_run0_eq

def box30129_10_gram136 : Tree 12 := .close 19 0xb56161b5b165b184615464516198b185815261529842425164b8648521852194915465824251
private theorem box30129_10_gram136_checked : box30129_10_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram136_run (by decide +kernel)

private def box30129_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram135_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_10_gram137_run0 : Option (Grid 12) := box30129_10_gram137_run0Rows.map Grid.ofRows
private theorem box30129_10_gram137_run0_eq : (box30129_10_gram135_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_10_gram137_run0 := by decide +kernel

private theorem box30129_10_gram137_run : box30129_10_gram135_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_10_gram137_run0 :=
  box30129_10_gram137_run0_eq

def box30129_10_gram137 : Tree 12 := .close 1 0x8054
private theorem box30129_10_gram137_checked : box30129_10_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram137_run (by decide +kernel)

def box30129_10_gram135 : Tree 12 := .split 12 0x42b886b5b265658286b5658286b5658286b5b28565828652 4 5 (183408838692345) box30129_10_gram136 box30129_10_gram137
private theorem box30129_10_gram135_checked : box30129_10_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram135_run box30129_10_gram135_left_eq box30129_10_gram135_right_eq box30129_10_gram136_checked box30129_10_gram137_checked

def box30129_10_gram133 : Tree 12 := .split 0 0x0 5 8 (-54604030857070) box30129_10_gram134 box30129_10_gram135
private theorem box30129_10_gram133_checked : box30129_10_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram129_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram133_run box30129_10_gram133_left_eq box30129_10_gram133_right_eq box30129_10_gram134_checked box30129_10_gram135_checked

def box30129_10_gram129 : Tree 12 := .split 12 0x504121504051504140515041b48581a49854a45140515041 2 8 (-100718128811785) box30129_10_gram130 box30129_10_gram133
private theorem box30129_10_gram129_checked : box30129_10_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram117_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram129_run box30129_10_gram129_left_eq box30129_10_gram129_right_eq box30129_10_gram130_checked box30129_10_gram133_checked

def box30129_10_gram117 : Tree 12 := .split 0 0x0 4 5 (161293030364916) box30129_10_gram118 box30129_10_gram129
private theorem box30129_10_gram117_checked : box30129_10_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram113_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram117_run box30129_10_gram117_left_eq box30129_10_gram117_right_eq box30129_10_gram118_checked box30129_10_gram129_checked

def box30129_10_gram113 : Tree 12 := .split 0 0x0 5 8 (-84802342849890) box30129_10_gram114 box30129_10_gram117
private theorem box30129_10_gram113_checked : box30129_10_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram85_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram113_run box30129_10_gram113_left_eq box30129_10_gram113_right_eq box30129_10_gram114_checked box30129_10_gram117_checked

def box30129_10_gram85 : Tree 12 := .split 2 0xb4855041 2 8 (-136429311912781) box30129_10_gram86 box30129_10_gram113
theorem box30129_10_gram85_checked : box30129_10_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram85_run box30129_10_gram85_left_eq box30129_10_gram85_right_eq box30129_10_gram86_checked box30129_10_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
