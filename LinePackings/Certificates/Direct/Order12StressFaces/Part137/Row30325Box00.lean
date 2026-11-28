module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30325_0_start : Option (Grid 12) := box30325_0_startRows.map Grid.ofRows
private theorem box30325_0_start_eq : (some (angleStart row30325Pattern row30325Cuts (203787883138514, 204157319045446))) = box30325_0_start := by decide +kernel

private def box30325_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_start.bind (run row30325Orientation.signs 7 0xa4913260a19595b1b28591b46582))).map Grid.toRows)
private def box30325_0_gram0_run0 : Option (Grid 12) := box30325_0_gram0_run0Rows.map Grid.ofRows
private theorem box30325_0_gram0_run0_eq : (box30325_0_start.bind (run row30325Orientation.signs 7 0xa4913260a19595b1b28591b46582)) = box30325_0_gram0_run0 := by decide +kernel

private theorem box30325_0_gram0_run : box30325_0_start.bind (run row30325Orientation.signs 7 0xa4913260a19595b1b28591b46582) = box30325_0_gram0_run0 :=
  box30325_0_gram0_run0_eq

private def box30325_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_0_gram0_run0 0 0 6 10 (-108883598559678) false).map Grid.toRows)
private def box30325_0_gram0_left : Option (Grid 12) := box30325_0_gram0_leftRows.map Grid.ofRows
private theorem box30325_0_gram0_left_eq : splitChild? row30325Orientation.signs box30325_0_gram0_run0 0 0 6 10 (-108883598559678) false = box30325_0_gram0_left := by decide +kernel

private def box30325_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_0_gram0_run0 0 0 6 10 (-108883598559678) true).map Grid.toRows)
private def box30325_0_gram0_right : Option (Grid 12) := box30325_0_gram0_rightRows.map Grid.ofRows
private theorem box30325_0_gram0_right_eq : splitChild? row30325Orientation.signs box30325_0_gram0_run0 0 0 6 10 (-108883598559678) true = box30325_0_gram0_right := by decide +kernel

private def box30325_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_gram0_left.bind (run row30325Orientation.signs 26 0xa1969176a1b561b571a5b165716561b4619497a265a2ba62ba52a652a1526152b29121b976a964a972a975a692a672a6a29665a2))).map Grid.toRows)
private def box30325_0_gram1_run0 : Option (Grid 12) := box30325_0_gram1_run0Rows.map Grid.ofRows
private theorem box30325_0_gram1_run0_eq : (box30325_0_gram0_left.bind (run row30325Orientation.signs 26 0xa1969176a1b561b571a5b165716561b4619497a265a2ba62ba52a652a1526152b29121b976a964a972a975a692a672a6a29665a2)) = box30325_0_gram1_run0 := by decide +kernel

private theorem box30325_0_gram1_run : box30325_0_gram0_left.bind (run row30325Orientation.signs 26 0xa1969176a1b561b571a5b165716561b4619497a265a2ba62ba52a652a1526152b29121b976a964a972a975a692a672a6a29665a2) = box30325_0_gram1_run0 :=
  box30325_0_gram1_run0_eq

def box30325_0_gram1 : Tree 12 := .close 26 0xa1969176a1b561b571a5b165716561b4619497a265a2ba62ba52a652a1526152b29121b976a964a972a975a692a672a6a29665a2
private theorem box30325_0_gram1_checked : box30325_0_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_0_gram1_run (by decide +kernel)

private def box30325_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_gram0_right.bind (run row30325Orientation.signs 3 0x615221b992a6))).map Grid.toRows)
private def box30325_0_gram2_run0 : Option (Grid 12) := box30325_0_gram2_run0Rows.map Grid.ofRows
private theorem box30325_0_gram2_run0_eq : (box30325_0_gram0_right.bind (run row30325Orientation.signs 3 0x615221b992a6)) = box30325_0_gram2_run0 := by decide +kernel

private theorem box30325_0_gram2_run : box30325_0_gram0_right.bind (run row30325Orientation.signs 3 0x615221b992a6) = box30325_0_gram2_run0 :=
  box30325_0_gram2_run0_eq

private def box30325_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_0_gram2_run0 0 0 10 11 (111320701832466) false).map Grid.toRows)
private def box30325_0_gram2_left : Option (Grid 12) := box30325_0_gram2_leftRows.map Grid.ofRows
private theorem box30325_0_gram2_left_eq : splitChild? row30325Orientation.signs box30325_0_gram2_run0 0 0 10 11 (111320701832466) false = box30325_0_gram2_left := by decide +kernel

private def box30325_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_0_gram2_run0 0 0 10 11 (111320701832466) true).map Grid.toRows)
private def box30325_0_gram2_right : Option (Grid 12) := box30325_0_gram2_rightRows.map Grid.ofRows
private theorem box30325_0_gram2_right_eq : splitChild? row30325Orientation.signs box30325_0_gram2_run0 0 0 10 11 (111320701832466) true = box30325_0_gram2_right := by decide +kernel

private def box30325_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_gram2_left.bind (run row30325Orientation.signs 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9))).map Grid.toRows)
private def box30325_0_gram3_run0 : Option (Grid 12) := box30325_0_gram3_run0Rows.map Grid.ofRows
private theorem box30325_0_gram3_run0_eq : (box30325_0_gram2_left.bind (run row30325Orientation.signs 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9)) = box30325_0_gram3_run0 := by decide +kernel

private theorem box30325_0_gram3_run : box30325_0_gram2_left.bind (run row30325Orientation.signs 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9) = box30325_0_gram3_run0 :=
  box30325_0_gram3_run0_eq

def box30325_0_gram3 : Tree 12 := .close 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9
private theorem box30325_0_gram3_checked : box30325_0_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30325_0_gram3_run (by decide +kernel)

private def box30325_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_0_gram4_run0 : Option (Grid 12) := box30325_0_gram4_run0Rows.map Grid.ofRows
private theorem box30325_0_gram4_run0_eq : (box30325_0_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_0_gram4_run0 := by decide +kernel

private theorem box30325_0_gram4_run : box30325_0_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_0_gram4_run0 :=
  box30325_0_gram4_run0_eq

private def box30325_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_0_gram4_run0 0 0 6 10 (-61246738316794) false).map Grid.toRows)
private def box30325_0_gram4_left : Option (Grid 12) := box30325_0_gram4_leftRows.map Grid.ofRows
private theorem box30325_0_gram4_left_eq : splitChild? row30325Orientation.signs box30325_0_gram4_run0 0 0 6 10 (-61246738316794) false = box30325_0_gram4_left := by decide +kernel

private def box30325_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_0_gram4_run0 0 0 6 10 (-61246738316794) true).map Grid.toRows)
private def box30325_0_gram4_right : Option (Grid 12) := box30325_0_gram4_rightRows.map Grid.ofRows
private theorem box30325_0_gram4_right_eq : splitChild? row30325Orientation.signs box30325_0_gram4_run0 0 0 6 10 (-61246738316794) true = box30325_0_gram4_right := by decide +kernel

private def box30325_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_gram4_left.bind (run row30325Orientation.signs 21 0x213031b921b932a8a3b793a6a8969376a2b59862b291b361312021b961a997a6b2a692a6a376ba62a862))).map Grid.toRows)
private def box30325_0_gram5_run0 : Option (Grid 12) := box30325_0_gram5_run0Rows.map Grid.ofRows
private theorem box30325_0_gram5_run0_eq : (box30325_0_gram4_left.bind (run row30325Orientation.signs 21 0x213031b921b932a8a3b793a6a8969376a2b59862b291b361312021b961a997a6b2a692a6a376ba62a862)) = box30325_0_gram5_run0 := by decide +kernel

private theorem box30325_0_gram5_run : box30325_0_gram4_left.bind (run row30325Orientation.signs 21 0x213031b921b932a8a3b793a6a8969376a2b59862b291b361312021b961a997a6b2a692a6a376ba62a862) = box30325_0_gram5_run0 :=
  box30325_0_gram5_run0_eq

def box30325_0_gram5 : Tree 12 := .close 21 0x213031b921b932a8a3b793a6a8969376a2b59862b291b361312021b961a997a6b2a692a6a376ba62a862
private theorem box30325_0_gram5_checked : box30325_0_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30325_0_gram5_run (by decide +kernel)

private def box30325_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_0_gram4_right.bind (run row30325Orientation.signs 6 0xa39693b1312093a632a6a376))).map Grid.toRows)
private def box30325_0_gram6_run0 : Option (Grid 12) := box30325_0_gram6_run0Rows.map Grid.ofRows
private theorem box30325_0_gram6_run0_eq : (box30325_0_gram4_right.bind (run row30325Orientation.signs 6 0xa39693b1312093a632a6a376)) = box30325_0_gram6_run0 := by decide +kernel

private theorem box30325_0_gram6_run : box30325_0_gram4_right.bind (run row30325Orientation.signs 6 0xa39693b1312093a632a6a376) = box30325_0_gram6_run0 :=
  box30325_0_gram6_run0_eq

def box30325_0_gram6 : Tree 12 := .close 6 0xa39693b1312093a632a6a376
private theorem box30325_0_gram6_checked : box30325_0_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30325_0_gram6_run (by decide +kernel)

def box30325_0_gram4 : Tree 12 := .split 1 0xb3a7 6 10 (-61246738316794) box30325_0_gram5 box30325_0_gram6
private theorem box30325_0_gram4_checked : box30325_0_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_0_gram4_run box30325_0_gram4_left_eq box30325_0_gram4_right_eq box30325_0_gram5_checked box30325_0_gram6_checked

def box30325_0_gram2 : Tree 12 := .split 3 0x615221b992a6 10 11 (111320701832466) box30325_0_gram3 box30325_0_gram4
private theorem box30325_0_gram2_checked : box30325_0_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_0_gram2_run box30325_0_gram2_left_eq box30325_0_gram2_right_eq box30325_0_gram3_checked box30325_0_gram4_checked

def box30325_0_gram0 : Tree 12 := .split 7 0xa4913260a19595b1b28591b46582 6 10 (-108883598559678) box30325_0_gram1 box30325_0_gram2
private theorem box30325_0_gram0_checked : box30325_0_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_0_start = true :=
  Tree.checkToFrom_split_eq box30325_0_gram0_run box30325_0_gram0_left_eq box30325_0_gram0_right_eq box30325_0_gram1_checked box30325_0_gram2_checked

def box30325_0 : CoherenceTree 12 := .box box30325_0_gram0

theorem box30325_0_checked : box30325_0.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30325_0_gram0)
    box30325_0_start_eq box30325_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
