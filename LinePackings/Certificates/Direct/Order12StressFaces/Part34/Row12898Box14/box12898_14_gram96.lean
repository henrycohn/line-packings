module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_14_gram96_run : box12898_14_gram42_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram42_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram42_right

private def box12898_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram42_right 0 0 6 7 (50675513028119) false).map Grid.toRows)
private def box12898_14_gram96_left : Option (Grid 12) := box12898_14_gram96_leftRows.map Grid.ofRows
private theorem box12898_14_gram96_left_eq : splitChild? row12898Orientation.signs box12898_14_gram42_right 0 0 6 7 (50675513028119) false = box12898_14_gram96_left := by decide +kernel

private def box12898_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram42_right 0 0 6 7 (50675513028119) true).map Grid.toRows)
private def box12898_14_gram96_right : Option (Grid 12) := box12898_14_gram96_rightRows.map Grid.ofRows
private theorem box12898_14_gram96_right_eq : splitChild? row12898Orientation.signs box12898_14_gram42_right 0 0 6 7 (50675513028119) true = box12898_14_gram96_right := by decide +kernel

private def box12898_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram96_left.bind (run row12898Orientation.signs 22 0x64a8649884966498849664a8649884966498849664a8649884966498849664a86498849664a861a79786a876))).map Grid.toRows)
private def box12898_14_gram97_run0 : Option (Grid 12) := box12898_14_gram97_run0Rows.map Grid.ofRows
private theorem box12898_14_gram97_run0_eq : (box12898_14_gram96_left.bind (run row12898Orientation.signs 22 0x64a8649884966498849664a8649884966498849664a8649884966498849664a86498849664a861a79786a876)) = box12898_14_gram97_run0 := by decide +kernel

private theorem box12898_14_gram97_run : box12898_14_gram96_left.bind (run row12898Orientation.signs 22 0x64a8649884966498849664a8649884966498849664a8649884966498849664a86498849664a861a79786a876) = box12898_14_gram97_run0 :=
  box12898_14_gram97_run0_eq

private def box12898_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram97_run0 0 0 7 8 (180648980505358) false).map Grid.toRows)
private def box12898_14_gram97_left : Option (Grid 12) := box12898_14_gram97_leftRows.map Grid.ofRows
private theorem box12898_14_gram97_left_eq : splitChild? row12898Orientation.signs box12898_14_gram97_run0 0 0 7 8 (180648980505358) false = box12898_14_gram97_left := by decide +kernel

private def box12898_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram97_run0 0 0 7 8 (180648980505358) true).map Grid.toRows)
private def box12898_14_gram97_right : Option (Grid 12) := box12898_14_gram97_rightRows.map Grid.ofRows
private theorem box12898_14_gram97_right_eq : splitChild? row12898Orientation.signs box12898_14_gram97_run0 0 0 7 8 (180648980505358) true = box12898_14_gram97_right := by decide +kernel

private def box12898_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram97_left.bind (run row12898Orientation.signs 24 0x64a86498849664a86498849664a8649884969783649893b684969184b683a26363b864a86498a3b7ba87b687b3878496))).map Grid.toRows)
private def box12898_14_gram98_run0 : Option (Grid 12) := box12898_14_gram98_run0Rows.map Grid.ofRows
private theorem box12898_14_gram98_run0_eq : (box12898_14_gram97_left.bind (run row12898Orientation.signs 24 0x64a86498849664a86498849664a8649884969783649893b684969184b683a26363b864a86498a3b7ba87b687b3878496)) = box12898_14_gram98_run0 := by decide +kernel

private theorem box12898_14_gram98_run : box12898_14_gram97_left.bind (run row12898Orientation.signs 24 0x64a86498849664a86498849664a8649884969783649893b684969184b683a26363b864a86498a3b7ba87b687b3878496) = box12898_14_gram98_run0 :=
  box12898_14_gram98_run0_eq

private def box12898_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram98_run0 0 0 6 7 (39726937643414) false).map Grid.toRows)
private def box12898_14_gram98_left : Option (Grid 12) := box12898_14_gram98_leftRows.map Grid.ofRows
private theorem box12898_14_gram98_left_eq : splitChild? row12898Orientation.signs box12898_14_gram98_run0 0 0 6 7 (39726937643414) false = box12898_14_gram98_left := by decide +kernel

private def box12898_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram98_run0 0 0 6 7 (39726937643414) true).map Grid.toRows)
private def box12898_14_gram98_right : Option (Grid 12) := box12898_14_gram98_rightRows.map Grid.ofRows
private theorem box12898_14_gram98_right_eq : splitChild? row12898Orientation.signs box12898_14_gram98_run0 0 0 6 7 (39726937643414) true = box12898_14_gram98_right := by decide +kernel

private def box12898_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram98_left.bind (run row12898Orientation.signs 25 0x3120217661947263321072b964a8649821a68496a2769176a2946194978372b964a842a861a772a6a986a876937691766194))).map Grid.toRows)
private def box12898_14_gram99_run0 : Option (Grid 12) := box12898_14_gram99_run0Rows.map Grid.ofRows
private theorem box12898_14_gram99_run0_eq : (box12898_14_gram98_left.bind (run row12898Orientation.signs 25 0x3120217661947263321072b964a8649821a68496a2769176a2946194978372b964a842a861a772a6a986a876937691766194)) = box12898_14_gram99_run0 := by decide +kernel

private theorem box12898_14_gram99_run : box12898_14_gram98_left.bind (run row12898Orientation.signs 25 0x3120217661947263321072b964a8649821a68496a2769176a2946194978372b964a842a861a772a6a986a876937691766194) = box12898_14_gram99_run0 :=
  box12898_14_gram99_run0_eq

def box12898_14_gram99 : Tree 12 := .close 25 0x3120217661947263321072b964a8649821a68496a2769176a2946194978372b964a842a861a772a6a986a876937691766194
private theorem box12898_14_gram99_checked : box12898_14_gram99.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram99_run (by decide +kernel)

private def box12898_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram98_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram100_run0 : Option (Grid 12) := box12898_14_gram100_run0Rows.map Grid.ofRows
private theorem box12898_14_gram100_run0_eq : (box12898_14_gram98_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram100_run0 := by decide +kernel

private theorem box12898_14_gram100_run : box12898_14_gram98_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram100_run0 :=
  box12898_14_gram100_run0_eq

def box12898_14_gram100 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram100_checked : box12898_14_gram100.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram100_run (by decide +kernel)

def box12898_14_gram98 : Tree 12 := .split 24 0x64a86498849664a86498849664a8649884969783649893b684969184b683a26363b864a86498a3b7ba87b687b3878496 6 7 (39726937643414) box12898_14_gram99 box12898_14_gram100
private theorem box12898_14_gram98_checked : box12898_14_gram98.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram97_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram98_run box12898_14_gram98_left_eq box12898_14_gram98_right_eq box12898_14_gram99_checked box12898_14_gram100_checked

private def box12898_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram97_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram101_run0 : Option (Grid 12) := box12898_14_gram101_run0Rows.map Grid.ofRows
private theorem box12898_14_gram101_run0_eq : (box12898_14_gram97_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram101_run0 := by decide +kernel

private theorem box12898_14_gram101_run : box12898_14_gram97_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram101_run0 :=
  box12898_14_gram101_run0_eq

def box12898_14_gram101 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram101_checked : box12898_14_gram101.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram101_run (by decide +kernel)

def box12898_14_gram97 : Tree 12 := .split 22 0x64a8649884966498849664a8649884966498849664a8649884966498849664a86498849664a861a79786a876 7 8 (180648980505358) box12898_14_gram98 box12898_14_gram101
private theorem box12898_14_gram97_checked : box12898_14_gram97.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram97_run box12898_14_gram97_left_eq box12898_14_gram97_right_eq box12898_14_gram98_checked box12898_14_gram101_checked

private def box12898_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram96_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram102_run0 : Option (Grid 12) := box12898_14_gram102_run0Rows.map Grid.ofRows
private theorem box12898_14_gram102_run0_eq : (box12898_14_gram96_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram102_run0 := by decide +kernel

private theorem box12898_14_gram102_run : box12898_14_gram96_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram102_run0 :=
  box12898_14_gram102_run0_eq

def box12898_14_gram102 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram102_checked : box12898_14_gram102.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram102_run (by decide +kernel)

def box12898_14_gram96 : Tree 12 := .split 0 0x0 6 7 (50675513028119) box12898_14_gram97 box12898_14_gram102
theorem box12898_14_gram96_checked : box12898_14_gram96.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram96_run box12898_14_gram96_left_eq box12898_14_gram96_right_eq box12898_14_gram97_checked box12898_14_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
