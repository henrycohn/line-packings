module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14457 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14457_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14457Pattern row14457Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box14457_13_start : Option (Grid 12) := box14457_13_startRows.map Grid.ofRows
private theorem box14457_13_start_eq : (some (angleStart row14457Pattern row14457Cuts (208590549928640, 208959985835573))) = box14457_13_start := by decide +kernel

private def box14457_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_start.bind (run row14457Orientation.signs 9 0xb0974081b0418490b697b19743814081a071))).map Grid.toRows)
private def box14457_13_gram0_run0 : Option (Grid 12) := box14457_13_gram0_run0Rows.map Grid.ofRows
private theorem box14457_13_gram0_run0_eq : (box14457_13_start.bind (run row14457Orientation.signs 9 0xb0974081b0418490b697b19743814081a071)) = box14457_13_gram0_run0 := by decide +kernel

private theorem box14457_13_gram0_run : box14457_13_start.bind (run row14457Orientation.signs 9 0xb0974081b0418490b697b19743814081a071) = box14457_13_gram0_run0 :=
  box14457_13_gram0_run0_eq

private def box14457_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram0_run0 0 0 4 7 (-105886149914976) false).map Grid.toRows)
private def box14457_13_gram0_left : Option (Grid 12) := box14457_13_gram0_leftRows.map Grid.ofRows
private theorem box14457_13_gram0_left_eq : splitChild? row14457Orientation.signs box14457_13_gram0_run0 0 0 4 7 (-105886149914976) false = box14457_13_gram0_left := by decide +kernel

private def box14457_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram0_run0 0 0 4 7 (-105886149914976) true).map Grid.toRows)
private def box14457_13_gram0_right : Option (Grid 12) := box14457_13_gram0_rightRows.map Grid.ofRows
private theorem box14457_13_gram0_right_eq : splitChild? row14457Orientation.signs box14457_13_gram0_run0 0 0 4 7 (-105886149914976) true = box14457_13_gram0_right := by decide +kernel

private def box14457_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram0_left.bind (run row14457Orientation.signs 1 0x6497))).map Grid.toRows)
private def box14457_13_gram1_run0 : Option (Grid 12) := box14457_13_gram1_run0Rows.map Grid.ofRows
private theorem box14457_13_gram1_run0_eq : (box14457_13_gram0_left.bind (run row14457Orientation.signs 1 0x6497)) = box14457_13_gram1_run0 := by decide +kernel

private theorem box14457_13_gram1_run : box14457_13_gram0_left.bind (run row14457Orientation.signs 1 0x6497) = box14457_13_gram1_run0 :=
  box14457_13_gram1_run0_eq

private def box14457_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram1_run0 0 0 3 4 (86391295050799) false).map Grid.toRows)
private def box14457_13_gram1_left : Option (Grid 12) := box14457_13_gram1_leftRows.map Grid.ofRows
private theorem box14457_13_gram1_left_eq : splitChild? row14457Orientation.signs box14457_13_gram1_run0 0 0 3 4 (86391295050799) false = box14457_13_gram1_left := by decide +kernel

private def box14457_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram1_run0 0 0 3 4 (86391295050799) true).map Grid.toRows)
private def box14457_13_gram1_right : Option (Grid 12) := box14457_13_gram1_rightRows.map Grid.ofRows
private theorem box14457_13_gram1_right_eq : splitChild? row14457Orientation.signs box14457_13_gram1_run0 0 0 3 4 (86391295050799) true = box14457_13_gram1_right := by decide +kernel

private def box14457_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram1_left.bind (run row14457Orientation.signs 10 0x84903260b0979043804343814081819391438043))).map Grid.toRows)
private def box14457_13_gram2_run0 : Option (Grid 12) := box14457_13_gram2_run0Rows.map Grid.ofRows
private theorem box14457_13_gram2_run0_eq : (box14457_13_gram1_left.bind (run row14457Orientation.signs 10 0x84903260b0979043804343814081819391438043)) = box14457_13_gram2_run0 := by decide +kernel

private theorem box14457_13_gram2_run : box14457_13_gram1_left.bind (run row14457Orientation.signs 10 0x84903260b0979043804343814081819391438043) = box14457_13_gram2_run0 :=
  box14457_13_gram2_run0_eq

private def box14457_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram2_run0 0 0 4 7 (-130113484194260) false).map Grid.toRows)
private def box14457_13_gram2_left : Option (Grid 12) := box14457_13_gram2_leftRows.map Grid.ofRows
private theorem box14457_13_gram2_left_eq : splitChild? row14457Orientation.signs box14457_13_gram2_run0 0 0 4 7 (-130113484194260) false = box14457_13_gram2_left := by decide +kernel

private def box14457_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram2_run0 0 0 4 7 (-130113484194260) true).map Grid.toRows)
private def box14457_13_gram2_right : Option (Grid 12) := box14457_13_gram2_rightRows.map Grid.ofRows
private theorem box14457_13_gram2_right_eq : splitChild? row14457Orientation.signs box14457_13_gram2_run0 0 0 4 7 (-130113484194260) true = box14457_13_gram2_right := by decide +kernel

private def box14457_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram2_left.bind (run row14457Orientation.signs 4 0x42102130b8406497))).map Grid.toRows)
private def box14457_13_gram3_run0 : Option (Grid 12) := box14457_13_gram3_run0Rows.map Grid.ofRows
private theorem box14457_13_gram3_run0_eq : (box14457_13_gram2_left.bind (run row14457Orientation.signs 4 0x42102130b8406497)) = box14457_13_gram3_run0 := by decide +kernel

private theorem box14457_13_gram3_run : box14457_13_gram2_left.bind (run row14457Orientation.signs 4 0x42102130b8406497) = box14457_13_gram3_run0 :=
  box14457_13_gram3_run0_eq

private def box14457_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram3_run0 0 0 4 7 (-142227151333902) false).map Grid.toRows)
private def box14457_13_gram3_left : Option (Grid 12) := box14457_13_gram3_leftRows.map Grid.ofRows
private theorem box14457_13_gram3_left_eq : splitChild? row14457Orientation.signs box14457_13_gram3_run0 0 0 4 7 (-142227151333902) false = box14457_13_gram3_left := by decide +kernel

private def box14457_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram3_run0 0 0 4 7 (-142227151333902) true).map Grid.toRows)
private def box14457_13_gram3_right : Option (Grid 12) := box14457_13_gram3_rightRows.map Grid.ofRows
private theorem box14457_13_gram3_right_eq : splitChild? row14457Orientation.signs box14457_13_gram3_run0 0 0 4 7 (-142227151333902) true = box14457_13_gram3_right := by decide +kernel

private def box14457_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram3_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_13_gram4_run0 : Option (Grid 12) := box14457_13_gram4_run0Rows.map Grid.ofRows
private theorem box14457_13_gram4_run0_eq : (box14457_13_gram3_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_13_gram4_run0 := by decide +kernel

private theorem box14457_13_gram4_run : box14457_13_gram3_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_13_gram4_run0 :=
  box14457_13_gram4_run0_eq

def box14457_13_gram4 : Tree 12 := .close 1 0x7043
private theorem box14457_13_gram4_checked : box14457_13_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram4_run (by decide +kernel)

private def box14457_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram3_right.bind (run row14457Orientation.signs 32 0x65b353b8b3a7a3b4b3a4a3b7b3a7a3b4b3a4b840a3b7b3a4b07442b0a3b7b3a7b0a7a3b4b3a4a084a081b041a8b7a3b7b3a7b1a7a3b4b8a4b6a4b3a4ba74a874))).map Grid.toRows)
private def box14457_13_gram5_run0 : Option (Grid 12) := box14457_13_gram5_run0Rows.map Grid.ofRows
private theorem box14457_13_gram5_run0_eq : (box14457_13_gram3_right.bind (run row14457Orientation.signs 32 0x65b353b8b3a7a3b4b3a4a3b7b3a7a3b4b3a4b840a3b7b3a4b07442b0a3b7b3a7b0a7a3b4b3a4a084a081b041a8b7a3b7b3a7b1a7a3b4b8a4b6a4b3a4ba74a874)) = box14457_13_gram5_run0 := by decide +kernel

private theorem box14457_13_gram5_run : box14457_13_gram3_right.bind (run row14457Orientation.signs 32 0x65b353b8b3a7a3b4b3a4a3b7b3a7a3b4b3a4b840a3b7b3a4b07442b0a3b7b3a7b0a7a3b4b3a4a084a081b041a8b7a3b7b3a7b1a7a3b4b8a4b6a4b3a4ba74a874) = box14457_13_gram5_run0 :=
  box14457_13_gram5_run0_eq

private def box14457_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram5_run0 0 0 3 4 (74461414896696) false).map Grid.toRows)
private def box14457_13_gram5_left : Option (Grid 12) := box14457_13_gram5_leftRows.map Grid.ofRows
private theorem box14457_13_gram5_left_eq : splitChild? row14457Orientation.signs box14457_13_gram5_run0 0 0 3 4 (74461414896696) false = box14457_13_gram5_left := by decide +kernel

private def box14457_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram5_run0 0 0 3 4 (74461414896696) true).map Grid.toRows)
private def box14457_13_gram5_right : Option (Grid 12) := box14457_13_gram5_rightRows.map Grid.ofRows
private theorem box14457_13_gram5_right_eq : splitChild? row14457Orientation.signs box14457_13_gram5_run0 0 0 3 4 (74461414896696) true = box14457_13_gram5_right := by decide +kernel

private def box14457_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram5_left.bind (run row14457Orientation.signs 32 0x20b992b6b285b074704343814081b940b84082404210b69742a6b085b07464938193978397438743914390438043704350624381b041a260b840a23021306098a3b4a084a874b074819340938643914380436032438184313240))).map Grid.toRows)
private def box14457_13_gram6_run0 : Option (Grid 12) := box14457_13_gram6_run0Rows.map Grid.ofRows
private theorem box14457_13_gram6_run0_eq : (box14457_13_gram5_left.bind (run row14457Orientation.signs 32 0x20b992b6b285b074704343814081b940b84082404210b69742a6b085b07464938193978397438743914390438043704350624381b041a260b840a23021306098a3b4a084a874b074819340938643914380436032438184313240)) = box14457_13_gram6_run0 := by decide +kernel

private def box14457_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram6_run0.bind (run row14457Orientation.signs 13 0x20b992b6b285b074704343814081b940b84082404210b69742a6))).map Grid.toRows)
private def box14457_13_gram6_run32 : Option (Grid 12) := box14457_13_gram6_run32Rows.map Grid.ofRows
private theorem box14457_13_gram6_run32_eq : (box14457_13_gram6_run0.bind (run row14457Orientation.signs 13 0x20b992b6b285b074704343814081b940b84082404210b69742a6)) = box14457_13_gram6_run32 := by decide +kernel

private theorem box14457_13_gram6_run : box14457_13_gram5_left.bind (run row14457Orientation.signs 45 0x20b992b6b285b074704343814081b940b84082404210b69742a6b085b07464938193978397438743914390438043704350624381b041a260b840a23021306098a3b4a084a874b074819340938643914380436032438184313240) = box14457_13_gram6_run32 :=
  run_from_eq row14457Orientation.signs 32 13 0x20b992b6b285b074704343814081b940b84082404210b69742a6b085b07464938193978397438743914390438043704350624381b041a260b840a23021306098a3b4a084a874b074819340938643914380436032438184313240 box14457_13_gram6_run0_eq (box14457_13_gram6_run32_eq)

def box14457_13_gram6 : Tree 12 := .close 45 0x20b992b6b285b074704343814081b940b84082404210b69742a6b085b07464938193978397438743914390438043704350624381b041a260b840a23021306098a3b4a084a874b074819340938643914380436032438184313240
private theorem box14457_13_gram6_checked : box14457_13_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram6_run (by decide +kernel)

private def box14457_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram5_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_13_gram7_run0 : Option (Grid 12) := box14457_13_gram7_run0Rows.map Grid.ofRows
private theorem box14457_13_gram7_run0_eq : (box14457_13_gram5_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_13_gram7_run0 := by decide +kernel

private theorem box14457_13_gram7_run : box14457_13_gram5_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_13_gram7_run0 :=
  box14457_13_gram7_run0_eq

def box14457_13_gram7 : Tree 12 := .close 1 0x7043
private theorem box14457_13_gram7_checked : box14457_13_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram7_run (by decide +kernel)

def box14457_13_gram5 : Tree 12 := .split 32 0x65b353b8b3a7a3b4b3a4a3b7b3a7a3b4b3a4b840a3b7b3a4b07442b0a3b7b3a7b0a7a3b4b3a4a084a081b041a8b7a3b7b3a7b1a7a3b4b8a4b6a4b3a4ba74a874 3 4 (74461414896696) box14457_13_gram6 box14457_13_gram7
private theorem box14457_13_gram5_checked : box14457_13_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram5_run box14457_13_gram5_left_eq box14457_13_gram5_right_eq box14457_13_gram6_checked box14457_13_gram7_checked

def box14457_13_gram3 : Tree 12 := .split 4 0x42102130b8406497 4 7 (-142227151333902) box14457_13_gram4 box14457_13_gram5
private theorem box14457_13_gram3_checked : box14457_13_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram3_run box14457_13_gram3_left_eq box14457_13_gram3_right_eq box14457_13_gram4_checked box14457_13_gram5_checked

private def box14457_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840ba74b074))).map Grid.toRows)
private def box14457_13_gram8_run0 : Option (Grid 12) := box14457_13_gram8_run0Rows.map Grid.ofRows
private theorem box14457_13_gram8_run0_eq : (box14457_13_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840ba74b074)) = box14457_13_gram8_run0 := by decide +kernel

private theorem box14457_13_gram8_run : box14457_13_gram2_right.bind (run row14457Orientation.signs 4 0xa8b7b840ba74b074) = box14457_13_gram8_run0 :=
  box14457_13_gram8_run0_eq

private def box14457_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram8_run0 0 0 4 7 (-117999817054618) false).map Grid.toRows)
private def box14457_13_gram8_left : Option (Grid 12) := box14457_13_gram8_leftRows.map Grid.ofRows
private theorem box14457_13_gram8_left_eq : splitChild? row14457Orientation.signs box14457_13_gram8_run0 0 0 4 7 (-117999817054618) false = box14457_13_gram8_left := by decide +kernel

private def box14457_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram8_run0 0 0 4 7 (-117999817054618) true).map Grid.toRows)
private def box14457_13_gram8_right : Option (Grid 12) := box14457_13_gram8_rightRows.map Grid.ofRows
private theorem box14457_13_gram8_right_eq : splitChild? row14457Orientation.signs box14457_13_gram8_run0 0 0 4 7 (-117999817054618) true = box14457_13_gram8_right := by decide +kernel

private def box14457_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram8_left.bind (run row14457Orientation.signs 10 0x2130324042102130b6a442b06497a0b4ba74b074))).map Grid.toRows)
private def box14457_13_gram9_run0 : Option (Grid 12) := box14457_13_gram9_run0Rows.map Grid.ofRows
private theorem box14457_13_gram9_run0_eq : (box14457_13_gram8_left.bind (run row14457Orientation.signs 10 0x2130324042102130b6a442b06497a0b4ba74b074)) = box14457_13_gram9_run0 := by decide +kernel

private theorem box14457_13_gram9_run : box14457_13_gram8_left.bind (run row14457Orientation.signs 10 0x2130324042102130b6a442b06497a0b4ba74b074) = box14457_13_gram9_run0 :=
  box14457_13_gram9_run0_eq

private def box14457_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram9_run0 0 0 3 4 (74461414896696) false).map Grid.toRows)
private def box14457_13_gram9_left : Option (Grid 12) := box14457_13_gram9_leftRows.map Grid.ofRows
private theorem box14457_13_gram9_left_eq : splitChild? row14457Orientation.signs box14457_13_gram9_run0 0 0 3 4 (74461414896696) false = box14457_13_gram9_left := by decide +kernel

private def box14457_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram9_run0 0 0 3 4 (74461414896696) true).map Grid.toRows)
private def box14457_13_gram9_right : Option (Grid 12) := box14457_13_gram9_rightRows.map Grid.ofRows
private theorem box14457_13_gram9_right_eq : splitChild? row14457Orientation.signs box14457_13_gram9_run0 0 0 3 4 (74461414896696) true = box14457_13_gram9_right := by decide +kernel

private def box14457_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram9_left.bind (run row14457Orientation.signs 32 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a642a6b285b6a49143904380434390a260b940b8408240a23021304210609876a46194a984a384a184a084a874b074649340938643904380436032843132404210))).map Grid.toRows)
private def box14457_13_gram10_run0 : Option (Grid 12) := box14457_13_gram10_run0Rows.map Grid.ofRows
private theorem box14457_13_gram10_run0_eq : (box14457_13_gram9_left.bind (run row14457Orientation.signs 32 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a642a6b285b6a49143904380434390a260b940b8408240a23021304210609876a46194a984a384a184a084a874b074649340938643904380436032843132404210)) = box14457_13_gram10_run0 := by decide +kernel

private def box14457_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram10_run0.bind (run row14457Orientation.signs 21 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a6))).map Grid.toRows)
private def box14457_13_gram10_run32 : Option (Grid 12) := box14457_13_gram10_run32Rows.map Grid.ofRows
private theorem box14457_13_gram10_run32_eq : (box14457_13_gram10_run0.bind (run row14457Orientation.signs 21 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a6)) = box14457_13_gram10_run32 := by decide +kernel

private theorem box14457_13_gram10_run : box14457_13_gram9_left.bind (run row14457Orientation.signs 53 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a642a6b285b6a49143904380434390a260b940b8408240a23021304210609876a46194a984a384a184a084a874b074649340938643904380436032843132404210) = box14457_13_gram10_run32 :=
  run_from_eq row14457Orientation.signs 32 21 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a642a6b285b6a49143904380434390a260b940b8408240a23021304210609876a46194a984a384a184a084a874b074649340938643904380436032843132404210 box14457_13_gram10_run0_eq (box14457_13_gram10_run32_eq)

def box14457_13_gram10 : Tree 12 := .close 53 0xb74242b07290429072b992b6b285b6a4649372634263b06276a190318290b84032404210619792b692a642a6b285b6a49143904380434390a260b940b8408240a23021304210609876a46194a984a384a184a084a874b074649340938643904380436032843132404210
private theorem box14457_13_gram10_checked : box14457_13_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram10_run (by decide +kernel)

private def box14457_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram9_right.bind (run row14457Orientation.signs 32 0xb920b0a792b6b285a0b470b4b0628290b940b840b62092b6b285b0626032829092b692a6b285b8a4a971b940b840824042a6a184a874b07440818490a2306098a374819386439143904380434210))).map Grid.toRows)
private def box14457_13_gram11_run0 : Option (Grid 12) := box14457_13_gram11_run0Rows.map Grid.ofRows
private theorem box14457_13_gram11_run0_eq : (box14457_13_gram9_right.bind (run row14457Orientation.signs 32 0xb920b0a792b6b285a0b470b4b0628290b940b840b62092b6b285b0626032829092b692a6b285b8a4a971b940b840824042a6a184a874b07440818490a2306098a374819386439143904380434210)) = box14457_13_gram11_run0 := by decide +kernel

private def box14457_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram11_run0.bind (run row14457Orientation.signs 7 0xb920b0a792b6b285a0b470b4b062))).map Grid.toRows)
private def box14457_13_gram11_run32 : Option (Grid 12) := box14457_13_gram11_run32Rows.map Grid.ofRows
private theorem box14457_13_gram11_run32_eq : (box14457_13_gram11_run0.bind (run row14457Orientation.signs 7 0xb920b0a792b6b285a0b470b4b062)) = box14457_13_gram11_run32 := by decide +kernel

private theorem box14457_13_gram11_run : box14457_13_gram9_right.bind (run row14457Orientation.signs 39 0xb920b0a792b6b285a0b470b4b0628290b940b840b62092b6b285b0626032829092b692a6b285b8a4a971b940b840824042a6a184a874b07440818490a2306098a374819386439143904380434210) = box14457_13_gram11_run32 :=
  run_from_eq row14457Orientation.signs 32 7 0xb920b0a792b6b285a0b470b4b0628290b940b840b62092b6b285b0626032829092b692a6b285b8a4a971b940b840824042a6a184a874b07440818490a2306098a374819386439143904380434210 box14457_13_gram11_run0_eq (box14457_13_gram11_run32_eq)

def box14457_13_gram11 : Tree 12 := .close 39 0xb920b0a792b6b285a0b470b4b0628290b940b840b62092b6b285b0626032829092b692a6b285b8a4a971b940b840824042a6a184a874b07440818490a2306098a374819386439143904380434210
private theorem box14457_13_gram11_checked : box14457_13_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram11_run (by decide +kernel)

def box14457_13_gram9 : Tree 12 := .split 10 0x2130324042102130b6a442b06497a0b4ba74b074 3 4 (74461414896696) box14457_13_gram10 box14457_13_gram11
private theorem box14457_13_gram9_checked : box14457_13_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram9_run box14457_13_gram9_left_eq box14457_13_gram9_right_eq box14457_13_gram10_checked box14457_13_gram11_checked

private def box14457_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram8_right.bind (run row14457Orientation.signs 14 0x2130324042102130a230a38142b0a9b7b1a7a0b4a184ba74a874b074))).map Grid.toRows)
private def box14457_13_gram12_run0 : Option (Grid 12) := box14457_13_gram12_run0Rows.map Grid.ofRows
private theorem box14457_13_gram12_run0_eq : (box14457_13_gram8_right.bind (run row14457Orientation.signs 14 0x2130324042102130a230a38142b0a9b7b1a7a0b4a184ba74a874b074)) = box14457_13_gram12_run0 := by decide +kernel

private theorem box14457_13_gram12_run : box14457_13_gram8_right.bind (run row14457Orientation.signs 14 0x2130324042102130a230a38142b0a9b7b1a7a0b4a184ba74a874b074) = box14457_13_gram12_run0 :=
  box14457_13_gram12_run0_eq

private def box14457_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram12_run0 0 0 3 4 (74461414896696) false).map Grid.toRows)
private def box14457_13_gram12_left : Option (Grid 12) := box14457_13_gram12_leftRows.map Grid.ofRows
private theorem box14457_13_gram12_left_eq : splitChild? row14457Orientation.signs box14457_13_gram12_run0 0 0 3 4 (74461414896696) false = box14457_13_gram12_left := by decide +kernel

private def box14457_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram12_run0 0 0 3 4 (74461414896696) true).map Grid.toRows)
private def box14457_13_gram12_right : Option (Grid 12) := box14457_13_gram12_rightRows.map Grid.ofRows
private theorem box14457_13_gram12_right_eq : splitChild? row14457Orientation.signs box14457_13_gram12_run0 0 0 3 4 (74461414896696) true = box14457_13_gram12_right := by decide +kernel

private def box14457_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram12_left.bind (run row14457Orientation.signs 32 0xb940b92092b6b285b074b062b632408182903290b3403240609892b692a642a6b285b6a4649381939143904380434381b8408240a230421042a6b9a4a984a084a874b0746493819340938643914380438431))).map Grid.toRows)
private def box14457_13_gram13_run0 : Option (Grid 12) := box14457_13_gram13_run0Rows.map Grid.ofRows
private theorem box14457_13_gram13_run0_eq : (box14457_13_gram12_left.bind (run row14457Orientation.signs 32 0xb940b92092b6b285b074b062b632408182903290b3403240609892b692a642a6b285b6a4649381939143904380434381b8408240a230421042a6b9a4a984a084a874b0746493819340938643914380438431)) = box14457_13_gram13_run0 := by decide +kernel

private def box14457_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram13_run0.bind (run row14457Orientation.signs 9 0xb940b92092b6b285b074b062b63240818290))).map Grid.toRows)
private def box14457_13_gram13_run32 : Option (Grid 12) := box14457_13_gram13_run32Rows.map Grid.ofRows
private theorem box14457_13_gram13_run32_eq : (box14457_13_gram13_run0.bind (run row14457Orientation.signs 9 0xb940b92092b6b285b074b062b63240818290)) = box14457_13_gram13_run32 := by decide +kernel

private theorem box14457_13_gram13_run : box14457_13_gram12_left.bind (run row14457Orientation.signs 41 0xb940b92092b6b285b074b062b632408182903290b3403240609892b692a642a6b285b6a4649381939143904380434381b8408240a230421042a6b9a4a984a084a874b0746493819340938643914380438431) = box14457_13_gram13_run32 :=
  run_from_eq row14457Orientation.signs 32 9 0xb940b92092b6b285b074b062b632408182903290b3403240609892b692a642a6b285b6a4649381939143904380434381b8408240a230421042a6b9a4a984a084a874b0746493819340938643914380438431 box14457_13_gram13_run0_eq (box14457_13_gram13_run32_eq)

def box14457_13_gram13 : Tree 12 := .close 41 0xb940b92092b6b285b074b062b632408182903290b3403240609892b692a642a6b285b6a4649381939143904380434381b8408240a230421042a6b9a4a984a084a874b0746493819340938643914380438431
private theorem box14457_13_gram13_checked : box14457_13_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram13_run (by decide +kernel)

private def box14457_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram12_right.bind (run row14457Orientation.signs 18 0x4231a9b792a642a68490b940a2302130a0b44081a3746493819391439043804332404210))).map Grid.toRows)
private def box14457_13_gram14_run0 : Option (Grid 12) := box14457_13_gram14_run0Rows.map Grid.ofRows
private theorem box14457_13_gram14_run0_eq : (box14457_13_gram12_right.bind (run row14457Orientation.signs 18 0x4231a9b792a642a68490b940a2302130a0b44081a3746493819391439043804332404210)) = box14457_13_gram14_run0 := by decide +kernel

private theorem box14457_13_gram14_run : box14457_13_gram12_right.bind (run row14457Orientation.signs 18 0x4231a9b792a642a68490b940a2302130a0b44081a3746493819391439043804332404210) = box14457_13_gram14_run0 :=
  box14457_13_gram14_run0_eq

private def box14457_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram14_run0 0 0 4 7 (-111942983484797) false).map Grid.toRows)
private def box14457_13_gram14_left : Option (Grid 12) := box14457_13_gram14_leftRows.map Grid.ofRows
private theorem box14457_13_gram14_left_eq : splitChild? row14457Orientation.signs box14457_13_gram14_run0 0 0 4 7 (-111942983484797) false = box14457_13_gram14_left := by decide +kernel

private def box14457_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram14_run0 0 0 4 7 (-111942983484797) true).map Grid.toRows)
private def box14457_13_gram14_right : Option (Grid 12) := box14457_13_gram14_rightRows.map Grid.ofRows
private theorem box14457_13_gram14_right_eq : splitChild? row14457Orientation.signs box14457_13_gram14_run0 0 0 4 7 (-111942983484797) true = box14457_13_gram14_right := by decide +kernel

private def box14457_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram14_left.bind (run row14457Orientation.signs 16 0xb92092b6b285b9a4a9748290a9b792b6b285b9a4b8a4b6a4ba74a874b0748240))).map Grid.toRows)
private def box14457_13_gram15_run0 : Option (Grid 12) := box14457_13_gram15_run0Rows.map Grid.ofRows
private theorem box14457_13_gram15_run0_eq : (box14457_13_gram14_left.bind (run row14457Orientation.signs 16 0xb92092b6b285b9a4a9748290a9b792b6b285b9a4b8a4b6a4ba74a874b0748240)) = box14457_13_gram15_run0 := by decide +kernel

private theorem box14457_13_gram15_run : box14457_13_gram14_left.bind (run row14457Orientation.signs 16 0xb92092b6b285b9a4a9748290a9b792b6b285b9a4b8a4b6a4ba74a874b0748240) = box14457_13_gram15_run0 :=
  box14457_13_gram15_run0_eq

def box14457_13_gram15 : Tree 12 := .close 16 0xb92092b6b285b9a4a9748290a9b792b6b285b9a4b8a4b6a4ba74a874b0748240
private theorem box14457_13_gram15_checked : box14457_13_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram15_run (by decide +kernel)

private def box14457_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram14_right.bind (run row14457Orientation.signs 25 0xb14242b042902130321021b992b64296b285b09292b08290213092b6b285b9a4b8a4b6a4ba74a974a874b174b07482403240))).map Grid.toRows)
private def box14457_13_gram16_run0 : Option (Grid 12) := box14457_13_gram16_run0Rows.map Grid.ofRows
private theorem box14457_13_gram16_run0_eq : (box14457_13_gram14_right.bind (run row14457Orientation.signs 25 0xb14242b042902130321021b992b64296b285b09292b08290213092b6b285b9a4b8a4b6a4ba74a974a874b174b07482403240)) = box14457_13_gram16_run0 := by decide +kernel

private theorem box14457_13_gram16_run : box14457_13_gram14_right.bind (run row14457Orientation.signs 25 0xb14242b042902130321021b992b64296b285b09292b08290213092b6b285b9a4b8a4b6a4ba74a974a874b174b07482403240) = box14457_13_gram16_run0 :=
  box14457_13_gram16_run0_eq

def box14457_13_gram16 : Tree 12 := .close 25 0xb14242b042902130321021b992b64296b285b09292b08290213092b6b285b9a4b8a4b6a4ba74a974a874b174b07482403240
private theorem box14457_13_gram16_checked : box14457_13_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram16_run (by decide +kernel)

def box14457_13_gram14 : Tree 12 := .split 18 0x4231a9b792a642a68490b940a2302130a0b44081a3746493819391439043804332404210 4 7 (-111942983484797) box14457_13_gram15 box14457_13_gram16
private theorem box14457_13_gram14_checked : box14457_13_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram14_run box14457_13_gram14_left_eq box14457_13_gram14_right_eq box14457_13_gram15_checked box14457_13_gram16_checked

def box14457_13_gram12 : Tree 12 := .split 14 0x2130324042102130a230a38142b0a9b7b1a7a0b4a184ba74a874b074 3 4 (74461414896696) box14457_13_gram13 box14457_13_gram14
private theorem box14457_13_gram12_checked : box14457_13_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram12_run box14457_13_gram12_left_eq box14457_13_gram12_right_eq box14457_13_gram13_checked box14457_13_gram14_checked

def box14457_13_gram8 : Tree 12 := .split 4 0xa8b7b840ba74b074 4 7 (-117999817054618) box14457_13_gram9 box14457_13_gram12
private theorem box14457_13_gram8_checked : box14457_13_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram8_run box14457_13_gram8_left_eq box14457_13_gram8_right_eq box14457_13_gram9_checked box14457_13_gram12_checked

def box14457_13_gram2 : Tree 12 := .split 10 0x84903260b0979043804343814081819391438043 4 7 (-130113484194260) box14457_13_gram3 box14457_13_gram8
private theorem box14457_13_gram2_checked : box14457_13_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram2_run box14457_13_gram2_left_eq box14457_13_gram2_right_eq box14457_13_gram3_checked box14457_13_gram8_checked

private theorem box14457_13_gram17_run : box14457_13_gram1_right.bind (run row14457Orientation.signs 0 0x0) = box14457_13_gram1_right :=
  run_from_zero row14457Orientation.signs 0 box14457_13_gram1_right

private def box14457_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram1_right 0 0 4 7 (-122807482809151) false).map Grid.toRows)
private def box14457_13_gram17_left : Option (Grid 12) := box14457_13_gram17_leftRows.map Grid.ofRows
private theorem box14457_13_gram17_left_eq : splitChild? row14457Orientation.signs box14457_13_gram1_right 0 0 4 7 (-122807482809151) false = box14457_13_gram17_left := by decide +kernel

private def box14457_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram1_right 0 0 4 7 (-122807482809151) true).map Grid.toRows)
private def box14457_13_gram17_right : Option (Grid 12) := box14457_13_gram17_rightRows.map Grid.ofRows
private theorem box14457_13_gram17_right_eq : splitChild? row14457Orientation.signs box14457_13_gram1_right 0 0 4 7 (-122807482809151) true = box14457_13_gram17_right := by decide +kernel

private def box14457_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram17_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_13_gram18_run0 : Option (Grid 12) := box14457_13_gram18_run0Rows.map Grid.ofRows
private theorem box14457_13_gram18_run0_eq : (box14457_13_gram17_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_13_gram18_run0 := by decide +kernel

private theorem box14457_13_gram18_run : box14457_13_gram17_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_13_gram18_run0 :=
  box14457_13_gram18_run0_eq

def box14457_13_gram18 : Tree 12 := .close 1 0x7043
private theorem box14457_13_gram18_checked : box14457_13_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram18_run (by decide +kernel)

private def box14457_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram17_right.bind (run row14457Orientation.signs 2 0xba743260))).map Grid.toRows)
private def box14457_13_gram19_run0 : Option (Grid 12) := box14457_13_gram19_run0Rows.map Grid.ofRows
private theorem box14457_13_gram19_run0_eq : (box14457_13_gram17_right.bind (run row14457Orientation.signs 2 0xba743260)) = box14457_13_gram19_run0 := by decide +kernel

private theorem box14457_13_gram19_run : box14457_13_gram17_right.bind (run row14457Orientation.signs 2 0xba743260) = box14457_13_gram19_run0 :=
  box14457_13_gram19_run0_eq

private def box14457_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram19_run0 0 0 3 4 (99021979019891) false).map Grid.toRows)
private def box14457_13_gram19_left : Option (Grid 12) := box14457_13_gram19_leftRows.map Grid.ofRows
private theorem box14457_13_gram19_left_eq : splitChild? row14457Orientation.signs box14457_13_gram19_run0 0 0 3 4 (99021979019891) false = box14457_13_gram19_left := by decide +kernel

private def box14457_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram19_run0 0 0 3 4 (99021979019891) true).map Grid.toRows)
private def box14457_13_gram19_right : Option (Grid 12) := box14457_13_gram19_rightRows.map Grid.ofRows
private theorem box14457_13_gram19_right_eq : splitChild? row14457Orientation.signs box14457_13_gram19_run0 0 0 3 4 (99021979019891) true = box14457_13_gram19_right := by decide +kernel

private def box14457_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram19_left.bind (run row14457Orientation.signs 28 0x42312130324042312130324092a690434081a971a87142b0b940a2304210a8b7a0b4a374b074849381939143b043904380434031b8402130))).map Grid.toRows)
private def box14457_13_gram20_run0 : Option (Grid 12) := box14457_13_gram20_run0Rows.map Grid.ofRows
private theorem box14457_13_gram20_run0_eq : (box14457_13_gram19_left.bind (run row14457Orientation.signs 28 0x42312130324042312130324092a690434081a971a87142b0b940a2304210a8b7a0b4a374b074849381939143b043904380434031b8402130)) = box14457_13_gram20_run0 := by decide +kernel

private theorem box14457_13_gram20_run : box14457_13_gram19_left.bind (run row14457Orientation.signs 28 0x42312130324042312130324092a690434081a971a87142b0b940a2304210a8b7a0b4a374b074849381939143b043904380434031b8402130) = box14457_13_gram20_run0 :=
  box14457_13_gram20_run0_eq

private def box14457_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram20_run0 0 0 4 7 (-114346816362064) false).map Grid.toRows)
private def box14457_13_gram20_left : Option (Grid 12) := box14457_13_gram20_leftRows.map Grid.ofRows
private theorem box14457_13_gram20_left_eq : splitChild? row14457Orientation.signs box14457_13_gram20_run0 0 0 4 7 (-114346816362064) false = box14457_13_gram20_left := by decide +kernel

private def box14457_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram20_run0 0 0 4 7 (-114346816362064) true).map Grid.toRows)
private def box14457_13_gram20_right : Option (Grid 12) := box14457_13_gram20_rightRows.map Grid.ofRows
private theorem box14457_13_gram20_right_eq : splitChild? row14457Orientation.signs box14457_13_gram20_run0 0 0 4 7 (-114346816362064) true = box14457_13_gram20_right := by decide +kernel

private def box14457_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram20_left.bind (run row14457Orientation.signs 32 0x321032ba21baa2b921b9a3b7b3a792b6b296a296b285b9a4a974b174b6a3b632a97192b032b08290b940b1a7b0a792b6b285a0b4b8a4b6a4a184ba74a874b374a374b0748793978397438743714370438240))).map Grid.toRows)
private def box14457_13_gram21_run0 : Option (Grid 12) := box14457_13_gram21_run0Rows.map Grid.ofRows
private theorem box14457_13_gram21_run0_eq : (box14457_13_gram20_left.bind (run row14457Orientation.signs 32 0x321032ba21baa2b921b9a3b7b3a792b6b296a296b285b9a4a974b174b6a3b632a97192b032b08290b940b1a7b0a792b6b285a0b4b8a4b6a4a184ba74a874b374a374b0748793978397438743714370438240)) = box14457_13_gram21_run0 := by decide +kernel

private def box14457_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram21_run0.bind (run row14457Orientation.signs 9 0x321032ba21baa2b921b9a3b7b3a792b6b296))).map Grid.toRows)
private def box14457_13_gram21_run32 : Option (Grid 12) := box14457_13_gram21_run32Rows.map Grid.ofRows
private theorem box14457_13_gram21_run32_eq : (box14457_13_gram21_run0.bind (run row14457Orientation.signs 9 0x321032ba21baa2b921b9a3b7b3a792b6b296)) = box14457_13_gram21_run32 := by decide +kernel

private theorem box14457_13_gram21_run : box14457_13_gram20_left.bind (run row14457Orientation.signs 41 0x321032ba21baa2b921b9a3b7b3a792b6b296a296b285b9a4a974b174b6a3b632a97192b032b08290b940b1a7b0a792b6b285a0b4b8a4b6a4a184ba74a874b374a374b0748793978397438743714370438240) = box14457_13_gram21_run32 :=
  run_from_eq row14457Orientation.signs 32 9 0x321032ba21baa2b921b9a3b7b3a792b6b296a296b285b9a4a974b174b6a3b632a97192b032b08290b940b1a7b0a792b6b285a0b4b8a4b6a4a184ba74a874b374a374b0748793978397438743714370438240 box14457_13_gram21_run0_eq (box14457_13_gram21_run32_eq)

def box14457_13_gram21 : Tree 12 := .close 41 0x321032ba21baa2b921b9a3b7b3a792b6b296a296b285b9a4a974b174b6a3b632a97192b032b08290b940b1a7b0a792b6b285a0b4b8a4b6a4a184ba74a874b374a374b0748793978397438743714370438240
private theorem box14457_13_gram21_checked : box14457_13_gram21.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram21_run (by decide +kernel)

private def box14457_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram20_right.bind (run row14457Orientation.signs 23 0x4231429092402130321021b992a642a6a296b9a4a97492b0a230a9b7b285a0b4b8a4ba74a874a374b174b0748240))).map Grid.toRows)
private def box14457_13_gram22_run0 : Option (Grid 12) := box14457_13_gram22_run0Rows.map Grid.ofRows
private theorem box14457_13_gram22_run0_eq : (box14457_13_gram20_right.bind (run row14457Orientation.signs 23 0x4231429092402130321021b992a642a6a296b9a4a97492b0a230a9b7b285a0b4b8a4ba74a874a374b174b0748240)) = box14457_13_gram22_run0 := by decide +kernel

private theorem box14457_13_gram22_run : box14457_13_gram20_right.bind (run row14457Orientation.signs 23 0x4231429092402130321021b992a642a6a296b9a4a97492b0a230a9b7b285a0b4b8a4ba74a874a374b174b0748240) = box14457_13_gram22_run0 :=
  box14457_13_gram22_run0_eq

def box14457_13_gram22 : Tree 12 := .close 23 0x4231429092402130321021b992a642a6a296b9a4a97492b0a230a9b7b285a0b4b8a4ba74a874a374b174b0748240
private theorem box14457_13_gram22_checked : box14457_13_gram22.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram22_run (by decide +kernel)

def box14457_13_gram20 : Tree 12 := .split 28 0x42312130324042312130324092a690434081a971a87142b0b940a2304210a8b7a0b4a374b074849381939143b043904380434031b8402130 4 7 (-114346816362064) box14457_13_gram21 box14457_13_gram22
private theorem box14457_13_gram20_checked : box14457_13_gram20.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram20_run box14457_13_gram20_left_eq box14457_13_gram20_right_eq box14457_13_gram21_checked box14457_13_gram22_checked

private def box14457_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram19_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_13_gram23_run0 : Option (Grid 12) := box14457_13_gram23_run0Rows.map Grid.ofRows
private theorem box14457_13_gram23_run0_eq : (box14457_13_gram19_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_13_gram23_run0 := by decide +kernel

private theorem box14457_13_gram23_run : box14457_13_gram19_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_13_gram23_run0 :=
  box14457_13_gram23_run0_eq

def box14457_13_gram23 : Tree 12 := .close 1 0x7043
private theorem box14457_13_gram23_checked : box14457_13_gram23.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram23_run (by decide +kernel)

def box14457_13_gram19 : Tree 12 := .split 2 0xba743260 3 4 (99021979019891) box14457_13_gram20 box14457_13_gram23
private theorem box14457_13_gram19_checked : box14457_13_gram19.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram19_run box14457_13_gram19_left_eq box14457_13_gram19_right_eq box14457_13_gram20_checked box14457_13_gram23_checked

def box14457_13_gram17 : Tree 12 := .split 0 0x0 4 7 (-122807482809151) box14457_13_gram18 box14457_13_gram19
private theorem box14457_13_gram17_checked : box14457_13_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram17_run box14457_13_gram17_left_eq box14457_13_gram17_right_eq box14457_13_gram18_checked box14457_13_gram19_checked

def box14457_13_gram1 : Tree 12 := .split 1 0x6497 3 4 (86391295050799) box14457_13_gram2 box14457_13_gram17
private theorem box14457_13_gram1_checked : box14457_13_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram1_run box14457_13_gram1_left_eq box14457_13_gram1_right_eq box14457_13_gram2_checked box14457_13_gram17_checked

private def box14457_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram0_right.bind (run row14457Orientation.signs 3 0xa8b7ba74b840))).map Grid.toRows)
private def box14457_13_gram24_run0 : Option (Grid 12) := box14457_13_gram24_run0Rows.map Grid.ofRows
private theorem box14457_13_gram24_run0_eq : (box14457_13_gram0_right.bind (run row14457Orientation.signs 3 0xa8b7ba74b840)) = box14457_13_gram24_run0 := by decide +kernel

private theorem box14457_13_gram24_run : box14457_13_gram0_right.bind (run row14457Orientation.signs 3 0xa8b7ba74b840) = box14457_13_gram24_run0 :=
  box14457_13_gram24_run0_eq

private def box14457_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram24_run0 0 0 3 4 (86391295050799) false).map Grid.toRows)
private def box14457_13_gram24_left : Option (Grid 12) := box14457_13_gram24_leftRows.map Grid.ofRows
private theorem box14457_13_gram24_left_eq : splitChild? row14457Orientation.signs box14457_13_gram24_run0 0 0 3 4 (86391295050799) false = box14457_13_gram24_left := by decide +kernel

private def box14457_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram24_run0 0 0 3 4 (86391295050799) true).map Grid.toRows)
private def box14457_13_gram24_right : Option (Grid 12) := box14457_13_gram24_rightRows.map Grid.ofRows
private theorem box14457_13_gram24_right_eq : splitChild? row14457Orientation.signs box14457_13_gram24_run0 0 0 3 4 (86391295050799) true = box14457_13_gram24_right := by decide +kernel

private def box14457_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram24_left.bind (run row14457Orientation.signs 11 0x40812130819391438043a87132606094ba7464937483))).map Grid.toRows)
private def box14457_13_gram25_run0 : Option (Grid 12) := box14457_13_gram25_run0Rows.map Grid.ofRows
private theorem box14457_13_gram25_run0_eq : (box14457_13_gram24_left.bind (run row14457Orientation.signs 11 0x40812130819391438043a87132606094ba7464937483)) = box14457_13_gram25_run0 := by decide +kernel

private theorem box14457_13_gram25_run : box14457_13_gram24_left.bind (run row14457Orientation.signs 11 0x40812130819391438043a87132606094ba7464937483) = box14457_13_gram25_run0 :=
  box14457_13_gram25_run0_eq

private def box14457_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram25_run0 0 0 3 4 (74461414896696) false).map Grid.toRows)
private def box14457_13_gram25_left : Option (Grid 12) := box14457_13_gram25_leftRows.map Grid.ofRows
private theorem box14457_13_gram25_left_eq : splitChild? row14457Orientation.signs box14457_13_gram25_run0 0 0 3 4 (74461414896696) false = box14457_13_gram25_left := by decide +kernel

private def box14457_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram25_run0 0 0 3 4 (74461414896696) true).map Grid.toRows)
private def box14457_13_gram25_right : Option (Grid 12) := box14457_13_gram25_rightRows.map Grid.ofRows
private theorem box14457_13_gram25_right_eq : splitChild? row14457Orientation.signs box14457_13_gram25_run0 0 0 3 4 (74461414896696) true = box14457_13_gram25_right := by decide +kernel

private def box14457_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram25_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_13_gram26_run0 : Option (Grid 12) := box14457_13_gram26_run0Rows.map Grid.ofRows
private theorem box14457_13_gram26_run0_eq : (box14457_13_gram25_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_13_gram26_run0 := by decide +kernel

private theorem box14457_13_gram26_run : box14457_13_gram25_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_13_gram26_run0 :=
  box14457_13_gram26_run0_eq

def box14457_13_gram26 : Tree 12 := .close 1 0x7043
private theorem box14457_13_gram26_checked : box14457_13_gram26.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram26_run (by decide +kernel)

private def box14457_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram25_right.bind (run row14457Orientation.signs 12 0x3240a9b742b08490b940b074904340818193914380434210))).map Grid.toRows)
private def box14457_13_gram27_run0 : Option (Grid 12) := box14457_13_gram27_run0Rows.map Grid.ofRows
private theorem box14457_13_gram27_run0_eq : (box14457_13_gram25_right.bind (run row14457Orientation.signs 12 0x3240a9b742b08490b940b074904340818193914380434210)) = box14457_13_gram27_run0 := by decide +kernel

private theorem box14457_13_gram27_run : box14457_13_gram25_right.bind (run row14457Orientation.signs 12 0x3240a9b742b08490b940b074904340818193914380434210) = box14457_13_gram27_run0 :=
  box14457_13_gram27_run0_eq

private def box14457_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram27_run0 0 0 4 7 (-96365323070755) false).map Grid.toRows)
private def box14457_13_gram27_left : Option (Grid 12) := box14457_13_gram27_leftRows.map Grid.ofRows
private theorem box14457_13_gram27_left_eq : splitChild? row14457Orientation.signs box14457_13_gram27_run0 0 0 4 7 (-96365323070755) false = box14457_13_gram27_left := by decide +kernel

private def box14457_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram27_run0 0 0 4 7 (-96365323070755) true).map Grid.toRows)
private def box14457_13_gram27_right : Option (Grid 12) := box14457_13_gram27_rightRows.map Grid.ofRows
private theorem box14457_13_gram27_right_eq : splitChild? row14457Orientation.signs box14457_13_gram27_run0 0 0 4 7 (-96365323070755) true = box14457_13_gram27_right := by decide +kernel

private def box14457_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram27_left.bind (run row14457Orientation.signs 21 0x4290428042a6a29682b592b0b29092a6b285b8408240a230b9a4a394a084ba74a974a874b07442312130))).map Grid.toRows)
private def box14457_13_gram28_run0 : Option (Grid 12) := box14457_13_gram28_run0Rows.map Grid.ofRows
private theorem box14457_13_gram28_run0_eq : (box14457_13_gram27_left.bind (run row14457Orientation.signs 21 0x4290428042a6a29682b592b0b29092a6b285b8408240a230b9a4a394a084ba74a974a874b07442312130)) = box14457_13_gram28_run0 := by decide +kernel

private theorem box14457_13_gram28_run : box14457_13_gram27_left.bind (run row14457Orientation.signs 21 0x4290428042a6a29682b592b0b29092a6b285b8408240a230b9a4a394a084ba74a974a874b07442312130) = box14457_13_gram28_run0 :=
  box14457_13_gram28_run0_eq

def box14457_13_gram28 : Tree 12 := .close 21 0x4290428042a6a29682b592b0b29092a6b285b8408240a230b9a4a394a084ba74a974a874b07442312130
private theorem box14457_13_gram28_checked : box14457_13_gram28.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram28_run (by decide +kernel)

private def box14457_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram27_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_13_gram29_run0 : Option (Grid 12) := box14457_13_gram29_run0Rows.map Grid.ofRows
private theorem box14457_13_gram29_run0_eq : (box14457_13_gram27_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_13_gram29_run0 := by decide +kernel

private theorem box14457_13_gram29_run : box14457_13_gram27_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_13_gram29_run0 :=
  box14457_13_gram29_run0_eq

def box14457_13_gram29 : Tree 12 := .close 1 0x7043
private theorem box14457_13_gram29_checked : box14457_13_gram29.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram29_run (by decide +kernel)

def box14457_13_gram27 : Tree 12 := .split 12 0x3240a9b742b08490b940b074904340818193914380434210 4 7 (-96365323070755) box14457_13_gram28 box14457_13_gram29
private theorem box14457_13_gram27_checked : box14457_13_gram27.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram27_run box14457_13_gram27_left_eq box14457_13_gram27_right_eq box14457_13_gram28_checked box14457_13_gram29_checked

def box14457_13_gram25 : Tree 12 := .split 11 0x40812130819391438043a87132606094ba7464937483 3 4 (74461414896696) box14457_13_gram26 box14457_13_gram27
private theorem box14457_13_gram25_checked : box14457_13_gram25.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram25_run box14457_13_gram25_left_eq box14457_13_gram25_right_eq box14457_13_gram26_checked box14457_13_gram27_checked

private def box14457_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram24_right.bind (run row14457Orientation.signs 21 0x819391438043408184904310819391438043408184904310819391438043403143104031431040314310))).map Grid.toRows)
private def box14457_13_gram30_run0 : Option (Grid 12) := box14457_13_gram30_run0Rows.map Grid.ofRows
private theorem box14457_13_gram30_run0_eq : (box14457_13_gram24_right.bind (run row14457Orientation.signs 21 0x819391438043408184904310819391438043408184904310819391438043403143104031431040314310)) = box14457_13_gram30_run0 := by decide +kernel

private theorem box14457_13_gram30_run : box14457_13_gram24_right.bind (run row14457Orientation.signs 21 0x819391438043408184904310819391438043408184904310819391438043403143104031431040314310) = box14457_13_gram30_run0 :=
  box14457_13_gram30_run0_eq

private def box14457_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram30_run0 0 0 4 7 (-79923843099921) false).map Grid.toRows)
private def box14457_13_gram30_left : Option (Grid 12) := box14457_13_gram30_leftRows.map Grid.ofRows
private theorem box14457_13_gram30_left_eq : splitChild? row14457Orientation.signs box14457_13_gram30_run0 0 0 4 7 (-79923843099921) false = box14457_13_gram30_left := by decide +kernel

private def box14457_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram30_run0 0 0 4 7 (-79923843099921) true).map Grid.toRows)
private def box14457_13_gram30_right : Option (Grid 12) := box14457_13_gram30_rightRows.map Grid.ofRows
private theorem box14457_13_gram30_right_eq : splitChild? row14457Orientation.signs box14457_13_gram30_run0 0 0 4 7 (-79923843099921) true = box14457_13_gram30_right := by decide +kernel

private def box14457_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram30_left.bind (run row14457Orientation.signs 24 0x819391438043603240818490326043106043603240818490819391438043431040818490326081939143804343104081))).map Grid.toRows)
private def box14457_13_gram31_run0 : Option (Grid 12) := box14457_13_gram31_run0Rows.map Grid.ofRows
private theorem box14457_13_gram31_run0_eq : (box14457_13_gram30_left.bind (run row14457Orientation.signs 24 0x819391438043603240818490326043106043603240818490819391438043431040818490326081939143804343104081)) = box14457_13_gram31_run0 := by decide +kernel

private theorem box14457_13_gram31_run : box14457_13_gram30_left.bind (run row14457Orientation.signs 24 0x819391438043603240818490326043106043603240818490819391438043431040818490326081939143804343104081) = box14457_13_gram31_run0 :=
  box14457_13_gram31_run0_eq

private def box14457_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram31_run0 0 0 4 7 (-92904996507449) false).map Grid.toRows)
private def box14457_13_gram31_left : Option (Grid 12) := box14457_13_gram31_leftRows.map Grid.ofRows
private theorem box14457_13_gram31_left_eq : splitChild? row14457Orientation.signs box14457_13_gram31_run0 0 0 4 7 (-92904996507449) false = box14457_13_gram31_left := by decide +kernel

private def box14457_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram31_run0 0 0 4 7 (-92904996507449) true).map Grid.toRows)
private def box14457_13_gram31_right : Option (Grid 12) := box14457_13_gram31_rightRows.map Grid.ofRows
private theorem box14457_13_gram31_right_eq : splitChild? row14457Orientation.signs box14457_13_gram31_run0 0 0 4 7 (-92904996507449) true = box14457_13_gram31_right := by decide +kernel

private def box14457_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram31_left.bind (run row14457Orientation.signs 32 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b074408142b08490a094b07481939143804343104081421072b9b9a4a974b1748193914380434081a871849021304310a9b7b1a7ba748193914380434081849032604310))).map Grid.toRows)
private def box14457_13_gram32_run0 : Option (Grid 12) := box14457_13_gram32_run0Rows.map Grid.ofRows
private theorem box14457_13_gram32_run0_eq : (box14457_13_gram31_left.bind (run row14457Orientation.signs 32 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b074408142b08490a094b07481939143804343104081421072b9b9a4a974b1748193914380434081a871849021304310a9b7b1a7ba748193914380434081849032604310)) = box14457_13_gram32_run0 := by decide +kernel

private def box14457_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram32_run0.bind (run row14457Orientation.signs 21 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b0744081))).map Grid.toRows)
private def box14457_13_gram32_run32 : Option (Grid 12) := box14457_13_gram32_run32Rows.map Grid.ofRows
private theorem box14457_13_gram32_run32_eq : (box14457_13_gram32_run0.bind (run row14457Orientation.signs 21 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b0744081)) = box14457_13_gram32_run32 := by decide +kernel

private theorem box14457_13_gram32_run : box14457_13_gram31_left.bind (run row14457Orientation.signs 53 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b074408142b08490a094b07481939143804343104081421072b9b9a4a974b1748193914380434081a871849021304310a9b7b1a7ba748193914380434081849032604310) = box14457_13_gram32_run32 :=
  run_from_eq row14457Orientation.signs 32 21 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b074408142b08490a094b07481939143804343104081421072b9b9a4a974b1748193914380434081a871849021304310a9b7b1a7ba748193914380434081849032604310 box14457_13_gram32_run0_eq (box14457_13_gram32_run32_eq)

private def box14457_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram32_run32 0 0 3 4 (99021690459404) false).map Grid.toRows)
private def box14457_13_gram32_left : Option (Grid 12) := box14457_13_gram32_leftRows.map Grid.ofRows
private theorem box14457_13_gram32_left_eq : splitChild? row14457Orientation.signs box14457_13_gram32_run32 0 0 3 4 (99021690459404) false = box14457_13_gram32_left := by decide +kernel

private def box14457_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_13_gram32_run32 0 0 3 4 (99021690459404) true).map Grid.toRows)
private def box14457_13_gram32_right : Option (Grid 12) := box14457_13_gram32_rightRows.map Grid.ofRows
private theorem box14457_13_gram32_right_eq : splitChild? row14457Orientation.signs box14457_13_gram32_run32 0 0 3 4 (99021690459404) true = box14457_13_gram32_right := by decide +kernel

private def box14457_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram32_left.bind (run row14457Orientation.signs 31 0x429092a6a294423192b042b0213021b9b285b0928290324092a6b2854081423142b0b84082403240a230a394a084a874b074849381939143904380434031))).map Grid.toRows)
private def box14457_13_gram33_run0 : Option (Grid 12) := box14457_13_gram33_run0Rows.map Grid.ofRows
private theorem box14457_13_gram33_run0_eq : (box14457_13_gram32_left.bind (run row14457Orientation.signs 31 0x429092a6a294423192b042b0213021b9b285b0928290324092a6b2854081423142b0b84082403240a230a394a084a874b074849381939143904380434031)) = box14457_13_gram33_run0 := by decide +kernel

private theorem box14457_13_gram33_run : box14457_13_gram32_left.bind (run row14457Orientation.signs 31 0x429092a6a294423192b042b0213021b9b285b0928290324092a6b2854081423142b0b84082403240a230a394a084a874b074849381939143904380434031) = box14457_13_gram33_run0 :=
  box14457_13_gram33_run0_eq

def box14457_13_gram33 : Tree 12 := .close 31 0x429092a6a294423192b042b0213021b9b285b0928290324092a6b2854081423142b0b84082403240a230a394a084a874b074849381939143904380434031
private theorem box14457_13_gram33_checked : box14457_13_gram33.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box14457_13_gram33_run (by decide +kernel)

private def box14457_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram32_right.bind (run row14457Orientation.signs 32 0x2190924092a642a621a6a296a294619491439043617276a14231403142b092403240723021306120431021b960b992a6b285b8a4b6a4a294a1946194a874b07442b364a384937093a8439143b04390436032b34142314031824032402130))).map Grid.toRows)
private def box14457_13_gram34_run0 : Option (Grid 12) := box14457_13_gram34_run0Rows.map Grid.ofRows
private theorem box14457_13_gram34_run0_eq : (box14457_13_gram32_right.bind (run row14457Orientation.signs 32 0x2190924092a642a621a6a296a294619491439043617276a14231403142b092403240723021306120431021b960b992a6b285b8a4b6a4a294a1946194a874b07442b364a384937093a8439143b04390436032b34142314031824032402130)) = box14457_13_gram34_run0 := by decide +kernel

private def box14457_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram34_run0.bind (run row14457Orientation.signs 15 0x2190924092a642a621a6a296a294619491439043617276a14231403142b0))).map Grid.toRows)
private def box14457_13_gram34_run32 : Option (Grid 12) := box14457_13_gram34_run32Rows.map Grid.ofRows
private theorem box14457_13_gram34_run32_eq : (box14457_13_gram34_run0.bind (run row14457Orientation.signs 15 0x2190924092a642a621a6a296a294619491439043617276a14231403142b0)) = box14457_13_gram34_run32 := by decide +kernel

private theorem box14457_13_gram34_run : box14457_13_gram32_right.bind (run row14457Orientation.signs 47 0x2190924092a642a621a6a296a294619491439043617276a14231403142b092403240723021306120431021b960b992a6b285b8a4b6a4a294a1946194a874b07442b364a384937093a8439143b04390436032b34142314031824032402130) = box14457_13_gram34_run32 :=
  run_from_eq row14457Orientation.signs 32 15 0x2190924092a642a621a6a296a294619491439043617276a14231403142b092403240723021306120431021b960b992a6b285b8a4b6a4a294a1946194a874b07442b364a384937093a8439143b04390436032b34142314031824032402130 box14457_13_gram34_run0_eq (box14457_13_gram34_run32_eq)

def box14457_13_gram34 : Tree 12 := .close 47 0x2190924092a642a621a6a296a294619491439043617276a14231403142b092403240723021306120431021b960b992a6b285b8a4b6a4a294a1946194a874b07442b364a384937093a8439143b04390436032b34142314031824032402130
private theorem box14457_13_gram34_checked : box14457_13_gram34.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram34_run (by decide +kernel)

def box14457_13_gram32 : Tree 12 := .split 53 0x42313240213042313240213092a642313240a230a394423132402130408142b0849032404310b074408142b08490a094b07481939143804343104081421072b9b9a4a974b1748193914380434081a871849021304310a9b7b1a7ba748193914380434081849032604310 3 4 (99021690459404) box14457_13_gram33 box14457_13_gram34
private theorem box14457_13_gram32_checked : box14457_13_gram32.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram32_run box14457_13_gram32_left_eq box14457_13_gram32_right_eq box14457_13_gram33_checked box14457_13_gram34_checked

private def box14457_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram31_right.bind (run row14457Orientation.signs 32 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b84082403240a230723043104210b9a4a394a0947094a974b174819391438043408142b0849021304310a9b7b1a7ba749174b0748193914380434081849032604310))).map Grid.toRows)
private def box14457_13_gram35_run0 : Option (Grid 12) := box14457_13_gram35_run0Rows.map Grid.ofRows
private theorem box14457_13_gram35_run0_eq : (box14457_13_gram31_right.bind (run row14457Orientation.signs 32 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b84082403240a230723043104210b9a4a394a0947094a974b174819391438043408142b0849021304310a9b7b1a7ba749174b0748193914380434081849032604310)) = box14457_13_gram35_run0 := by decide +kernel

private def box14457_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram35_run0.bind (run row14457Orientation.signs 32 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b840))).map Grid.toRows)
private def box14457_13_gram35_run32 : Option (Grid 12) := box14457_13_gram35_run32Rows.map Grid.ofRows
private theorem box14457_13_gram35_run32_eq : (box14457_13_gram35_run0.bind (run row14457Orientation.signs 32 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b840)) = box14457_13_gram35_run32 := by decide +kernel

private def box14457_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram35_run32.bind (run row14457Orientation.signs 13 0x31203298219792a6a29682b572b4a294729442939231423142b0))).map Grid.toRows)
private def box14457_13_gram35_run64 : Option (Grid 12) := box14457_13_gram35_run64Rows.map Grid.ofRows
private theorem box14457_13_gram35_run64_eq : (box14457_13_gram35_run32.bind (run row14457Orientation.signs 13 0x31203298219792a6a29682b572b4a294729442939231423142b0)) = box14457_13_gram35_run64 := by decide +kernel

private theorem box14457_13_gram35_run : box14457_13_gram31_right.bind (run row14457Orientation.signs 77 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b84082403240a230723043104210b9a4a394a0947094a974b174819391438043408142b0849021304310a9b7b1a7ba749174b0748193914380434081849032604310) = box14457_13_gram35_run64 :=
  run_from_eq row14457Orientation.signs 32 45 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b84082403240a230723043104210b9a4a394a0947094a974b174819391438043408142b0849021304310a9b7b1a7ba749174b0748193914380434081849032604310 box14457_13_gram35_run0_eq (run_from_eq row14457Orientation.signs 32 13 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b840 box14457_13_gram35_run32_eq (box14457_13_gram35_run64_eq))

def box14457_13_gram35 : Tree 12 := .close 77 0x31203298219792a6a29682b572b4a294729442939231423142b0b2908290b8402130321021b992a6b285a294b074914380434081423142b08490b2908290b84032402130431021b992a6b2857094b0744081b04142318490b84082403240a230723043104210b9a4a394a0947094a974b174819391438043408142b0849021304310a9b7b1a7ba749174b0748193914380434081849032604310
private theorem box14457_13_gram35_checked : box14457_13_gram35.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram35_run (by decide +kernel)

def box14457_13_gram31 : Tree 12 := .split 24 0x819391438043603240818490326043106043603240818490819391438043431040818490326081939143804343104081 4 7 (-92904996507449) box14457_13_gram32 box14457_13_gram35
private theorem box14457_13_gram31_checked : box14457_13_gram31.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box14457_13_gram31_run box14457_13_gram31_left_eq box14457_13_gram31_right_eq box14457_13_gram32_checked box14457_13_gram35_checked

private def box14457_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_13_gram30_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310))).map Grid.toRows)
private def box14457_13_gram36_run0 : Option (Grid 12) := box14457_13_gram36_run0Rows.map Grid.ofRows
private theorem box14457_13_gram36_run0_eq : (box14457_13_gram30_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310)) = box14457_13_gram36_run0 := by decide +kernel

private theorem box14457_13_gram36_run : box14457_13_gram30_right.bind (run row14457Orientation.signs 6 0x837474838743874184904310) = box14457_13_gram36_run0 :=
  box14457_13_gram36_run0_eq

def box14457_13_gram36 : Tree 12 := .close 6 0x837474838743874184904310
private theorem box14457_13_gram36_checked : box14457_13_gram36.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box14457_13_gram36_run (by decide +kernel)

def box14457_13_gram30 : Tree 12 := .split 21 0x819391438043408184904310819391438043408184904310819391438043403143104031431040314310 4 7 (-79923843099921) box14457_13_gram31 box14457_13_gram36
private theorem box14457_13_gram30_checked : box14457_13_gram30.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram30_run box14457_13_gram30_left_eq box14457_13_gram30_right_eq box14457_13_gram31_checked box14457_13_gram36_checked

def box14457_13_gram24 : Tree 12 := .split 3 0xa8b7ba74b840 3 4 (86391295050799) box14457_13_gram25 box14457_13_gram30
private theorem box14457_13_gram24_checked : box14457_13_gram24.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_13_gram24_run box14457_13_gram24_left_eq box14457_13_gram24_right_eq box14457_13_gram25_checked box14457_13_gram30_checked

def box14457_13_gram0 : Tree 12 := .split 9 0xb0974081b0418490b697b19743814081a071 4 7 (-105886149914976) box14457_13_gram1 box14457_13_gram24
private theorem box14457_13_gram0_checked : box14457_13_gram0.checkToFrom row14457Orientation.signs (fun _ => false) box14457_13_start = true :=
  Tree.checkToFrom_split_eq box14457_13_gram0_run box14457_13_gram0_left_eq box14457_13_gram0_right_eq box14457_13_gram1_checked box14457_13_gram24_checked

def box14457_13 : CoherenceTree 12 := .box box14457_13_gram0

theorem box14457_13_checked : box14457_13.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14457Pattern) (s := row14457Orientation.signs) (cuts := row14457Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box14457_13_gram0)
    box14457_13_start_eq box14457_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
