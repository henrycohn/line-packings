module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.Bounds

/-! # Gram checks for row 14457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14457_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram0_left.bind (run row14457Orientation.signs 2 0x64974081))).map Grid.toRows)
private def box14457_15_gram1_run0 : Option (Grid 12) := box14457_15_gram1_run0Rows.map Grid.ofRows
private theorem box14457_15_gram1_run0_eq : (box14457_15_gram0_left.bind (run row14457Orientation.signs 2 0x64974081)) = box14457_15_gram1_run0 := by decide +kernel

private theorem box14457_15_gram1_run : box14457_15_gram0_left.bind (run row14457Orientation.signs 2 0x64974081) = box14457_15_gram1_run0 :=
  box14457_15_gram1_run0_eq

private def box14457_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram1_run0 0 0 3 4 (88455474637143) false).map Grid.toRows)
private def box14457_15_gram1_left : Option (Grid 12) := box14457_15_gram1_leftRows.map Grid.ofRows
private theorem box14457_15_gram1_left_eq : splitChild? row14457Orientation.signs box14457_15_gram1_run0 0 0 3 4 (88455474637143) false = box14457_15_gram1_left := by decide +kernel

private def box14457_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram1_run0 0 0 3 4 (88455474637143) true).map Grid.toRows)
private def box14457_15_gram1_right : Option (Grid 12) := box14457_15_gram1_rightRows.map Grid.ofRows
private theorem box14457_15_gram1_right_eq : splitChild? row14457Orientation.signs box14457_15_gram1_run0 0 0 3 4 (88455474637143) true = box14457_15_gram1_right := by decide +kernel

private def box14457_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram1_left.bind (run row14457Orientation.signs 14 0x3260b840b09781939143904343814081b0418490b197819391438043))).map Grid.toRows)
private def box14457_15_gram2_run0 : Option (Grid 12) := box14457_15_gram2_run0Rows.map Grid.ofRows
private theorem box14457_15_gram2_run0_eq : (box14457_15_gram1_left.bind (run row14457Orientation.signs 14 0x3260b840b09781939143904343814081b0418490b197819391438043)) = box14457_15_gram2_run0 := by decide +kernel

private theorem box14457_15_gram2_run : box14457_15_gram1_left.bind (run row14457Orientation.signs 14 0x3260b840b09781939143904343814081b0418490b197819391438043) = box14457_15_gram2_run0 :=
  box14457_15_gram2_run0_eq

private def box14457_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram2_run0 0 0 4 7 (-127349653327166) false).map Grid.toRows)
private def box14457_15_gram2_left : Option (Grid 12) := box14457_15_gram2_leftRows.map Grid.ofRows
private theorem box14457_15_gram2_left_eq : splitChild? row14457Orientation.signs box14457_15_gram2_run0 0 0 4 7 (-127349653327166) false = box14457_15_gram2_left := by decide +kernel

private def box14457_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram2_run0 0 0 4 7 (-127349653327166) true).map Grid.toRows)
private def box14457_15_gram2_right : Option (Grid 12) := box14457_15_gram2_rightRows.map Grid.ofRows
private theorem box14457_15_gram2_right_eq : splitChild? row14457Orientation.signs box14457_15_gram2_run0 0 0 4 7 (-127349653327166) true = box14457_15_gram2_right := by decide +kernel

private def box14457_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram2_left.bind (run row14457Orientation.signs 1 0x6497))).map Grid.toRows)
private def box14457_15_gram3_run0 : Option (Grid 12) := box14457_15_gram3_run0Rows.map Grid.ofRows
private theorem box14457_15_gram3_run0_eq : (box14457_15_gram2_left.bind (run row14457Orientation.signs 1 0x6497)) = box14457_15_gram3_run0 := by decide +kernel

private theorem box14457_15_gram3_run : box14457_15_gram2_left.bind (run row14457Orientation.signs 1 0x6497) = box14457_15_gram3_run0 :=
  box14457_15_gram3_run0_eq

private def box14457_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram3_run0 0 0 4 7 (-139453853402922) false).map Grid.toRows)
private def box14457_15_gram3_left : Option (Grid 12) := box14457_15_gram3_leftRows.map Grid.ofRows
private theorem box14457_15_gram3_left_eq : splitChild? row14457Orientation.signs box14457_15_gram3_run0 0 0 4 7 (-139453853402922) false = box14457_15_gram3_left := by decide +kernel

private def box14457_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram3_run0 0 0 4 7 (-139453853402922) true).map Grid.toRows)
private def box14457_15_gram3_right : Option (Grid 12) := box14457_15_gram3_rightRows.map Grid.ofRows
private theorem box14457_15_gram3_right_eq : splitChild? row14457Orientation.signs box14457_15_gram3_run0 0 0 4 7 (-139453853402922) true = box14457_15_gram3_right := by decide +kernel

private def box14457_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram3_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_15_gram4_run0 : Option (Grid 12) := box14457_15_gram4_run0Rows.map Grid.ofRows
private theorem box14457_15_gram4_run0_eq : (box14457_15_gram3_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_15_gram4_run0 := by decide +kernel

private theorem box14457_15_gram4_run : box14457_15_gram3_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_15_gram4_run0 :=
  box14457_15_gram4_run0_eq

def box14457_15_gram4 : Tree 12 := .close 1 0x7043
private theorem box14457_15_gram4_checked : box14457_15_gram4.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram4_run (by decide +kernel)

private def box14457_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram3_right.bind (run row14457Orientation.signs 20 0x32404210a8b742b0b8402130b074b093b3a7b0a7a3b4a0b4a084b093a8b7b3a7a3b4a0b4b6a4ba74))).map Grid.toRows)
private def box14457_15_gram5_run0 : Option (Grid 12) := box14457_15_gram5_run0Rows.map Grid.ofRows
private theorem box14457_15_gram5_run0_eq : (box14457_15_gram3_right.bind (run row14457Orientation.signs 20 0x32404210a8b742b0b8402130b074b093b3a7b0a7a3b4a0b4a084b093a8b7b3a7a3b4a0b4b6a4ba74)) = box14457_15_gram5_run0 := by decide +kernel

private theorem box14457_15_gram5_run : box14457_15_gram3_right.bind (run row14457Orientation.signs 20 0x32404210a8b742b0b8402130b074b093b3a7b0a7a3b4a0b4a084b093a8b7b3a7a3b4a0b4b6a4ba74) = box14457_15_gram5_run0 :=
  box14457_15_gram5_run0_eq

private def box14457_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram5_run0 0 0 3 4 (76439664898218) false).map Grid.toRows)
private def box14457_15_gram5_left : Option (Grid 12) := box14457_15_gram5_leftRows.map Grid.ofRows
private theorem box14457_15_gram5_left_eq : splitChild? row14457Orientation.signs box14457_15_gram5_run0 0 0 3 4 (76439664898218) false = box14457_15_gram5_left := by decide +kernel

private def box14457_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram5_run0 0 0 3 4 (76439664898218) true).map Grid.toRows)
private def box14457_15_gram5_right : Option (Grid 12) := box14457_15_gram5_rightRows.map Grid.ofRows
private theorem box14457_15_gram5_right_eq : splitChild? row14457Orientation.signs box14457_15_gram5_run0 0 0 3 4 (76439664898218) true = box14457_15_gram5_right := by decide +kernel

private def box14457_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram5_left.bind (run row14457Orientation.signs 32 0x42b04290429892b6b285b07470434381408190318290b940b840b69792b692a6b285a984b0748193709397839743874391439043804370434381b940b8408240a2304210a084a874b0748193409391438043438184312130))).map Grid.toRows)
private def box14457_15_gram6_run0 : Option (Grid 12) := box14457_15_gram6_run0Rows.map Grid.ofRows
private theorem box14457_15_gram6_run0_eq : (box14457_15_gram5_left.bind (run row14457Orientation.signs 32 0x42b04290429892b6b285b07470434381408190318290b940b840b69792b692a6b285a984b0748193709397839743874391439043804370434381b940b8408240a2304210a084a874b0748193409391438043438184312130)) = box14457_15_gram6_run0 := by decide +kernel

private def box14457_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram6_run0.bind (run row14457Orientation.signs 12 0x42b04290429892b6b285b07470434381408190318290b940))).map Grid.toRows)
private def box14457_15_gram6_run32 : Option (Grid 12) := box14457_15_gram6_run32Rows.map Grid.ofRows
private theorem box14457_15_gram6_run32_eq : (box14457_15_gram6_run0.bind (run row14457Orientation.signs 12 0x42b04290429892b6b285b07470434381408190318290b940)) = box14457_15_gram6_run32 := by decide +kernel

private theorem box14457_15_gram6_run : box14457_15_gram5_left.bind (run row14457Orientation.signs 44 0x42b04290429892b6b285b07470434381408190318290b940b840b69792b692a6b285a984b0748193709397839743874391439043804370434381b940b8408240a2304210a084a874b0748193409391438043438184312130) = box14457_15_gram6_run32 :=
  run_from_eq row14457Orientation.signs 32 12 0x42b04290429892b6b285b07470434381408190318290b940b840b69792b692a6b285a984b0748193709397839743874391439043804370434381b940b8408240a2304210a084a874b0748193409391438043438184312130 box14457_15_gram6_run0_eq (box14457_15_gram6_run32_eq)

def box14457_15_gram6 : Tree 12 := .close 44 0x42b04290429892b6b285b07470434381408190318290b940b840b69792b692a6b285a984b0748193709397839743874391439043804370434381b940b8408240a2304210a084a874b0748193409391438043438184312130
private theorem box14457_15_gram6_checked : box14457_15_gram6.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram6_run (by decide +kernel)

private def box14457_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram5_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_15_gram7_run0 : Option (Grid 12) := box14457_15_gram7_run0Rows.map Grid.ofRows
private theorem box14457_15_gram7_run0_eq : (box14457_15_gram5_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_15_gram7_run0 := by decide +kernel

private theorem box14457_15_gram7_run : box14457_15_gram5_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_15_gram7_run0 :=
  box14457_15_gram7_run0_eq

def box14457_15_gram7 : Tree 12 := .close 1 0x7043
private theorem box14457_15_gram7_checked : box14457_15_gram7.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram7_run (by decide +kernel)

def box14457_15_gram5 : Tree 12 := .split 20 0x32404210a8b742b0b8402130b074b093b3a7b0a7a3b4a0b4a084b093a8b7b3a7a3b4a0b4b6a4ba74 3 4 (76439664898218) box14457_15_gram6 box14457_15_gram7
private theorem box14457_15_gram5_checked : box14457_15_gram5.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram5_run box14457_15_gram5_left_eq box14457_15_gram5_right_eq box14457_15_gram6_checked box14457_15_gram7_checked

def box14457_15_gram3 : Tree 12 := .split 1 0x6497 4 7 (-139453853402922) box14457_15_gram4 box14457_15_gram5
private theorem box14457_15_gram3_checked : box14457_15_gram3.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram3_run box14457_15_gram3_left_eq box14457_15_gram3_right_eq box14457_15_gram4_checked box14457_15_gram5_checked

private theorem box14457_15_gram8_run : box14457_15_gram2_right.bind (run row14457Orientation.signs 0 0x0) = box14457_15_gram2_right :=
  run_from_zero row14457Orientation.signs 0 box14457_15_gram2_right

private def box14457_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram2_right 0 0 4 7 (-115245453251410) false).map Grid.toRows)
private def box14457_15_gram8_left : Option (Grid 12) := box14457_15_gram8_leftRows.map Grid.ofRows
private theorem box14457_15_gram8_left_eq : splitChild? row14457Orientation.signs box14457_15_gram2_right 0 0 4 7 (-115245453251410) false = box14457_15_gram8_left := by decide +kernel

private def box14457_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram2_right 0 0 4 7 (-115245453251410) true).map Grid.toRows)
private def box14457_15_gram8_right : Option (Grid 12) := box14457_15_gram8_rightRows.map Grid.ofRows
private theorem box14457_15_gram8_right_eq : splitChild? row14457Orientation.signs box14457_15_gram2_right 0 0 4 7 (-115245453251410) true = box14457_15_gram8_right := by decide +kernel

private def box14457_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram8_left.bind (run row14457Orientation.signs 10 0x213032404210213042b0a8b76497a0b4ba74b074))).map Grid.toRows)
private def box14457_15_gram9_run0 : Option (Grid 12) := box14457_15_gram9_run0Rows.map Grid.ofRows
private theorem box14457_15_gram9_run0_eq : (box14457_15_gram8_left.bind (run row14457Orientation.signs 10 0x213032404210213042b0a8b76497a0b4ba74b074)) = box14457_15_gram9_run0 := by decide +kernel

private theorem box14457_15_gram9_run : box14457_15_gram8_left.bind (run row14457Orientation.signs 10 0x213032404210213042b0a8b76497a0b4ba74b074) = box14457_15_gram9_run0 :=
  box14457_15_gram9_run0_eq

private def box14457_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram9_run0 0 0 3 4 (76439664898218) false).map Grid.toRows)
private def box14457_15_gram9_left : Option (Grid 12) := box14457_15_gram9_leftRows.map Grid.ofRows
private theorem box14457_15_gram9_left_eq : splitChild? row14457Orientation.signs box14457_15_gram9_run0 0 0 3 4 (76439664898218) false = box14457_15_gram9_left := by decide +kernel

private def box14457_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram9_run0 0 0 3 4 (76439664898218) true).map Grid.toRows)
private def box14457_15_gram9_right : Option (Grid 12) := box14457_15_gram9_rightRows.map Grid.ofRows
private theorem box14457_15_gram9_right_eq : splitChild? row14457Orientation.signs box14457_15_gram9_run0 0 0 3 4 (76439664898218) true = box14457_15_gram9_right := by decide +kernel

private def box14457_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram9_left.bind (run row14457Orientation.signs 32 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a230421042a681936193914390438043a3814381a260a23021306098a0b476a46194a984a384a184a084a874b07464938193409386439143804360324381843132404210))).map Grid.toRows)
private def box14457_15_gram10_run0 : Option (Grid 12) := box14457_15_gram10_run0Rows.map Grid.ofRows
private theorem box14457_15_gram10_run0_eq : (box14457_15_gram9_left.bind (run row14457Orientation.signs 32 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a230421042a681936193914390438043a3814381a260a23021306098a0b476a46194a984a384a184a084a874b07464938193409386439143804360324381843132404210)) = box14457_15_gram10_run0 := by decide +kernel

private def box14457_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram10_run0.bind (run row14457Orientation.signs 32 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a2304210))).map Grid.toRows)
private def box14457_15_gram10_run32 : Option (Grid 12) := box14457_15_gram10_run32Rows.map Grid.ofRows
private theorem box14457_15_gram10_run32_eq : (box14457_15_gram10_run0.bind (run row14457Orientation.signs 32 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a2304210)) = box14457_15_gram10_run32 := by decide +kernel

private def box14457_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram10_run32.bind (run row14457Orientation.signs 2 0x74b242b0))).map Grid.toRows)
private def box14457_15_gram10_run64 : Option (Grid 12) := box14457_15_gram10_run64Rows.map Grid.ofRows
private theorem box14457_15_gram10_run64_eq : (box14457_15_gram10_run32.bind (run row14457Orientation.signs 2 0x74b242b0)) = box14457_15_gram10_run64 := by decide +kernel

private theorem box14457_15_gram10_run : box14457_15_gram9_left.bind (run row14457Orientation.signs 66 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a230421042a681936193914390438043a3814381a260a23021306098a0b476a46194a984a384a184a084a874b07464938193409386439143804360324381843132404210) = box14457_15_gram10_run64 :=
  run_from_eq row14457Orientation.signs 32 34 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a230421042a681936193914390438043a3814381a260a23021306098a0b476a46194a984a384a184a084a874b07464938193409386439143804360324381843132404210 box14457_15_gram10_run0_eq (run_from_eq row14457Orientation.signs 32 2 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a2304210 box14457_15_gram10_run32_eq (box14457_15_gram10_run64_eq))

def box14457_15_gram10 : Tree 12 := .close 66 0x74b242b07290429092b6b2857263426376a182903290b940b8403240619792b692a642a6b285b6a46194b07464939143804376a1438140819031b940b8408240a230421042a681936193914390438043a3814381a260a23021306098a0b476a46194a984a384a184a084a874b07464938193409386439143804360324381843132404210
private theorem box14457_15_gram10_checked : box14457_15_gram10.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram10_run (by decide +kernel)

private def box14457_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram9_right.bind (run row14457Orientation.signs 32 0x42313240213042313240213042313240213042313240213042313240213042a642318490b9403240a230a0b4b074b04390434081a37481939143804342314210))).map Grid.toRows)
private def box14457_15_gram11_run0 : Option (Grid 12) := box14457_15_gram11_run0Rows.map Grid.ofRows
private theorem box14457_15_gram11_run0_eq : (box14457_15_gram9_right.bind (run row14457Orientation.signs 32 0x42313240213042313240213042313240213042313240213042313240213042a642318490b9403240a230a0b4b074b04390434081a37481939143804342314210)) = box14457_15_gram11_run0 := by decide +kernel

private theorem box14457_15_gram11_run : box14457_15_gram9_right.bind (run row14457Orientation.signs 32 0x42313240213042313240213042313240213042313240213042313240213042a642318490b9403240a230a0b4b074b04390434081a37481939143804342314210) = box14457_15_gram11_run0 :=
  box14457_15_gram11_run0_eq

private def box14457_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram11_run0 0 0 4 7 (-121297553289288) false).map Grid.toRows)
private def box14457_15_gram11_left : Option (Grid 12) := box14457_15_gram11_leftRows.map Grid.ofRows
private theorem box14457_15_gram11_left_eq : splitChild? row14457Orientation.signs box14457_15_gram11_run0 0 0 4 7 (-121297553289288) false = box14457_15_gram11_left := by decide +kernel

private def box14457_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram11_run0 0 0 4 7 (-121297553289288) true).map Grid.toRows)
private def box14457_15_gram11_right : Option (Grid 12) := box14457_15_gram11_rightRows.map Grid.ofRows
private theorem box14457_15_gram11_right_eq : splitChild? row14457Orientation.signs box14457_15_gram11_run0 0 0 4 7 (-121297553289288) true = box14457_15_gram11_right := by decide +kernel

private def box14457_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram11_left.bind (run row14457Orientation.signs 32 0xb0a6b096a0b460b2b692b092b962b63292b0b290b940324092b642a6b285b6a46094b0928290b940a230b697649792b692a6b285a0b4b8a4b6a4a984ba74a874b374a374b074879397839743874370438240))).map Grid.toRows)
private def box14457_15_gram12_run0 : Option (Grid 12) := box14457_15_gram12_run0Rows.map Grid.ofRows
private theorem box14457_15_gram12_run0_eq : (box14457_15_gram11_left.bind (run row14457Orientation.signs 32 0xb0a6b096a0b460b2b692b092b962b63292b0b290b940324092b642a6b285b6a46094b0928290b940a230b697649792b692a6b285a0b4b8a4b6a4a984ba74a874b374a374b074879397839743874370438240)) = box14457_15_gram12_run0 := by decide +kernel

private def box14457_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram12_run0.bind (run row14457Orientation.signs 9 0xb0a6b096a0b460b2b692b092b962b63292b0))).map Grid.toRows)
private def box14457_15_gram12_run32 : Option (Grid 12) := box14457_15_gram12_run32Rows.map Grid.ofRows
private theorem box14457_15_gram12_run32_eq : (box14457_15_gram12_run0.bind (run row14457Orientation.signs 9 0xb0a6b096a0b460b2b692b092b962b63292b0)) = box14457_15_gram12_run32 := by decide +kernel

private theorem box14457_15_gram12_run : box14457_15_gram11_left.bind (run row14457Orientation.signs 41 0xb0a6b096a0b460b2b692b092b962b63292b0b290b940324092b642a6b285b6a46094b0928290b940a230b697649792b692a6b285a0b4b8a4b6a4a984ba74a874b374a374b074879397839743874370438240) = box14457_15_gram12_run32 :=
  run_from_eq row14457Orientation.signs 32 9 0xb0a6b096a0b460b2b692b092b962b63292b0b290b940324092b642a6b285b6a46094b0928290b940a230b697649792b692a6b285a0b4b8a4b6a4a984ba74a874b374a374b074879397839743874370438240 box14457_15_gram12_run0_eq (box14457_15_gram12_run32_eq)

def box14457_15_gram12 : Tree 12 := .close 41 0xb0a6b096a0b460b2b692b092b962b63292b0b290b940324092b642a6b285b6a46094b0928290b940a230b697649792b692a6b285a0b4b8a4b6a4a984ba74a874b374a374b074879397839743874370438240
private theorem box14457_15_gram12_checked : box14457_15_gram12.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram12_run (by decide +kernel)

private def box14457_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram11_right.bind (run row14457Orientation.signs 31 0xb6323241b6904290b94092b64296b28560b2b092b63292b08290213092b6b285b9408240324092a642a6a230a0b4b8a4b6a4a984ba74a874b374a374b074))).map Grid.toRows)
private def box14457_15_gram13_run0 : Option (Grid 12) := box14457_15_gram13_run0Rows.map Grid.ofRows
private theorem box14457_15_gram13_run0_eq : (box14457_15_gram11_right.bind (run row14457Orientation.signs 31 0xb6323241b6904290b94092b64296b28560b2b092b63292b08290213092b6b285b9408240324092a642a6a230a0b4b8a4b6a4a984ba74a874b374a374b074)) = box14457_15_gram13_run0 := by decide +kernel

private theorem box14457_15_gram13_run : box14457_15_gram11_right.bind (run row14457Orientation.signs 31 0xb6323241b6904290b94092b64296b28560b2b092b63292b08290213092b6b285b9408240324092a642a6a230a0b4b8a4b6a4a984ba74a874b374a374b074) = box14457_15_gram13_run0 :=
  box14457_15_gram13_run0_eq

def box14457_15_gram13 : Tree 12 := .close 31 0xb6323241b6904290b94092b64296b28560b2b092b63292b08290213092b6b285b9408240324092a642a6a230a0b4b8a4b6a4a984ba74a874b374a374b074
private theorem box14457_15_gram13_checked : box14457_15_gram13.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram13_run (by decide +kernel)

def box14457_15_gram11 : Tree 12 := .split 32 0x42313240213042313240213042313240213042313240213042313240213042a642318490b9403240a230a0b4b074b04390434081a37481939143804342314210 4 7 (-121297553289288) box14457_15_gram12 box14457_15_gram13
private theorem box14457_15_gram11_checked : box14457_15_gram11.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram11_run box14457_15_gram11_left_eq box14457_15_gram11_right_eq box14457_15_gram12_checked box14457_15_gram13_checked

def box14457_15_gram9 : Tree 12 := .split 10 0x213032404210213042b0a8b76497a0b4ba74b074 3 4 (76439664898218) box14457_15_gram10 box14457_15_gram11
private theorem box14457_15_gram9_checked : box14457_15_gram9.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram9_run box14457_15_gram9_left_eq box14457_15_gram9_right_eq box14457_15_gram10_checked box14457_15_gram11_checked

private def box14457_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram8_right.bind (run row14457Orientation.signs 15 0x213032404210213032404210213032404210213042b0a8b776a4ba74b074))).map Grid.toRows)
private def box14457_15_gram14_run0 : Option (Grid 12) := box14457_15_gram14_run0Rows.map Grid.ofRows
private theorem box14457_15_gram14_run0_eq : (box14457_15_gram8_right.bind (run row14457Orientation.signs 15 0x213032404210213032404210213032404210213042b0a8b776a4ba74b074)) = box14457_15_gram14_run0 := by decide +kernel

private theorem box14457_15_gram14_run : box14457_15_gram8_right.bind (run row14457Orientation.signs 15 0x213032404210213032404210213032404210213042b0a8b776a4ba74b074) = box14457_15_gram14_run0 :=
  box14457_15_gram14_run0_eq

private def box14457_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram14_run0 0 0 3 4 (76439664898218) false).map Grid.toRows)
private def box14457_15_gram14_left : Option (Grid 12) := box14457_15_gram14_leftRows.map Grid.ofRows
private theorem box14457_15_gram14_left_eq : splitChild? row14457Orientation.signs box14457_15_gram14_run0 0 0 3 4 (76439664898218) false = box14457_15_gram14_left := by decide +kernel

private def box14457_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram14_run0 0 0 3 4 (76439664898218) true).map Grid.toRows)
private def box14457_15_gram14_right : Option (Grid 12) := box14457_15_gram14_rightRows.map Grid.ofRows
private theorem box14457_15_gram14_right_eq : splitChild? row14457Orientation.signs box14457_15_gram14_run0 0 0 3 4 (76439664898218) true = box14457_15_gram14_right := by decide +kernel

private def box14457_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram14_left.bind (run row14457Orientation.signs 32 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940b8402130609892b6b285b6a46493819386438243914390438043438192b042b0b940b840824032404210a184a874b07464938193409391439043804343818431))).map Grid.toRows)
private def box14457_15_gram15_run0 : Option (Grid 12) := box14457_15_gram15_run0Rows.map Grid.ofRows
private theorem box14457_15_gram15_run0_eq : (box14457_15_gram14_left.bind (run row14457Orientation.signs 32 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940b8402130609892b6b285b6a46493819386438243914390438043438192b042b0b940b840824032404210a184a874b07464938193409391439043804343818431)) = box14457_15_gram15_run0 := by decide +kernel

private def box14457_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram15_run0.bind (run row14457Orientation.signs 32 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940))).map Grid.toRows)
private def box14457_15_gram15_run32 : Option (Grid 12) := box14457_15_gram15_run32Rows.map Grid.ofRows
private theorem box14457_15_gram15_run32_eq : (box14457_15_gram15_run0.bind (run row14457Orientation.signs 32 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940)) = box14457_15_gram15_run32 := by decide +kernel

private def box14457_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram15_run32.bind (run row14457Orientation.signs 7 0x704374b27290429072b992b64296))).map Grid.toRows)
private def box14457_15_gram15_run64 : Option (Grid 12) := box14457_15_gram15_run64Rows.map Grid.ofRows
private theorem box14457_15_gram15_run64_eq : (box14457_15_gram15_run32.bind (run row14457Orientation.signs 7 0x704374b27290429072b992b64296)) = box14457_15_gram15_run64 := by decide +kernel

private theorem box14457_15_gram15_run : box14457_15_gram14_left.bind (run row14457Orientation.signs 71 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940b8402130609892b6b285b6a46493819386438243914390438043438192b042b0b940b840824032404210a184a874b07464938193409391439043804343818431) = box14457_15_gram15_run64 :=
  run_from_eq row14457Orientation.signs 32 39 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940b8402130609892b6b285b6a46493819386438243914390438043438192b042b0b940b840824032404210a184a874b07464938193409391439043804343818431 box14457_15_gram15_run0_eq (run_from_eq row14457Orientation.signs 32 7 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940 box14457_15_gram15_run32_eq (box14457_15_gram15_run64_eq))

def box14457_15_gram15 : Tree 12 := .close 71 0x704374b27290429072b992b64296b28570b47263b092b63276a143814081903192b082903290b940b840b340324092b6b285b6a46194b0746493819391438043b06243814281408190318290b940b8402130609892b6b285b6a46493819386438243914390438043438192b042b0b940b840824032404210a184a874b07464938193409391439043804343818431
private theorem box14457_15_gram15_checked : box14457_15_gram15.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram15_run (by decide +kernel)

private def box14457_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram14_right.bind (run row14457Orientation.signs 10 0xb1a7a184a8744081849064938193914390438043))).map Grid.toRows)
private def box14457_15_gram16_run0 : Option (Grid 12) := box14457_15_gram16_run0Rows.map Grid.ofRows
private theorem box14457_15_gram16_run0_eq : (box14457_15_gram14_right.bind (run row14457Orientation.signs 10 0xb1a7a184a8744081849064938193914390438043)) = box14457_15_gram16_run0 := by decide +kernel

private theorem box14457_15_gram16_run : box14457_15_gram14_right.bind (run row14457Orientation.signs 10 0xb1a7a184a8744081849064938193914390438043) = box14457_15_gram16_run0 :=
  box14457_15_gram16_run0_eq

private def box14457_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram16_run0 0 0 4 7 (-109193353213532) false).map Grid.toRows)
private def box14457_15_gram16_left : Option (Grid 12) := box14457_15_gram16_leftRows.map Grid.ofRows
private theorem box14457_15_gram16_left_eq : splitChild? row14457Orientation.signs box14457_15_gram16_run0 0 0 4 7 (-109193353213532) false = box14457_15_gram16_left := by decide +kernel

private def box14457_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram16_run0 0 0 4 7 (-109193353213532) true).map Grid.toRows)
private def box14457_15_gram16_right : Option (Grid 12) := box14457_15_gram16_rightRows.map Grid.ofRows
private theorem box14457_15_gram16_right_eq : splitChild? row14457Orientation.signs box14457_15_gram16_run0 0 0 4 7 (-109193353213532) true = box14457_15_gram16_right := by decide +kernel

private def box14457_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram16_left.bind (run row14457Orientation.signs 32 0xb2a9a9b692b6a296b285b692b63292b0b2908290324092b64296b285b092423192b08290213092b6b285b9a4a97482403240a9b742a6423192b0b9403240a230a0b4b8a4b6a4ba74a874b374a374b0744231))).map Grid.toRows)
private def box14457_15_gram17_run0 : Option (Grid 12) := box14457_15_gram17_run0Rows.map Grid.ofRows
private theorem box14457_15_gram17_run0_eq : (box14457_15_gram16_left.bind (run row14457Orientation.signs 32 0xb2a9a9b692b6a296b285b692b63292b0b2908290324092b64296b285b092423192b08290213092b6b285b9a4a97482403240a9b742a6423192b0b9403240a230a0b4b8a4b6a4ba74a874b374a374b0744231)) = box14457_15_gram17_run0 := by decide +kernel

private def box14457_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram17_run0.bind (run row14457Orientation.signs 9 0xb2a9a9b692b6a296b285b692b63292b0b290))).map Grid.toRows)
private def box14457_15_gram17_run32 : Option (Grid 12) := box14457_15_gram17_run32Rows.map Grid.ofRows
private theorem box14457_15_gram17_run32_eq : (box14457_15_gram17_run0.bind (run row14457Orientation.signs 9 0xb2a9a9b692b6a296b285b692b63292b0b290)) = box14457_15_gram17_run32 := by decide +kernel

private theorem box14457_15_gram17_run : box14457_15_gram16_left.bind (run row14457Orientation.signs 41 0xb2a9a9b692b6a296b285b692b63292b0b2908290324092b64296b285b092423192b08290213092b6b285b9a4a97482403240a9b742a6423192b0b9403240a230a0b4b8a4b6a4ba74a874b374a374b0744231) = box14457_15_gram17_run32 :=
  run_from_eq row14457Orientation.signs 32 9 0xb2a9a9b692b6a296b285b692b63292b0b2908290324092b64296b285b092423192b08290213092b6b285b9a4a97482403240a9b742a6423192b0b9403240a230a0b4b8a4b6a4ba74a874b374a374b0744231 box14457_15_gram17_run0_eq (box14457_15_gram17_run32_eq)

def box14457_15_gram17 : Tree 12 := .close 41 0xb2a9a9b692b6a296b285b692b63292b0b2908290324092b64296b285b092423192b08290213092b6b285b9a4a97482403240a9b742a6423192b0b9403240a230a0b4b8a4b6a4ba74a874b374a374b0744231
private theorem box14457_15_gram17_checked : box14457_15_gram17.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram17_run (by decide +kernel)

private def box14457_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram16_right.bind (run row14457Orientation.signs 32 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b092423192b082903240213092a6b285423182403240a2302130b9a4a394a974a081b341423142b0b84032402130a9b7a1b4a0b4b6a4ba74b974a874b174b07442313240))).map Grid.toRows)
private def box14457_15_gram18_run0 : Option (Grid 12) := box14457_15_gram18_run0Rows.map Grid.ofRows
private theorem box14457_15_gram18_run0_eq : (box14457_15_gram16_right.bind (run row14457Orientation.signs 32 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b092423192b082903240213092a6b285423182403240a2302130b9a4a394a974a081b341423142b0b84032402130a9b7a1b4a0b4b6a4ba74b974a874b174b07442313240)) = box14457_15_gram18_run0 := by decide +kernel

private def box14457_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram18_run0.bind (run row14457Orientation.signs 18 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b0924231))).map Grid.toRows)
private def box14457_15_gram18_run32 : Option (Grid 12) := box14457_15_gram18_run32Rows.map Grid.ofRows
private theorem box14457_15_gram18_run32_eq : (box14457_15_gram18_run0.bind (run row14457Orientation.signs 18 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b0924231)) = box14457_15_gram18_run32 := by decide +kernel

private theorem box14457_15_gram18_run : box14457_15_gram16_right.bind (run row14457Orientation.signs 50 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b092423192b082903240213092a6b285423182403240a2302130b9a4a394a974a081b341423142b0b84032402130a9b7a1b4a0b4b6a4ba74b974a874b174b07442313240) = box14457_15_gram18_run32 :=
  run_from_eq row14457Orientation.signs 32 18 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b092423192b082903240213092a6b285423182403240a2302130b9a4a394a974a081b341423142b0b84032402130a9b7a1b4a0b4b6a4ba74b974a874b174b07442313240 box14457_15_gram18_run0_eq (box14457_15_gram18_run32_eq)

def box14457_15_gram18 : Tree 12 := .close 50 0x20b992b6b285b6a48243b632643242314290b8403240213092b642a6a296b285b092423192b082903240213092a6b285423182403240a2302130b9a4a394a974a081b341423142b0b84032402130a9b7a1b4a0b4b6a4ba74b974a874b174b07442313240
private theorem box14457_15_gram18_checked : box14457_15_gram18.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram18_run (by decide +kernel)

def box14457_15_gram16 : Tree 12 := .split 10 0xb1a7a184a8744081849064938193914390438043 4 7 (-109193353213532) box14457_15_gram17 box14457_15_gram18
private theorem box14457_15_gram16_checked : box14457_15_gram16.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram16_run box14457_15_gram16_left_eq box14457_15_gram16_right_eq box14457_15_gram17_checked box14457_15_gram18_checked

def box14457_15_gram14 : Tree 12 := .split 15 0x213032404210213032404210213032404210213042b0a8b776a4ba74b074 3 4 (76439664898218) box14457_15_gram15 box14457_15_gram16
private theorem box14457_15_gram14_checked : box14457_15_gram14.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram14_run box14457_15_gram14_left_eq box14457_15_gram14_right_eq box14457_15_gram15_checked box14457_15_gram16_checked

def box14457_15_gram8 : Tree 12 := .split 0 0x0 4 7 (-115245453251410) box14457_15_gram9 box14457_15_gram14
private theorem box14457_15_gram8_checked : box14457_15_gram8.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram8_run box14457_15_gram8_left_eq box14457_15_gram8_right_eq box14457_15_gram9_checked box14457_15_gram14_checked

def box14457_15_gram2 : Tree 12 := .split 14 0x3260b840b09781939143904343814081b0418490b197819391438043 4 7 (-127349653327166) box14457_15_gram3 box14457_15_gram8
private theorem box14457_15_gram2_checked : box14457_15_gram2.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram2_run box14457_15_gram2_left_eq box14457_15_gram2_right_eq box14457_15_gram3_checked box14457_15_gram8_checked

private def box14457_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram1_right.bind (run row14457Orientation.signs 8 0xb041b197914343104031431040314310))).map Grid.toRows)
private def box14457_15_gram19_run0 : Option (Grid 12) := box14457_15_gram19_run0Rows.map Grid.ofRows
private theorem box14457_15_gram19_run0_eq : (box14457_15_gram1_right.bind (run row14457Orientation.signs 8 0xb041b197914343104031431040314310)) = box14457_15_gram19_run0 := by decide +kernel

private theorem box14457_15_gram19_run : box14457_15_gram1_right.bind (run row14457Orientation.signs 8 0xb041b197914343104031431040314310) = box14457_15_gram19_run0 :=
  box14457_15_gram19_run0_eq

private def box14457_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram19_run0 0 0 4 7 (-119878514172385) false).map Grid.toRows)
private def box14457_15_gram19_left : Option (Grid 12) := box14457_15_gram19_leftRows.map Grid.ofRows
private theorem box14457_15_gram19_left_eq : splitChild? row14457Orientation.signs box14457_15_gram19_run0 0 0 4 7 (-119878514172385) false = box14457_15_gram19_left := by decide +kernel

private def box14457_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram19_run0 0 0 4 7 (-119878514172385) true).map Grid.toRows)
private def box14457_15_gram19_right : Option (Grid 12) := box14457_15_gram19_rightRows.map Grid.ofRows
private theorem box14457_15_gram19_right_eq : splitChild? row14457Orientation.signs box14457_15_gram19_run0 0 0 4 7 (-119878514172385) true = box14457_15_gram19_right := by decide +kernel

private def box14457_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram19_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_15_gram20_run0 : Option (Grid 12) := box14457_15_gram20_run0Rows.map Grid.ofRows
private theorem box14457_15_gram20_run0_eq : (box14457_15_gram19_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_15_gram20_run0 := by decide +kernel

private theorem box14457_15_gram20_run : box14457_15_gram19_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_15_gram20_run0 :=
  box14457_15_gram20_run0_eq

def box14457_15_gram20 : Tree 12 := .close 1 0x7043
private theorem box14457_15_gram20_checked : box14457_15_gram20.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram20_run (by decide +kernel)

private def box14457_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram19_right.bind (run row14457Orientation.signs 1 0x3260))).map Grid.toRows)
private def box14457_15_gram21_run0 : Option (Grid 12) := box14457_15_gram21_run0Rows.map Grid.ofRows
private theorem box14457_15_gram21_run0_eq : (box14457_15_gram19_right.bind (run row14457Orientation.signs 1 0x3260)) = box14457_15_gram21_run0 := by decide +kernel

private theorem box14457_15_gram21_run : box14457_15_gram19_right.bind (run row14457Orientation.signs 1 0x3260) = box14457_15_gram21_run0 :=
  box14457_15_gram21_run0_eq

private def box14457_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram21_run0 0 0 3 4 (100917725577443) false).map Grid.toRows)
private def box14457_15_gram21_left : Option (Grid 12) := box14457_15_gram21_leftRows.map Grid.ofRows
private theorem box14457_15_gram21_left_eq : splitChild? row14457Orientation.signs box14457_15_gram21_run0 0 0 3 4 (100917725577443) false = box14457_15_gram21_left := by decide +kernel

private def box14457_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram21_run0 0 0 3 4 (100917725577443) true).map Grid.toRows)
private def box14457_15_gram21_right : Option (Grid 12) := box14457_15_gram21_rightRows.map Grid.ofRows
private theorem box14457_15_gram21_right_eq : splitChild? row14457Orientation.signs box14457_15_gram21_run0 0 0 3 4 (100917725577443) true = box14457_15_gram21_right := by decide +kernel

private def box14457_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram21_left.bind (run row14457Orientation.signs 28 0x423121303240423132402130423132402130423142b03240b074b0439043408142b04210b097849381939143b04390438043704340312130))).map Grid.toRows)
private def box14457_15_gram22_run0 : Option (Grid 12) := box14457_15_gram22_run0Rows.map Grid.ofRows
private theorem box14457_15_gram22_run0_eq : (box14457_15_gram21_left.bind (run row14457Orientation.signs 28 0x423121303240423132402130423132402130423142b03240b074b0439043408142b04210b097849381939143b04390438043704340312130)) = box14457_15_gram22_run0 := by decide +kernel

private theorem box14457_15_gram22_run : box14457_15_gram21_left.bind (run row14457Orientation.signs 28 0x423121303240423132402130423132402130423142b03240b074b0439043408142b04210b097849381939143b04390438043704340312130) = box14457_15_gram22_run0 :=
  box14457_15_gram22_run0_eq

private def box14457_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram22_run0 0 0 4 7 (-111509883674020) false).map Grid.toRows)
private def box14457_15_gram22_left : Option (Grid 12) := box14457_15_gram22_leftRows.map Grid.ofRows
private theorem box14457_15_gram22_left_eq : splitChild? row14457Orientation.signs box14457_15_gram22_run0 0 0 4 7 (-111509883674020) false = box14457_15_gram22_left := by decide +kernel

private def box14457_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram22_run0 0 0 4 7 (-111509883674020) true).map Grid.toRows)
private def box14457_15_gram22_right : Option (Grid 12) := box14457_15_gram22_rightRows.map Grid.ofRows
private theorem box14457_15_gram22_right_eq : splitChild? row14457Orientation.signs box14457_15_gram22_run0 0 0 4 7 (-111509883674020) true = box14457_15_gram22_right := by decide +kernel

private def box14457_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram22_left.bind (run row14457Orientation.signs 19 0x429092a642a6a974a2634231a2302130a9b7a0b4ba74b974a374b07497839743874370433240))).map Grid.toRows)
private def box14457_15_gram23_run0 : Option (Grid 12) := box14457_15_gram23_run0Rows.map Grid.ofRows
private theorem box14457_15_gram23_run0_eq : (box14457_15_gram22_left.bind (run row14457Orientation.signs 19 0x429092a642a6a974a2634231a2302130a9b7a0b4ba74b974a374b07497839743874370433240)) = box14457_15_gram23_run0 := by decide +kernel

private theorem box14457_15_gram23_run : box14457_15_gram22_left.bind (run row14457Orientation.signs 19 0x429092a642a6a974a2634231a2302130a9b7a0b4ba74b974a374b07497839743874370433240) = box14457_15_gram23_run0 :=
  box14457_15_gram23_run0_eq

def box14457_15_gram23 : Tree 12 := .close 19 0x429092a642a6a974a2634231a2302130a9b7a0b4ba74b974a374b07497839743874370433240
private theorem box14457_15_gram23_checked : box14457_15_gram23.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram23_run (by decide +kernel)

private def box14457_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram22_right.bind (run row14457Orientation.signs 23 0x20b992a6b285a2b482414290924042a6a29692b092a6b285b9a4a974b8408240a230a9b7a0b4ba74b974a374b074))).map Grid.toRows)
private def box14457_15_gram24_run0 : Option (Grid 12) := box14457_15_gram24_run0Rows.map Grid.ofRows
private theorem box14457_15_gram24_run0_eq : (box14457_15_gram22_right.bind (run row14457Orientation.signs 23 0x20b992a6b285a2b482414290924042a6a29692b092a6b285b9a4a974b8408240a230a9b7a0b4ba74b974a374b074)) = box14457_15_gram24_run0 := by decide +kernel

private theorem box14457_15_gram24_run : box14457_15_gram22_right.bind (run row14457Orientation.signs 23 0x20b992a6b285a2b482414290924042a6a29692b092a6b285b9a4a974b8408240a230a9b7a0b4ba74b974a374b074) = box14457_15_gram24_run0 :=
  box14457_15_gram24_run0_eq

def box14457_15_gram24 : Tree 12 := .close 23 0x20b992a6b285a2b482414290924042a6a29692b092a6b285b9a4a974b8408240a230a9b7a0b4ba74b974a374b074
private theorem box14457_15_gram24_checked : box14457_15_gram24.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram24_run (by decide +kernel)

def box14457_15_gram22 : Tree 12 := .split 28 0x423121303240423132402130423132402130423142b03240b074b0439043408142b04210b097849381939143b04390438043704340312130 4 7 (-111509883674020) box14457_15_gram23 box14457_15_gram24
private theorem box14457_15_gram22_checked : box14457_15_gram22.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram22_run box14457_15_gram22_left_eq box14457_15_gram22_right_eq box14457_15_gram23_checked box14457_15_gram24_checked

private def box14457_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram21_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_15_gram25_run0 : Option (Grid 12) := box14457_15_gram25_run0Rows.map Grid.ofRows
private theorem box14457_15_gram25_run0_eq : (box14457_15_gram21_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_15_gram25_run0 := by decide +kernel

private theorem box14457_15_gram25_run : box14457_15_gram21_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_15_gram25_run0 :=
  box14457_15_gram25_run0_eq

def box14457_15_gram25 : Tree 12 := .close 1 0x7043
private theorem box14457_15_gram25_checked : box14457_15_gram25.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram25_run (by decide +kernel)

def box14457_15_gram21 : Tree 12 := .split 1 0x3260 3 4 (100917725577443) box14457_15_gram22 box14457_15_gram25
private theorem box14457_15_gram21_checked : box14457_15_gram21.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram21_run box14457_15_gram21_left_eq box14457_15_gram21_right_eq box14457_15_gram22_checked box14457_15_gram25_checked

def box14457_15_gram19 : Tree 12 := .split 8 0xb041b197914343104031431040314310 4 7 (-119878514172385) box14457_15_gram20 box14457_15_gram21
private theorem box14457_15_gram19_checked : box14457_15_gram19.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram19_run box14457_15_gram19_left_eq box14457_15_gram19_right_eq box14457_15_gram20_checked box14457_15_gram21_checked

def box14457_15_gram1 : Tree 12 := .split 2 0x64974081 3 4 (88455474637143) box14457_15_gram2 box14457_15_gram19
theorem box14457_15_gram1_checked : box14457_15_gram1.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram1_run box14457_15_gram1_left_eq box14457_15_gram1_right_eq box14457_15_gram2_checked box14457_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
