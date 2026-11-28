module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02.Bounds

/-! # Gram checks for row 27654 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram0_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_2_gram30_run0 : Option (Grid 12) := box27654_2_gram30_run0Rows.map Grid.ofRows
private theorem box27654_2_gram30_run0_eq : (box27654_2_gram0_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_2_gram30_run0 := by decide +kernel

private theorem box27654_2_gram30_run : box27654_2_gram0_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_2_gram30_run0 :=
  box27654_2_gram30_run0_eq

private def box27654_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram30_run0 0 0 1 7 (-89941826923553) false).map Grid.toRows)
private def box27654_2_gram30_left : Option (Grid 12) := box27654_2_gram30_leftRows.map Grid.ofRows
private theorem box27654_2_gram30_left_eq : splitChild? row27654Orientation.signs box27654_2_gram30_run0 0 0 1 7 (-89941826923553) false = box27654_2_gram30_left := by decide +kernel

private def box27654_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram30_run0 0 0 1 7 (-89941826923553) true).map Grid.toRows)
private def box27654_2_gram30_right : Option (Grid 12) := box27654_2_gram30_rightRows.map Grid.ofRows
private theorem box27654_2_gram30_right_eq : splitChild? row27654Orientation.signs box27654_2_gram30_run0 0 0 1 7 (-89941826923553) true = box27654_2_gram30_right := by decide +kernel

private theorem box27654_2_gram31_run : box27654_2_gram30_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram30_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram30_left

private def box27654_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram30_left 0 0 0 7 (144162611842255) false).map Grid.toRows)
private def box27654_2_gram31_left : Option (Grid 12) := box27654_2_gram31_leftRows.map Grid.ofRows
private theorem box27654_2_gram31_left_eq : splitChild? row27654Orientation.signs box27654_2_gram30_left 0 0 0 7 (144162611842255) false = box27654_2_gram31_left := by decide +kernel

private def box27654_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram30_left 0 0 0 7 (144162611842255) true).map Grid.toRows)
private def box27654_2_gram31_right : Option (Grid 12) := box27654_2_gram31_rightRows.map Grid.ofRows
private theorem box27654_2_gram31_right_eq : splitChild? row27654Orientation.signs box27654_2_gram30_left 0 0 0 7 (144162611842255) true = box27654_2_gram31_right := by decide +kernel

private theorem box27654_2_gram32_run : box27654_2_gram31_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram31_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram31_left

private def box27654_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram31_left 0 0 1 7 (-118088004183687) false).map Grid.toRows)
private def box27654_2_gram32_left : Option (Grid 12) := box27654_2_gram32_leftRows.map Grid.ofRows
private theorem box27654_2_gram32_left_eq : splitChild? row27654Orientation.signs box27654_2_gram31_left 0 0 1 7 (-118088004183687) false = box27654_2_gram32_left := by decide +kernel

private def box27654_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram31_left 0 0 1 7 (-118088004183687) true).map Grid.toRows)
private def box27654_2_gram32_right : Option (Grid 12) := box27654_2_gram32_rightRows.map Grid.ofRows
private theorem box27654_2_gram32_right_eq : splitChild? row27654Orientation.signs box27654_2_gram31_left 0 0 1 7 (-118088004183687) true = box27654_2_gram32_right := by decide +kernel

private def box27654_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram32_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_2_gram33_run0 : Option (Grid 12) := box27654_2_gram33_run0Rows.map Grid.ofRows
private theorem box27654_2_gram33_run0_eq : (box27654_2_gram32_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_2_gram33_run0 := by decide +kernel

private theorem box27654_2_gram33_run : box27654_2_gram32_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_2_gram33_run0 :=
  box27654_2_gram33_run0_eq

def box27654_2_gram33 : Tree 12 := .close 1 0x7210
private theorem box27654_2_gram33_checked : box27654_2_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram33_run (by decide +kernel)

private def box27654_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram32_right.bind (run row27654Orientation.signs 5 0x73415341435054715071))).map Grid.toRows)
private def box27654_2_gram34_run0 : Option (Grid 12) := box27654_2_gram34_run0Rows.map Grid.ofRows
private theorem box27654_2_gram34_run0_eq : (box27654_2_gram32_right.bind (run row27654Orientation.signs 5 0x73415341435054715071)) = box27654_2_gram34_run0 := by decide +kernel

private theorem box27654_2_gram34_run : box27654_2_gram32_right.bind (run row27654Orientation.signs 5 0x73415341435054715071) = box27654_2_gram34_run0 :=
  box27654_2_gram34_run0_eq

private def box27654_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram34_run0 0 0 0 7 (127243736116927) false).map Grid.toRows)
private def box27654_2_gram34_left : Option (Grid 12) := box27654_2_gram34_leftRows.map Grid.ofRows
private theorem box27654_2_gram34_left_eq : splitChild? row27654Orientation.signs box27654_2_gram34_run0 0 0 0 7 (127243736116927) false = box27654_2_gram34_left := by decide +kernel

private def box27654_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram34_run0 0 0 0 7 (127243736116927) true).map Grid.toRows)
private def box27654_2_gram34_right : Option (Grid 12) := box27654_2_gram34_rightRows.map Grid.ofRows
private theorem box27654_2_gram34_right_eq : splitChild? row27654Orientation.signs box27654_2_gram34_run0 0 0 0 7 (127243736116927) true = box27654_2_gram34_right := by decide +kernel

private def box27654_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram34_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310))).map Grid.toRows)
private def box27654_2_gram35_run0 : Option (Grid 12) := box27654_2_gram35_run0Rows.map Grid.ofRows
private theorem box27654_2_gram35_run0_eq : (box27654_2_gram34_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310)) = box27654_2_gram35_run0 := by decide +kernel

private theorem box27654_2_gram35_run : box27654_2_gram34_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310) = box27654_2_gram35_run0 :=
  box27654_2_gram35_run0_eq

private def box27654_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram35_run0 0 0 1 7 (-104014915553620) false).map Grid.toRows)
private def box27654_2_gram35_left : Option (Grid 12) := box27654_2_gram35_leftRows.map Grid.ofRows
private theorem box27654_2_gram35_left_eq : splitChild? row27654Orientation.signs box27654_2_gram35_run0 0 0 1 7 (-104014915553620) false = box27654_2_gram35_left := by decide +kernel

private def box27654_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram35_run0 0 0 1 7 (-104014915553620) true).map Grid.toRows)
private def box27654_2_gram35_right : Option (Grid 12) := box27654_2_gram35_rightRows.map Grid.ofRows
private theorem box27654_2_gram35_right_eq : splitChild? row27654Orientation.signs box27654_2_gram35_run0 0 0 1 7 (-104014915553620) true = box27654_2_gram35_right := by decide +kernel

private def box27654_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram35_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_2_gram36_run0 : Option (Grid 12) := box27654_2_gram36_run0Rows.map Grid.ofRows
private theorem box27654_2_gram36_run0_eq : (box27654_2_gram35_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_2_gram36_run0 := by decide +kernel

private theorem box27654_2_gram36_run : box27654_2_gram35_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_2_gram36_run0 :=
  box27654_2_gram36_run0_eq

def box27654_2_gram36 : Tree 12 := .close 1 0x7210
private theorem box27654_2_gram36_checked : box27654_2_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram36_run (by decide +kernel)

private def box27654_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram35_right.bind (run row27654Orientation.signs 29 0xa0949053a071a741a490954050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341))).map Grid.toRows)
private def box27654_2_gram37_run0 : Option (Grid 12) := box27654_2_gram37_run0Rows.map Grid.ofRows
private theorem box27654_2_gram37_run0_eq : (box27654_2_gram35_right.bind (run row27654Orientation.signs 29 0xa0949053a071a741a490954050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341)) = box27654_2_gram37_run0 := by decide +kernel

private theorem box27654_2_gram37_run : box27654_2_gram35_right.bind (run row27654Orientation.signs 29 0xa0949053a071a741a490954050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341) = box27654_2_gram37_run0 :=
  box27654_2_gram37_run0_eq

def box27654_2_gram37 : Tree 12 := .close 29 0xa0949053a071a741a490954050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341
private theorem box27654_2_gram37_checked : box27654_2_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram37_run (by decide +kernel)

def box27654_2_gram35 : Tree 12 := .split 11 0xb532b281b175b352b532b28787213270b17021707310 1 7 (-104014915553620) box27654_2_gram36 box27654_2_gram37
private theorem box27654_2_gram35_checked : box27654_2_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram35_run box27654_2_gram35_left_eq box27654_2_gram35_right_eq box27654_2_gram36_checked box27654_2_gram37_checked

private def box27654_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram34_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_2_gram38_run0 : Option (Grid 12) := box27654_2_gram38_run0Rows.map Grid.ofRows
private theorem box27654_2_gram38_run0_eq : (box27654_2_gram34_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_2_gram38_run0 := by decide +kernel

private theorem box27654_2_gram38_run : box27654_2_gram34_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_2_gram38_run0 :=
  box27654_2_gram38_run0_eq

def box27654_2_gram38 : Tree 12 := .close 1 0x7210
private theorem box27654_2_gram38_checked : box27654_2_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram38_run (by decide +kernel)

def box27654_2_gram34 : Tree 12 := .split 5 0x73415341435054715071 0 7 (127243736116927) box27654_2_gram35 box27654_2_gram38
private theorem box27654_2_gram34_checked : box27654_2_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram34_run box27654_2_gram34_left_eq box27654_2_gram34_right_eq box27654_2_gram35_checked box27654_2_gram38_checked

def box27654_2_gram32 : Tree 12 := .split 0 0x0 1 7 (-118088004183687) box27654_2_gram33 box27654_2_gram34
private theorem box27654_2_gram32_checked : box27654_2_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram32_run box27654_2_gram32_left_eq box27654_2_gram32_right_eq box27654_2_gram33_checked box27654_2_gram34_checked

private def box27654_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram31_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_2_gram39_run0 : Option (Grid 12) := box27654_2_gram39_run0Rows.map Grid.ofRows
private theorem box27654_2_gram39_run0_eq : (box27654_2_gram31_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_2_gram39_run0 := by decide +kernel

private theorem box27654_2_gram39_run : box27654_2_gram31_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_2_gram39_run0 :=
  box27654_2_gram39_run0_eq

def box27654_2_gram39 : Tree 12 := .close 1 0x7210
private theorem box27654_2_gram39_checked : box27654_2_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram39_run (by decide +kernel)

def box27654_2_gram31 : Tree 12 := .split 0 0x0 0 7 (144162611842255) box27654_2_gram32 box27654_2_gram39
private theorem box27654_2_gram31_checked : box27654_2_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram31_run box27654_2_gram31_left_eq box27654_2_gram31_right_eq box27654_2_gram32_checked box27654_2_gram39_checked

private def box27654_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram30_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_2_gram40_run0 : Option (Grid 12) := box27654_2_gram40_run0Rows.map Grid.ofRows
private theorem box27654_2_gram40_run0_eq : (box27654_2_gram30_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_2_gram40_run0 := by decide +kernel

private theorem box27654_2_gram40_run : box27654_2_gram30_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_2_gram40_run0 :=
  box27654_2_gram40_run0_eq

private def box27654_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram40_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27654_2_gram40_left : Option (Grid 12) := box27654_2_gram40_leftRows.map Grid.ofRows
private theorem box27654_2_gram40_left_eq : splitChild? row27654Orientation.signs box27654_2_gram40_run0 0 0 0 7 (157610525625455) false = box27654_2_gram40_left := by decide +kernel

private def box27654_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram40_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27654_2_gram40_right : Option (Grid 12) := box27654_2_gram40_rightRows.map Grid.ofRows
private theorem box27654_2_gram40_right_eq : splitChild? row27654Orientation.signs box27654_2_gram40_run0 0 0 0 7 (157610525625455) true = box27654_2_gram40_right := by decide +kernel

private theorem box27654_2_gram41_run : box27654_2_gram40_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram40_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram40_left

private def box27654_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram40_left 0 0 1 7 (-52847678423720) false).map Grid.toRows)
private def box27654_2_gram41_left : Option (Grid 12) := box27654_2_gram41_leftRows.map Grid.ofRows
private theorem box27654_2_gram41_left_eq : splitChild? row27654Orientation.signs box27654_2_gram40_left 0 0 1 7 (-52847678423720) false = box27654_2_gram41_left := by decide +kernel

private def box27654_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram40_left 0 0 1 7 (-52847678423720) true).map Grid.toRows)
private def box27654_2_gram41_right : Option (Grid 12) := box27654_2_gram41_rightRows.map Grid.ofRows
private theorem box27654_2_gram41_right_eq : splitChild? row27654Orientation.signs box27654_2_gram40_left 0 0 1 7 (-52847678423720) true = box27654_2_gram41_right := by decide +kernel

private theorem box27654_2_gram42_run : box27654_2_gram41_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram41_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram41_left

private def box27654_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram41_left 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27654_2_gram42_left : Option (Grid 12) := box27654_2_gram42_leftRows.map Grid.ofRows
private theorem box27654_2_gram42_left_eq : splitChild? row27654Orientation.signs box27654_2_gram41_left 0 0 0 7 (133967693008527) false = box27654_2_gram42_left := by decide +kernel

private def box27654_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram41_left 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27654_2_gram42_right : Option (Grid 12) := box27654_2_gram42_rightRows.map Grid.ofRows
private theorem box27654_2_gram42_right_eq : splitChild? row27654Orientation.signs box27654_2_gram41_left 0 0 0 7 (133967693008527) true = box27654_2_gram42_right := by decide +kernel

private theorem box27654_2_gram43_run : box27654_2_gram42_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram42_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram42_left

private def box27654_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram42_left 0 0 1 7 (-71394752673637) false).map Grid.toRows)
private def box27654_2_gram43_left : Option (Grid 12) := box27654_2_gram43_leftRows.map Grid.ofRows
private theorem box27654_2_gram43_left_eq : splitChild? row27654Orientation.signs box27654_2_gram42_left 0 0 1 7 (-71394752673637) false = box27654_2_gram43_left := by decide +kernel

private def box27654_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram42_left 0 0 1 7 (-71394752673637) true).map Grid.toRows)
private def box27654_2_gram43_right : Option (Grid 12) := box27654_2_gram43_rightRows.map Grid.ofRows
private theorem box27654_2_gram43_right_eq : splitChild? row27654Orientation.signs box27654_2_gram42_left 0 0 1 7 (-71394752673637) true = box27654_2_gram43_right := by decide +kernel

private theorem box27654_2_gram44_run : box27654_2_gram43_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram43_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram43_left

private def box27654_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram43_left 0 0 0 7 (122146276700063) false).map Grid.toRows)
private def box27654_2_gram44_left : Option (Grid 12) := box27654_2_gram44_leftRows.map Grid.ofRows
private theorem box27654_2_gram44_left_eq : splitChild? row27654Orientation.signs box27654_2_gram43_left 0 0 0 7 (122146276700063) false = box27654_2_gram44_left := by decide +kernel

private def box27654_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram43_left 0 0 0 7 (122146276700063) true).map Grid.toRows)
private def box27654_2_gram44_right : Option (Grid 12) := box27654_2_gram44_rightRows.map Grid.ofRows
private theorem box27654_2_gram44_right_eq : splitChild? row27654Orientation.signs box27654_2_gram43_left 0 0 0 7 (122146276700063) true = box27654_2_gram44_right := by decide +kernel

private theorem box27654_2_gram45_run : box27654_2_gram44_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram44_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram44_left

private def box27654_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram44_left 0 0 1 7 (-80668289798595) false).map Grid.toRows)
private def box27654_2_gram45_left : Option (Grid 12) := box27654_2_gram45_leftRows.map Grid.ofRows
private theorem box27654_2_gram45_left_eq : splitChild? row27654Orientation.signs box27654_2_gram44_left 0 0 1 7 (-80668289798595) false = box27654_2_gram45_left := by decide +kernel

private def box27654_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram44_left 0 0 1 7 (-80668289798595) true).map Grid.toRows)
private def box27654_2_gram45_right : Option (Grid 12) := box27654_2_gram45_rightRows.map Grid.ofRows
private theorem box27654_2_gram45_right_eq : splitChild? row27654Orientation.signs box27654_2_gram44_left 0 0 1 7 (-80668289798595) true = box27654_2_gram45_right := by decide +kernel

private def box27654_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram45_left.bind (run row27654Orientation.signs 32 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085baa495a295b175975392539053a8b2a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310))).map Grid.toRows)
private def box27654_2_gram46_run0 : Option (Grid 12) := box27654_2_gram46_run0Rows.map Grid.ofRows
private theorem box27654_2_gram46_run0_eq : (box27654_2_gram45_left.bind (run row27654Orientation.signs 32 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085baa495a295b175975392539053a8b2a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310)) = box27654_2_gram46_run0 := by decide +kernel

private def box27654_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram46_run0.bind (run row27654Orientation.signs 32 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085ba))).map Grid.toRows)
private def box27654_2_gram46_run32 : Option (Grid 12) := box27654_2_gram46_run32Rows.map Grid.ofRows
private theorem box27654_2_gram46_run32_eq : (box27654_2_gram46_run0.bind (run row27654Orientation.signs 32 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085ba)) = box27654_2_gram46_run32 := by decide +kernel

private def box27654_2_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram46_run32.bind (run row27654Orientation.signs 5 0xa51050a9a095a175a7b4))).map Grid.toRows)
private def box27654_2_gram46_run64 : Option (Grid 12) := box27654_2_gram46_run64Rows.map Grid.ofRows
private theorem box27654_2_gram46_run64_eq : (box27654_2_gram46_run32.bind (run row27654Orientation.signs 5 0xa51050a9a095a175a7b4)) = box27654_2_gram46_run64 := by decide +kernel

private theorem box27654_2_gram46_run : box27654_2_gram45_left.bind (run row27654Orientation.signs 69 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085baa495a295b175975392539053a8b2a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310) = box27654_2_gram46_run64 :=
  run_from_eq row27654Orientation.signs 32 37 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085baa495a295b175975392539053a8b2a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310 box27654_2_gram46_run0_eq (run_from_eq row27654Orientation.signs 32 5 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085ba box27654_2_gram46_run32_eq (box27654_2_gram46_run64_eq))

def box27654_2_gram46 : Tree 12 := .close 69 0xa51050a9a095a175a7b4a094a051a475a175a7b4a490a097a475a7b4a0b4a052a4909740a295a475a7b4a0b4b094b974b983925390539852b352a052b281a451a49092709740954085baa495a295b175975392539053a8b2a152a052b532b28132709540a295b17592539053b352b53273415341435032509540b2875471507187213270b17021707310
private theorem box27654_2_gram46_checked : box27654_2_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram46_run (by decide +kernel)

private def box27654_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram45_right.bind (run row27654Orientation.signs 4 0x7341435054715071))).map Grid.toRows)
private def box27654_2_gram47_run0 : Option (Grid 12) := box27654_2_gram47_run0Rows.map Grid.ofRows
private theorem box27654_2_gram47_run0_eq : (box27654_2_gram45_right.bind (run row27654Orientation.signs 4 0x7341435054715071)) = box27654_2_gram47_run0 := by decide +kernel

private theorem box27654_2_gram47_run : box27654_2_gram45_right.bind (run row27654Orientation.signs 4 0x7341435054715071) = box27654_2_gram47_run0 :=
  box27654_2_gram47_run0_eq

private def box27654_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram47_run0 0 0 0 7 (116235568545831) false).map Grid.toRows)
private def box27654_2_gram47_left : Option (Grid 12) := box27654_2_gram47_leftRows.map Grid.ofRows
private theorem box27654_2_gram47_left_eq : splitChild? row27654Orientation.signs box27654_2_gram47_run0 0 0 0 7 (116235568545831) false = box27654_2_gram47_left := by decide +kernel

private def box27654_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram47_run0 0 0 0 7 (116235568545831) true).map Grid.toRows)
private def box27654_2_gram47_right : Option (Grid 12) := box27654_2_gram47_rightRows.map Grid.ofRows
private theorem box27654_2_gram47_right_eq : splitChild? row27654Orientation.signs box27654_2_gram47_run0 0 0 0 7 (116235568545831) true = box27654_2_gram47_right := by decide +kernel

private def box27654_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram47_left.bind (run row27654Orientation.signs 29 0x40b8b0a7a795a095b094b9748493b983b352a0528052b53285328432987150715341872142704350215097409540914043105074407132707310))).map Grid.toRows)
private def box27654_2_gram48_run0 : Option (Grid 12) := box27654_2_gram48_run0Rows.map Grid.ofRows
private theorem box27654_2_gram48_run0_eq : (box27654_2_gram47_left.bind (run row27654Orientation.signs 29 0x40b8b0a7a795a095b094b9748493b983b352a0528052b53285328432987150715341872142704350215097409540914043105074407132707310)) = box27654_2_gram48_run0 := by decide +kernel

private theorem box27654_2_gram48_run : box27654_2_gram47_left.bind (run row27654Orientation.signs 29 0x40b8b0a7a795a095b094b9748493b983b352a0528052b53285328432987150715341872142704350215097409540914043105074407132707310) = box27654_2_gram48_run0 :=
  box27654_2_gram48_run0_eq

def box27654_2_gram48 : Tree 12 := .close 29 0x40b8b0a7a795a095b094b9748493b983b352a0528052b53285328432987150715341872142704350215097409540914043105074407132707310
private theorem box27654_2_gram48_checked : box27654_2_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram48_run (by decide +kernel)

private def box27654_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram47_right.bind (run row27654Orientation.signs 8 0xb352b532734153414350954050713270))).map Grid.toRows)
private def box27654_2_gram49_run0 : Option (Grid 12) := box27654_2_gram49_run0Rows.map Grid.ofRows
private theorem box27654_2_gram49_run0_eq : (box27654_2_gram47_right.bind (run row27654Orientation.signs 8 0xb352b532734153414350954050713270)) = box27654_2_gram49_run0 := by decide +kernel

private theorem box27654_2_gram49_run : box27654_2_gram47_right.bind (run row27654Orientation.signs 8 0xb352b532734153414350954050713270) = box27654_2_gram49_run0 :=
  box27654_2_gram49_run0_eq

private def box27654_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram49_run0 0 0 1 7 (-76031521236116) false).map Grid.toRows)
private def box27654_2_gram49_left : Option (Grid 12) := box27654_2_gram49_leftRows.map Grid.ofRows
private theorem box27654_2_gram49_left_eq : splitChild? row27654Orientation.signs box27654_2_gram49_run0 0 0 1 7 (-76031521236116) false = box27654_2_gram49_left := by decide +kernel

private def box27654_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram49_run0 0 0 1 7 (-76031521236116) true).map Grid.toRows)
private def box27654_2_gram49_right : Option (Grid 12) := box27654_2_gram49_rightRows.map Grid.ofRows
private theorem box27654_2_gram49_right_eq : splitChild? row27654Orientation.signs box27654_2_gram49_run0 0 0 1 7 (-76031521236116) true = box27654_2_gram49_right := by decide +kernel

private def box27654_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram49_left.bind (run row27654Orientation.signs 20 0x10baa0959053b072a052b28153419540a295b1759053b532b2815471437150713270b17021707310))).map Grid.toRows)
private def box27654_2_gram50_run0 : Option (Grid 12) := box27654_2_gram50_run0Rows.map Grid.ofRows
private theorem box27654_2_gram50_run0_eq : (box27654_2_gram49_left.bind (run row27654Orientation.signs 20 0x10baa0959053b072a052b28153419540a295b1759053b532b2815471437150713270b17021707310)) = box27654_2_gram50_run0 := by decide +kernel

private theorem box27654_2_gram50_run : box27654_2_gram49_left.bind (run row27654Orientation.signs 20 0x10baa0959053b072a052b28153419540a295b1759053b532b2815471437150713270b17021707310) = box27654_2_gram50_run0 :=
  box27654_2_gram50_run0_eq

def box27654_2_gram50 : Tree 12 := .close 20 0x10baa0959053b072a052b28153419540a295b1759053b532b2815471437150713270b17021707310
private theorem box27654_2_gram50_checked : box27654_2_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram50_run (by decide +kernel)

private def box27654_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram49_right.bind (run row27654Orientation.signs 20 0xb0848493b07380738432987143718721b37042703270217021509740973073105074547140717341))).map Grid.toRows)
private def box27654_2_gram51_run0 : Option (Grid 12) := box27654_2_gram51_run0Rows.map Grid.ofRows
private theorem box27654_2_gram51_run0_eq : (box27654_2_gram49_right.bind (run row27654Orientation.signs 20 0xb0848493b07380738432987143718721b37042703270217021509740973073105074547140717341)) = box27654_2_gram51_run0 := by decide +kernel

private theorem box27654_2_gram51_run : box27654_2_gram49_right.bind (run row27654Orientation.signs 20 0xb0848493b07380738432987143718721b37042703270217021509740973073105074547140717341) = box27654_2_gram51_run0 :=
  box27654_2_gram51_run0_eq

def box27654_2_gram51 : Tree 12 := .close 20 0xb0848493b07380738432987143718721b37042703270217021509740973073105074547140717341
private theorem box27654_2_gram51_checked : box27654_2_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram51_run (by decide +kernel)

def box27654_2_gram49 : Tree 12 := .split 8 0xb352b532734153414350954050713270 1 7 (-76031521236116) box27654_2_gram50 box27654_2_gram51
private theorem box27654_2_gram49_checked : box27654_2_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram49_run box27654_2_gram49_left_eq box27654_2_gram49_right_eq box27654_2_gram50_checked box27654_2_gram51_checked

def box27654_2_gram47 : Tree 12 := .split 4 0x7341435054715071 0 7 (116235568545831) box27654_2_gram48 box27654_2_gram49
private theorem box27654_2_gram47_checked : box27654_2_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram47_run box27654_2_gram47_left_eq box27654_2_gram47_right_eq box27654_2_gram48_checked box27654_2_gram49_checked

def box27654_2_gram45 : Tree 12 := .split 0 0x0 1 7 (-80668289798595) box27654_2_gram46 box27654_2_gram47
private theorem box27654_2_gram45_checked : box27654_2_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram45_run box27654_2_gram45_left_eq box27654_2_gram45_right_eq box27654_2_gram46_checked box27654_2_gram47_checked

private def box27654_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram44_right.bind (run row27654Orientation.signs 2 0xb1702170))).map Grid.toRows)
private def box27654_2_gram52_run0 : Option (Grid 12) := box27654_2_gram52_run0Rows.map Grid.ofRows
private theorem box27654_2_gram52_run0_eq : (box27654_2_gram44_right.bind (run row27654Orientation.signs 2 0xb1702170)) = box27654_2_gram52_run0 := by decide +kernel

private theorem box27654_2_gram52_run : box27654_2_gram44_right.bind (run row27654Orientation.signs 2 0xb1702170) = box27654_2_gram52_run0 :=
  box27654_2_gram52_run0_eq

private def box27654_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram52_run0 0 0 1 7 (-80668289798595) false).map Grid.toRows)
private def box27654_2_gram52_left : Option (Grid 12) := box27654_2_gram52_leftRows.map Grid.ofRows
private theorem box27654_2_gram52_left_eq : splitChild? row27654Orientation.signs box27654_2_gram52_run0 0 0 1 7 (-80668289798595) false = box27654_2_gram52_left := by decide +kernel

private def box27654_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram52_run0 0 0 1 7 (-80668289798595) true).map Grid.toRows)
private def box27654_2_gram52_right : Option (Grid 12) := box27654_2_gram52_rightRows.map Grid.ofRows
private theorem box27654_2_gram52_right_eq : splitChild? row27654Orientation.signs box27654_2_gram52_run0 0 0 1 7 (-80668289798595) true = box27654_2_gram52_right := by decide +kernel

private def box27654_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram52_left.bind (run row27654Orientation.signs 18 0x90a5a095a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310))).map Grid.toRows)
private def box27654_2_gram53_run0 : Option (Grid 12) := box27654_2_gram53_run0Rows.map Grid.ofRows
private theorem box27654_2_gram53_run0_eq : (box27654_2_gram52_left.bind (run row27654Orientation.signs 18 0x90a5a095a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310)) = box27654_2_gram53_run0 := by decide +kernel

private theorem box27654_2_gram53_run : box27654_2_gram52_left.bind (run row27654Orientation.signs 18 0x90a5a095a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310) = box27654_2_gram53_run0 :=
  box27654_2_gram53_run0_eq

def box27654_2_gram53 : Tree 12 := .close 18 0x90a5a095a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310
private theorem box27654_2_gram53_checked : box27654_2_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram53_run (by decide +kernel)

private def box27654_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram52_right.bind (run row27654Orientation.signs 30 0xb072b28121b0b270b170b0a9a095b175b9839053b0729852b352a052b5328532b2819540a295b17592539053b352534143503250b540954054715071))).map Grid.toRows)
private def box27654_2_gram54_run0 : Option (Grid 12) := box27654_2_gram54_run0Rows.map Grid.ofRows
private theorem box27654_2_gram54_run0_eq : (box27654_2_gram52_right.bind (run row27654Orientation.signs 30 0xb072b28121b0b270b170b0a9a095b175b9839053b0729852b352a052b5328532b2819540a295b17592539053b352534143503250b540954054715071)) = box27654_2_gram54_run0 := by decide +kernel

private theorem box27654_2_gram54_run : box27654_2_gram52_right.bind (run row27654Orientation.signs 30 0xb072b28121b0b270b170b0a9a095b175b9839053b0729852b352a052b5328532b2819540a295b17592539053b352534143503250b540954054715071) = box27654_2_gram54_run0 :=
  box27654_2_gram54_run0_eq

def box27654_2_gram54 : Tree 12 := .close 30 0xb072b28121b0b270b170b0a9a095b175b9839053b0729852b352a052b5328532b2819540a295b17592539053b352534143503250b540954054715071
private theorem box27654_2_gram54_checked : box27654_2_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram54_run (by decide +kernel)

def box27654_2_gram52 : Tree 12 := .split 2 0xb1702170 1 7 (-80668289798595) box27654_2_gram53 box27654_2_gram54
private theorem box27654_2_gram52_checked : box27654_2_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram52_run box27654_2_gram52_left_eq box27654_2_gram52_right_eq box27654_2_gram53_checked box27654_2_gram54_checked

def box27654_2_gram44 : Tree 12 := .split 0 0x0 0 7 (122146276700063) box27654_2_gram45 box27654_2_gram52
private theorem box27654_2_gram44_checked : box27654_2_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram43_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram44_run box27654_2_gram44_left_eq box27654_2_gram44_right_eq box27654_2_gram45_checked box27654_2_gram52_checked

private def box27654_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram43_right.bind (run row27654Orientation.signs 4 0x4350b17450717351))).map Grid.toRows)
private def box27654_2_gram55_run0 : Option (Grid 12) := box27654_2_gram55_run0Rows.map Grid.ofRows
private theorem box27654_2_gram55_run0_eq : (box27654_2_gram43_right.bind (run row27654Orientation.signs 4 0x4350b17450717351)) = box27654_2_gram55_run0 := by decide +kernel

private theorem box27654_2_gram55_run : box27654_2_gram43_right.bind (run row27654Orientation.signs 4 0x4350b17450717351) = box27654_2_gram55_run0 :=
  box27654_2_gram55_run0_eq

private def box27654_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram55_run0 0 0 0 7 (122146276700063) false).map Grid.toRows)
private def box27654_2_gram55_left : Option (Grid 12) := box27654_2_gram55_leftRows.map Grid.ofRows
private theorem box27654_2_gram55_left_eq : splitChild? row27654Orientation.signs box27654_2_gram55_run0 0 0 0 7 (122146276700063) false = box27654_2_gram55_left := by decide +kernel

private def box27654_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram55_run0 0 0 0 7 (122146276700063) true).map Grid.toRows)
private def box27654_2_gram55_right : Option (Grid 12) := box27654_2_gram55_rightRows.map Grid.ofRows
private theorem box27654_2_gram55_right_eq : splitChild? row27654Orientation.signs box27654_2_gram55_run0 0 0 0 7 (122146276700063) true = box27654_2_gram55_right := by decide +kernel

private theorem box27654_2_gram56_run : box27654_2_gram55_left.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram55_left :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram55_left

private def box27654_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram55_left 0 0 1 7 (-62121215548679) false).map Grid.toRows)
private def box27654_2_gram56_left : Option (Grid 12) := box27654_2_gram56_leftRows.map Grid.ofRows
private theorem box27654_2_gram56_left_eq : splitChild? row27654Orientation.signs box27654_2_gram55_left 0 0 1 7 (-62121215548679) false = box27654_2_gram56_left := by decide +kernel

private def box27654_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram55_left 0 0 1 7 (-62121215548679) true).map Grid.toRows)
private def box27654_2_gram56_right : Option (Grid 12) := box27654_2_gram56_rightRows.map Grid.ofRows
private theorem box27654_2_gram56_right_eq : splitChild? row27654Orientation.signs box27654_2_gram55_left 0 0 1 7 (-62121215548679) true = box27654_2_gram56_right := by decide +kernel

private def box27654_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram56_left.bind (run row27654Orientation.signs 15 0xb072b281b1702170b0a9a0952174a0525071427095405074547150714071))).map Grid.toRows)
private def box27654_2_gram57_run0 : Option (Grid 12) := box27654_2_gram57_run0Rows.map Grid.ofRows
private theorem box27654_2_gram57_run0_eq : (box27654_2_gram56_left.bind (run row27654Orientation.signs 15 0xb072b281b1702170b0a9a0952174a0525071427095405074547150714071)) = box27654_2_gram57_run0 := by decide +kernel

private theorem box27654_2_gram57_run : box27654_2_gram56_left.bind (run row27654Orientation.signs 15 0xb072b281b1702170b0a9a0952174a0525071427095405074547150714071) = box27654_2_gram57_run0 :=
  box27654_2_gram57_run0_eq

def box27654_2_gram57 : Tree 12 := .close 15 0xb072b281b1702170b0a9a0952174a0525071427095405074547150714071
private theorem box27654_2_gram57_checked : box27654_2_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram57_run (by decide +kernel)

private def box27654_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram56_right.bind (run row27654Orientation.signs 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310))).map Grid.toRows)
private def box27654_2_gram58_run0 : Option (Grid 12) := box27654_2_gram58_run0Rows.map Grid.ofRows
private theorem box27654_2_gram58_run0_eq : (box27654_2_gram56_right.bind (run row27654Orientation.signs 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310)) = box27654_2_gram58_run0 := by decide +kernel

private theorem box27654_2_gram58_run : box27654_2_gram56_right.bind (run row27654Orientation.signs 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310) = box27654_2_gram58_run0 :=
  box27654_2_gram58_run0_eq

def box27654_2_gram58 : Tree 12 := .close 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310
private theorem box27654_2_gram58_checked : box27654_2_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram58_run (by decide +kernel)

def box27654_2_gram56 : Tree 12 := .split 0 0x0 1 7 (-62121215548679) box27654_2_gram57 box27654_2_gram58
private theorem box27654_2_gram56_checked : box27654_2_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram56_run box27654_2_gram56_left_eq box27654_2_gram56_right_eq box27654_2_gram57_checked box27654_2_gram58_checked

private theorem box27654_2_gram59_run : box27654_2_gram55_right.bind (run row27654Orientation.signs 0 0x0) = box27654_2_gram55_right :=
  run_from_zero row27654Orientation.signs 0 box27654_2_gram55_right

private def box27654_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram55_right 0 0 1 7 (-62121215548679) false).map Grid.toRows)
private def box27654_2_gram59_left : Option (Grid 12) := box27654_2_gram59_leftRows.map Grid.ofRows
private theorem box27654_2_gram59_left_eq : splitChild? row27654Orientation.signs box27654_2_gram55_right 0 0 1 7 (-62121215548679) false = box27654_2_gram59_left := by decide +kernel

private def box27654_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram55_right 0 0 1 7 (-62121215548679) true).map Grid.toRows)
private def box27654_2_gram59_right : Option (Grid 12) := box27654_2_gram59_rightRows.map Grid.ofRows
private theorem box27654_2_gram59_right_eq : splitChild? row27654Orientation.signs box27654_2_gram55_right 0 0 1 7 (-62121215548679) true = box27654_2_gram59_right := by decide +kernel

private def box27654_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram59_left.bind (run row27654Orientation.signs 13 0x9852a4909540a052a495a2959253905385323250954054715071))).map Grid.toRows)
private def box27654_2_gram60_run0 : Option (Grid 12) := box27654_2_gram60_run0Rows.map Grid.ofRows
private theorem box27654_2_gram60_run0_eq : (box27654_2_gram59_left.bind (run row27654Orientation.signs 13 0x9852a4909540a052a495a2959253905385323250954054715071)) = box27654_2_gram60_run0 := by decide +kernel

private theorem box27654_2_gram60_run : box27654_2_gram59_left.bind (run row27654Orientation.signs 13 0x9852a4909540a052a495a2959253905385323250954054715071) = box27654_2_gram60_run0 :=
  box27654_2_gram60_run0_eq

private def box27654_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram60_run0 0 0 0 7 (128056984854295) false).map Grid.toRows)
private def box27654_2_gram60_left : Option (Grid 12) := box27654_2_gram60_leftRows.map Grid.ofRows
private theorem box27654_2_gram60_left_eq : splitChild? row27654Orientation.signs box27654_2_gram60_run0 0 0 0 7 (128056984854295) false = box27654_2_gram60_left := by decide +kernel

private def box27654_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram60_run0 0 0 0 7 (128056984854295) true).map Grid.toRows)
private def box27654_2_gram60_right : Option (Grid 12) := box27654_2_gram60_rightRows.map Grid.ofRows
private theorem box27654_2_gram60_right_eq : splitChild? row27654Orientation.signs box27654_2_gram60_run0 0 0 0 7 (128056984854295) true = box27654_2_gram60_right := by decide +kernel

private def box27654_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram60_left.bind (run row27654Orientation.signs 9 0x985285baa475a7b4b532a475a7b4a475a8b2))).map Grid.toRows)
private def box27654_2_gram61_run0 : Option (Grid 12) := box27654_2_gram61_run0Rows.map Grid.ofRows
private theorem box27654_2_gram61_run0_eq : (box27654_2_gram60_left.bind (run row27654Orientation.signs 9 0x985285baa475a7b4b532a475a7b4a475a8b2)) = box27654_2_gram61_run0 := by decide +kernel

private theorem box27654_2_gram61_run : box27654_2_gram60_left.bind (run row27654Orientation.signs 9 0x985285baa475a7b4b532a475a7b4a475a8b2) = box27654_2_gram61_run0 :=
  box27654_2_gram61_run0_eq

private def box27654_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram61_run0 0 0 1 7 (-66757984111158) false).map Grid.toRows)
private def box27654_2_gram61_left : Option (Grid 12) := box27654_2_gram61_leftRows.map Grid.ofRows
private theorem box27654_2_gram61_left_eq : splitChild? row27654Orientation.signs box27654_2_gram61_run0 0 0 1 7 (-66757984111158) false = box27654_2_gram61_left := by decide +kernel

private def box27654_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram61_run0 0 0 1 7 (-66757984111158) true).map Grid.toRows)
private def box27654_2_gram61_right : Option (Grid 12) := box27654_2_gram61_rightRows.map Grid.ofRows
private theorem box27654_2_gram61_right_eq : splitChild? row27654Orientation.signs box27654_2_gram61_run0 0 0 1 7 (-66757984111158) true = box27654_2_gram61_right := by decide +kernel

private def box27654_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram61_left.bind (run row27654Orientation.signs 25 0x1083807373b281b2b3827382807287b1b281734121b0b270b17043503250b0a9a095b9839053b072b352b2815071b1702170))).map Grid.toRows)
private def box27654_2_gram62_run0 : Option (Grid 12) := box27654_2_gram62_run0Rows.map Grid.ofRows
private theorem box27654_2_gram62_run0_eq : (box27654_2_gram61_left.bind (run row27654Orientation.signs 25 0x1083807373b281b2b3827382807287b1b281734121b0b270b17043503250b0a9a095b9839053b072b352b2815071b1702170)) = box27654_2_gram62_run0 := by decide +kernel

private theorem box27654_2_gram62_run : box27654_2_gram61_left.bind (run row27654Orientation.signs 25 0x1083807373b281b2b3827382807287b1b281734121b0b270b17043503250b0a9a095b9839053b072b352b2815071b1702170) = box27654_2_gram62_run0 :=
  box27654_2_gram62_run0_eq

def box27654_2_gram62 : Tree 12 := .close 25 0x1083807373b281b2b3827382807287b1b281734121b0b270b17043503250b0a9a095b9839053b072b352b2815071b1702170
private theorem box27654_2_gram62_checked : box27654_2_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram62_run (by decide +kernel)

private def box27654_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram61_right.bind (run row27654Orientation.signs 10 0x517050a9a095a0b4b07450749053547150714071))).map Grid.toRows)
private def box27654_2_gram63_run0 : Option (Grid 12) := box27654_2_gram63_run0Rows.map Grid.ofRows
private theorem box27654_2_gram63_run0_eq : (box27654_2_gram61_right.bind (run row27654Orientation.signs 10 0x517050a9a095a0b4b07450749053547150714071)) = box27654_2_gram63_run0 := by decide +kernel

private theorem box27654_2_gram63_run : box27654_2_gram61_right.bind (run row27654Orientation.signs 10 0x517050a9a095a0b4b07450749053547150714071) = box27654_2_gram63_run0 :=
  box27654_2_gram63_run0_eq

def box27654_2_gram63 : Tree 12 := .close 10 0x517050a9a095a0b4b07450749053547150714071
private theorem box27654_2_gram63_checked : box27654_2_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram63_run (by decide +kernel)

def box27654_2_gram61 : Tree 12 := .split 9 0x985285baa475a7b4b532a475a7b4a475a8b2 1 7 (-66757984111158) box27654_2_gram62 box27654_2_gram63
private theorem box27654_2_gram61_checked : box27654_2_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram61_run box27654_2_gram61_left_eq box27654_2_gram61_right_eq box27654_2_gram62_checked box27654_2_gram63_checked

private def box27654_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram60_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b28150713270b170217073207310))).map Grid.toRows)
private def box27654_2_gram64_run0 : Option (Grid 12) := box27654_2_gram64_run0Rows.map Grid.ofRows
private theorem box27654_2_gram64_run0_eq : (box27654_2_gram60_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b28150713270b170217073207310)) = box27654_2_gram64_run0 := by decide +kernel

private theorem box27654_2_gram64_run : box27654_2_gram60_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b28150713270b170217073207310) = box27654_2_gram64_run0 :=
  box27654_2_gram64_run0_eq

def box27654_2_gram64 : Tree 12 := .close 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b28150713270b170217073207310
private theorem box27654_2_gram64_checked : box27654_2_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram64_run (by decide +kernel)

def box27654_2_gram60 : Tree 12 := .split 13 0x9852a4909540a052a495a2959253905385323250954054715071 0 7 (128056984854295) box27654_2_gram61 box27654_2_gram64
private theorem box27654_2_gram60_checked : box27654_2_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram60_run box27654_2_gram60_left_eq box27654_2_gram60_right_eq box27654_2_gram61_checked box27654_2_gram64_checked

private def box27654_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram59_right.bind (run row27654Orientation.signs 5 0x54717154547171545471))).map Grid.toRows)
private def box27654_2_gram65_run0 : Option (Grid 12) := box27654_2_gram65_run0Rows.map Grid.ofRows
private theorem box27654_2_gram65_run0_eq : (box27654_2_gram59_right.bind (run row27654Orientation.signs 5 0x54717154547171545471)) = box27654_2_gram65_run0 := by decide +kernel

private theorem box27654_2_gram65_run : box27654_2_gram59_right.bind (run row27654Orientation.signs 5 0x54717154547171545471) = box27654_2_gram65_run0 :=
  box27654_2_gram65_run0_eq

def box27654_2_gram65 : Tree 12 := .close 5 0x54717154547171545471
private theorem box27654_2_gram65_checked : box27654_2_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram65_run (by decide +kernel)

def box27654_2_gram59 : Tree 12 := .split 0 0x0 1 7 (-62121215548679) box27654_2_gram60 box27654_2_gram65
private theorem box27654_2_gram59_checked : box27654_2_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram55_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram59_run box27654_2_gram59_left_eq box27654_2_gram59_right_eq box27654_2_gram60_checked box27654_2_gram65_checked

def box27654_2_gram55 : Tree 12 := .split 4 0x4350b17450717351 0 7 (122146276700063) box27654_2_gram56 box27654_2_gram59
private theorem box27654_2_gram55_checked : box27654_2_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram55_run box27654_2_gram55_left_eq box27654_2_gram55_right_eq box27654_2_gram56_checked box27654_2_gram59_checked

def box27654_2_gram43 : Tree 12 := .split 0 0x0 1 7 (-71394752673637) box27654_2_gram44 box27654_2_gram55
private theorem box27654_2_gram43_checked : box27654_2_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram42_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram43_run box27654_2_gram43_left_eq box27654_2_gram43_right_eq box27654_2_gram44_checked box27654_2_gram55_checked

private def box27654_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram42_right.bind (run row27654Orientation.signs 4 0xb074b35232707320))).map Grid.toRows)
private def box27654_2_gram66_run0 : Option (Grid 12) := box27654_2_gram66_run0Rows.map Grid.ofRows
private theorem box27654_2_gram66_run0_eq : (box27654_2_gram42_right.bind (run row27654Orientation.signs 4 0xb074b35232707320)) = box27654_2_gram66_run0 := by decide +kernel

private theorem box27654_2_gram66_run : box27654_2_gram42_right.bind (run row27654Orientation.signs 4 0xb074b35232707320) = box27654_2_gram66_run0 :=
  box27654_2_gram66_run0_eq

private def box27654_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram66_run0 0 0 1 7 (-71394752673637) false).map Grid.toRows)
private def box27654_2_gram66_left : Option (Grid 12) := box27654_2_gram66_leftRows.map Grid.ofRows
private theorem box27654_2_gram66_left_eq : splitChild? row27654Orientation.signs box27654_2_gram66_run0 0 0 1 7 (-71394752673637) false = box27654_2_gram66_left := by decide +kernel

private def box27654_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_2_gram66_run0 0 0 1 7 (-71394752673637) true).map Grid.toRows)
private def box27654_2_gram66_right : Option (Grid 12) := box27654_2_gram66_rightRows.map Grid.ofRows
private theorem box27654_2_gram66_right_eq : splitChild? row27654Orientation.signs box27654_2_gram66_run0 0 0 1 7 (-71394752673637) true = box27654_2_gram66_right := by decide +kernel

private def box27654_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram66_left.bind (run row27654Orientation.signs 20 0x50a9a095a0b49053b072b281534143509540a475b175b532b2815471507140713270b17021707310))).map Grid.toRows)
private def box27654_2_gram67_run0 : Option (Grid 12) := box27654_2_gram67_run0Rows.map Grid.ofRows
private theorem box27654_2_gram67_run0_eq : (box27654_2_gram66_left.bind (run row27654Orientation.signs 20 0x50a9a095a0b49053b072b281534143509540a475b175b532b2815471507140713270b17021707310)) = box27654_2_gram67_run0 := by decide +kernel

private theorem box27654_2_gram67_run : box27654_2_gram66_left.bind (run row27654Orientation.signs 20 0x50a9a095a0b49053b072b281534143509540a475b175b532b2815471507140713270b17021707310) = box27654_2_gram67_run0 :=
  box27654_2_gram67_run0_eq

def box27654_2_gram67 : Tree 12 := .close 20 0x50a9a095a0b49053b072b281534143509540a475b175b532b2815471507140713270b17021707310
private theorem box27654_2_gram67_checked : box27654_2_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram66_left = true :=
  Tree.checkToFrom_close_eq box27654_2_gram67_run (by decide +kernel)

private def box27654_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram66_right.bind (run row27654Orientation.signs 24 0xb072b28121b0b270b170b0a9a095b98390539852b352a052b53295402130a29592539053853232509540b17454715071))).map Grid.toRows)
private def box27654_2_gram68_run0 : Option (Grid 12) := box27654_2_gram68_run0Rows.map Grid.ofRows
private theorem box27654_2_gram68_run0_eq : (box27654_2_gram66_right.bind (run row27654Orientation.signs 24 0xb072b28121b0b270b170b0a9a095b98390539852b352a052b53295402130a29592539053853232509540b17454715071)) = box27654_2_gram68_run0 := by decide +kernel

private theorem box27654_2_gram68_run : box27654_2_gram66_right.bind (run row27654Orientation.signs 24 0xb072b28121b0b270b170b0a9a095b98390539852b352a052b53295402130a29592539053853232509540b17454715071) = box27654_2_gram68_run0 :=
  box27654_2_gram68_run0_eq

def box27654_2_gram68 : Tree 12 := .close 24 0xb072b28121b0b270b170b0a9a095b98390539852b352a052b53295402130a29592539053853232509540b17454715071
private theorem box27654_2_gram68_checked : box27654_2_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram68_run (by decide +kernel)

def box27654_2_gram66 : Tree 12 := .split 4 0xb074b35232707320 1 7 (-71394752673637) box27654_2_gram67 box27654_2_gram68
private theorem box27654_2_gram66_checked : box27654_2_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram42_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram66_run box27654_2_gram66_left_eq box27654_2_gram66_right_eq box27654_2_gram67_checked box27654_2_gram68_checked

def box27654_2_gram42 : Tree 12 := .split 0 0x0 0 7 (133967693008527) box27654_2_gram43 box27654_2_gram66
private theorem box27654_2_gram42_checked : box27654_2_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram42_run box27654_2_gram42_left_eq box27654_2_gram42_right_eq box27654_2_gram43_checked box27654_2_gram66_checked

private def box27654_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram41_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_2_gram69_run0 : Option (Grid 12) := box27654_2_gram69_run0Rows.map Grid.ofRows
private theorem box27654_2_gram69_run0_eq : (box27654_2_gram41_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_2_gram69_run0 := by decide +kernel

private theorem box27654_2_gram69_run : box27654_2_gram41_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_2_gram69_run0 :=
  box27654_2_gram69_run0_eq

def box27654_2_gram69 : Tree 12 := .close 1 0x5471
private theorem box27654_2_gram69_checked : box27654_2_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram69_run (by decide +kernel)

def box27654_2_gram41 : Tree 12 := .split 0 0x0 1 7 (-52847678423720) box27654_2_gram42 box27654_2_gram69
private theorem box27654_2_gram41_checked : box27654_2_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box27654_2_gram41_run box27654_2_gram41_left_eq box27654_2_gram41_right_eq box27654_2_gram42_checked box27654_2_gram69_checked

private def box27654_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_2_gram40_right.bind (run row27654Orientation.signs 3 0x721071545470))).map Grid.toRows)
private def box27654_2_gram70_run0 : Option (Grid 12) := box27654_2_gram70_run0Rows.map Grid.ofRows
private theorem box27654_2_gram70_run0_eq : (box27654_2_gram40_right.bind (run row27654Orientation.signs 3 0x721071545470)) = box27654_2_gram70_run0 := by decide +kernel

private theorem box27654_2_gram70_run : box27654_2_gram40_right.bind (run row27654Orientation.signs 3 0x721071545470) = box27654_2_gram70_run0 :=
  box27654_2_gram70_run0_eq

def box27654_2_gram70 : Tree 12 := .close 3 0x721071545470
private theorem box27654_2_gram70_checked : box27654_2_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box27654_2_gram70_run (by decide +kernel)

def box27654_2_gram40 : Tree 12 := .split 1 0xb174 0 7 (157610525625455) box27654_2_gram41 box27654_2_gram70
private theorem box27654_2_gram40_checked : box27654_2_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram40_run box27654_2_gram40_left_eq box27654_2_gram40_right_eq box27654_2_gram41_checked box27654_2_gram70_checked

def box27654_2_gram30 : Tree 12 := .split 1 0xb074 1 7 (-89941826923553) box27654_2_gram31 box27654_2_gram40
theorem box27654_2_gram30_checked : box27654_2_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_2_gram30_run box27654_2_gram30_left_eq box27654_2_gram30_right_eq box27654_2_gram31_checked box27654_2_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
