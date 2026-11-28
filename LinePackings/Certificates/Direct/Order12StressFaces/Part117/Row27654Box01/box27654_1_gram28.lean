module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01.Bounds

/-! # Gram checks for row 27654 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram0_right.bind (run row27654Orientation.signs 2 0xb0747320))).map Grid.toRows)
private def box27654_1_gram28_run0 : Option (Grid 12) := box27654_1_gram28_run0Rows.map Grid.ofRows
private theorem box27654_1_gram28_run0_eq : (box27654_1_gram0_right.bind (run row27654Orientation.signs 2 0xb0747320)) = box27654_1_gram28_run0 := by decide +kernel

private theorem box27654_1_gram28_run : box27654_1_gram0_right.bind (run row27654Orientation.signs 2 0xb0747320) = box27654_1_gram28_run0 :=
  box27654_1_gram28_run0_eq

private def box27654_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram28_run0 0 0 1 7 (-89722141075238) false).map Grid.toRows)
private def box27654_1_gram28_left : Option (Grid 12) := box27654_1_gram28_leftRows.map Grid.ofRows
private theorem box27654_1_gram28_left_eq : splitChild? row27654Orientation.signs box27654_1_gram28_run0 0 0 1 7 (-89722141075238) false = box27654_1_gram28_left := by decide +kernel

private def box27654_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram28_run0 0 0 1 7 (-89722141075238) true).map Grid.toRows)
private def box27654_1_gram28_right : Option (Grid 12) := box27654_1_gram28_rightRows.map Grid.ofRows
private theorem box27654_1_gram28_right_eq : splitChild? row27654Orientation.signs box27654_1_gram28_run0 0 0 1 7 (-89722141075238) true = box27654_1_gram28_right := by decide +kernel

private theorem box27654_1_gram29_run : box27654_1_gram28_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram28_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram28_left

private def box27654_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram28_left 0 0 0 7 (144053914824505) false).map Grid.toRows)
private def box27654_1_gram29_left : Option (Grid 12) := box27654_1_gram29_leftRows.map Grid.ofRows
private theorem box27654_1_gram29_left_eq : splitChild? row27654Orientation.signs box27654_1_gram28_left 0 0 0 7 (144053914824505) false = box27654_1_gram29_left := by decide +kernel

private def box27654_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram28_left 0 0 0 7 (144053914824505) true).map Grid.toRows)
private def box27654_1_gram29_right : Option (Grid 12) := box27654_1_gram29_rightRows.map Grid.ofRows
private theorem box27654_1_gram29_right_eq : splitChild? row27654Orientation.signs box27654_1_gram28_left 0 0 0 7 (144053914824505) true = box27654_1_gram29_right := by decide +kernel

private theorem box27654_1_gram30_run : box27654_1_gram29_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram29_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram29_left

private def box27654_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram29_left 0 0 1 7 (-118699798687177) false).map Grid.toRows)
private def box27654_1_gram30_left : Option (Grid 12) := box27654_1_gram30_leftRows.map Grid.ofRows
private theorem box27654_1_gram30_left_eq : splitChild? row27654Orientation.signs box27654_1_gram29_left 0 0 1 7 (-118699798687177) false = box27654_1_gram30_left := by decide +kernel

private def box27654_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram29_left 0 0 1 7 (-118699798687177) true).map Grid.toRows)
private def box27654_1_gram30_right : Option (Grid 12) := box27654_1_gram30_rightRows.map Grid.ofRows
private theorem box27654_1_gram30_right_eq : splitChild? row27654Orientation.signs box27654_1_gram29_left 0 0 1 7 (-118699798687177) true = box27654_1_gram30_right := by decide +kernel

private def box27654_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram30_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_1_gram31_run0 : Option (Grid 12) := box27654_1_gram31_run0Rows.map Grid.ofRows
private theorem box27654_1_gram31_run0_eq : (box27654_1_gram30_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_1_gram31_run0 := by decide +kernel

private theorem box27654_1_gram31_run : box27654_1_gram30_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_1_gram31_run0 :=
  box27654_1_gram31_run0_eq

def box27654_1_gram31 : Tree 12 := .close 1 0x7210
private theorem box27654_1_gram31_checked : box27654_1_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram31_run (by decide +kernel)

private def box27654_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram30_right.bind (run row27654Orientation.signs 5 0x73415341435054715071))).map Grid.toRows)
private def box27654_1_gram32_run0 : Option (Grid 12) := box27654_1_gram32_run0Rows.map Grid.ofRows
private theorem box27654_1_gram32_run0_eq : (box27654_1_gram30_right.bind (run row27654Orientation.signs 5 0x73415341435054715071)) = box27654_1_gram32_run0 := by decide +kernel

private theorem box27654_1_gram32_run : box27654_1_gram30_right.bind (run row27654Orientation.signs 5 0x73415341435054715071) = box27654_1_gram32_run0 :=
  box27654_1_gram32_run0_eq

private def box27654_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram32_run0 0 0 0 7 (126828829707757) false).map Grid.toRows)
private def box27654_1_gram32_left : Option (Grid 12) := box27654_1_gram32_leftRows.map Grid.ofRows
private theorem box27654_1_gram32_left_eq : splitChild? row27654Orientation.signs box27654_1_gram32_run0 0 0 0 7 (126828829707757) false = box27654_1_gram32_left := by decide +kernel

private def box27654_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram32_run0 0 0 0 7 (126828829707757) true).map Grid.toRows)
private def box27654_1_gram32_right : Option (Grid 12) := box27654_1_gram32_rightRows.map Grid.ofRows
private theorem box27654_1_gram32_right_eq : splitChild? row27654Orientation.signs box27654_1_gram32_run0 0 0 0 7 (126828829707757) true = box27654_1_gram32_right := by decide +kernel

private def box27654_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram32_left.bind (run row27654Orientation.signs 11 0xb532b281b287b175b352b53287213270b17021707310))).map Grid.toRows)
private def box27654_1_gram33_run0 : Option (Grid 12) := box27654_1_gram33_run0Rows.map Grid.ofRows
private theorem box27654_1_gram33_run0_eq : (box27654_1_gram32_left.bind (run row27654Orientation.signs 11 0xb532b281b287b175b352b53287213270b17021707310)) = box27654_1_gram33_run0 := by decide +kernel

private theorem box27654_1_gram33_run : box27654_1_gram32_left.bind (run row27654Orientation.signs 11 0xb532b281b287b175b352b53287213270b17021707310) = box27654_1_gram33_run0 :=
  box27654_1_gram33_run0_eq

private def box27654_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram33_run0 0 0 1 7 (-104210969881208) false).map Grid.toRows)
private def box27654_1_gram33_left : Option (Grid 12) := box27654_1_gram33_leftRows.map Grid.ofRows
private theorem box27654_1_gram33_left_eq : splitChild? row27654Orientation.signs box27654_1_gram33_run0 0 0 1 7 (-104210969881208) false = box27654_1_gram33_left := by decide +kernel

private def box27654_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram33_run0 0 0 1 7 (-104210969881208) true).map Grid.toRows)
private def box27654_1_gram33_right : Option (Grid 12) := box27654_1_gram33_rightRows.map Grid.ofRows
private theorem box27654_1_gram33_right_eq : splitChild? row27654Orientation.signs box27654_1_gram33_run0 0 0 1 7 (-104210969881208) true = box27654_1_gram33_right := by decide +kernel

private def box27654_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram33_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_1_gram34_run0 : Option (Grid 12) := box27654_1_gram34_run0Rows.map Grid.ofRows
private theorem box27654_1_gram34_run0_eq : (box27654_1_gram33_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_1_gram34_run0 := by decide +kernel

private theorem box27654_1_gram34_run : box27654_1_gram33_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_1_gram34_run0 :=
  box27654_1_gram34_run0_eq

def box27654_1_gram34 : Tree 12 := .close 1 0x7210
private theorem box27654_1_gram34_checked : box27654_1_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram34_run (by decide +kernel)

private def box27654_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram33_right.bind (run row27654Orientation.signs 28 0xa0949053a071a741a49050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341))).map Grid.toRows)
private def box27654_1_gram35_run0 : Option (Grid 12) := box27654_1_gram35_run0Rows.map Grid.ofRows
private theorem box27654_1_gram35_run0_eq : (box27654_1_gram33_right.bind (run row27654Orientation.signs 28 0xa0949053a071a741a49050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341)) = box27654_1_gram35_run0 := by decide +kernel

private theorem box27654_1_gram35_run : box27654_1_gram33_right.bind (run row27654Orientation.signs 28 0xa0949053a071a741a49050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341) = box27654_1_gram35_run0 :=
  box27654_1_gram35_run0_eq

def box27654_1_gram35 : Tree 12 := .close 28 0xa0949053a071a741a49050a9a0b7a475a175a7b4b072b281a490a495b175a0b49053b072b532b281a451534132709540b175547150717341
private theorem box27654_1_gram35_checked : box27654_1_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram35_run (by decide +kernel)

def box27654_1_gram33 : Tree 12 := .split 11 0xb532b281b287b175b352b53287213270b17021707310 1 7 (-104210969881208) box27654_1_gram34 box27654_1_gram35
private theorem box27654_1_gram33_checked : box27654_1_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram33_run box27654_1_gram33_left_eq box27654_1_gram33_right_eq box27654_1_gram34_checked box27654_1_gram35_checked

private def box27654_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram32_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_1_gram36_run0 : Option (Grid 12) := box27654_1_gram36_run0Rows.map Grid.ofRows
private theorem box27654_1_gram36_run0_eq : (box27654_1_gram32_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_1_gram36_run0 := by decide +kernel

private theorem box27654_1_gram36_run : box27654_1_gram32_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_1_gram36_run0 :=
  box27654_1_gram36_run0_eq

def box27654_1_gram36 : Tree 12 := .close 1 0x7210
private theorem box27654_1_gram36_checked : box27654_1_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram36_run (by decide +kernel)

def box27654_1_gram32 : Tree 12 := .split 5 0x73415341435054715071 0 7 (126828829707757) box27654_1_gram33 box27654_1_gram36
private theorem box27654_1_gram32_checked : box27654_1_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram32_run box27654_1_gram32_left_eq box27654_1_gram32_right_eq box27654_1_gram33_checked box27654_1_gram36_checked

def box27654_1_gram30 : Tree 12 := .split 0 0x0 1 7 (-118699798687177) box27654_1_gram31 box27654_1_gram32
private theorem box27654_1_gram30_checked : box27654_1_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram30_run box27654_1_gram30_left_eq box27654_1_gram30_right_eq box27654_1_gram31_checked box27654_1_gram32_checked

private def box27654_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram29_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_1_gram37_run0 : Option (Grid 12) := box27654_1_gram37_run0Rows.map Grid.ofRows
private theorem box27654_1_gram37_run0_eq : (box27654_1_gram29_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_1_gram37_run0 := by decide +kernel

private theorem box27654_1_gram37_run : box27654_1_gram29_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_1_gram37_run0 :=
  box27654_1_gram37_run0_eq

def box27654_1_gram37 : Tree 12 := .close 1 0x7210
private theorem box27654_1_gram37_checked : box27654_1_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram37_run (by decide +kernel)

def box27654_1_gram29 : Tree 12 := .split 0 0x0 0 7 (144053914824505) box27654_1_gram30 box27654_1_gram37
private theorem box27654_1_gram29_checked : box27654_1_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram29_run box27654_1_gram29_left_eq box27654_1_gram29_right_eq box27654_1_gram30_checked box27654_1_gram37_checked

private theorem box27654_1_gram38_run : box27654_1_gram28_right.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram28_right :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram28_right

private def box27654_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram28_right 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27654_1_gram38_left : Option (Grid 12) := box27654_1_gram38_leftRows.map Grid.ofRows
private theorem box27654_1_gram38_left_eq : splitChild? row27654Orientation.signs box27654_1_gram28_right 0 0 0 7 (157065249771694) false = box27654_1_gram38_left := by decide +kernel

private def box27654_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram28_right 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27654_1_gram38_right : Option (Grid 12) := box27654_1_gram38_rightRows.map Grid.ofRows
private theorem box27654_1_gram38_right_eq : splitChild? row27654Orientation.signs box27654_1_gram28_right 0 0 0 7 (157065249771694) true = box27654_1_gram38_right := by decide +kernel

private theorem box27654_1_gram39_run : box27654_1_gram38_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram38_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram38_left

private def box27654_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram38_left 0 0 1 7 (-52201437652439) false).map Grid.toRows)
private def box27654_1_gram39_left : Option (Grid 12) := box27654_1_gram39_leftRows.map Grid.ofRows
private theorem box27654_1_gram39_left_eq : splitChild? row27654Orientation.signs box27654_1_gram38_left 0 0 1 7 (-52201437652439) false = box27654_1_gram39_left := by decide +kernel

private def box27654_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram38_left 0 0 1 7 (-52201437652439) true).map Grid.toRows)
private def box27654_1_gram39_right : Option (Grid 12) := box27654_1_gram39_rightRows.map Grid.ofRows
private theorem box27654_1_gram39_right_eq : splitChild? row27654Orientation.signs box27654_1_gram38_left 0 0 1 7 (-52201437652439) true = box27654_1_gram39_right := by decide +kernel

private theorem box27654_1_gram40_run : box27654_1_gram39_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram39_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram39_left

private def box27654_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram39_left 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27654_1_gram40_left : Option (Grid 12) := box27654_1_gram40_leftRows.map Grid.ofRows
private theorem box27654_1_gram40_left_eq : splitChild? row27654Orientation.signs box27654_1_gram39_left 0 0 0 7 (133334497181351) false = box27654_1_gram40_left := by decide +kernel

private def box27654_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram39_left 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27654_1_gram40_right : Option (Grid 12) := box27654_1_gram40_rightRows.map Grid.ofRows
private theorem box27654_1_gram40_right_eq : splitChild? row27654Orientation.signs box27654_1_gram39_left 0 0 0 7 (133334497181351) true = box27654_1_gram40_right := by decide +kernel

private theorem box27654_1_gram41_run : box27654_1_gram40_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram40_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram40_left

private def box27654_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram40_left 0 0 1 7 (-70961789363839) false).map Grid.toRows)
private def box27654_1_gram41_left : Option (Grid 12) := box27654_1_gram41_leftRows.map Grid.ofRows
private theorem box27654_1_gram41_left_eq : splitChild? row27654Orientation.signs box27654_1_gram40_left 0 0 1 7 (-70961789363839) false = box27654_1_gram41_left := by decide +kernel

private def box27654_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram40_left 0 0 1 7 (-70961789363839) true).map Grid.toRows)
private def box27654_1_gram41_right : Option (Grid 12) := box27654_1_gram41_rightRows.map Grid.ofRows
private theorem box27654_1_gram41_right_eq : splitChild? row27654Orientation.signs box27654_1_gram40_left 0 0 1 7 (-70961789363839) true = box27654_1_gram41_right := by decide +kernel

private def box27654_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram41_left.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_1_gram42_run0 : Option (Grid 12) := box27654_1_gram42_run0Rows.map Grid.ofRows
private theorem box27654_1_gram42_run0_eq : (box27654_1_gram41_left.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_1_gram42_run0 := by decide +kernel

private theorem box27654_1_gram42_run : box27654_1_gram41_left.bind (run row27654Orientation.signs 2 0x43505071) = box27654_1_gram42_run0 :=
  box27654_1_gram42_run0_eq

private def box27654_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram42_run0 0 0 0 7 (121469120886180) false).map Grid.toRows)
private def box27654_1_gram42_left : Option (Grid 12) := box27654_1_gram42_leftRows.map Grid.ofRows
private theorem box27654_1_gram42_left_eq : splitChild? row27654Orientation.signs box27654_1_gram42_run0 0 0 0 7 (121469120886180) false = box27654_1_gram42_left := by decide +kernel

private def box27654_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram42_run0 0 0 0 7 (121469120886180) true).map Grid.toRows)
private def box27654_1_gram42_right : Option (Grid 12) := box27654_1_gram42_rightRows.map Grid.ofRows
private theorem box27654_1_gram42_right_eq : splitChild? row27654Orientation.signs box27654_1_gram42_run0 0 0 0 7 (121469120886180) true = box27654_1_gram42_right := by decide +kernel

private def box27654_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram42_left.bind (run row27654Orientation.signs 3 0xb35232707310))).map Grid.toRows)
private def box27654_1_gram43_run0 : Option (Grid 12) := box27654_1_gram43_run0Rows.map Grid.ofRows
private theorem box27654_1_gram43_run0_eq : (box27654_1_gram42_left.bind (run row27654Orientation.signs 3 0xb35232707310)) = box27654_1_gram43_run0 := by decide +kernel

private theorem box27654_1_gram43_run : box27654_1_gram42_left.bind (run row27654Orientation.signs 3 0xb35232707310) = box27654_1_gram43_run0 :=
  box27654_1_gram43_run0_eq

private def box27654_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram43_run0 0 0 1 7 (-80341965219539) false).map Grid.toRows)
private def box27654_1_gram43_left : Option (Grid 12) := box27654_1_gram43_leftRows.map Grid.ofRows
private theorem box27654_1_gram43_left_eq : splitChild? row27654Orientation.signs box27654_1_gram43_run0 0 0 1 7 (-80341965219539) false = box27654_1_gram43_left := by decide +kernel

private def box27654_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram43_run0 0 0 1 7 (-80341965219539) true).map Grid.toRows)
private def box27654_1_gram43_right : Option (Grid 12) := box27654_1_gram43_rightRows.map Grid.ofRows
private theorem box27654_1_gram43_right_eq : splitChild? row27654Orientation.signs box27654_1_gram43_run0 0 0 1 7 (-80341965219539) true = box27654_1_gram43_right := by decide +kernel

private def box27654_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram43_left.bind (run row27654Orientation.signs 32 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832b532b281927032709740954085baa295b175975392539053a8b2b532b281a45173415341327043509540b287b175b53254715071734187213270b17021707310))).map Grid.toRows)
private def box27654_1_gram44_run0 : Option (Grid 12) := box27654_1_gram44_run0Rows.map Grid.ofRows
private theorem box27654_1_gram44_run0_eq : (box27654_1_gram43_left.bind (run row27654Orientation.signs 32 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832b532b281927032709740954085baa295b175975392539053a8b2b532b281a45173415341327043509540b287b175b53254715071734187213270b17021707310)) = box27654_1_gram44_run0 := by decide +kernel

private def box27654_1_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram44_run0.bind (run row27654Orientation.signs 30 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832))).map Grid.toRows)
private def box27654_1_gram44_run32 : Option (Grid 12) := box27654_1_gram44_run32Rows.map Grid.ofRows
private theorem box27654_1_gram44_run32_eq : (box27654_1_gram44_run0.bind (run row27654Orientation.signs 30 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832)) = box27654_1_gram44_run32 := by decide +kernel

private theorem box27654_1_gram44_run : box27654_1_gram43_left.bind (run row27654Orientation.signs 62 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832b532b281927032709740954085baa295b175975392539053a8b2b532b281a45173415341327043509540b287b175b53254715071734187213270b17021707310) = box27654_1_gram44_run32 :=
  run_from_eq row27654Orientation.signs 32 30 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832b532b281927032709740954085baa295b175975392539053a8b2b532b281a45173415341327043509540b287b175b53254715071734187213270b17021707310 box27654_1_gram44_run0_eq (box27654_1_gram44_run32_eq)

def box27654_1_gram44 : Tree 12 := .close 62 0xa51050a9a095a175a7b4a0b4b094b9839852a490a097a475a7b4a052a490974085baa495a295a0b4b094b974b98392539053a8b29852b352a0529832b532b281927032709740954085baa295b175975392539053a8b2b532b281a45173415341327043509540b287b175b53254715071734187213270b17021707310
private theorem box27654_1_gram44_checked : box27654_1_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram44_run (by decide +kernel)

private def box27654_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram43_right.bind (run row27654Orientation.signs 5 0x73414350954054715071))).map Grid.toRows)
private def box27654_1_gram45_run0 : Option (Grid 12) := box27654_1_gram45_run0Rows.map Grid.ofRows
private theorem box27654_1_gram45_run0_eq : (box27654_1_gram43_right.bind (run row27654Orientation.signs 5 0x73414350954054715071)) = box27654_1_gram45_run0 := by decide +kernel

private theorem box27654_1_gram45_run : box27654_1_gram43_right.bind (run row27654Orientation.signs 5 0x73414350954054715071) = box27654_1_gram45_run0 :=
  box27654_1_gram45_run0_eq

private def box27654_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram45_run0 0 0 0 7 (115536432738594) false).map Grid.toRows)
private def box27654_1_gram45_left : Option (Grid 12) := box27654_1_gram45_leftRows.map Grid.ofRows
private theorem box27654_1_gram45_left_eq : splitChild? row27654Orientation.signs box27654_1_gram45_run0 0 0 0 7 (115536432738594) false = box27654_1_gram45_left := by decide +kernel

private def box27654_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram45_run0 0 0 0 7 (115536432738594) true).map Grid.toRows)
private def box27654_1_gram45_right : Option (Grid 12) := box27654_1_gram45_rightRows.map Grid.ofRows
private theorem box27654_1_gram45_right_eq : splitChild? row27654Orientation.signs box27654_1_gram45_run0 0 0 0 7 (115536432738594) true = box27654_1_gram45_right := by decide +kernel

private def box27654_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram45_left.bind (run row27654Orientation.signs 11 0x80b48493b07398528532843280324371407132707310))).map Grid.toRows)
private def box27654_1_gram46_run0 : Option (Grid 12) := box27654_1_gram46_run0Rows.map Grid.ofRows
private theorem box27654_1_gram46_run0_eq : (box27654_1_gram45_left.bind (run row27654Orientation.signs 11 0x80b48493b07398528532843280324371407132707310)) = box27654_1_gram46_run0 := by decide +kernel

private theorem box27654_1_gram46_run : box27654_1_gram45_left.bind (run row27654Orientation.signs 11 0x80b48493b07398528532843280324371407132707310) = box27654_1_gram46_run0 :=
  box27654_1_gram46_run0_eq

def box27654_1_gram46 : Tree 12 := .close 11 0x80b48493b07398528532843280324371407132707310
private theorem box27654_1_gram46_checked : box27654_1_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram46_run (by decide +kernel)

private def box27654_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram45_right.bind (run row27654Orientation.signs 3 0x734143505071))).map Grid.toRows)
private def box27654_1_gram47_run0 : Option (Grid 12) := box27654_1_gram47_run0Rows.map Grid.ofRows
private theorem box27654_1_gram47_run0_eq : (box27654_1_gram45_right.bind (run row27654Orientation.signs 3 0x734143505071)) = box27654_1_gram47_run0 := by decide +kernel

private theorem box27654_1_gram47_run : box27654_1_gram45_right.bind (run row27654Orientation.signs 3 0x734143505071) = box27654_1_gram47_run0 :=
  box27654_1_gram47_run0_eq

private def box27654_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram47_run0 0 0 1 7 (-75651877291689) false).map Grid.toRows)
private def box27654_1_gram47_left : Option (Grid 12) := box27654_1_gram47_leftRows.map Grid.ofRows
private theorem box27654_1_gram47_left_eq : splitChild? row27654Orientation.signs box27654_1_gram47_run0 0 0 1 7 (-75651877291689) false = box27654_1_gram47_left := by decide +kernel

private def box27654_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram47_run0 0 0 1 7 (-75651877291689) true).map Grid.toRows)
private def box27654_1_gram47_right : Option (Grid 12) := box27654_1_gram47_rightRows.map Grid.ofRows
private theorem box27654_1_gram47_right_eq : splitChild? row27654Orientation.signs box27654_1_gram47_run0 0 0 1 7 (-75651877291689) true = box27654_1_gram47_right := by decide +kernel

private def box27654_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram47_left.bind (run row27654Orientation.signs 22 0xa095a0b4b094b974b9839053b352a0529871507153418721327021509740b540954091404310507440719741))).map Grid.toRows)
private def box27654_1_gram48_run0 : Option (Grid 12) := box27654_1_gram48_run0Rows.map Grid.ofRows
private theorem box27654_1_gram48_run0_eq : (box27654_1_gram47_left.bind (run row27654Orientation.signs 22 0xa095a0b4b094b974b9839053b352a0529871507153418721327021509740b540954091404310507440719741)) = box27654_1_gram48_run0 := by decide +kernel

private theorem box27654_1_gram48_run : box27654_1_gram47_left.bind (run row27654Orientation.signs 22 0xa095a0b4b094b974b9839053b352a0529871507153418721327021509740b540954091404310507440719741) = box27654_1_gram48_run0 :=
  box27654_1_gram48_run0_eq

def box27654_1_gram48 : Tree 12 := .close 22 0xa095a0b4b094b974b9839053b352a0529871507153418721327021509740b540954091404310507440719741
private theorem box27654_1_gram48_checked : box27654_1_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram48_run (by decide +kernel)

private def box27654_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram47_right.bind (run row27654Orientation.signs 10 0x80b48493b0739852853284328032437132707310))).map Grid.toRows)
private def box27654_1_gram49_run0 : Option (Grid 12) := box27654_1_gram49_run0Rows.map Grid.ofRows
private theorem box27654_1_gram49_run0_eq : (box27654_1_gram47_right.bind (run row27654Orientation.signs 10 0x80b48493b0739852853284328032437132707310)) = box27654_1_gram49_run0 := by decide +kernel

private theorem box27654_1_gram49_run : box27654_1_gram47_right.bind (run row27654Orientation.signs 10 0x80b48493b0739852853284328032437132707310) = box27654_1_gram49_run0 :=
  box27654_1_gram49_run0_eq

def box27654_1_gram49 : Tree 12 := .close 10 0x80b48493b0739852853284328032437132707310
private theorem box27654_1_gram49_checked : box27654_1_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram49_run (by decide +kernel)

def box27654_1_gram47 : Tree 12 := .split 3 0x734143505071 1 7 (-75651877291689) box27654_1_gram48 box27654_1_gram49
private theorem box27654_1_gram47_checked : box27654_1_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram47_run box27654_1_gram47_left_eq box27654_1_gram47_right_eq box27654_1_gram48_checked box27654_1_gram49_checked

def box27654_1_gram45 : Tree 12 := .split 5 0x73414350954054715071 0 7 (115536432738594) box27654_1_gram46 box27654_1_gram47
private theorem box27654_1_gram45_checked : box27654_1_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram43_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram45_run box27654_1_gram45_left_eq box27654_1_gram45_right_eq box27654_1_gram46_checked box27654_1_gram47_checked

def box27654_1_gram43 : Tree 12 := .split 3 0xb35232707310 1 7 (-80341965219539) box27654_1_gram44 box27654_1_gram45
private theorem box27654_1_gram43_checked : box27654_1_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram43_run box27654_1_gram43_left_eq box27654_1_gram43_right_eq box27654_1_gram44_checked box27654_1_gram45_checked

private def box27654_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram42_right.bind (run row27654Orientation.signs 8 0xb175b074b352b5323270217073207310))).map Grid.toRows)
private def box27654_1_gram50_run0 : Option (Grid 12) := box27654_1_gram50_run0Rows.map Grid.ofRows
private theorem box27654_1_gram50_run0_eq : (box27654_1_gram42_right.bind (run row27654Orientation.signs 8 0xb175b074b352b5323270217073207310)) = box27654_1_gram50_run0 := by decide +kernel

private theorem box27654_1_gram50_run : box27654_1_gram42_right.bind (run row27654Orientation.signs 8 0xb175b074b352b5323270217073207310) = box27654_1_gram50_run0 :=
  box27654_1_gram50_run0_eq

private def box27654_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram50_run0 0 0 1 7 (-80341965219539) false).map Grid.toRows)
private def box27654_1_gram50_left : Option (Grid 12) := box27654_1_gram50_leftRows.map Grid.ofRows
private theorem box27654_1_gram50_left_eq : splitChild? row27654Orientation.signs box27654_1_gram50_run0 0 0 1 7 (-80341965219539) false = box27654_1_gram50_left := by decide +kernel

private def box27654_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram50_run0 0 0 1 7 (-80341965219539) true).map Grid.toRows)
private def box27654_1_gram50_right : Option (Grid 12) := box27654_1_gram50_rightRows.map Grid.ofRows
private theorem box27654_1_gram50_right_eq : splitChild? row27654Orientation.signs box27654_1_gram50_run0 0 0 1 7 (-80341965219539) true = box27654_1_gram50_right := by decide +kernel

private def box27654_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram50_left.bind (run row27654Orientation.signs 20 0x9530531050a990a5a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310))).map Grid.toRows)
private def box27654_1_gram51_run0 : Option (Grid 12) := box27654_1_gram51_run0Rows.map Grid.ofRows
private theorem box27654_1_gram51_run0_eq : (box27654_1_gram50_left.bind (run row27654Orientation.signs 20 0x9530531050a990a5a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310)) = box27654_1_gram51_run0 := by decide +kernel

private theorem box27654_1_gram51_run : box27654_1_gram50_left.bind (run row27654Orientation.signs 20 0x9530531050a990a5a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310) = box27654_1_gram51_run0 :=
  box27654_1_gram51_run0_eq

def box27654_1_gram51 : Tree 12 := .close 20 0x9530531050a990a5a0b49053b072b281a4519540b175a152b532b281547150713270b17021707310
private theorem box27654_1_gram51_checked : box27654_1_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram51_run (by decide +kernel)

private def box27654_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram50_right.bind (run row27654Orientation.signs 24 0xb072b28121b0b270b170b0a9a095b175b98390539852b352a052b532853232509540a295905353414350954054715071))).map Grid.toRows)
private def box27654_1_gram52_run0 : Option (Grid 12) := box27654_1_gram52_run0Rows.map Grid.ofRows
private theorem box27654_1_gram52_run0_eq : (box27654_1_gram50_right.bind (run row27654Orientation.signs 24 0xb072b28121b0b270b170b0a9a095b175b98390539852b352a052b532853232509540a295905353414350954054715071)) = box27654_1_gram52_run0 := by decide +kernel

private theorem box27654_1_gram52_run : box27654_1_gram50_right.bind (run row27654Orientation.signs 24 0xb072b28121b0b270b170b0a9a095b175b98390539852b352a052b532853232509540a295905353414350954054715071) = box27654_1_gram52_run0 :=
  box27654_1_gram52_run0_eq

def box27654_1_gram52 : Tree 12 := .close 24 0xb072b28121b0b270b170b0a9a095b175b98390539852b352a052b532853232509540a295905353414350954054715071
private theorem box27654_1_gram52_checked : box27654_1_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram52_run (by decide +kernel)

def box27654_1_gram50 : Tree 12 := .split 8 0xb175b074b352b5323270217073207310 1 7 (-80341965219539) box27654_1_gram51 box27654_1_gram52
private theorem box27654_1_gram50_checked : box27654_1_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram50_run box27654_1_gram50_left_eq box27654_1_gram50_right_eq box27654_1_gram51_checked box27654_1_gram52_checked

def box27654_1_gram42 : Tree 12 := .split 2 0x43505071 0 7 (121469120886180) box27654_1_gram43 box27654_1_gram50
private theorem box27654_1_gram42_checked : box27654_1_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram42_run box27654_1_gram42_left_eq box27654_1_gram42_right_eq box27654_1_gram43_checked box27654_1_gram50_checked

private def box27654_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram41_right.bind (run row27654Orientation.signs 3 0x4350b1745071))).map Grid.toRows)
private def box27654_1_gram53_run0 : Option (Grid 12) := box27654_1_gram53_run0Rows.map Grid.ofRows
private theorem box27654_1_gram53_run0_eq : (box27654_1_gram41_right.bind (run row27654Orientation.signs 3 0x4350b1745071)) = box27654_1_gram53_run0 := by decide +kernel

private theorem box27654_1_gram53_run : box27654_1_gram41_right.bind (run row27654Orientation.signs 3 0x4350b1745071) = box27654_1_gram53_run0 :=
  box27654_1_gram53_run0_eq

private def box27654_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram53_run0 0 0 0 7 (121469120886180) false).map Grid.toRows)
private def box27654_1_gram53_left : Option (Grid 12) := box27654_1_gram53_leftRows.map Grid.ofRows
private theorem box27654_1_gram53_left_eq : splitChild? row27654Orientation.signs box27654_1_gram53_run0 0 0 0 7 (121469120886180) false = box27654_1_gram53_left := by decide +kernel

private def box27654_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram53_run0 0 0 0 7 (121469120886180) true).map Grid.toRows)
private def box27654_1_gram53_right : Option (Grid 12) := box27654_1_gram53_rightRows.map Grid.ofRows
private theorem box27654_1_gram53_right_eq : splitChild? row27654Orientation.signs box27654_1_gram53_run0 0 0 0 7 (121469120886180) true = box27654_1_gram53_right := by decide +kernel

private theorem box27654_1_gram54_run : box27654_1_gram53_left.bind (run row27654Orientation.signs 0 0x0) = box27654_1_gram53_left :=
  run_from_zero row27654Orientation.signs 0 box27654_1_gram53_left

private def box27654_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram53_left 0 0 1 7 (-61581613508139) false).map Grid.toRows)
private def box27654_1_gram54_left : Option (Grid 12) := box27654_1_gram54_leftRows.map Grid.ofRows
private theorem box27654_1_gram54_left_eq : splitChild? row27654Orientation.signs box27654_1_gram53_left 0 0 1 7 (-61581613508139) false = box27654_1_gram54_left := by decide +kernel

private def box27654_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram53_left 0 0 1 7 (-61581613508139) true).map Grid.toRows)
private def box27654_1_gram54_right : Option (Grid 12) := box27654_1_gram54_rightRows.map Grid.ofRows
private theorem box27654_1_gram54_right_eq : splitChild? row27654Orientation.signs box27654_1_gram53_left 0 0 1 7 (-61581613508139) true = box27654_1_gram54_right := by decide +kernel

private def box27654_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram54_left.bind (run row27654Orientation.signs 14 0xb072b281b170b0a9a0952174a0525071427095405074547150714071))).map Grid.toRows)
private def box27654_1_gram55_run0 : Option (Grid 12) := box27654_1_gram55_run0Rows.map Grid.ofRows
private theorem box27654_1_gram55_run0_eq : (box27654_1_gram54_left.bind (run row27654Orientation.signs 14 0xb072b281b170b0a9a0952174a0525071427095405074547150714071)) = box27654_1_gram55_run0 := by decide +kernel

private theorem box27654_1_gram55_run : box27654_1_gram54_left.bind (run row27654Orientation.signs 14 0xb072b281b170b0a9a0952174a0525071427095405074547150714071) = box27654_1_gram55_run0 :=
  box27654_1_gram55_run0_eq

def box27654_1_gram55 : Tree 12 := .close 14 0xb072b281b170b0a9a0952174a0525071427095405074547150714071
private theorem box27654_1_gram55_checked : box27654_1_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram55_run (by decide +kernel)

private def box27654_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram54_right.bind (run row27654Orientation.signs 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310))).map Grid.toRows)
private def box27654_1_gram56_run0 : Option (Grid 12) := box27654_1_gram56_run0Rows.map Grid.ofRows
private theorem box27654_1_gram56_run0_eq : (box27654_1_gram54_right.bind (run row27654Orientation.signs 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310)) = box27654_1_gram56_run0 := by decide +kernel

private theorem box27654_1_gram56_run : box27654_1_gram54_right.bind (run row27654Orientation.signs 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310) = box27654_1_gram56_run0 :=
  box27654_1_gram56_run0_eq

def box27654_1_gram56 : Tree 12 := .close 15 0x80b4b0948493b983b07398328432803243714071b3709270327097307310
private theorem box27654_1_gram56_checked : box27654_1_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram56_run (by decide +kernel)

def box27654_1_gram54 : Tree 12 := .split 0 0x0 1 7 (-61581613508139) box27654_1_gram55 box27654_1_gram56
private theorem box27654_1_gram54_checked : box27654_1_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram54_run box27654_1_gram54_left_eq box27654_1_gram54_right_eq box27654_1_gram55_checked box27654_1_gram56_checked

private def box27654_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram53_right.bind (run row27654Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27654_1_gram57_run0 : Option (Grid 12) := box27654_1_gram57_run0Rows.map Grid.ofRows
private theorem box27654_1_gram57_run0_eq : (box27654_1_gram53_right.bind (run row27654Orientation.signs 1 0x7320)) = box27654_1_gram57_run0 := by decide +kernel

private theorem box27654_1_gram57_run : box27654_1_gram53_right.bind (run row27654Orientation.signs 1 0x7320) = box27654_1_gram57_run0 :=
  box27654_1_gram57_run0_eq

private def box27654_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram57_run0 0 0 1 7 (-61581613508139) false).map Grid.toRows)
private def box27654_1_gram57_left : Option (Grid 12) := box27654_1_gram57_leftRows.map Grid.ofRows
private theorem box27654_1_gram57_left_eq : splitChild? row27654Orientation.signs box27654_1_gram57_run0 0 0 1 7 (-61581613508139) false = box27654_1_gram57_left := by decide +kernel

private def box27654_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram57_run0 0 0 1 7 (-61581613508139) true).map Grid.toRows)
private def box27654_1_gram57_right : Option (Grid 12) := box27654_1_gram57_rightRows.map Grid.ofRows
private theorem box27654_1_gram57_right_eq : splitChild? row27654Orientation.signs box27654_1_gram57_run0 0 0 1 7 (-61581613508139) true = box27654_1_gram57_right := by decide +kernel

private def box27654_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram57_left.bind (run row27654Orientation.signs 18 0xa4909540a475a7b490539852a052a490a295a475a0529540a495a2959053954054715071))).map Grid.toRows)
private def box27654_1_gram58_run0 : Option (Grid 12) := box27654_1_gram58_run0Rows.map Grid.ofRows
private theorem box27654_1_gram58_run0_eq : (box27654_1_gram57_left.bind (run row27654Orientation.signs 18 0xa4909540a475a7b490539852a052a490a295a475a0529540a495a2959053954054715071)) = box27654_1_gram58_run0 := by decide +kernel

private theorem box27654_1_gram58_run : box27654_1_gram57_left.bind (run row27654Orientation.signs 18 0xa4909540a475a7b490539852a052a490a295a475a0529540a495a2959053954054715071) = box27654_1_gram58_run0 :=
  box27654_1_gram58_run0_eq

private def box27654_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram58_run0 0 0 0 7 (127401809033765) false).map Grid.toRows)
private def box27654_1_gram58_left : Option (Grid 12) := box27654_1_gram58_leftRows.map Grid.ofRows
private theorem box27654_1_gram58_left_eq : splitChild? row27654Orientation.signs box27654_1_gram58_run0 0 0 0 7 (127401809033765) false = box27654_1_gram58_left := by decide +kernel

private def box27654_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram58_run0 0 0 0 7 (127401809033765) true).map Grid.toRows)
private def box27654_1_gram58_right : Option (Grid 12) := box27654_1_gram58_rightRows.map Grid.ofRows
private theorem box27654_1_gram58_right_eq : splitChild? row27654Orientation.signs box27654_1_gram58_run0 0 0 0 7 (127401809033765) true = box27654_1_gram58_right := by decide +kernel

private def box27654_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram58_left.bind (run row27654Orientation.signs 4 0xa475a7b4a475a7b4))).map Grid.toRows)
private def box27654_1_gram59_run0 : Option (Grid 12) := box27654_1_gram59_run0Rows.map Grid.ofRows
private theorem box27654_1_gram59_run0_eq : (box27654_1_gram58_left.bind (run row27654Orientation.signs 4 0xa475a7b4a475a7b4)) = box27654_1_gram59_run0 := by decide +kernel

private theorem box27654_1_gram59_run : box27654_1_gram58_left.bind (run row27654Orientation.signs 4 0xa475a7b4a475a7b4) = box27654_1_gram59_run0 :=
  box27654_1_gram59_run0_eq

private def box27654_1_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram59_run0 0 0 1 7 (-66271701435989) false).map Grid.toRows)
private def box27654_1_gram59_left : Option (Grid 12) := box27654_1_gram59_leftRows.map Grid.ofRows
private theorem box27654_1_gram59_left_eq : splitChild? row27654Orientation.signs box27654_1_gram59_run0 0 0 1 7 (-66271701435989) false = box27654_1_gram59_left := by decide +kernel

private def box27654_1_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram59_run0 0 0 1 7 (-66271701435989) true).map Grid.toRows)
private def box27654_1_gram59_right : Option (Grid 12) := box27654_1_gram59_rightRows.map Grid.ofRows
private theorem box27654_1_gram59_right_eq : splitChild? row27654Orientation.signs box27654_1_gram59_run0 0 0 1 7 (-66271701435989) true = box27654_1_gram59_right := by decide +kernel

private def box27654_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram59_left.bind (run row27654Orientation.signs 12 0x547050a9a095a0b49053b072b281547150714071b1702170))).map Grid.toRows)
private def box27654_1_gram60_run0 : Option (Grid 12) := box27654_1_gram60_run0Rows.map Grid.ofRows
private theorem box27654_1_gram60_run0_eq : (box27654_1_gram59_left.bind (run row27654Orientation.signs 12 0x547050a9a095a0b49053b072b281547150714071b1702170)) = box27654_1_gram60_run0 := by decide +kernel

private theorem box27654_1_gram60_run : box27654_1_gram59_left.bind (run row27654Orientation.signs 12 0x547050a9a095a0b49053b072b281547150714071b1702170) = box27654_1_gram60_run0 :=
  box27654_1_gram60_run0_eq

def box27654_1_gram60 : Tree 12 := .close 12 0x547050a9a095a0b49053b072b281547150714071b1702170
private theorem box27654_1_gram60_checked : box27654_1_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram59_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram60_run (by decide +kernel)

private def box27654_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram59_right.bind (run row27654Orientation.signs 15 0xb094b974b983b073975390539852853253714071b3709270327097307310))).map Grid.toRows)
private def box27654_1_gram61_run0 : Option (Grid 12) := box27654_1_gram61_run0Rows.map Grid.ofRows
private theorem box27654_1_gram61_run0_eq : (box27654_1_gram59_right.bind (run row27654Orientation.signs 15 0xb094b974b983b073975390539852853253714071b3709270327097307310)) = box27654_1_gram61_run0 := by decide +kernel

private theorem box27654_1_gram61_run : box27654_1_gram59_right.bind (run row27654Orientation.signs 15 0xb094b974b983b073975390539852853253714071b3709270327097307310) = box27654_1_gram61_run0 :=
  box27654_1_gram61_run0_eq

def box27654_1_gram61 : Tree 12 := .close 15 0xb094b974b983b073975390539852853253714071b3709270327097307310
private theorem box27654_1_gram61_checked : box27654_1_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram59_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram61_run (by decide +kernel)

def box27654_1_gram59 : Tree 12 := .split 4 0xa475a7b4a475a7b4 1 7 (-66271701435989) box27654_1_gram60 box27654_1_gram61
private theorem box27654_1_gram59_checked : box27654_1_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram58_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram59_run box27654_1_gram59_left_eq box27654_1_gram59_right_eq box27654_1_gram60_checked box27654_1_gram61_checked

private def box27654_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram58_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b532b28150713270b17021707310))).map Grid.toRows)
private def box27654_1_gram62_run0 : Option (Grid 12) := box27654_1_gram62_run0Rows.map Grid.ofRows
private theorem box27654_1_gram62_run0_eq : (box27654_1_gram58_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b532b28150713270b17021707310)) = box27654_1_gram62_run0 := by decide +kernel

private theorem box27654_1_gram62_run : box27654_1_gram58_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b532b28150713270b17021707310) = box27654_1_gram62_run0 :=
  box27654_1_gram62_run0_eq

def box27654_1_gram62 : Tree 12 := .close 18 0xb072b28121b0b270b170b0a9a095b9839053b072b352b532b28150713270b17021707310
private theorem box27654_1_gram62_checked : box27654_1_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram62_run (by decide +kernel)

def box27654_1_gram58 : Tree 12 := .split 18 0xa4909540a475a7b490539852a052a490a295a475a0529540a495a2959053954054715071 0 7 (127401809033765) box27654_1_gram59 box27654_1_gram62
private theorem box27654_1_gram58_checked : box27654_1_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram58_run box27654_1_gram58_left_eq box27654_1_gram58_right_eq box27654_1_gram59_checked box27654_1_gram62_checked

private def box27654_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram57_right.bind (run row27654Orientation.signs 19 0x10baa095b07450749053a0525471507140719540a29571549053547150719540715454715071))).map Grid.toRows)
private def box27654_1_gram63_run0 : Option (Grid 12) := box27654_1_gram63_run0Rows.map Grid.ofRows
private theorem box27654_1_gram63_run0_eq : (box27654_1_gram57_right.bind (run row27654Orientation.signs 19 0x10baa095b07450749053a0525471507140719540a29571549053547150719540715454715071)) = box27654_1_gram63_run0 := by decide +kernel

private theorem box27654_1_gram63_run : box27654_1_gram57_right.bind (run row27654Orientation.signs 19 0x10baa095b07450749053a0525471507140719540a29571549053547150719540715454715071) = box27654_1_gram63_run0 :=
  box27654_1_gram63_run0_eq

def box27654_1_gram63 : Tree 12 := .close 19 0x10baa095b07450749053a0525471507140719540a29571549053547150719540715454715071
private theorem box27654_1_gram63_checked : box27654_1_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram63_run (by decide +kernel)

def box27654_1_gram57 : Tree 12 := .split 1 0x7320 1 7 (-61581613508139) box27654_1_gram58 box27654_1_gram63
private theorem box27654_1_gram57_checked : box27654_1_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram57_run box27654_1_gram57_left_eq box27654_1_gram57_right_eq box27654_1_gram58_checked box27654_1_gram63_checked

def box27654_1_gram53 : Tree 12 := .split 3 0x4350b1745071 0 7 (121469120886180) box27654_1_gram54 box27654_1_gram57
private theorem box27654_1_gram53_checked : box27654_1_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram53_run box27654_1_gram53_left_eq box27654_1_gram53_right_eq box27654_1_gram54_checked box27654_1_gram57_checked

def box27654_1_gram41 : Tree 12 := .split 0 0x0 1 7 (-70961789363839) box27654_1_gram42 box27654_1_gram53
private theorem box27654_1_gram41_checked : box27654_1_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram41_run box27654_1_gram41_left_eq box27654_1_gram41_right_eq box27654_1_gram42_checked box27654_1_gram53_checked

private def box27654_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram40_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_1_gram64_run0 : Option (Grid 12) := box27654_1_gram64_run0Rows.map Grid.ofRows
private theorem box27654_1_gram64_run0_eq : (box27654_1_gram40_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_1_gram64_run0 := by decide +kernel

private theorem box27654_1_gram64_run : box27654_1_gram40_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_1_gram64_run0 :=
  box27654_1_gram64_run0_eq

private def box27654_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram64_run0 0 0 1 7 (-70961789363839) false).map Grid.toRows)
private def box27654_1_gram64_left : Option (Grid 12) := box27654_1_gram64_leftRows.map Grid.ofRows
private theorem box27654_1_gram64_left_eq : splitChild? row27654Orientation.signs box27654_1_gram64_run0 0 0 1 7 (-70961789363839) false = box27654_1_gram64_left := by decide +kernel

private def box27654_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_1_gram64_run0 0 0 1 7 (-70961789363839) true).map Grid.toRows)
private def box27654_1_gram64_right : Option (Grid 12) := box27654_1_gram64_rightRows.map Grid.ofRows
private theorem box27654_1_gram64_right_eq : splitChild? row27654Orientation.signs box27654_1_gram64_run0 0 0 1 7 (-70961789363839) true = box27654_1_gram64_right := by decide +kernel

private def box27654_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram64_left.bind (run row27654Orientation.signs 27 0x90a5a095a0b4b072a052b281a9509540a295b175a0b492539053b072b532b28132509540a475b175b532547150713270b17021707310))).map Grid.toRows)
private def box27654_1_gram65_run0 : Option (Grid 12) := box27654_1_gram65_run0Rows.map Grid.ofRows
private theorem box27654_1_gram65_run0_eq : (box27654_1_gram64_left.bind (run row27654Orientation.signs 27 0x90a5a095a0b4b072a052b281a9509540a295b175a0b492539053b072b532b28132509540a475b175b532547150713270b17021707310)) = box27654_1_gram65_run0 := by decide +kernel

private theorem box27654_1_gram65_run : box27654_1_gram64_left.bind (run row27654Orientation.signs 27 0x90a5a095a0b4b072a052b281a9509540a295b175a0b492539053b072b532b28132509540a475b175b532547150713270b17021707310) = box27654_1_gram65_run0 :=
  box27654_1_gram65_run0_eq

def box27654_1_gram65 : Tree 12 := .close 27 0x90a5a095a0b4b072a052b281a9509540a295b175a0b492539053b072b532b28132509540a475b175b532547150713270b17021707310
private theorem box27654_1_gram65_checked : box27654_1_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box27654_1_gram65_run (by decide +kernel)

private def box27654_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram64_right.bind (run row27654Orientation.signs 23 0xb072b28121b0b270b170b0a9a095b983b352a052b5329540a2959053985295402130905332509540b17454715071))).map Grid.toRows)
private def box27654_1_gram66_run0 : Option (Grid 12) := box27654_1_gram66_run0Rows.map Grid.ofRows
private theorem box27654_1_gram66_run0_eq : (box27654_1_gram64_right.bind (run row27654Orientation.signs 23 0xb072b28121b0b270b170b0a9a095b983b352a052b5329540a2959053985295402130905332509540b17454715071)) = box27654_1_gram66_run0 := by decide +kernel

private theorem box27654_1_gram66_run : box27654_1_gram64_right.bind (run row27654Orientation.signs 23 0xb072b28121b0b270b170b0a9a095b983b352a052b5329540a2959053985295402130905332509540b17454715071) = box27654_1_gram66_run0 :=
  box27654_1_gram66_run0_eq

def box27654_1_gram66 : Tree 12 := .close 23 0xb072b28121b0b270b170b0a9a095b983b352a052b5329540a2959053985295402130905332509540b17454715071
private theorem box27654_1_gram66_checked : box27654_1_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram66_run (by decide +kernel)

def box27654_1_gram64 : Tree 12 := .split 1 0xb074 1 7 (-70961789363839) box27654_1_gram65 box27654_1_gram66
private theorem box27654_1_gram64_checked : box27654_1_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram64_run box27654_1_gram64_left_eq box27654_1_gram64_right_eq box27654_1_gram65_checked box27654_1_gram66_checked

def box27654_1_gram40 : Tree 12 := .split 0 0x0 0 7 (133334497181351) box27654_1_gram41 box27654_1_gram64
private theorem box27654_1_gram40_checked : box27654_1_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram40_run box27654_1_gram40_left_eq box27654_1_gram40_right_eq box27654_1_gram41_checked box27654_1_gram64_checked

private def box27654_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram39_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_1_gram67_run0 : Option (Grid 12) := box27654_1_gram67_run0Rows.map Grid.ofRows
private theorem box27654_1_gram67_run0_eq : (box27654_1_gram39_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_1_gram67_run0 := by decide +kernel

private theorem box27654_1_gram67_run : box27654_1_gram39_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_1_gram67_run0 :=
  box27654_1_gram67_run0_eq

def box27654_1_gram67 : Tree 12 := .close 1 0x5471
private theorem box27654_1_gram67_checked : box27654_1_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram67_run (by decide +kernel)

def box27654_1_gram39 : Tree 12 := .split 0 0x0 1 7 (-52201437652439) box27654_1_gram40 box27654_1_gram67
private theorem box27654_1_gram39_checked : box27654_1_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box27654_1_gram39_run box27654_1_gram39_left_eq box27654_1_gram39_right_eq box27654_1_gram40_checked box27654_1_gram67_checked

private def box27654_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_1_gram38_right.bind (run row27654Orientation.signs 9 0x90a5a095a0b4b07490539540a47550745470))).map Grid.toRows)
private def box27654_1_gram68_run0 : Option (Grid 12) := box27654_1_gram68_run0Rows.map Grid.ofRows
private theorem box27654_1_gram68_run0_eq : (box27654_1_gram38_right.bind (run row27654Orientation.signs 9 0x90a5a095a0b4b07490539540a47550745470)) = box27654_1_gram68_run0 := by decide +kernel

private theorem box27654_1_gram68_run : box27654_1_gram38_right.bind (run row27654Orientation.signs 9 0x90a5a095a0b4b07490539540a47550745470) = box27654_1_gram68_run0 :=
  box27654_1_gram68_run0_eq

def box27654_1_gram68 : Tree 12 := .close 9 0x90a5a095a0b4b07490539540a47550745470
private theorem box27654_1_gram68_checked : box27654_1_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box27654_1_gram68_run (by decide +kernel)

def box27654_1_gram38 : Tree 12 := .split 0 0x0 0 7 (157065249771694) box27654_1_gram39 box27654_1_gram68
private theorem box27654_1_gram38_checked : box27654_1_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram38_run box27654_1_gram38_left_eq box27654_1_gram38_right_eq box27654_1_gram39_checked box27654_1_gram68_checked

def box27654_1_gram28 : Tree 12 := .split 2 0xb0747320 1 7 (-89722141075238) box27654_1_gram29 box27654_1_gram38
theorem box27654_1_gram28_checked : box27654_1_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_1_gram28_run box27654_1_gram28_left_eq box27654_1_gram28_right_eq box27654_1_gram29_checked box27654_1_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
