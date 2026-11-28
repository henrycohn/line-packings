module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13.Bounds

/-! # Gram checks for row 11395 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11395_13_gram28_run : box11395_13_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram0_right

private def box11395_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram0_right 0 0 3 6 (140003622414218) false).map Grid.toRows)
private def box11395_13_gram28_left : Option (Grid 12) := box11395_13_gram28_leftRows.map Grid.ofRows
private theorem box11395_13_gram28_left_eq : splitChild? row11395Orientation.signs box11395_13_gram0_right 0 0 3 6 (140003622414218) false = box11395_13_gram28_left := by decide +kernel

private def box11395_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram0_right 0 0 3 6 (140003622414218) true).map Grid.toRows)
private def box11395_13_gram28_right : Option (Grid 12) := box11395_13_gram28_rightRows.map Grid.ofRows
private theorem box11395_13_gram28_right_eq : splitChild? row11395Orientation.signs box11395_13_gram0_right 0 0 3 6 (140003622414218) true = box11395_13_gram28_right := by decide +kernel

private theorem box11395_13_gram29_run : box11395_13_gram28_left.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram28_left :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram28_left

private def box11395_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram28_left 0 0 2 3 (82195912305593) false).map Grid.toRows)
private def box11395_13_gram29_left : Option (Grid 12) := box11395_13_gram29_leftRows.map Grid.ofRows
private theorem box11395_13_gram29_left_eq : splitChild? row11395Orientation.signs box11395_13_gram28_left 0 0 2 3 (82195912305593) false = box11395_13_gram29_left := by decide +kernel

private def box11395_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram28_left 0 0 2 3 (82195912305593) true).map Grid.toRows)
private def box11395_13_gram29_right : Option (Grid 12) := box11395_13_gram29_rightRows.map Grid.ofRows
private theorem box11395_13_gram29_right_eq : splitChild? row11395Orientation.signs box11395_13_gram28_left 0 0 2 3 (82195912305593) true = box11395_13_gram29_right := by decide +kernel

private theorem box11395_13_gram30_run : box11395_13_gram29_left.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram29_left :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram29_left

private def box11395_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram29_left 0 0 3 6 (105525440703540) false).map Grid.toRows)
private def box11395_13_gram30_left : Option (Grid 12) := box11395_13_gram30_leftRows.map Grid.ofRows
private theorem box11395_13_gram30_left_eq : splitChild? row11395Orientation.signs box11395_13_gram29_left 0 0 3 6 (105525440703540) false = box11395_13_gram30_left := by decide +kernel

private def box11395_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram29_left 0 0 3 6 (105525440703540) true).map Grid.toRows)
private def box11395_13_gram30_right : Option (Grid 12) := box11395_13_gram30_rightRows.map Grid.ofRows
private theorem box11395_13_gram30_right_eq : splitChild? row11395Orientation.signs box11395_13_gram29_left 0 0 3 6 (105525440703540) true = box11395_13_gram30_right := by decide +kernel

private theorem box11395_13_gram31_run : box11395_13_gram30_left.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram30_left :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram30_left

private def box11395_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram30_left 0 0 2 3 (54939102203960) false).map Grid.toRows)
private def box11395_13_gram31_left : Option (Grid 12) := box11395_13_gram31_leftRows.map Grid.ofRows
private theorem box11395_13_gram31_left_eq : splitChild? row11395Orientation.signs box11395_13_gram30_left 0 0 2 3 (54939102203960) false = box11395_13_gram31_left := by decide +kernel

private def box11395_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram30_left 0 0 2 3 (54939102203960) true).map Grid.toRows)
private def box11395_13_gram31_right : Option (Grid 12) := box11395_13_gram31_rightRows.map Grid.ofRows
private theorem box11395_13_gram31_right_eq : splitChild? row11395Orientation.signs box11395_13_gram30_left 0 0 2 3 (54939102203960) true = box11395_13_gram31_right := by decide +kernel

private def box11395_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram31_left.bind (run row11395Orientation.signs 21 0xb263b37242109184b263b3724031b263b37243818170b263b3727032b276728576538253763282712130))).map Grid.toRows)
private def box11395_13_gram32_run0 : Option (Grid 12) := box11395_13_gram32_run0Rows.map Grid.ofRows
private theorem box11395_13_gram32_run0_eq : (box11395_13_gram31_left.bind (run row11395Orientation.signs 21 0xb263b37242109184b263b3724031b263b37243818170b263b3727032b276728576538253763282712130)) = box11395_13_gram32_run0 := by decide +kernel

private theorem box11395_13_gram32_run : box11395_13_gram31_left.bind (run row11395Orientation.signs 21 0xb263b37242109184b263b3724031b263b37243818170b263b3727032b276728576538253763282712130) = box11395_13_gram32_run0 :=
  box11395_13_gram32_run0_eq

private def box11395_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram32_run0 0 0 3 6 (88286349848201) false).map Grid.toRows)
private def box11395_13_gram32_left : Option (Grid 12) := box11395_13_gram32_leftRows.map Grid.ofRows
private theorem box11395_13_gram32_left_eq : splitChild? row11395Orientation.signs box11395_13_gram32_run0 0 0 3 6 (88286349848201) false = box11395_13_gram32_left := by decide +kernel

private def box11395_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram32_run0 0 0 3 6 (88286349848201) true).map Grid.toRows)
private def box11395_13_gram32_right : Option (Grid 12) := box11395_13_gram32_rightRows.map Grid.ofRows
private theorem box11395_13_gram32_right_eq : splitChild? row11395Orientation.signs box11395_13_gram32_run0 0 0 3 6 (88286349848201) true = box11395_13_gram32_right := by decide +kernel

private def box11395_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram32_left.bind (run row11395Orientation.signs 20 0xb08480b3b263b063b372b480b084b263b372b263b063b372b263b37296a7b2637653b37265326032))).map Grid.toRows)
private def box11395_13_gram33_run0 : Option (Grid 12) := box11395_13_gram33_run0Rows.map Grid.ofRows
private theorem box11395_13_gram33_run0_eq : (box11395_13_gram32_left.bind (run row11395Orientation.signs 20 0xb08480b3b263b063b372b480b084b263b372b263b063b372b263b37296a7b2637653b37265326032)) = box11395_13_gram33_run0 := by decide +kernel

private theorem box11395_13_gram33_run : box11395_13_gram32_left.bind (run row11395Orientation.signs 20 0xb08480b3b263b063b372b480b084b263b372b263b063b372b263b37296a7b2637653b37265326032) = box11395_13_gram33_run0 :=
  box11395_13_gram33_run0_eq

private def box11395_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram33_run0 0 0 2 3 (41310697153144) false).map Grid.toRows)
private def box11395_13_gram33_left : Option (Grid 12) := box11395_13_gram33_leftRows.map Grid.ofRows
private theorem box11395_13_gram33_left_eq : splitChild? row11395Orientation.signs box11395_13_gram33_run0 0 0 2 3 (41310697153144) false = box11395_13_gram33_left := by decide +kernel

private def box11395_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram33_run0 0 0 2 3 (41310697153144) true).map Grid.toRows)
private def box11395_13_gram33_right : Option (Grid 12) := box11395_13_gram33_rightRows.map Grid.ofRows
private theorem box11395_13_gram33_right_eq : splitChild? row11395Orientation.signs box11395_13_gram33_run0 0 0 2 3 (41310697153144) true = box11395_13_gram33_right := by decide +kernel

private def box11395_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram33_left.bind (run row11395Orientation.signs 32 0xb321213021b732b6b194b263b45391b2b372b362b1327132431040b892a6a2867285b875b084b15480b3b873b573b563b263b06386538253b372b36265325132603240314321b4802130))).map Grid.toRows)
private def box11395_13_gram34_run0 : Option (Grid 12) := box11395_13_gram34_run0Rows.map Grid.ofRows
private theorem box11395_13_gram34_run0_eq : (box11395_13_gram33_left.bind (run row11395Orientation.signs 32 0xb321213021b732b6b194b263b45391b2b372b362b1327132431040b892a6a2867285b875b084b15480b3b873b573b563b263b06386538253b372b36265325132603240314321b4802130)) = box11395_13_gram34_run0 := by decide +kernel

private def box11395_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram34_run0.bind (run row11395Orientation.signs 5 0xb321213021b732b6b194))).map Grid.toRows)
private def box11395_13_gram34_run32 : Option (Grid 12) := box11395_13_gram34_run32Rows.map Grid.ofRows
private theorem box11395_13_gram34_run32_eq : (box11395_13_gram34_run0.bind (run row11395Orientation.signs 5 0xb321213021b732b6b194)) = box11395_13_gram34_run32 := by decide +kernel

private theorem box11395_13_gram34_run : box11395_13_gram33_left.bind (run row11395Orientation.signs 37 0xb321213021b732b6b194b263b45391b2b372b362b1327132431040b892a6a2867285b875b084b15480b3b873b573b563b263b06386538253b372b36265325132603240314321b4802130) = box11395_13_gram34_run32 :=
  run_from_eq row11395Orientation.signs 32 5 0xb321213021b732b6b194b263b45391b2b372b362b1327132431040b892a6a2867285b875b084b15480b3b873b573b563b263b06386538253b372b36265325132603240314321b4802130 box11395_13_gram34_run0_eq (box11395_13_gram34_run32_eq)

def box11395_13_gram34 : Tree 12 := .close 37 0xb321213021b732b6b194b263b45391b2b372b362b1327132431040b892a6a2867285b875b084b15480b3b873b573b563b263b06386538253b372b36265325132603240314321b4802130
private theorem box11395_13_gram34_checked : box11395_13_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram34_run (by decide +kernel)

private def box11395_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram33_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram35_run0 : Option (Grid 12) := box11395_13_gram35_run0Rows.map Grid.ofRows
private theorem box11395_13_gram35_run0_eq : (box11395_13_gram33_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram35_run0 := by decide +kernel

private theorem box11395_13_gram35_run : box11395_13_gram33_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram35_run0 :=
  box11395_13_gram35_run0_eq

def box11395_13_gram35 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram35_checked : box11395_13_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram35_run (by decide +kernel)

def box11395_13_gram33 : Tree 12 := .split 20 0xb08480b3b263b063b372b480b084b263b372b263b063b372b263b37296a7b2637653b37265326032 2 3 (41310697153144) box11395_13_gram34 box11395_13_gram35
private theorem box11395_13_gram33_checked : box11395_13_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram33_run box11395_13_gram33_left_eq box11395_13_gram33_right_eq box11395_13_gram34_checked box11395_13_gram35_checked

private def box11395_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram32_right.bind (run row11395Orientation.signs 21 0xb273b2637253b372b36232412130432040b832b680b3b873b263b063b372b362b084b263b372b072b362))).map Grid.toRows)
private def box11395_13_gram36_run0 : Option (Grid 12) := box11395_13_gram36_run0Rows.map Grid.ofRows
private theorem box11395_13_gram36_run0_eq : (box11395_13_gram32_right.bind (run row11395Orientation.signs 21 0xb273b2637253b372b36232412130432040b832b680b3b873b263b063b372b362b084b263b372b072b362)) = box11395_13_gram36_run0 := by decide +kernel

private theorem box11395_13_gram36_run : box11395_13_gram32_right.bind (run row11395Orientation.signs 21 0xb273b2637253b372b36232412130432040b832b680b3b873b263b063b372b362b084b263b372b072b362) = box11395_13_gram36_run0 :=
  box11395_13_gram36_run0_eq

def box11395_13_gram36 : Tree 12 := .close 21 0xb273b2637253b372b36232412130432040b832b680b3b873b263b063b372b362b084b263b372b072b362
private theorem box11395_13_gram36_checked : box11395_13_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram36_run (by decide +kernel)

def box11395_13_gram32 : Tree 12 := .split 21 0xb263b37242109184b263b3724031b263b37243818170b263b3727032b276728576538253763282712130 3 6 (88286349848201) box11395_13_gram33 box11395_13_gram36
private theorem box11395_13_gram32_checked : box11395_13_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram32_run box11395_13_gram32_left_eq box11395_13_gram32_right_eq box11395_13_gram33_checked box11395_13_gram36_checked

private def box11395_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram31_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram37_run0 : Option (Grid 12) := box11395_13_gram37_run0Rows.map Grid.ofRows
private theorem box11395_13_gram37_run0_eq : (box11395_13_gram31_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram37_run0 := by decide +kernel

private theorem box11395_13_gram37_run : box11395_13_gram31_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram37_run0 :=
  box11395_13_gram37_run0_eq

def box11395_13_gram37 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram37_checked : box11395_13_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram37_run (by decide +kernel)

def box11395_13_gram31 : Tree 12 := .split 0 0x0 2 3 (54939102203960) box11395_13_gram32 box11395_13_gram37
private theorem box11395_13_gram31_checked : box11395_13_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram31_run box11395_13_gram31_left_eq box11395_13_gram31_right_eq box11395_13_gram32_checked box11395_13_gram37_checked

private theorem box11395_13_gram38_run : box11395_13_gram30_right.bind (run row11395Orientation.signs 0 0x0) = box11395_13_gram30_right :=
  run_from_zero row11395Orientation.signs 0 box11395_13_gram30_right

private def box11395_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram30_right 0 0 2 3 (54939102203960) false).map Grid.toRows)
private def box11395_13_gram38_left : Option (Grid 12) := box11395_13_gram38_leftRows.map Grid.ofRows
private theorem box11395_13_gram38_left_eq : splitChild? row11395Orientation.signs box11395_13_gram30_right 0 0 2 3 (54939102203960) false = box11395_13_gram38_left := by decide +kernel

private def box11395_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram30_right 0 0 2 3 (54939102203960) true).map Grid.toRows)
private def box11395_13_gram38_right : Option (Grid 12) := box11395_13_gram38_rightRows.map Grid.ofRows
private theorem box11395_13_gram38_right_eq : splitChild? row11395Orientation.signs box11395_13_gram30_right 0 0 2 3 (54939102203960) true = box11395_13_gram38_right := by decide +kernel

private def box11395_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram38_left.bind (run row11395Orientation.signs 20 0x30414021213032b6b372b263b372b362b286b2638653b3726532b276728565738253763282712130))).map Grid.toRows)
private def box11395_13_gram39_run0 : Option (Grid 12) := box11395_13_gram39_run0Rows.map Grid.ofRows
private theorem box11395_13_gram39_run0_eq : (box11395_13_gram38_left.bind (run row11395Orientation.signs 20 0x30414021213032b6b372b263b372b362b286b2638653b3726532b276728565738253763282712130)) = box11395_13_gram39_run0 := by decide +kernel

private theorem box11395_13_gram39_run : box11395_13_gram38_left.bind (run row11395Orientation.signs 20 0x30414021213032b6b372b263b372b362b286b2638653b3726532b276728565738253763282712130) = box11395_13_gram39_run0 :=
  box11395_13_gram39_run0_eq

def box11395_13_gram39 : Tree 12 := .close 20 0x30414021213032b6b372b263b372b362b286b2638653b3726532b276728565738253763282712130
private theorem box11395_13_gram39_checked : box11395_13_gram39.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram39_run (by decide +kernel)

private def box11395_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram38_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_13_gram40_run0 : Option (Grid 12) := box11395_13_gram40_run0Rows.map Grid.ofRows
private theorem box11395_13_gram40_run0_eq : (box11395_13_gram38_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_13_gram40_run0 := by decide +kernel

private theorem box11395_13_gram40_run : box11395_13_gram38_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_13_gram40_run0 :=
  box11395_13_gram40_run0_eq

def box11395_13_gram40 : Tree 12 := .close 3 0x304140212130
private theorem box11395_13_gram40_checked : box11395_13_gram40.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram40_run (by decide +kernel)

def box11395_13_gram38 : Tree 12 := .split 0 0x0 2 3 (54939102203960) box11395_13_gram39 box11395_13_gram40
private theorem box11395_13_gram38_checked : box11395_13_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram38_run box11395_13_gram38_left_eq box11395_13_gram38_right_eq box11395_13_gram39_checked box11395_13_gram40_checked

def box11395_13_gram30 : Tree 12 := .split 0 0x0 3 6 (105525440703540) box11395_13_gram31 box11395_13_gram38
private theorem box11395_13_gram30_checked : box11395_13_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram30_run box11395_13_gram30_left_eq box11395_13_gram30_right_eq box11395_13_gram31_checked box11395_13_gram38_checked

private def box11395_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram29_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_13_gram41_run0 : Option (Grid 12) := box11395_13_gram41_run0Rows.map Grid.ofRows
private theorem box11395_13_gram41_run0_eq : (box11395_13_gram29_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_13_gram41_run0 := by decide +kernel

private theorem box11395_13_gram41_run : box11395_13_gram29_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_13_gram41_run0 :=
  box11395_13_gram41_run0_eq

def box11395_13_gram41 : Tree 12 := .close 1 0x7230
private theorem box11395_13_gram41_checked : box11395_13_gram41.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram41_run (by decide +kernel)

def box11395_13_gram29 : Tree 12 := .split 0 0x0 2 3 (82195912305593) box11395_13_gram30 box11395_13_gram41
private theorem box11395_13_gram29_checked : box11395_13_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram29_run box11395_13_gram29_left_eq box11395_13_gram29_right_eq box11395_13_gram30_checked box11395_13_gram41_checked

private def box11395_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram28_right.bind (run row11395Orientation.signs 1 0x6183))).map Grid.toRows)
private def box11395_13_gram42_run0 : Option (Grid 12) := box11395_13_gram42_run0Rows.map Grid.ofRows
private theorem box11395_13_gram42_run0_eq : (box11395_13_gram28_right.bind (run row11395Orientation.signs 1 0x6183)) = box11395_13_gram42_run0 := by decide +kernel

private theorem box11395_13_gram42_run : box11395_13_gram28_right.bind (run row11395Orientation.signs 1 0x6183) = box11395_13_gram42_run0 :=
  box11395_13_gram42_run0_eq

private def box11395_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram42_run0 0 0 2 3 (82195912305593) false).map Grid.toRows)
private def box11395_13_gram42_left : Option (Grid 12) := box11395_13_gram42_leftRows.map Grid.ofRows
private theorem box11395_13_gram42_left_eq : splitChild? row11395Orientation.signs box11395_13_gram42_run0 0 0 2 3 (82195912305593) false = box11395_13_gram42_left := by decide +kernel

private def box11395_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram42_run0 0 0 2 3 (82195912305593) true).map Grid.toRows)
private def box11395_13_gram42_right : Option (Grid 12) := box11395_13_gram42_rightRows.map Grid.ofRows
private theorem box11395_13_gram42_right_eq : splitChild? row11395Orientation.signs box11395_13_gram42_run0 0 0 2 3 (82195912305593) true = box11395_13_gram42_right := by decide +kernel

private def box11395_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram42_left.bind (run row11395Orientation.signs 3 0x725360322130))).map Grid.toRows)
private def box11395_13_gram43_run0 : Option (Grid 12) := box11395_13_gram43_run0Rows.map Grid.ofRows
private theorem box11395_13_gram43_run0_eq : (box11395_13_gram42_left.bind (run row11395Orientation.signs 3 0x725360322130)) = box11395_13_gram43_run0 := by decide +kernel

private theorem box11395_13_gram43_run : box11395_13_gram42_left.bind (run row11395Orientation.signs 3 0x725360322130) = box11395_13_gram43_run0 :=
  box11395_13_gram43_run0_eq

private def box11395_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram43_run0 0 0 3 6 (174481804124895) false).map Grid.toRows)
private def box11395_13_gram43_left : Option (Grid 12) := box11395_13_gram43_leftRows.map Grid.ofRows
private theorem box11395_13_gram43_left_eq : splitChild? row11395Orientation.signs box11395_13_gram43_run0 0 0 3 6 (174481804124895) false = box11395_13_gram43_left := by decide +kernel

private def box11395_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram43_run0 0 0 3 6 (174481804124895) true).map Grid.toRows)
private def box11395_13_gram43_right : Option (Grid 12) := box11395_13_gram43_rightRows.map Grid.ofRows
private theorem box11395_13_gram43_right_eq : splitChild? row11395Orientation.signs box11395_13_gram43_run0 0 0 3 6 (174481804124895) true = box11395_13_gram43_right := by decide +kernel

private def box11395_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram43_left.bind (run row11395Orientation.signs 32 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480763064306130438661838673406381437081603140317621643061304386718361834063814360314031643061304386618386738143603140317621643061304386718361838163706381436031403164306130438661838673814360314031762164306130438671836183867381638143603140317621643061304381603140316480613061838673816381434381603140317621613064a87285718361838673816364538253814343818271603176306130768365837183816360316130))).map Grid.toRows)
private def box11395_13_gram44_run0 : Option (Grid 12) := box11395_13_gram44_run0Rows.map Grid.ofRows
private theorem box11395_13_gram44_run0_eq : (box11395_13_gram43_left.bind (run row11395Orientation.signs 32 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480763064306130438661838673406381437081603140317621643061304386718361834063814360314031643061304386618386738143603140317621643061304386718361838163706381436031403164306130438661838673814360314031762164306130438671836183867381638143603140317621643061304381603140316480613061838673816381434381603140317621613064a87285718361838673816364538253814343818271603176306130768365837183816360316130)) = box11395_13_gram44_run0 := by decide +kernel

private def box11395_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram44_run0.bind (run row11395Orientation.signs 32 0x32b6408642538643b3728031403164304386b286b27684756384816340637453864381436031403174807630643061304386618386734063814370816031403176216430613043867183618340638143603140316430613043866183867381436031403176216430613043867183618381637063814360314031643061304386618386738143603140317621643061304386718361838673816381436031403176216430613043816031))).map Grid.toRows)
private def box11395_13_gram44_run32 : Option (Grid 12) := box11395_13_gram44_run32Rows.map Grid.ofRows
private theorem box11395_13_gram44_run32_eq : (box11395_13_gram44_run0.bind (run row11395Orientation.signs 32 0x32b6408642538643b3728031403164304386b286b27684756384816340637453864381436031403174807630643061304386618386734063814370816031403176216430613043867183618340638143603140316430613043866183867381436031403176216430613043867183618381637063814360314031643061304386618386738143603140317621643061304386718361838673816381436031403176216430613043816031)) = box11395_13_gram44_run32 := by decide +kernel

private def box11395_13_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram44_run32.bind (run row11395Orientation.signs 32 0x32b6408642538643b3728031403164304386b286b276847563848163406374538643814360314031748076306430613043866183867340638143708160314031762164306130438671836183406381436031403164306130438661838673814360314031762164306130))).map Grid.toRows)
private def box11395_13_gram44_run64 : Option (Grid 12) := box11395_13_gram44_run64Rows.map Grid.ofRows
private theorem box11395_13_gram44_run64_eq : (box11395_13_gram44_run32.bind (run row11395Orientation.signs 32 0x32b6408642538643b3728031403164304386b286b276847563848163406374538643814360314031748076306430613043866183867340638143708160314031762164306130438671836183406381436031403164306130438661838673814360314031762164306130)) = box11395_13_gram44_run64 := by decide +kernel

private def box11395_13_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram44_run64.bind (run row11395Orientation.signs 21 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480))).map Grid.toRows)
private def box11395_13_gram44_run96 : Option (Grid 12) := box11395_13_gram44_run96Rows.map Grid.ofRows
private theorem box11395_13_gram44_run96_eq : (box11395_13_gram44_run64.bind (run row11395Orientation.signs 21 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480)) = box11395_13_gram44_run96 := by decide +kernel

private theorem box11395_13_gram44_run : box11395_13_gram43_left.bind (run row11395Orientation.signs 117 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480763064306130438661838673406381437081603140317621643061304386718361834063814360314031643061304386618386738143603140317621643061304386718361838163706381436031403164306130438661838673814360314031762164306130438671836183867381638143603140317621643061304381603140316480613061838673816381434381603140317621613064a87285718361838673816364538253814343818271603176306130768365837183816360316130) = box11395_13_gram44_run96 :=
  run_from_eq row11395Orientation.signs 32 85 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480763064306130438661838673406381437081603140317621643061304386718361834063814360314031643061304386618386738143603140317621643061304386718361838163706381436031403164306130438661838673814360314031762164306130438671836183867381638143603140317621643061304381603140316480613061838673816381434381603140317621613064a87285718361838673816364538253814343818271603176306130768365837183816360316130 box11395_13_gram44_run0_eq (run_from_eq row11395Orientation.signs 32 53 0x32b6408642538643b3728031403164304386b286b27684756384816340637453864381436031403174807630643061304386618386734063814370816031403176216430613043867183618340638143603140316430613043866183867381436031403176216430613043867183618381637063814360314031643061304386618386738143603140317621643061304386718361838673816381436031403176216430613043816031 box11395_13_gram44_run32_eq (run_from_eq row11395Orientation.signs 32 21 0x32b6408642538643b3728031403164304386b286b276847563848163406374538643814360314031748076306430613043866183867340638143708160314031762164306130438671836183406381436031403164306130438661838673814360314031762164306130 box11395_13_gram44_run64_eq (box11395_13_gram44_run96_eq)))

private def box11395_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram44_run96 0 0 2 3 (62500684155688) false).map Grid.toRows)
private def box11395_13_gram44_left : Option (Grid 12) := box11395_13_gram44_leftRows.map Grid.ofRows
private theorem box11395_13_gram44_left_eq : splitChild? row11395Orientation.signs box11395_13_gram44_run96 0 0 2 3 (62500684155688) false = box11395_13_gram44_left := by decide +kernel

private def box11395_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_13_gram44_run96 0 0 2 3 (62500684155688) true).map Grid.toRows)
private def box11395_13_gram44_right : Option (Grid 12) := box11395_13_gram44_rightRows.map Grid.ofRows
private theorem box11395_13_gram44_right_eq : splitChild? row11395Orientation.signs box11395_13_gram44_run96 0 0 2 3 (62500684155688) true = box11395_13_gram44_right := by decide +kernel

private def box11395_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram44_left.bind (run row11395Orientation.signs 5 0x40212140423021304320))).map Grid.toRows)
private def box11395_13_gram45_run0 : Option (Grid 12) := box11395_13_gram45_run0Rows.map Grid.ofRows
private theorem box11395_13_gram45_run0_eq : (box11395_13_gram44_left.bind (run row11395Orientation.signs 5 0x40212140423021304320)) = box11395_13_gram45_run0 := by decide +kernel

private theorem box11395_13_gram45_run : box11395_13_gram44_left.bind (run row11395Orientation.signs 5 0x40212140423021304320) = box11395_13_gram45_run0 :=
  box11395_13_gram45_run0_eq

def box11395_13_gram45 : Tree 12 := .close 5 0x40212140423021304320
private theorem box11395_13_gram45_checked : box11395_13_gram45.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box11395_13_gram45_run (by decide +kernel)

private def box11395_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram44_right.bind (run row11395Orientation.signs 1 0x4320))).map Grid.toRows)
private def box11395_13_gram46_run0 : Option (Grid 12) := box11395_13_gram46_run0Rows.map Grid.ofRows
private theorem box11395_13_gram46_run0_eq : (box11395_13_gram44_right.bind (run row11395Orientation.signs 1 0x4320)) = box11395_13_gram46_run0 := by decide +kernel

private theorem box11395_13_gram46_run : box11395_13_gram44_right.bind (run row11395Orientation.signs 1 0x4320) = box11395_13_gram46_run0 :=
  box11395_13_gram46_run0_eq

def box11395_13_gram46 : Tree 12 := .close 1 0x4320
private theorem box11395_13_gram46_checked : box11395_13_gram46.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram46_run (by decide +kernel)

def box11395_13_gram44 : Tree 12 := .split 117 0x32b6408642538643b3728031403164304386b286b2768475638481634063745386438143603140317480763064306130438661838673406381437081603140317621643061304386718361834063814360314031643061304386618386738143603140317621643061304386718361838163706381436031403164306130438661838673814360314031762164306130438671836183867381638143603140317621643061304381603140316480613061838673816381434381603140317621613064a87285718361838673816364538253814343818271603176306130768365837183816360316130 2 3 (62500684155688) box11395_13_gram45 box11395_13_gram46
private theorem box11395_13_gram44_checked : box11395_13_gram44.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram44_run box11395_13_gram44_left_eq box11395_13_gram44_right_eq box11395_13_gram45_checked box11395_13_gram46_checked

private def box11395_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram43_right.bind (run row11395Orientation.signs 1 0x8063))).map Grid.toRows)
private def box11395_13_gram47_run0 : Option (Grid 12) := box11395_13_gram47_run0Rows.map Grid.ofRows
private theorem box11395_13_gram47_run0_eq : (box11395_13_gram43_right.bind (run row11395Orientation.signs 1 0x8063)) = box11395_13_gram47_run0 := by decide +kernel

private theorem box11395_13_gram47_run : box11395_13_gram43_right.bind (run row11395Orientation.signs 1 0x8063) = box11395_13_gram47_run0 :=
  box11395_13_gram47_run0_eq

def box11395_13_gram47 : Tree 12 := .close 1 0x8063
private theorem box11395_13_gram47_checked : box11395_13_gram47.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram47_run (by decide +kernel)

def box11395_13_gram43 : Tree 12 := .split 3 0x725360322130 3 6 (174481804124895) box11395_13_gram44 box11395_13_gram47
private theorem box11395_13_gram43_checked : box11395_13_gram43.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box11395_13_gram43_run box11395_13_gram43_left_eq box11395_13_gram43_right_eq box11395_13_gram44_checked box11395_13_gram47_checked

private def box11395_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_13_gram42_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_13_gram48_run0 : Option (Grid 12) := box11395_13_gram48_run0Rows.map Grid.ofRows
private theorem box11395_13_gram48_run0_eq : (box11395_13_gram42_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_13_gram48_run0 := by decide +kernel

private theorem box11395_13_gram48_run : box11395_13_gram42_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_13_gram48_run0 :=
  box11395_13_gram48_run0_eq

def box11395_13_gram48 : Tree 12 := .close 1 0x7230
private theorem box11395_13_gram48_checked : box11395_13_gram48.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11395_13_gram48_run (by decide +kernel)

def box11395_13_gram42 : Tree 12 := .split 1 0x6183 2 3 (82195912305593) box11395_13_gram43 box11395_13_gram48
private theorem box11395_13_gram42_checked : box11395_13_gram42.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram42_run box11395_13_gram42_left_eq box11395_13_gram42_right_eq box11395_13_gram43_checked box11395_13_gram48_checked

def box11395_13_gram28 : Tree 12 := .split 0 0x0 3 6 (140003622414218) box11395_13_gram29 box11395_13_gram42
theorem box11395_13_gram28_checked : box11395_13_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_13_gram28_run box11395_13_gram28_left_eq box11395_13_gram28_right_eq box11395_13_gram29_checked box11395_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
