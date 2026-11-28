module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.Bounds

/-! # Gram checks for row 11138 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11138_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram0_right.bind (run row11138Orientation.signs 1 0x72a4))).map Grid.toRows)
private def box11138_10_gram26_run0 : Option (Grid 12) := box11138_10_gram26_run0Rows.map Grid.ofRows
private theorem box11138_10_gram26_run0_eq : (box11138_10_gram0_right.bind (run row11138Orientation.signs 1 0x72a4)) = box11138_10_gram26_run0 := by decide +kernel

private theorem box11138_10_gram26_run : box11138_10_gram0_right.bind (run row11138Orientation.signs 1 0x72a4) = box11138_10_gram26_run0 :=
  box11138_10_gram26_run0_eq

private def box11138_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram26_run0 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11138_10_gram26_left : Option (Grid 12) := box11138_10_gram26_leftRows.map Grid.ofRows
private theorem box11138_10_gram26_left_eq : splitChild? row11138Orientation.signs box11138_10_gram26_run0 0 0 3 4 (103659857800506) false = box11138_10_gram26_left := by decide +kernel

private def box11138_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram26_run0 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11138_10_gram26_right : Option (Grid 12) := box11138_10_gram26_rightRows.map Grid.ofRows
private theorem box11138_10_gram26_right_eq : splitChild? row11138Orientation.signs box11138_10_gram26_run0 0 0 3 4 (103659857800506) true = box11138_10_gram26_right := by decide +kernel

private theorem box11138_10_gram27_run : box11138_10_gram26_left.bind (run row11138Orientation.signs 0 0x0) = box11138_10_gram26_left :=
  run_from_zero row11138Orientation.signs 0 box11138_10_gram26_left

private def box11138_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram26_left 0 0 4 7 (-88190367631730) false).map Grid.toRows)
private def box11138_10_gram27_left : Option (Grid 12) := box11138_10_gram27_leftRows.map Grid.ofRows
private theorem box11138_10_gram27_left_eq : splitChild? row11138Orientation.signs box11138_10_gram26_left 0 0 4 7 (-88190367631730) false = box11138_10_gram27_left := by decide +kernel

private def box11138_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram26_left 0 0 4 7 (-88190367631730) true).map Grid.toRows)
private def box11138_10_gram27_right : Option (Grid 12) := box11138_10_gram27_rightRows.map Grid.ofRows
private theorem box11138_10_gram27_right_eq : splitChild? row11138Orientation.signs box11138_10_gram26_left 0 0 4 7 (-88190367631730) true = box11138_10_gram27_right := by decide +kernel

private theorem box11138_10_gram28_run : box11138_10_gram27_left.bind (run row11138Orientation.signs 0 0x0) = box11138_10_gram27_left :=
  run_from_zero row11138Orientation.signs 0 box11138_10_gram27_left

private def box11138_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram27_left 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11138_10_gram28_left : Option (Grid 12) := box11138_10_gram28_leftRows.map Grid.ofRows
private theorem box11138_10_gram28_left_eq : splitChild? row11138Orientation.signs box11138_10_gram27_left 0 0 3 4 (64032788332378) false = box11138_10_gram28_left := by decide +kernel

private def box11138_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram27_left 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11138_10_gram28_right : Option (Grid 12) := box11138_10_gram28_rightRows.map Grid.ofRows
private theorem box11138_10_gram28_right_eq : splitChild? row11138Orientation.signs box11138_10_gram27_left 0 0 3 4 (64032788332378) true = box11138_10_gram28_right := by decide +kernel

private def box11138_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram28_left.bind (run row11138Orientation.signs 1 0x2140))).map Grid.toRows)
private def box11138_10_gram29_run0 : Option (Grid 12) := box11138_10_gram29_run0Rows.map Grid.ofRows
private theorem box11138_10_gram29_run0_eq : (box11138_10_gram28_left.bind (run row11138Orientation.signs 1 0x2140)) = box11138_10_gram29_run0 := by decide +kernel

private theorem box11138_10_gram29_run : box11138_10_gram28_left.bind (run row11138Orientation.signs 1 0x2140) = box11138_10_gram29_run0 :=
  box11138_10_gram29_run0_eq

private def box11138_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram29_run0 0 0 4 7 (-108133919378904) false).map Grid.toRows)
private def box11138_10_gram29_left : Option (Grid 12) := box11138_10_gram29_leftRows.map Grid.ofRows
private theorem box11138_10_gram29_left_eq : splitChild? row11138Orientation.signs box11138_10_gram29_run0 0 0 4 7 (-108133919378904) false = box11138_10_gram29_left := by decide +kernel

private def box11138_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram29_run0 0 0 4 7 (-108133919378904) true).map Grid.toRows)
private def box11138_10_gram29_right : Option (Grid 12) := box11138_10_gram29_rightRows.map Grid.ofRows
private theorem box11138_10_gram29_right_eq : splitChild? row11138Orientation.signs box11138_10_gram29_run0 0 0 4 7 (-108133919378904) true = box11138_10_gram29_right := by decide +kernel

private def box11138_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram29_left.bind (run row11138Orientation.signs 6 0xa296a96463a4a67497647264))).map Grid.toRows)
private def box11138_10_gram30_run0 : Option (Grid 12) := box11138_10_gram30_run0Rows.map Grid.ofRows
private theorem box11138_10_gram30_run0_eq : (box11138_10_gram29_left.bind (run row11138Orientation.signs 6 0xa296a96463a4a67497647264)) = box11138_10_gram30_run0 := by decide +kernel

private theorem box11138_10_gram30_run : box11138_10_gram29_left.bind (run row11138Orientation.signs 6 0xa296a96463a4a67497647264) = box11138_10_gram30_run0 :=
  box11138_10_gram30_run0_eq

private def box11138_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram30_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11138_10_gram30_left : Option (Grid 12) := box11138_10_gram30_leftRows.map Grid.ofRows
private theorem box11138_10_gram30_left_eq : splitChild? row11138Orientation.signs box11138_10_gram30_run0 0 0 3 4 (44219253598314) false = box11138_10_gram30_left := by decide +kernel

private def box11138_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram30_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11138_10_gram30_right : Option (Grid 12) := box11138_10_gram30_rightRows.map Grid.ofRows
private theorem box11138_10_gram30_right_eq : splitChild? row11138Orientation.signs box11138_10_gram30_run0 0 0 3 4 (44219253598314) true = box11138_10_gram30_right := by decide +kernel

private def box11138_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram30_left.bind (run row11138Orientation.signs 17 0x726442737243726121303210427672612130321032a9a39793749364213032766374))).map Grid.toRows)
private def box11138_10_gram31_run0 : Option (Grid 12) := box11138_10_gram31_run0Rows.map Grid.ofRows
private theorem box11138_10_gram31_run0_eq : (box11138_10_gram30_left.bind (run row11138Orientation.signs 17 0x726442737243726121303210427672612130321032a9a39793749364213032766374)) = box11138_10_gram31_run0 := by decide +kernel

private theorem box11138_10_gram31_run : box11138_10_gram30_left.bind (run row11138Orientation.signs 17 0x726442737243726121303210427672612130321032a9a39793749364213032766374) = box11138_10_gram31_run0 :=
  box11138_10_gram31_run0_eq

def box11138_10_gram31 : Tree 12 := .close 17 0x726442737243726121303210427672612130321032a9a39793749364213032766374
private theorem box11138_10_gram31_checked : box11138_10_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram31_run (by decide +kernel)

private def box11138_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram30_right.bind (run row11138Orientation.signs 6 0x423121303276724332404031))).map Grid.toRows)
private def box11138_10_gram32_run0 : Option (Grid 12) := box11138_10_gram32_run0Rows.map Grid.ofRows
private theorem box11138_10_gram32_run0_eq : (box11138_10_gram30_right.bind (run row11138Orientation.signs 6 0x423121303276724332404031)) = box11138_10_gram32_run0 := by decide +kernel

private theorem box11138_10_gram32_run : box11138_10_gram30_right.bind (run row11138Orientation.signs 6 0x423121303276724332404031) = box11138_10_gram32_run0 :=
  box11138_10_gram32_run0_eq

def box11138_10_gram32 : Tree 12 := .close 6 0x423121303276724332404031
private theorem box11138_10_gram32_checked : box11138_10_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram32_run (by decide +kernel)

def box11138_10_gram30 : Tree 12 := .split 6 0xa296a96463a4a67497647264 3 4 (44219253598314) box11138_10_gram31 box11138_10_gram32
private theorem box11138_10_gram30_checked : box11138_10_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram30_run box11138_10_gram30_left_eq box11138_10_gram30_right_eq box11138_10_gram31_checked box11138_10_gram32_checked

private def box11138_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram29_right.bind (run row11138Orientation.signs 12 0x427372437261213032104276327663a472a4a67421747264))).map Grid.toRows)
private def box11138_10_gram33_run0 : Option (Grid 12) := box11138_10_gram33_run0Rows.map Grid.ofRows
private theorem box11138_10_gram33_run0_eq : (box11138_10_gram29_right.bind (run row11138Orientation.signs 12 0x427372437261213032104276327663a472a4a67421747264)) = box11138_10_gram33_run0 := by decide +kernel

private theorem box11138_10_gram33_run : box11138_10_gram29_right.bind (run row11138Orientation.signs 12 0x427372437261213032104276327663a472a4a67421747264) = box11138_10_gram33_run0 :=
  box11138_10_gram33_run0_eq

def box11138_10_gram33 : Tree 12 := .close 12 0x427372437261213032104276327663a472a4a67421747264
private theorem box11138_10_gram33_checked : box11138_10_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram33_run (by decide +kernel)

def box11138_10_gram29 : Tree 12 := .split 1 0x2140 4 7 (-108133919378904) box11138_10_gram30 box11138_10_gram33
private theorem box11138_10_gram29_checked : box11138_10_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram29_run box11138_10_gram29_left_eq box11138_10_gram29_right_eq box11138_10_gram30_checked box11138_10_gram33_checked

private def box11138_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram28_right.bind (run row11138Orientation.signs 8 0x634272a3a0433240427672a332404031))).map Grid.toRows)
private def box11138_10_gram34_run0 : Option (Grid 12) := box11138_10_gram34_run0Rows.map Grid.ofRows
private theorem box11138_10_gram34_run0_eq : (box11138_10_gram28_right.bind (run row11138Orientation.signs 8 0x634272a3a0433240427672a332404031)) = box11138_10_gram34_run0 := by decide +kernel

private theorem box11138_10_gram34_run : box11138_10_gram28_right.bind (run row11138Orientation.signs 8 0x634272a3a0433240427672a332404031) = box11138_10_gram34_run0 :=
  box11138_10_gram34_run0_eq

private def box11138_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram34_run0 0 0 4 7 (-108133919378904) false).map Grid.toRows)
private def box11138_10_gram34_left : Option (Grid 12) := box11138_10_gram34_leftRows.map Grid.ofRows
private theorem box11138_10_gram34_left_eq : splitChild? row11138Orientation.signs box11138_10_gram34_run0 0 0 4 7 (-108133919378904) false = box11138_10_gram34_left := by decide +kernel

private def box11138_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram34_run0 0 0 4 7 (-108133919378904) true).map Grid.toRows)
private def box11138_10_gram34_right : Option (Grid 12) := box11138_10_gram34_rightRows.map Grid.ofRows
private theorem box11138_10_gram34_right_eq : splitChild? row11138Orientation.signs box11138_10_gram34_run0 0 0 4 7 (-108133919378904) true = box11138_10_gram34_right := by decide +kernel

private def box11138_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram34_left.bind (run row11138Orientation.signs 19 0x846282408462824084b9b4a998a784a793a7a9648273a863906263a760a4a674927497647264))).map Grid.toRows)
private def box11138_10_gram35_run0 : Option (Grid 12) := box11138_10_gram35_run0Rows.map Grid.ofRows
private theorem box11138_10_gram35_run0_eq : (box11138_10_gram34_left.bind (run row11138Orientation.signs 19 0x846282408462824084b9b4a998a784a793a7a9648273a863906263a760a4a674927497647264)) = box11138_10_gram35_run0 := by decide +kernel

private theorem box11138_10_gram35_run : box11138_10_gram34_left.bind (run row11138Orientation.signs 19 0x846282408462824084b9b4a998a784a793a7a9648273a863906263a760a4a674927497647264) = box11138_10_gram35_run0 :=
  box11138_10_gram35_run0_eq

private def box11138_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram35_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11138_10_gram35_left : Option (Grid 12) := box11138_10_gram35_leftRows.map Grid.ofRows
private theorem box11138_10_gram35_left_eq : splitChild? row11138Orientation.signs box11138_10_gram35_run0 0 0 3 4 (83846323066442) false = box11138_10_gram35_left := by decide +kernel

private def box11138_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram35_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11138_10_gram35_right : Option (Grid 12) := box11138_10_gram35_rightRows.map Grid.ofRows
private theorem box11138_10_gram35_right_eq : splitChild? row11138Orientation.signs box11138_10_gram35_run0 0 0 3 4 (83846323066442) true = box11138_10_gram35_right := by decide +kernel

private def box11138_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram35_left.bind (run row11138Orientation.signs 32 0x8264824384628240324084b998a74286a8648043b4828462824084b998a742868273a863b2438043846263428240324084b9b39898a786a7427672a38273a86380439372846293626342403182403240))).map Grid.toRows)
private def box11138_10_gram36_run0 : Option (Grid 12) := box11138_10_gram36_run0Rows.map Grid.ofRows
private theorem box11138_10_gram36_run0_eq : (box11138_10_gram35_left.bind (run row11138Orientation.signs 32 0x8264824384628240324084b998a74286a8648043b4828462824084b998a742868273a863b2438043846263428240324084b9b39898a786a7427672a38273a86380439372846293626342403182403240)) = box11138_10_gram36_run0 := by decide +kernel

private def box11138_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram36_run0.bind (run row11138Orientation.signs 8 0x8264824384628240324084b998a74286))).map Grid.toRows)
private def box11138_10_gram36_run32 : Option (Grid 12) := box11138_10_gram36_run32Rows.map Grid.ofRows
private theorem box11138_10_gram36_run32_eq : (box11138_10_gram36_run0.bind (run row11138Orientation.signs 8 0x8264824384628240324084b998a74286)) = box11138_10_gram36_run32 := by decide +kernel

private theorem box11138_10_gram36_run : box11138_10_gram35_left.bind (run row11138Orientation.signs 40 0x8264824384628240324084b998a74286a8648043b4828462824084b998a742868273a863b2438043846263428240324084b9b39898a786a7427672a38273a86380439372846293626342403182403240) = box11138_10_gram36_run32 :=
  run_from_eq row11138Orientation.signs 32 8 0x8264824384628240324084b998a74286a8648043b4828462824084b998a742868273a863b2438043846263428240324084b9b39898a786a7427672a38273a86380439372846293626342403182403240 box11138_10_gram36_run0_eq (box11138_10_gram36_run32_eq)

def box11138_10_gram36 : Tree 12 := .close 40 0x8264824384628240324084b998a74286a8648043b4828462824084b998a742868273a863b2438043846263428240324084b9b39898a786a7427672a38273a86380439372846293626342403182403240
private theorem box11138_10_gram36_checked : box11138_10_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram36_run (by decide +kernel)

private def box11138_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram35_right.bind (run row11138Orientation.signs 32 0x42b8b4974286b284b493b7838462b342934082403240b3984286b493b2438462906293408240324084b9b39898a786a760a49374907490a3a863a0439362634240313240))).map Grid.toRows)
private def box11138_10_gram37_run0 : Option (Grid 12) := box11138_10_gram37_run0Rows.map Grid.ofRows
private theorem box11138_10_gram37_run0_eq : (box11138_10_gram35_right.bind (run row11138Orientation.signs 32 0x42b8b4974286b284b493b7838462b342934082403240b3984286b493b2438462906293408240324084b9b39898a786a760a49374907490a3a863a0439362634240313240)) = box11138_10_gram37_run0 := by decide +kernel

private def box11138_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram37_run0.bind (run row11138Orientation.signs 2 0x42b8b497))).map Grid.toRows)
private def box11138_10_gram37_run32 : Option (Grid 12) := box11138_10_gram37_run32Rows.map Grid.ofRows
private theorem box11138_10_gram37_run32_eq : (box11138_10_gram37_run0.bind (run row11138Orientation.signs 2 0x42b8b497)) = box11138_10_gram37_run32 := by decide +kernel

private theorem box11138_10_gram37_run : box11138_10_gram35_right.bind (run row11138Orientation.signs 34 0x42b8b4974286b284b493b7838462b342934082403240b3984286b493b2438462906293408240324084b9b39898a786a760a49374907490a3a863a0439362634240313240) = box11138_10_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0x42b8b4974286b284b493b7838462b342934082403240b3984286b493b2438462906293408240324084b9b39898a786a760a49374907490a3a863a0439362634240313240 box11138_10_gram37_run0_eq (box11138_10_gram37_run32_eq)

def box11138_10_gram37 : Tree 12 := .close 34 0x42b8b4974286b284b493b7838462b342934082403240b3984286b493b2438462906293408240324084b9b39898a786a760a49374907490a3a863a0439362634240313240
private theorem box11138_10_gram37_checked : box11138_10_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram37_run (by decide +kernel)

def box11138_10_gram35 : Tree 12 := .split 19 0x846282408462824084b9b4a998a784a793a7a9648273a863906263a760a4a674927497647264 3 4 (83846323066442) box11138_10_gram36 box11138_10_gram37
private theorem box11138_10_gram35_checked : box11138_10_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram35_run box11138_10_gram35_left_eq box11138_10_gram35_right_eq box11138_10_gram36_checked box11138_10_gram37_checked

private def box11138_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram34_right.bind (run row11138Orientation.signs 32 0x84b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a872846290627264b4a9427660a49274a96472a3827393a2a04293413240a2764276a674917497647264))).map Grid.toRows)
private def box11138_10_gram38_run0 : Option (Grid 12) := box11138_10_gram38_run0Rows.map Grid.ofRows
private theorem box11138_10_gram38_run0_eq : (box11138_10_gram34_right.bind (run row11138Orientation.signs 32 0x84b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a872846290627264b4a9427660a49274a96472a3827393a2a04293413240a2764276a674917497647264)) = box11138_10_gram38_run0 := by decide +kernel

private def box11138_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram38_run0.bind (run row11138Orientation.signs 11 0x84b998a7a8728462824084b998a7a8728462824084b9))).map Grid.toRows)
private def box11138_10_gram38_run32 : Option (Grid 12) := box11138_10_gram38_run32Rows.map Grid.ofRows
private theorem box11138_10_gram38_run32_eq : (box11138_10_gram38_run0.bind (run row11138Orientation.signs 11 0x84b998a7a8728462824084b998a7a8728462824084b9)) = box11138_10_gram38_run32 := by decide +kernel

private theorem box11138_10_gram38_run : box11138_10_gram34_right.bind (run row11138Orientation.signs 43 0x84b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a872846290627264b4a9427660a49274a96472a3827393a2a04293413240a2764276a674917497647264) = box11138_10_gram38_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x84b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a872846290627264b4a9427660a49274a96472a3827393a2a04293413240a2764276a674917497647264 box11138_10_gram38_run0_eq (box11138_10_gram38_run32_eq)

private def box11138_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram38_run32 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11138_10_gram38_left : Option (Grid 12) := box11138_10_gram38_leftRows.map Grid.ofRows
private theorem box11138_10_gram38_left_eq : splitChild? row11138Orientation.signs box11138_10_gram38_run32 0 0 3 4 (83846323066442) false = box11138_10_gram38_left := by decide +kernel

private def box11138_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram38_run32 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11138_10_gram38_right : Option (Grid 12) := box11138_10_gram38_rightRows.map Grid.ofRows
private theorem box11138_10_gram38_right_eq : splitChild? row11138Orientation.signs box11138_10_gram38_run32 0 0 3 4 (83846323066442) true = box11138_10_gram38_right := by decide +kernel

private def box11138_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram38_left.bind (run row11138Orientation.signs 6 0x408384738073704370424031))).map Grid.toRows)
private def box11138_10_gram39_run0 : Option (Grid 12) := box11138_10_gram39_run0Rows.map Grid.ofRows
private theorem box11138_10_gram39_run0_eq : (box11138_10_gram38_left.bind (run row11138Orientation.signs 6 0x408384738073704370424031)) = box11138_10_gram39_run0 := by decide +kernel

private theorem box11138_10_gram39_run : box11138_10_gram38_left.bind (run row11138Orientation.signs 6 0x408384738073704370424031) = box11138_10_gram39_run0 :=
  box11138_10_gram39_run0_eq

def box11138_10_gram39 : Tree 12 := .close 6 0x408384738073704370424031
private theorem box11138_10_gram39_checked : box11138_10_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram39_run (by decide +kernel)

private def box11138_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram38_right.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240324084b9b39898a786a74276a26472648273a87284629062934082407240324084b998a7427660a49274907472a382738073a043a87284627042403182403240))).map Grid.toRows)
private def box11138_10_gram40_run0 : Option (Grid 12) := box11138_10_gram40_run0Rows.map Grid.ofRows
private theorem box11138_10_gram40_run0_eq : (box11138_10_gram38_right.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240324084b9b39898a786a74276a26472648273a87284629062934082407240324084b998a7427660a49274907472a382738073a043a87284627042403182403240)) = box11138_10_gram40_run0 := by decide +kernel

private def box11138_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram40_run0.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240))).map Grid.toRows)
private def box11138_10_gram40_run32 : Option (Grid 12) := box11138_10_gram40_run32Rows.map Grid.ofRows
private theorem box11138_10_gram40_run32_eq : (box11138_10_gram40_run0.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240)) = box11138_10_gram40_run32 := by decide +kernel

private def box11138_10_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram40_run32.bind (run row11138Orientation.signs 9 0x73b8b794b394b493b4829340824084b9b398))).map Grid.toRows)
private def box11138_10_gram40_run64 : Option (Grid 12) := box11138_10_gram40_run64Rows.map Grid.ofRows
private theorem box11138_10_gram40_run64_eq : (box11138_10_gram40_run32.bind (run row11138Orientation.signs 9 0x73b8b794b394b493b4829340824084b9b398)) = box11138_10_gram40_run64 := by decide +kernel

private theorem box11138_10_gram40_run : box11138_10_gram38_right.bind (run row11138Orientation.signs 73 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240324084b9b39898a786a74276a26472648273a87284629062934082407240324084b998a7427660a49274907472a382738073a043a87284627042403182403240) = box11138_10_gram40_run64 :=
  run_from_eq row11138Orientation.signs 32 41 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240324084b9b39898a786a74276a26472648273a87284629062934082407240324084b998a7427660a49274907472a382738073a043a87284627042403182403240 box11138_10_gram40_run0_eq (run_from_eq row11138Orientation.signs 32 9 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240 box11138_10_gram40_run32_eq (box11138_10_gram40_run64_eq))

def box11138_10_gram40 : Tree 12 := .close 73 0x73b8b794b394b493b4829340824084b9b39898a782b5a964b243b482a8729062a632843285408240b39898a75086a26492647264b49382738073b24365a254a250a2a8726342a04270426042843293408240324084b9b39898a786a74276a26472648273a87284629062934082407240324084b998a7427660a49274907472a382738073a043a87284627042403182403240
private theorem box11138_10_gram40_checked : box11138_10_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram40_run (by decide +kernel)

def box11138_10_gram38 : Tree 12 := .split 43 0x84b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a8728462824084b998a7a872846290627264b4a9427660a49274a96472a3827393a2a04293413240a2764276a674917497647264 3 4 (83846323066442) box11138_10_gram39 box11138_10_gram40
private theorem box11138_10_gram38_checked : box11138_10_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram38_run box11138_10_gram38_left_eq box11138_10_gram38_right_eq box11138_10_gram39_checked box11138_10_gram40_checked

def box11138_10_gram34 : Tree 12 := .split 8 0x634272a3a0433240427672a332404031 4 7 (-108133919378904) box11138_10_gram35 box11138_10_gram38
private theorem box11138_10_gram34_checked : box11138_10_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram34_run box11138_10_gram34_left_eq box11138_10_gram34_right_eq box11138_10_gram35_checked box11138_10_gram38_checked

def box11138_10_gram28 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11138_10_gram29 box11138_10_gram34
private theorem box11138_10_gram28_checked : box11138_10_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram28_run box11138_10_gram28_left_eq box11138_10_gram28_right_eq box11138_10_gram29_checked box11138_10_gram34_checked

private def box11138_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11138_10_gram41_run0 : Option (Grid 12) := box11138_10_gram41_run0Rows.map Grid.ofRows
private theorem box11138_10_gram41_run0_eq : (box11138_10_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674)) = box11138_10_gram41_run0 := by decide +kernel

private theorem box11138_10_gram41_run : box11138_10_gram27_right.bind (run row11138Orientation.signs 2 0xa065a674) = box11138_10_gram41_run0 :=
  box11138_10_gram41_run0_eq

def box11138_10_gram41 : Tree 12 := .close 2 0xa065a674
private theorem box11138_10_gram41_checked : box11138_10_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram41_run (by decide +kernel)

def box11138_10_gram27 : Tree 12 := .split 0 0x0 4 7 (-88190367631730) box11138_10_gram28 box11138_10_gram41
private theorem box11138_10_gram27_checked : box11138_10_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram27_run box11138_10_gram27_left_eq box11138_10_gram27_right_eq box11138_10_gram28_checked box11138_10_gram41_checked

private def box11138_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram26_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_10_gram42_run0 : Option (Grid 12) := box11138_10_gram42_run0Rows.map Grid.ofRows
private theorem box11138_10_gram42_run0_eq : (box11138_10_gram26_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_10_gram42_run0 := by decide +kernel

private theorem box11138_10_gram42_run : box11138_10_gram26_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_10_gram42_run0 :=
  box11138_10_gram42_run0_eq

def box11138_10_gram42 : Tree 12 := .close 1 0x3041
private theorem box11138_10_gram42_checked : box11138_10_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram42_run (by decide +kernel)

def box11138_10_gram26 : Tree 12 := .split 1 0x72a4 3 4 (103659857800506) box11138_10_gram27 box11138_10_gram42
theorem box11138_10_gram26_checked : box11138_10_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram26_run box11138_10_gram26_left_eq box11138_10_gram26_right_eq box11138_10_gram27_checked box11138_10_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
