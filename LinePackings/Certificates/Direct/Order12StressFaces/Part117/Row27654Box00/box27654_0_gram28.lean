module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box00.Bounds

/-! # Gram checks for row 27654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_0_gram28_run : box27654_0_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram0_right

private def box27654_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram0_right 0 0 1 7 (-89493738476781) false).map Grid.toRows)
private def box27654_0_gram28_left : Option (Grid 12) := box27654_0_gram28_leftRows.map Grid.ofRows
private theorem box27654_0_gram28_left_eq : splitChild? row27654Orientation.signs box27654_0_gram0_right 0 0 1 7 (-89493738476781) false = box27654_0_gram28_left := by decide +kernel

private def box27654_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram0_right 0 0 1 7 (-89493738476781) true).map Grid.toRows)
private def box27654_0_gram28_right : Option (Grid 12) := box27654_0_gram28_rightRows.map Grid.ofRows
private theorem box27654_0_gram28_right_eq : splitChild? row27654Orientation.signs box27654_0_gram0_right 0 0 1 7 (-89493738476781) true = box27654_0_gram28_right := by decide +kernel

private theorem box27654_0_gram29_run : box27654_0_gram28_left.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram28_left :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram28_left

private def box27654_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram28_left 0 0 1 7 (-124701733567992) false).map Grid.toRows)
private def box27654_0_gram29_left : Option (Grid 12) := box27654_0_gram29_leftRows.map Grid.ofRows
private theorem box27654_0_gram29_left_eq : splitChild? row27654Orientation.signs box27654_0_gram28_left 0 0 1 7 (-124701733567992) false = box27654_0_gram29_left := by decide +kernel

private def box27654_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram28_left 0 0 1 7 (-124701733567992) true).map Grid.toRows)
private def box27654_0_gram29_right : Option (Grid 12) := box27654_0_gram29_rightRows.map Grid.ofRows
private theorem box27654_0_gram29_right_eq : splitChild? row27654Orientation.signs box27654_0_gram28_left 0 0 1 7 (-124701733567992) true = box27654_0_gram29_right := by decide +kernel

private def box27654_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram29_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_0_gram30_run0 : Option (Grid 12) := box27654_0_gram30_run0Rows.map Grid.ofRows
private theorem box27654_0_gram30_run0_eq : (box27654_0_gram29_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_0_gram30_run0 := by decide +kernel

private theorem box27654_0_gram30_run : box27654_0_gram29_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_0_gram30_run0 :=
  box27654_0_gram30_run0_eq

def box27654_0_gram30 : Tree 12 := .close 1 0x7210
private theorem box27654_0_gram30_checked : box27654_0_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram30_run (by decide +kernel)

private theorem box27654_0_gram31_run : box27654_0_gram29_right.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram29_right :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram29_right

private def box27654_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram29_right 0 0 0 7 (143193854187863) false).map Grid.toRows)
private def box27654_0_gram31_left : Option (Grid 12) := box27654_0_gram31_leftRows.map Grid.ofRows
private theorem box27654_0_gram31_left_eq : splitChild? row27654Orientation.signs box27654_0_gram29_right 0 0 0 7 (143193854187863) false = box27654_0_gram31_left := by decide +kernel

private def box27654_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram29_right 0 0 0 7 (143193854187863) true).map Grid.toRows)
private def box27654_0_gram31_right : Option (Grid 12) := box27654_0_gram31_rightRows.map Grid.ofRows
private theorem box27654_0_gram31_right_eq : splitChild? row27654Orientation.signs box27654_0_gram29_right 0 0 0 7 (143193854187863) true = box27654_0_gram31_right := by decide +kernel

private def box27654_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram31_left.bind (run row27654Orientation.signs 4 0xb287872121707310))).map Grid.toRows)
private def box27654_0_gram32_run0 : Option (Grid 12) := box27654_0_gram32_run0Rows.map Grid.ofRows
private theorem box27654_0_gram32_run0_eq : (box27654_0_gram31_left.bind (run row27654Orientation.signs 4 0xb287872121707310)) = box27654_0_gram32_run0 := by decide +kernel

private theorem box27654_0_gram32_run : box27654_0_gram31_left.bind (run row27654Orientation.signs 4 0xb287872121707310) = box27654_0_gram32_run0 :=
  box27654_0_gram32_run0_eq

private def box27654_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram32_run0 0 0 1 7 (-107097736022387) false).map Grid.toRows)
private def box27654_0_gram32_left : Option (Grid 12) := box27654_0_gram32_leftRows.map Grid.ofRows
private theorem box27654_0_gram32_left_eq : splitChild? row27654Orientation.signs box27654_0_gram32_run0 0 0 1 7 (-107097736022387) false = box27654_0_gram32_left := by decide +kernel

private def box27654_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram32_run0 0 0 1 7 (-107097736022387) true).map Grid.toRows)
private def box27654_0_gram32_right : Option (Grid 12) := box27654_0_gram32_rightRows.map Grid.ofRows
private theorem box27654_0_gram32_right_eq : splitChild? row27654Orientation.signs box27654_0_gram32_run0 0 0 1 7 (-107097736022387) true = box27654_0_gram32_right := by decide +kernel

private def box27654_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram32_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_0_gram33_run0 : Option (Grid 12) := box27654_0_gram33_run0Rows.map Grid.ofRows
private theorem box27654_0_gram33_run0_eq : (box27654_0_gram32_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_0_gram33_run0 := by decide +kernel

private theorem box27654_0_gram33_run : box27654_0_gram32_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_0_gram33_run0 :=
  box27654_0_gram33_run0_eq

def box27654_0_gram33 : Tree 12 := .close 1 0x7210
private theorem box27654_0_gram33_checked : box27654_0_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram33_run (by decide +kernel)

private def box27654_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram32_right.bind (run row27654Orientation.signs 11 0xb1759753b532a4517341534143503250954054715071))).map Grid.toRows)
private def box27654_0_gram34_run0 : Option (Grid 12) := box27654_0_gram34_run0Rows.map Grid.ofRows
private theorem box27654_0_gram34_run0_eq : (box27654_0_gram32_right.bind (run row27654Orientation.signs 11 0xb1759753b532a4517341534143503250954054715071)) = box27654_0_gram34_run0 := by decide +kernel

private theorem box27654_0_gram34_run : box27654_0_gram32_right.bind (run row27654Orientation.signs 11 0xb1759753b532a4517341534143503250954054715071) = box27654_0_gram34_run0 :=
  box27654_0_gram34_run0_eq

private def box27654_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram34_run0 0 0 0 7 (126038726373770) false).map Grid.toRows)
private def box27654_0_gram34_left : Option (Grid 12) := box27654_0_gram34_leftRows.map Grid.ofRows
private theorem box27654_0_gram34_left_eq : splitChild? row27654Orientation.signs box27654_0_gram34_run0 0 0 0 7 (126038726373770) false = box27654_0_gram34_left := by decide +kernel

private def box27654_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram34_run0 0 0 0 7 (126038726373770) true).map Grid.toRows)
private def box27654_0_gram34_right : Option (Grid 12) := box27654_0_gram34_rightRows.map Grid.ofRows
private theorem box27654_0_gram34_right_eq : splitChild? row27654Orientation.signs box27654_0_gram34_run0 0 0 0 7 (126038726373770) true = box27654_0_gram34_right := by decide +kernel

private def box27654_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram34_left.bind (run row27654Orientation.signs 32 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052b532a7909540a0b950a9b287a0b4b094b98387b2b0729852b352b532b28185bab287b175b9749253a8b287b2b3529832b532b28192703270b170217097407310))).map Grid.toRows)
private def box27654_0_gram35_run0 : Option (Grid 12) := box27654_0_gram35_run0Rows.map Grid.ofRows
private theorem box27654_0_gram35_run0_eq : (box27654_0_gram34_left.bind (run row27654Orientation.signs 32 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052b532a7909540a0b950a9b287a0b4b094b98387b2b0729852b352b532b28185bab287b175b9749253a8b287b2b3529832b532b28192703270b170217097407310)) = box27654_0_gram35_run0 := by decide +kernel

private def box27654_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram35_run0.bind (run row27654Orientation.signs 30 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052))).map Grid.toRows)
private def box27654_0_gram35_run32 : Option (Grid 12) := box27654_0_gram35_run32Rows.map Grid.ofRows
private theorem box27654_0_gram35_run32_eq : (box27654_0_gram35_run0.bind (run row27654Orientation.signs 30 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052)) = box27654_0_gram35_run32 := by decide +kernel

private theorem box27654_0_gram35_run : box27654_0_gram34_left.bind (run row27654Orientation.signs 62 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052b532a7909540a0b950a9b287a0b4b094b98387b2b0729852b352b532b28185bab287b175b9749253a8b287b2b3529832b532b28192703270b170217097407310) = box27654_0_gram35_run32 :=
  run_from_eq row27654Orientation.signs 32 30 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052b532a7909540a0b950a9b287a0b4b094b98387b2b0729852b352b532b28185bab287b175b9749253a8b287b2b3529832b532b28192703270b170217097407310 box27654_0_gram35_run0_eq (box27654_0_gram35_run32_eq)

def box27654_0_gram35 : Tree 12 := .close 62 0x54b7b4a5a475a7b4b532b281a490215050a9b287a495a475a0b4b094b974b983905387b2a052b281a79097409540a0b950a9a475b375b1759053a052b532a7909540a0b950a9b287a0b4b094b98387b2b0729852b352b532b28185bab287b175b9749253a8b287b2b3529832b532b28192703270b170217097407310
private theorem box27654_0_gram35_checked : box27654_0_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram35_run (by decide +kernel)

private def box27654_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram34_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_0_gram36_run0 : Option (Grid 12) := box27654_0_gram36_run0Rows.map Grid.ofRows
private theorem box27654_0_gram36_run0_eq : (box27654_0_gram34_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_0_gram36_run0 := by decide +kernel

private theorem box27654_0_gram36_run : box27654_0_gram34_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_0_gram36_run0 :=
  box27654_0_gram36_run0_eq

def box27654_0_gram36 : Tree 12 := .close 1 0x7210
private theorem box27654_0_gram36_checked : box27654_0_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram36_run (by decide +kernel)

def box27654_0_gram34 : Tree 12 := .split 11 0xb1759753b532a4517341534143503250954054715071 0 7 (126038726373770) box27654_0_gram35 box27654_0_gram36
private theorem box27654_0_gram34_checked : box27654_0_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram34_run box27654_0_gram34_left_eq box27654_0_gram34_right_eq box27654_0_gram35_checked box27654_0_gram36_checked

def box27654_0_gram32 : Tree 12 := .split 4 0xb287872121707310 1 7 (-107097736022387) box27654_0_gram33 box27654_0_gram34
private theorem box27654_0_gram32_checked : box27654_0_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram32_run box27654_0_gram32_left_eq box27654_0_gram32_right_eq box27654_0_gram33_checked box27654_0_gram34_checked

private def box27654_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram31_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_0_gram37_run0 : Option (Grid 12) := box27654_0_gram37_run0Rows.map Grid.ofRows
private theorem box27654_0_gram37_run0_eq : (box27654_0_gram31_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_0_gram37_run0 := by decide +kernel

private theorem box27654_0_gram37_run : box27654_0_gram31_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_0_gram37_run0 :=
  box27654_0_gram37_run0_eq

def box27654_0_gram37 : Tree 12 := .close 1 0x7210
private theorem box27654_0_gram37_checked : box27654_0_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram37_run (by decide +kernel)

def box27654_0_gram31 : Tree 12 := .split 0 0x0 0 7 (143193854187863) box27654_0_gram32 box27654_0_gram37
private theorem box27654_0_gram31_checked : box27654_0_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram31_run box27654_0_gram31_left_eq box27654_0_gram31_right_eq box27654_0_gram32_checked box27654_0_gram37_checked

def box27654_0_gram29 : Tree 12 := .split 0 0x0 1 7 (-124701733567992) box27654_0_gram30 box27654_0_gram31
private theorem box27654_0_gram29_checked : box27654_0_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram29_run box27654_0_gram29_left_eq box27654_0_gram29_right_eq box27654_0_gram30_checked box27654_0_gram31_checked

private theorem box27654_0_gram38_run : box27654_0_gram28_right.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram28_right :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram28_right

private def box27654_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram28_right 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27654_0_gram38_left : Option (Grid 12) := box27654_0_gram38_leftRows.map Grid.ofRows
private theorem box27654_0_gram38_left_eq : splitChild? row27654Orientation.signs box27654_0_gram28_right 0 0 0 7 (156520458802562) false = box27654_0_gram38_left := by decide +kernel

private def box27654_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram28_right 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27654_0_gram38_right : Option (Grid 12) := box27654_0_gram38_rightRows.map Grid.ofRows
private theorem box27654_0_gram38_right_eq : splitChild? row27654Orientation.signs box27654_0_gram28_right 0 0 0 7 (156520458802562) true = box27654_0_gram38_right := by decide +kernel

private theorem box27654_0_gram39_run : box27654_0_gram38_left.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram38_left :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram38_left

private def box27654_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram38_left 0 0 1 7 (-51551808275346) false).map Grid.toRows)
private def box27654_0_gram39_left : Option (Grid 12) := box27654_0_gram39_leftRows.map Grid.ofRows
private theorem box27654_0_gram39_left_eq : splitChild? row27654Orientation.signs box27654_0_gram38_left 0 0 1 7 (-51551808275346) false = box27654_0_gram39_left := by decide +kernel

private def box27654_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram38_left 0 0 1 7 (-51551808275346) true).map Grid.toRows)
private def box27654_0_gram39_right : Option (Grid 12) := box27654_0_gram39_rightRows.map Grid.ofRows
private theorem box27654_0_gram39_right_eq : splitChild? row27654Orientation.signs box27654_0_gram38_left 0 0 1 7 (-51551808275346) true = box27654_0_gram39_right := by decide +kernel

private theorem box27654_0_gram40_run : box27654_0_gram39_left.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram39_left :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram39_left

private def box27654_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram39_left 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27654_0_gram40_left : Option (Grid 12) := box27654_0_gram40_leftRows.map Grid.ofRows
private theorem box27654_0_gram40_left_eq : splitChild? row27654Orientation.signs box27654_0_gram39_left 0 0 0 7 (132702028681120) false = box27654_0_gram40_left := by decide +kernel

private def box27654_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram39_left 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27654_0_gram40_right : Option (Grid 12) := box27654_0_gram40_rightRows.map Grid.ofRows
private theorem box27654_0_gram40_right_eq : splitChild? row27654Orientation.signs box27654_0_gram39_left 0 0 0 7 (132702028681120) true = box27654_0_gram40_right := by decide +kernel

private theorem box27654_0_gram41_run : box27654_0_gram40_left.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram40_left :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram40_left

private def box27654_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram40_left 0 0 1 7 (-70522773376064) false).map Grid.toRows)
private def box27654_0_gram41_left : Option (Grid 12) := box27654_0_gram41_leftRows.map Grid.ofRows
private theorem box27654_0_gram41_left_eq : splitChild? row27654Orientation.signs box27654_0_gram40_left 0 0 1 7 (-70522773376064) false = box27654_0_gram41_left := by decide +kernel

private def box27654_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram40_left 0 0 1 7 (-70522773376064) true).map Grid.toRows)
private def box27654_0_gram41_right : Option (Grid 12) := box27654_0_gram41_rightRows.map Grid.ofRows
private theorem box27654_0_gram41_right_eq : splitChild? row27654Orientation.signs box27654_0_gram40_left 0 0 1 7 (-70522773376064) true = box27654_0_gram41_right := by decide +kernel

private def box27654_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram41_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_0_gram42_run0 : Option (Grid 12) := box27654_0_gram42_run0Rows.map Grid.ofRows
private theorem box27654_0_gram42_run0_eq : (box27654_0_gram41_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_0_gram42_run0 := by decide +kernel

private theorem box27654_0_gram42_run : box27654_0_gram41_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_0_gram42_run0 :=
  box27654_0_gram42_run0_eq

private def box27654_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram42_run0 0 0 0 7 (120792813620399) false).map Grid.toRows)
private def box27654_0_gram42_left : Option (Grid 12) := box27654_0_gram42_leftRows.map Grid.ofRows
private theorem box27654_0_gram42_left_eq : splitChild? row27654Orientation.signs box27654_0_gram42_run0 0 0 0 7 (120792813620399) false = box27654_0_gram42_left := by decide +kernel

private def box27654_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram42_run0 0 0 0 7 (120792813620399) true).map Grid.toRows)
private def box27654_0_gram42_right : Option (Grid 12) := box27654_0_gram42_rightRows.map Grid.ofRows
private theorem box27654_0_gram42_right_eq : splitChild? row27654Orientation.signs box27654_0_gram42_run0 0 0 0 7 (120792813620399) true = box27654_0_gram42_right := by decide +kernel

private theorem box27654_0_gram43_run : box27654_0_gram42_left.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram42_left :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram42_left

private def box27654_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram42_left 0 0 1 7 (-80008255926423) false).map Grid.toRows)
private def box27654_0_gram43_left : Option (Grid 12) := box27654_0_gram43_leftRows.map Grid.ofRows
private theorem box27654_0_gram43_left_eq : splitChild? row27654Orientation.signs box27654_0_gram42_left 0 0 1 7 (-80008255926423) false = box27654_0_gram43_left := by decide +kernel

private def box27654_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram42_left 0 0 1 7 (-80008255926423) true).map Grid.toRows)
private def box27654_0_gram43_right : Option (Grid 12) := box27654_0_gram43_rightRows.map Grid.ofRows
private theorem box27654_0_gram43_right_eq : splitChild? row27654Orientation.signs box27654_0_gram42_left 0 0 1 7 (-80008255926423) true = box27654_0_gram43_right := by decide +kernel

private def box27654_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram43_left.bind (run row27654Orientation.signs 32 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352a152a0529832b5328532b281b0719270327097409540a295b175975392539053b352b532a45173415341435032509540b2875471507187213270b17021707310))).map Grid.toRows)
private def box27654_0_gram44_run0 : Option (Grid 12) := box27654_0_gram44_run0Rows.map Grid.ofRows
private theorem box27654_0_gram44_run0_eq : (box27654_0_gram43_left.bind (run row27654Orientation.signs 32 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352a152a0529832b5328532b281b0719270327097409540a295b175975392539053b352b532a45173415341435032509540b2875471507187213270b17021707310)) = box27654_0_gram44_run0 := by decide +kernel

private def box27654_0_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram44_run0.bind (run row27654Orientation.signs 25 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352))).map Grid.toRows)
private def box27654_0_gram44_run32 : Option (Grid 12) := box27654_0_gram44_run32Rows.map Grid.ofRows
private theorem box27654_0_gram44_run32_eq : (box27654_0_gram44_run0.bind (run row27654Orientation.signs 25 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352)) = box27654_0_gram44_run32 := by decide +kernel

private theorem box27654_0_gram44_run : box27654_0_gram43_left.bind (run row27654Orientation.signs 57 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352a152a0529832b5328532b281b0719270327097409540a295b175975392539053b352b532a45173415341435032509540b2875471507187213270b17021707310) = box27654_0_gram44_run32 :=
  run_from_eq row27654Orientation.signs 32 25 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352a152a0529832b5328532b281b0719270327097409540a295b175975392539053b352b532a45173415341435032509540b2875471507187213270b17021707310 box27654_0_gram44_run0_eq (box27654_0_gram44_run32_eq)

def box27654_0_gram44 : Tree 12 := .close 57 0x10a5a095a154a490a0b7a097a475a175a7b4b094b9839852a451a490974085baa495a0b4b094b974b9839053a8b29852b352a152a0529832b5328532b281b0719270327097409540a295b175975392539053b352b532a45173415341435032509540b2875471507187213270b17021707310
private theorem box27654_0_gram44_checked : box27654_0_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram44_run (by decide +kernel)

private def box27654_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram43_right.bind (run row27654Orientation.signs 30 0xa095a0b4b094b9839053987187215321b3703270217095407310a097b97491742174734142704350425097404310a475b07450745471507140719741))).map Grid.toRows)
private def box27654_0_gram45_run0 : Option (Grid 12) := box27654_0_gram45_run0Rows.map Grid.ofRows
private theorem box27654_0_gram45_run0_eq : (box27654_0_gram43_right.bind (run row27654Orientation.signs 30 0xa095a0b4b094b9839053987187215321b3703270217095407310a097b97491742174734142704350425097404310a475b07450745471507140719741)) = box27654_0_gram45_run0 := by decide +kernel

private theorem box27654_0_gram45_run : box27654_0_gram43_right.bind (run row27654Orientation.signs 30 0xa095a0b4b094b9839053987187215321b3703270217095407310a097b97491742174734142704350425097404310a475b07450745471507140719741) = box27654_0_gram45_run0 :=
  box27654_0_gram45_run0_eq

def box27654_0_gram45 : Tree 12 := .close 30 0xa095a0b4b094b9839053987187215321b3703270217095407310a097b97491742174734142704350425097404310a475b07450745471507140719741
private theorem box27654_0_gram45_checked : box27654_0_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram45_run (by decide +kernel)

def box27654_0_gram43 : Tree 12 := .split 0 0x0 1 7 (-80008255926423) box27654_0_gram44 box27654_0_gram45
private theorem box27654_0_gram43_checked : box27654_0_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram42_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram43_run box27654_0_gram43_left_eq box27654_0_gram43_right_eq box27654_0_gram44_checked box27654_0_gram45_checked

private def box27654_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram42_right.bind (run row27654Orientation.signs 14 0xb175b532b28143509540b175b352b53250713270b170217073207310))).map Grid.toRows)
private def box27654_0_gram46_run0 : Option (Grid 12) := box27654_0_gram46_run0Rows.map Grid.ofRows
private theorem box27654_0_gram46_run0_eq : (box27654_0_gram42_right.bind (run row27654Orientation.signs 14 0xb175b532b28143509540b175b352b53250713270b170217073207310)) = box27654_0_gram46_run0 := by decide +kernel

private theorem box27654_0_gram46_run : box27654_0_gram42_right.bind (run row27654Orientation.signs 14 0xb175b532b28143509540b175b352b53250713270b170217073207310) = box27654_0_gram46_run0 :=
  box27654_0_gram46_run0_eq

private def box27654_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram46_run0 0 0 1 7 (-80008255926423) false).map Grid.toRows)
private def box27654_0_gram46_left : Option (Grid 12) := box27654_0_gram46_leftRows.map Grid.ofRows
private theorem box27654_0_gram46_left_eq : splitChild? row27654Orientation.signs box27654_0_gram46_run0 0 0 1 7 (-80008255926423) false = box27654_0_gram46_left := by decide +kernel

private def box27654_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram46_run0 0 0 1 7 (-80008255926423) true).map Grid.toRows)
private def box27654_0_gram46_right : Option (Grid 12) := box27654_0_gram46_rightRows.map Grid.ofRows
private theorem box27654_0_gram46_right_eq : splitChild? row27654Orientation.signs box27654_0_gram46_run0 0 0 1 7 (-80008255926423) true = box27654_0_gram46_right := by decide +kernel

private def box27654_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram46_left.bind (run row27654Orientation.signs 29 0x541050a940a9a0b790a5a475a7b49053b072b281a4515341a490a9509540a0b7a495b175b072a152b532b2815471437150713270b17021707310))).map Grid.toRows)
private def box27654_0_gram47_run0 : Option (Grid 12) := box27654_0_gram47_run0Rows.map Grid.ofRows
private theorem box27654_0_gram47_run0_eq : (box27654_0_gram46_left.bind (run row27654Orientation.signs 29 0x541050a940a9a0b790a5a475a7b49053b072b281a4515341a490a9509540a0b7a495b175b072a152b532b2815471437150713270b17021707310)) = box27654_0_gram47_run0 := by decide +kernel

private theorem box27654_0_gram47_run : box27654_0_gram46_left.bind (run row27654Orientation.signs 29 0x541050a940a9a0b790a5a475a7b49053b072b281a4515341a490a9509540a0b7a495b175b072a152b532b2815471437150713270b17021707310) = box27654_0_gram47_run0 :=
  box27654_0_gram47_run0_eq

def box27654_0_gram47 : Tree 12 := .close 29 0x541050a940a9a0b790a5a475a7b49053b072b281a4515341a490a9509540a0b7a495b175b072a152b532b2815471437150713270b17021707310
private theorem box27654_0_gram47_checked : box27654_0_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram47_run (by decide +kernel)

private def box27654_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram46_right.bind (run row27654Orientation.signs 31 0xa541a490a15050a9a095a175a7b4a0b49053b072a052b281a490a295a475b175a7b4a052b532a4909540a495a29590535341435032509540a47554715071))).map Grid.toRows)
private def box27654_0_gram48_run0 : Option (Grid 12) := box27654_0_gram48_run0Rows.map Grid.ofRows
private theorem box27654_0_gram48_run0_eq : (box27654_0_gram46_right.bind (run row27654Orientation.signs 31 0xa541a490a15050a9a095a175a7b4a0b49053b072a052b281a490a295a475b175a7b4a052b532a4909540a495a29590535341435032509540a47554715071)) = box27654_0_gram48_run0 := by decide +kernel

private theorem box27654_0_gram48_run : box27654_0_gram46_right.bind (run row27654Orientation.signs 31 0xa541a490a15050a9a095a175a7b4a0b49053b072a052b281a490a295a475b175a7b4a052b532a4909540a495a29590535341435032509540a47554715071) = box27654_0_gram48_run0 :=
  box27654_0_gram48_run0_eq

def box27654_0_gram48 : Tree 12 := .close 31 0xa541a490a15050a9a095a175a7b4a0b49053b072a052b281a490a295a475b175a7b4a052b532a4909540a495a29590535341435032509540a47554715071
private theorem box27654_0_gram48_checked : box27654_0_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram48_run (by decide +kernel)

def box27654_0_gram46 : Tree 12 := .split 14 0xb175b532b28143509540b175b352b53250713270b170217073207310 1 7 (-80008255926423) box27654_0_gram47 box27654_0_gram48
private theorem box27654_0_gram46_checked : box27654_0_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram46_run box27654_0_gram46_left_eq box27654_0_gram46_right_eq box27654_0_gram47_checked box27654_0_gram48_checked

def box27654_0_gram42 : Tree 12 := .split 1 0x5471 0 7 (120792813620399) box27654_0_gram43 box27654_0_gram46
private theorem box27654_0_gram42_checked : box27654_0_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram42_run box27654_0_gram42_left_eq box27654_0_gram42_right_eq box27654_0_gram43_checked box27654_0_gram46_checked

private def box27654_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram41_right.bind (run row27654Orientation.signs 4 0xb174547150717351))).map Grid.toRows)
private def box27654_0_gram49_run0 : Option (Grid 12) := box27654_0_gram49_run0Rows.map Grid.ofRows
private theorem box27654_0_gram49_run0_eq : (box27654_0_gram41_right.bind (run row27654Orientation.signs 4 0xb174547150717351)) = box27654_0_gram49_run0 := by decide +kernel

private theorem box27654_0_gram49_run : box27654_0_gram41_right.bind (run row27654Orientation.signs 4 0xb174547150717351) = box27654_0_gram49_run0 :=
  box27654_0_gram49_run0_eq

private def box27654_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram49_run0 0 0 0 7 (120792813620399) false).map Grid.toRows)
private def box27654_0_gram49_left : Option (Grid 12) := box27654_0_gram49_leftRows.map Grid.ofRows
private theorem box27654_0_gram49_left_eq : splitChild? row27654Orientation.signs box27654_0_gram49_run0 0 0 0 7 (120792813620399) false = box27654_0_gram49_left := by decide +kernel

private def box27654_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram49_run0 0 0 0 7 (120792813620399) true).map Grid.toRows)
private def box27654_0_gram49_right : Option (Grid 12) := box27654_0_gram49_rightRows.map Grid.ofRows
private theorem box27654_0_gram49_right_eq : splitChild? row27654Orientation.signs box27654_0_gram49_run0 0 0 0 7 (120792813620399) true = box27654_0_gram49_right := by decide +kernel

private def box27654_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram49_left.bind (run row27654Orientation.signs 27 0x50a9a095a0b490b4b094b983b07398528532b3703270b94073107395a475a7b4b974a49092709740a475974195409140b07450744071))).map Grid.toRows)
private def box27654_0_gram50_run0 : Option (Grid 12) := box27654_0_gram50_run0Rows.map Grid.ofRows
private theorem box27654_0_gram50_run0_eq : (box27654_0_gram49_left.bind (run row27654Orientation.signs 27 0x50a9a095a0b490b4b094b983b07398528532b3703270b94073107395a475a7b4b974a49092709740a475974195409140b07450744071)) = box27654_0_gram50_run0 := by decide +kernel

private theorem box27654_0_gram50_run : box27654_0_gram49_left.bind (run row27654Orientation.signs 27 0x50a9a095a0b490b4b094b983b07398528532b3703270b94073107395a475a7b4b974a49092709740a475974195409140b07450744071) = box27654_0_gram50_run0 :=
  box27654_0_gram50_run0_eq

def box27654_0_gram50 : Tree 12 := .close 27 0x50a9a095a0b490b4b094b983b07398528532b3703270b94073107395a475a7b4b974a49092709740a475974195409140b07450744071
private theorem box27654_0_gram50_checked : box27654_0_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram49_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram50_run (by decide +kernel)

private def box27654_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram49_right.bind (run row27654Orientation.signs 2 0xb0717320))).map Grid.toRows)
private def box27654_0_gram51_run0 : Option (Grid 12) := box27654_0_gram51_run0Rows.map Grid.ofRows
private theorem box27654_0_gram51_run0_eq : (box27654_0_gram49_right.bind (run row27654Orientation.signs 2 0xb0717320)) = box27654_0_gram51_run0 := by decide +kernel

private theorem box27654_0_gram51_run : box27654_0_gram49_right.bind (run row27654Orientation.signs 2 0xb0717320) = box27654_0_gram51_run0 :=
  box27654_0_gram51_run0_eq

private def box27654_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram51_run0 0 0 1 7 (-61037290825705) false).map Grid.toRows)
private def box27654_0_gram51_left : Option (Grid 12) := box27654_0_gram51_leftRows.map Grid.ofRows
private theorem box27654_0_gram51_left_eq : splitChild? row27654Orientation.signs box27654_0_gram51_run0 0 0 1 7 (-61037290825705) false = box27654_0_gram51_left := by decide +kernel

private def box27654_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram51_run0 0 0 1 7 (-61037290825705) true).map Grid.toRows)
private def box27654_0_gram51_right : Option (Grid 12) := box27654_0_gram51_rightRows.map Grid.ofRows
private theorem box27654_0_gram51_right_eq : splitChild? row27654Orientation.signs box27654_0_gram51_run0 0 0 1 7 (-61037290825705) true = box27654_0_gram51_right := by decide +kernel

private def box27654_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram51_left.bind (run row27654Orientation.signs 17 0xa475a7b4a490a475a7b49852a052a4909540a495a295905342509540a47554715071))).map Grid.toRows)
private def box27654_0_gram52_run0 : Option (Grid 12) := box27654_0_gram52_run0Rows.map Grid.ofRows
private theorem box27654_0_gram52_run0_eq : (box27654_0_gram51_left.bind (run row27654Orientation.signs 17 0xa475a7b4a490a475a7b49852a052a4909540a495a295905342509540a47554715071)) = box27654_0_gram52_run0 := by decide +kernel

private theorem box27654_0_gram52_run : box27654_0_gram51_left.bind (run row27654Orientation.signs 17 0xa475a7b4a490a475a7b49852a052a4909540a495a295905342509540a47554715071) = box27654_0_gram52_run0 :=
  box27654_0_gram52_run0_eq

private def box27654_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram52_run0 0 0 0 7 (126747421150759) false).map Grid.toRows)
private def box27654_0_gram52_left : Option (Grid 12) := box27654_0_gram52_leftRows.map Grid.ofRows
private theorem box27654_0_gram52_left_eq : splitChild? row27654Orientation.signs box27654_0_gram52_run0 0 0 0 7 (126747421150759) false = box27654_0_gram52_left := by decide +kernel

private def box27654_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram52_run0 0 0 0 7 (126747421150759) true).map Grid.toRows)
private def box27654_0_gram52_right : Option (Grid 12) := box27654_0_gram52_rightRows.map Grid.ofRows
private theorem box27654_0_gram52_right_eq : splitChild? row27654Orientation.signs box27654_0_gram52_run0 0 0 0 7 (126747421150759) true = box27654_0_gram52_right := by decide +kernel

private def box27654_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram52_left.bind (run row27654Orientation.signs 2 0xa475a7b4))).map Grid.toRows)
private def box27654_0_gram53_run0 : Option (Grid 12) := box27654_0_gram53_run0Rows.map Grid.ofRows
private theorem box27654_0_gram53_run0_eq : (box27654_0_gram52_left.bind (run row27654Orientation.signs 2 0xa475a7b4)) = box27654_0_gram53_run0 := by decide +kernel

private theorem box27654_0_gram53_run : box27654_0_gram52_left.bind (run row27654Orientation.signs 2 0xa475a7b4) = box27654_0_gram53_run0 :=
  box27654_0_gram53_run0_eq

private def box27654_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram53_run0 0 0 1 7 (-65780032100885) false).map Grid.toRows)
private def box27654_0_gram53_left : Option (Grid 12) := box27654_0_gram53_leftRows.map Grid.ofRows
private theorem box27654_0_gram53_left_eq : splitChild? row27654Orientation.signs box27654_0_gram53_run0 0 0 1 7 (-65780032100885) false = box27654_0_gram53_left := by decide +kernel

private def box27654_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram53_run0 0 0 1 7 (-65780032100885) true).map Grid.toRows)
private def box27654_0_gram53_right : Option (Grid 12) := box27654_0_gram53_rightRows.map Grid.ofRows
private theorem box27654_0_gram53_right_eq : splitChild? row27654Orientation.signs box27654_0_gram53_run0 0 0 1 7 (-65780032100885) true = box27654_0_gram53_right := by decide +kernel

private def box27654_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram53_left.bind (run row27654Orientation.signs 15 0xa950954050a990a5a095a0b450749053b072b281547150714071b1702170))).map Grid.toRows)
private def box27654_0_gram54_run0 : Option (Grid 12) := box27654_0_gram54_run0Rows.map Grid.ofRows
private theorem box27654_0_gram54_run0_eq : (box27654_0_gram53_left.bind (run row27654Orientation.signs 15 0xa950954050a990a5a095a0b450749053b072b281547150714071b1702170)) = box27654_0_gram54_run0 := by decide +kernel

private theorem box27654_0_gram54_run : box27654_0_gram53_left.bind (run row27654Orientation.signs 15 0xa950954050a990a5a095a0b450749053b072b281547150714071b1702170) = box27654_0_gram54_run0 :=
  box27654_0_gram54_run0_eq

def box27654_0_gram54 : Tree 12 := .close 15 0xa950954050a990a5a095a0b450749053b072b281547150714071b1702170
private theorem box27654_0_gram54_checked : box27654_0_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram54_run (by decide +kernel)

private def box27654_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram53_right.bind (run row27654Orientation.signs 16 0xb0848493b073985285328432803243714071b370437092703270974097307310))).map Grid.toRows)
private def box27654_0_gram55_run0 : Option (Grid 12) := box27654_0_gram55_run0Rows.map Grid.ofRows
private theorem box27654_0_gram55_run0_eq : (box27654_0_gram53_right.bind (run row27654Orientation.signs 16 0xb0848493b073985285328432803243714071b370437092703270974097307310)) = box27654_0_gram55_run0 := by decide +kernel

private theorem box27654_0_gram55_run : box27654_0_gram53_right.bind (run row27654Orientation.signs 16 0xb0848493b073985285328432803243714071b370437092703270974097307310) = box27654_0_gram55_run0 :=
  box27654_0_gram55_run0_eq

def box27654_0_gram55 : Tree 12 := .close 16 0xb0848493b073985285328432803243714071b370437092703270974097307310
private theorem box27654_0_gram55_checked : box27654_0_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram55_run (by decide +kernel)

def box27654_0_gram53 : Tree 12 := .split 2 0xa475a7b4 1 7 (-65780032100885) box27654_0_gram54 box27654_0_gram55
private theorem box27654_0_gram53_checked : box27654_0_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram53_run box27654_0_gram53_left_eq box27654_0_gram53_right_eq box27654_0_gram54_checked box27654_0_gram55_checked

private def box27654_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram52_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095a0b4b9839053b072b352b28150713270b17021707310))).map Grid.toRows)
private def box27654_0_gram56_run0 : Option (Grid 12) := box27654_0_gram56_run0Rows.map Grid.ofRows
private theorem box27654_0_gram56_run0_eq : (box27654_0_gram52_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095a0b4b9839053b072b352b28150713270b17021707310)) = box27654_0_gram56_run0 := by decide +kernel

private theorem box27654_0_gram56_run : box27654_0_gram52_right.bind (run row27654Orientation.signs 18 0xb072b28121b0b270b170b0a9a095a0b4b9839053b072b352b28150713270b17021707310) = box27654_0_gram56_run0 :=
  box27654_0_gram56_run0_eq

def box27654_0_gram56 : Tree 12 := .close 18 0xb072b28121b0b270b170b0a9a095a0b4b9839053b072b352b28150713270b17021707310
private theorem box27654_0_gram56_checked : box27654_0_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram56_run (by decide +kernel)

def box27654_0_gram52 : Tree 12 := .split 17 0xa475a7b4a490a475a7b49852a052a4909540a495a295905342509540a47554715071 0 7 (126747421150759) box27654_0_gram53 box27654_0_gram56
private theorem box27654_0_gram52_checked : box27654_0_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram51_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram52_run box27654_0_gram52_left_eq box27654_0_gram52_right_eq box27654_0_gram53_checked box27654_0_gram56_checked

private def box27654_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram51_right.bind (run row27654Orientation.signs 23 0x80b4b0948493b983b0739852853284328032437140714031b3704370927032704350954097307310547150717351))).map Grid.toRows)
private def box27654_0_gram57_run0 : Option (Grid 12) := box27654_0_gram57_run0Rows.map Grid.ofRows
private theorem box27654_0_gram57_run0_eq : (box27654_0_gram51_right.bind (run row27654Orientation.signs 23 0x80b4b0948493b983b0739852853284328032437140714031b3704370927032704350954097307310547150717351)) = box27654_0_gram57_run0 := by decide +kernel

private theorem box27654_0_gram57_run : box27654_0_gram51_right.bind (run row27654Orientation.signs 23 0x80b4b0948493b983b0739852853284328032437140714031b3704370927032704350954097307310547150717351) = box27654_0_gram57_run0 :=
  box27654_0_gram57_run0_eq

def box27654_0_gram57 : Tree 12 := .close 23 0x80b4b0948493b983b0739852853284328032437140714031b3704370927032704350954097307310547150717351
private theorem box27654_0_gram57_checked : box27654_0_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram57_run (by decide +kernel)

def box27654_0_gram51 : Tree 12 := .split 2 0xb0717320 1 7 (-61037290825705) box27654_0_gram52 box27654_0_gram57
private theorem box27654_0_gram51_checked : box27654_0_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram51_run box27654_0_gram51_left_eq box27654_0_gram51_right_eq box27654_0_gram52_checked box27654_0_gram57_checked

def box27654_0_gram49 : Tree 12 := .split 4 0xb174547150717351 0 7 (120792813620399) box27654_0_gram50 box27654_0_gram51
private theorem box27654_0_gram49_checked : box27654_0_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram49_run box27654_0_gram49_left_eq box27654_0_gram49_right_eq box27654_0_gram50_checked box27654_0_gram51_checked

def box27654_0_gram41 : Tree 12 := .split 0 0x0 1 7 (-70522773376064) box27654_0_gram42 box27654_0_gram49
private theorem box27654_0_gram41_checked : box27654_0_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram41_run box27654_0_gram41_left_eq box27654_0_gram41_right_eq box27654_0_gram42_checked box27654_0_gram49_checked

private def box27654_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram40_right.bind (run row27654Orientation.signs 5 0xb074b352327073207310))).map Grid.toRows)
private def box27654_0_gram58_run0 : Option (Grid 12) := box27654_0_gram58_run0Rows.map Grid.ofRows
private theorem box27654_0_gram58_run0_eq : (box27654_0_gram40_right.bind (run row27654Orientation.signs 5 0xb074b352327073207310)) = box27654_0_gram58_run0 := by decide +kernel

private theorem box27654_0_gram58_run : box27654_0_gram40_right.bind (run row27654Orientation.signs 5 0xb074b352327073207310) = box27654_0_gram58_run0 :=
  box27654_0_gram58_run0_eq

private def box27654_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram58_run0 0 0 1 7 (-70522773376064) false).map Grid.toRows)
private def box27654_0_gram58_left : Option (Grid 12) := box27654_0_gram58_leftRows.map Grid.ofRows
private theorem box27654_0_gram58_left_eq : splitChild? row27654Orientation.signs box27654_0_gram58_run0 0 0 1 7 (-70522773376064) false = box27654_0_gram58_left := by decide +kernel

private def box27654_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram58_run0 0 0 1 7 (-70522773376064) true).map Grid.toRows)
private def box27654_0_gram58_right : Option (Grid 12) := box27654_0_gram58_rightRows.map Grid.ofRows
private theorem box27654_0_gram58_right_eq : splitChild? row27654Orientation.signs box27654_0_gram58_run0 0 0 1 7 (-70522773376064) true = box27654_0_gram58_right := by decide +kernel

private def box27654_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram58_left.bind (run row27654Orientation.signs 27 0xa095a0b4b072a052b281a950215050a9b175a0b49053b072b532b2815341435032509540a475b175b532547150713270b17021707310))).map Grid.toRows)
private def box27654_0_gram59_run0 : Option (Grid 12) := box27654_0_gram59_run0Rows.map Grid.ofRows
private theorem box27654_0_gram59_run0_eq : (box27654_0_gram58_left.bind (run row27654Orientation.signs 27 0xa095a0b4b072a052b281a950215050a9b175a0b49053b072b532b2815341435032509540a475b175b532547150713270b17021707310)) = box27654_0_gram59_run0 := by decide +kernel

private theorem box27654_0_gram59_run : box27654_0_gram58_left.bind (run row27654Orientation.signs 27 0xa095a0b4b072a052b281a950215050a9b175a0b49053b072b532b2815341435032509540a475b175b532547150713270b17021707310) = box27654_0_gram59_run0 :=
  box27654_0_gram59_run0_eq

def box27654_0_gram59 : Tree 12 := .close 27 0xa095a0b4b072a052b281a950215050a9b175a0b49053b072b532b2815341435032509540a475b175b532547150713270b17021707310
private theorem box27654_0_gram59_checked : box27654_0_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram59_run (by decide +kernel)

private def box27654_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram58_right.bind (run row27654Orientation.signs 32 0xb072b28121b0b270b170b0a9a095a0b4b9839053a490a475a7b4a0b4a490a475a7b4a052a49095402130a495a29590539852b35232509540a475b17454715071))).map Grid.toRows)
private def box27654_0_gram60_run0 : Option (Grid 12) := box27654_0_gram60_run0Rows.map Grid.ofRows
private theorem box27654_0_gram60_run0_eq : (box27654_0_gram58_right.bind (run row27654Orientation.signs 32 0xb072b28121b0b270b170b0a9a095a0b4b9839053a490a475a7b4a0b4a490a475a7b4a052a49095402130a495a29590539852b35232509540a475b17454715071)) = box27654_0_gram60_run0 := by decide +kernel

private theorem box27654_0_gram60_run : box27654_0_gram58_right.bind (run row27654Orientation.signs 32 0xb072b28121b0b270b170b0a9a095a0b4b9839053a490a475a7b4a0b4a490a475a7b4a052a49095402130a495a29590539852b35232509540a475b17454715071) = box27654_0_gram60_run0 :=
  box27654_0_gram60_run0_eq

def box27654_0_gram60 : Tree 12 := .close 32 0xb072b28121b0b270b170b0a9a095a0b4b9839053a490a475a7b4a0b4a490a475a7b4a052a49095402130a495a29590539852b35232509540a475b17454715071
private theorem box27654_0_gram60_checked : box27654_0_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram60_run (by decide +kernel)

def box27654_0_gram58 : Tree 12 := .split 5 0xb074b352327073207310 1 7 (-70522773376064) box27654_0_gram59 box27654_0_gram60
private theorem box27654_0_gram58_checked : box27654_0_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram58_run box27654_0_gram58_left_eq box27654_0_gram58_right_eq box27654_0_gram59_checked box27654_0_gram60_checked

def box27654_0_gram40 : Tree 12 := .split 0 0x0 0 7 (132702028681120) box27654_0_gram41 box27654_0_gram58
private theorem box27654_0_gram40_checked : box27654_0_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram40_run box27654_0_gram40_left_eq box27654_0_gram40_right_eq box27654_0_gram41_checked box27654_0_gram58_checked

private def box27654_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram39_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_0_gram61_run0 : Option (Grid 12) := box27654_0_gram61_run0Rows.map Grid.ofRows
private theorem box27654_0_gram61_run0_eq : (box27654_0_gram39_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_0_gram61_run0 := by decide +kernel

private theorem box27654_0_gram61_run : box27654_0_gram39_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_0_gram61_run0 :=
  box27654_0_gram61_run0_eq

def box27654_0_gram61 : Tree 12 := .close 1 0x5471
private theorem box27654_0_gram61_checked : box27654_0_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram61_run (by decide +kernel)

def box27654_0_gram39 : Tree 12 := .split 0 0x0 1 7 (-51551808275346) box27654_0_gram40 box27654_0_gram61
private theorem box27654_0_gram39_checked : box27654_0_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram39_run box27654_0_gram39_left_eq box27654_0_gram39_right_eq box27654_0_gram40_checked box27654_0_gram61_checked

private def box27654_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram38_right.bind (run row27654Orientation.signs 9 0x547050a9a0b490539540a475b07450745470))).map Grid.toRows)
private def box27654_0_gram62_run0 : Option (Grid 12) := box27654_0_gram62_run0Rows.map Grid.ofRows
private theorem box27654_0_gram62_run0_eq : (box27654_0_gram38_right.bind (run row27654Orientation.signs 9 0x547050a9a0b490539540a475b07450745470)) = box27654_0_gram62_run0 := by decide +kernel

private theorem box27654_0_gram62_run : box27654_0_gram38_right.bind (run row27654Orientation.signs 9 0x547050a9a0b490539540a475b07450745470) = box27654_0_gram62_run0 :=
  box27654_0_gram62_run0_eq

def box27654_0_gram62 : Tree 12 := .close 9 0x547050a9a0b490539540a475b07450745470
private theorem box27654_0_gram62_checked : box27654_0_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram62_run (by decide +kernel)

def box27654_0_gram38 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box27654_0_gram39 box27654_0_gram62
private theorem box27654_0_gram38_checked : box27654_0_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram38_run box27654_0_gram38_left_eq box27654_0_gram38_right_eq box27654_0_gram39_checked box27654_0_gram62_checked

def box27654_0_gram28 : Tree 12 := .split 0 0x0 1 7 (-89493738476781) box27654_0_gram29 box27654_0_gram38
theorem box27654_0_gram28_checked : box27654_0_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram28_run box27654_0_gram28_left_eq box27654_0_gram28_right_eq box27654_0_gram29_checked box27654_0_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
