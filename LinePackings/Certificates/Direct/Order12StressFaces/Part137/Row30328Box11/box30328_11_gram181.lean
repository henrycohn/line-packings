module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_11_gram181_run : box30328_11_gram165_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram165_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram165_right

private def box30328_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram165_right 0 0 0 5 (182694384847535) false).map Grid.toRows)
private def box30328_11_gram181_left : Option (Grid 12) := box30328_11_gram181_leftRows.map Grid.ofRows
private theorem box30328_11_gram181_left_eq : splitChild? row30328Orientation.signs box30328_11_gram165_right 0 0 0 5 (182694384847535) false = box30328_11_gram181_left := by decide +kernel

private def box30328_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram165_right 0 0 0 5 (182694384847535) true).map Grid.toRows)
private def box30328_11_gram181_right : Option (Grid 12) := box30328_11_gram181_rightRows.map Grid.ofRows
private theorem box30328_11_gram181_right_eq : splitChild? row30328Orientation.signs box30328_11_gram165_right 0 0 0 5 (182694384847535) true = box30328_11_gram181_right := by decide +kernel

private def box30328_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram181_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_11_gram182_run0 : Option (Grid 12) := box30328_11_gram182_run0Rows.map Grid.ofRows
private theorem box30328_11_gram182_run0_eq : (box30328_11_gram181_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150)) = box30328_11_gram182_run0 := by decide +kernel

private theorem box30328_11_gram182_run : box30328_11_gram181_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150) = box30328_11_gram182_run0 :=
  box30328_11_gram182_run0_eq

private def box30328_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram182_run0 0 0 0 7 (42833702452090) false).map Grid.toRows)
private def box30328_11_gram182_left : Option (Grid 12) := box30328_11_gram182_leftRows.map Grid.ofRows
private theorem box30328_11_gram182_left_eq : splitChild? row30328Orientation.signs box30328_11_gram182_run0 0 0 0 7 (42833702452090) false = box30328_11_gram182_left := by decide +kernel

private def box30328_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram182_run0 0 0 0 7 (42833702452090) true).map Grid.toRows)
private def box30328_11_gram182_right : Option (Grid 12) := box30328_11_gram182_rightRows.map Grid.ofRows
private theorem box30328_11_gram182_right_eq : splitChild? row30328Orientation.signs box30328_11_gram182_run0 0 0 0 7 (42833702452090) true = box30328_11_gram182_right := by decide +kernel

private def box30328_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram182_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_11_gram183_run0 : Option (Grid 12) := box30328_11_gram183_run0Rows.map Grid.ofRows
private theorem box30328_11_gram183_run0_eq : (box30328_11_gram182_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210)) = box30328_11_gram183_run0 := by decide +kernel

private theorem box30328_11_gram183_run : box30328_11_gram182_left.bind (run row30328Orientation.signs 8 0x7150712072b571a5a172b27171207210) = box30328_11_gram183_run0 :=
  box30328_11_gram183_run0_eq

def box30328_11_gram183 : Tree 12 := .close 8 0x7150712072b571a5a172b27171207210
private theorem box30328_11_gram183_checked : box30328_11_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram183_run (by decide +kernel)

private theorem box30328_11_gram184_run : box30328_11_gram182_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram182_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram182_right

private def box30328_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram182_right 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram184_left : Option (Grid 12) := box30328_11_gram184_leftRows.map Grid.ofRows
private theorem box30328_11_gram184_left_eq : splitChild? row30328Orientation.signs box30328_11_gram182_right 0 0 5 7 (-139553239845029) false = box30328_11_gram184_left := by decide +kernel

private def box30328_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram182_right 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram184_right : Option (Grid 12) := box30328_11_gram184_rightRows.map Grid.ofRows
private theorem box30328_11_gram184_right_eq : splitChild? row30328Orientation.signs box30328_11_gram182_right 0 0 5 7 (-139553239845029) true = box30328_11_gram184_right := by decide +kernel

private def box30328_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram184_left.bind (run row30328Orientation.signs 32 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b0217071207210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram185_run0 : Option (Grid 12) := box30328_11_gram185_run0Rows.map Grid.ofRows
private theorem box30328_11_gram185_run0_eq : (box30328_11_gram184_left.bind (run row30328Orientation.signs 32 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b0217071207210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_11_gram185_run0 := by decide +kernel

private def box30328_11_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram185_run0.bind (run row30328Orientation.signs 11 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b0))).map Grid.toRows)
private def box30328_11_gram185_run32 : Option (Grid 12) := box30328_11_gram185_run32Rows.map Grid.ofRows
private theorem box30328_11_gram185_run32_eq : (box30328_11_gram185_run0.bind (run row30328Orientation.signs 11 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b0)) = box30328_11_gram185_run32 := by decide +kernel

private theorem box30328_11_gram185_run : box30328_11_gram184_left.bind (run row30328Orientation.signs 43 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b0217071207210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75) = box30328_11_gram185_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b0217071207210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75 box30328_11_gram185_run0_eq (box30328_11_gram185_run32_eq)

def box30328_11_gram185 : Tree 12 := .close 43 0x20a7a2b5a07570a272b1b2715071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b0217071207210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_11_gram185_checked : box30328_11_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram184_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram185_run (by decide +kernel)

private def box30328_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram184_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5))).map Grid.toRows)
private def box30328_11_gram186_run0 : Option (Grid 12) := box30328_11_gram186_run0Rows.map Grid.ofRows
private theorem box30328_11_gram186_run0_eq : (box30328_11_gram184_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5)) = box30328_11_gram186_run0 := by decide +kernel

private theorem box30328_11_gram186_run : box30328_11_gram184_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5) = box30328_11_gram186_run0 :=
  box30328_11_gram186_run0_eq

def box30328_11_gram186 : Tree 12 := .close 11 0x21707250715072b571a5a172b2717120721072b571a5
private theorem box30328_11_gram186_checked : box30328_11_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram186_run (by decide +kernel)

def box30328_11_gram184 : Tree 12 := .split 0 0x0 5 7 (-139553239845029) box30328_11_gram185 box30328_11_gram186
private theorem box30328_11_gram184_checked : box30328_11_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram184_run box30328_11_gram184_left_eq box30328_11_gram184_right_eq box30328_11_gram185_checked box30328_11_gram186_checked

def box30328_11_gram182 : Tree 12 := .split 8 0x72a0a051712072b571a5a152b2512150 0 7 (42833702452090) box30328_11_gram183 box30328_11_gram184
private theorem box30328_11_gram182_checked : box30328_11_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram182_run box30328_11_gram182_left_eq box30328_11_gram182_right_eq box30328_11_gram183_checked box30328_11_gram184_checked

private def box30328_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram181_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150))).map Grid.toRows)
private def box30328_11_gram187_run0 : Option (Grid 12) := box30328_11_gram187_run0Rows.map Grid.ofRows
private theorem box30328_11_gram187_run0_eq : (box30328_11_gram181_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150)) = box30328_11_gram187_run0 := by decide +kernel

private theorem box30328_11_gram187_run : box30328_11_gram181_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150) = box30328_11_gram187_run0 :=
  box30328_11_gram187_run0_eq

private def box30328_11_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram187_run0 0 0 0 7 (42833702452090) false).map Grid.toRows)
private def box30328_11_gram187_left : Option (Grid 12) := box30328_11_gram187_leftRows.map Grid.ofRows
private theorem box30328_11_gram187_left_eq : splitChild? row30328Orientation.signs box30328_11_gram187_run0 0 0 0 7 (42833702452090) false = box30328_11_gram187_left := by decide +kernel

private def box30328_11_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram187_run0 0 0 0 7 (42833702452090) true).map Grid.toRows)
private def box30328_11_gram187_right : Option (Grid 12) := box30328_11_gram187_rightRows.map Grid.ofRows
private theorem box30328_11_gram187_right_eq : splitChild? row30328Orientation.signs box30328_11_gram187_run0 0 0 0 7 (42833702452090) true = box30328_11_gram187_right := by decide +kernel

private def box30328_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram187_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_11_gram188_run0 : Option (Grid 12) := box30328_11_gram188_run0Rows.map Grid.ofRows
private theorem box30328_11_gram188_run0_eq : (box30328_11_gram187_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_11_gram188_run0 := by decide +kernel

private theorem box30328_11_gram188_run : box30328_11_gram187_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_11_gram188_run0 :=
  box30328_11_gram188_run0_eq

private def box30328_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram188_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram188_left : Option (Grid 12) := box30328_11_gram188_leftRows.map Grid.ofRows
private theorem box30328_11_gram188_left_eq : splitChild? row30328Orientation.signs box30328_11_gram188_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram188_left := by decide +kernel

private def box30328_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram188_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram188_right : Option (Grid 12) := box30328_11_gram188_rightRows.map Grid.ofRows
private theorem box30328_11_gram188_right_eq : splitChild? row30328Orientation.signs box30328_11_gram188_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram188_right := by decide +kernel

private def box30328_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram188_left.bind (run row30328Orientation.signs 29 0xb052b271b071725171b0b170217072b571a5a172b052b271725171b02170712072b571a5a1b2b052b071b2512170712072b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram189_run0 : Option (Grid 12) := box30328_11_gram189_run0Rows.map Grid.ofRows
private theorem box30328_11_gram189_run0_eq : (box30328_11_gram188_left.bind (run row30328Orientation.signs 29 0xb052b271b071725171b0b170217072b571a5a172b052b271725171b02170712072b571a5a1b2b052b071b2512170712072b5b2a571a5b0a5ba75)) = box30328_11_gram189_run0 := by decide +kernel

private theorem box30328_11_gram189_run : box30328_11_gram188_left.bind (run row30328Orientation.signs 29 0xb052b271b071725171b0b170217072b571a5a172b052b271725171b02170712072b571a5a1b2b052b071b2512170712072b5b2a571a5b0a5ba75) = box30328_11_gram189_run0 :=
  box30328_11_gram189_run0_eq

def box30328_11_gram189 : Tree 12 := .close 29 0xb052b271b071725171b0b170217072b571a5a172b052b271725171b02170712072b571a5a1b2b052b071b2512170712072b5b2a571a5b0a5ba75
private theorem box30328_11_gram189_checked : box30328_11_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram189_run (by decide +kernel)

private def box30328_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram188_right.bind (run row30328Orientation.signs 6 0x502121707250712072b571a5))).map Grid.toRows)
private def box30328_11_gram190_run0 : Option (Grid 12) := box30328_11_gram190_run0Rows.map Grid.ofRows
private theorem box30328_11_gram190_run0_eq : (box30328_11_gram188_right.bind (run row30328Orientation.signs 6 0x502121707250712072b571a5)) = box30328_11_gram190_run0 := by decide +kernel

private theorem box30328_11_gram190_run : box30328_11_gram188_right.bind (run row30328Orientation.signs 6 0x502121707250712072b571a5) = box30328_11_gram190_run0 :=
  box30328_11_gram190_run0_eq

def box30328_11_gram190 : Tree 12 := .close 6 0x502121707250712072b571a5
private theorem box30328_11_gram190_checked : box30328_11_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram190_run (by decide +kernel)

def box30328_11_gram188 : Tree 12 := .split 1 0x72a0 5 7 (-139553239845029) box30328_11_gram189 box30328_11_gram190
private theorem box30328_11_gram188_checked : box30328_11_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram187_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram188_run box30328_11_gram188_left_eq box30328_11_gram188_right_eq box30328_11_gram189_checked box30328_11_gram190_checked

private theorem box30328_11_gram191_run : box30328_11_gram187_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram187_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram187_right

private def box30328_11_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram187_right 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram191_left : Option (Grid 12) := box30328_11_gram191_leftRows.map Grid.ofRows
private theorem box30328_11_gram191_left_eq : splitChild? row30328Orientation.signs box30328_11_gram187_right 0 0 5 7 (-139553239845029) false = box30328_11_gram191_left := by decide +kernel

private def box30328_11_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram187_right 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram191_right : Option (Grid 12) := box30328_11_gram191_rightRows.map Grid.ofRows
private theorem box30328_11_gram191_right_eq : splitChild? row30328Orientation.signs box30328_11_gram187_right 0 0 5 7 (-139553239845029) true = box30328_11_gram191_right := by decide +kernel

private def box30328_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram191_left.bind (run row30328Orientation.signs 3 0xa051a1b2ba75))).map Grid.toRows)
private def box30328_11_gram192_run0 : Option (Grid 12) := box30328_11_gram192_run0Rows.map Grid.ofRows
private theorem box30328_11_gram192_run0_eq : (box30328_11_gram191_left.bind (run row30328Orientation.signs 3 0xa051a1b2ba75)) = box30328_11_gram192_run0 := by decide +kernel

private theorem box30328_11_gram192_run : box30328_11_gram191_left.bind (run row30328Orientation.signs 3 0xa051a1b2ba75) = box30328_11_gram192_run0 :=
  box30328_11_gram192_run0_eq

private def box30328_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram192_run0 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram192_left : Option (Grid 12) := box30328_11_gram192_leftRows.map Grid.ofRows
private theorem box30328_11_gram192_left_eq : splitChild? row30328Orientation.signs box30328_11_gram192_run0 0 0 0 5 (194349441713822) false = box30328_11_gram192_left := by decide +kernel

private def box30328_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram192_run0 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram192_right : Option (Grid 12) := box30328_11_gram192_rightRows.map Grid.ofRows
private theorem box30328_11_gram192_right_eq : splitChild? row30328Orientation.signs box30328_11_gram192_run0 0 0 0 5 (194349441713822) true = box30328_11_gram192_right := by decide +kernel

private def box30328_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram192_left.bind (run row30328Orientation.signs 32 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a597a2a672a172a072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b251a0512150))).map Grid.toRows)
private def box30328_11_gram193_run0 : Option (Grid 12) := box30328_11_gram193_run0Rows.map Grid.ofRows
private theorem box30328_11_gram193_run0_eq : (box30328_11_gram192_left.bind (run row30328Orientation.signs 32 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a597a2a672a172a072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b251a0512150)) = box30328_11_gram193_run0 := by decide +kernel

private def box30328_11_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram193_run0.bind (run row30328Orientation.signs 32 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071))).map Grid.toRows)
private def box30328_11_gram193_run32 : Option (Grid 12) := box30328_11_gram193_run32Rows.map Grid.ofRows
private theorem box30328_11_gram193_run32_eq : (box30328_11_gram193_run0.bind (run row30328Orientation.signs 32 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071)) = box30328_11_gram193_run32 := by decide +kernel

private theorem box30328_11_gram193_run : box30328_11_gram192_left.bind (run row30328Orientation.signs 64 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a597a2a672a172a072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b251a0512150) = box30328_11_gram193_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a597a2a672a172a072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b251a0512150 box30328_11_gram193_run0_eq (box30328_11_gram193_run32_eq)

def box30328_11_gram193 : Tree 12 := .close 64 0x20a992a790a790a6a2969276907697a2a07292719761a051a6b076b0a1b071b097a072a0ba7061a992a6a2b590a2a672a17291726172a0726072b052b271b071a051ba21a1b071b0b1702170721092a6a2b572b571a597a2a672a172a072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b251a0512150
private theorem box30328_11_gram193_checked : box30328_11_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram193_run (by decide +kernel)

private def box30328_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram192_right.bind (run row30328Orientation.signs 32 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071a051ba21a1b071b0327021706520721092a6a2b572b5b1a571a5a672a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b2512150))).map Grid.toRows)
private def box30328_11_gram194_run0 : Option (Grid 12) := box30328_11_gram194_run0Rows.map Grid.ofRows
private theorem box30328_11_gram194_run0_eq : (box30328_11_gram192_right.bind (run row30328Orientation.signs 32 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071a051ba21a1b071b0327021706520721092a6a2b572b5b1a571a5a672a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b2512150)) = box30328_11_gram194_run0 := by decide +kernel

private def box30328_11_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram194_run0.bind (run row30328Orientation.signs 32 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071))).map Grid.toRows)
private def box30328_11_gram194_run32 : Option (Grid 12) := box30328_11_gram194_run32Rows.map Grid.ofRows
private theorem box30328_11_gram194_run32_eq : (box30328_11_gram194_run0.bind (run row30328Orientation.signs 32 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071)) = box30328_11_gram194_run32 := by decide +kernel

private def box30328_11_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram194_run32.bind (run row30328Orientation.signs 21 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a5))).map Grid.toRows)
private def box30328_11_gram194_run64 : Option (Grid 12) := box30328_11_gram194_run64Rows.map Grid.ofRows
private theorem box30328_11_gram194_run64_eq : (box30328_11_gram194_run32.bind (run row30328Orientation.signs 21 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a5)) = box30328_11_gram194_run64 := by decide +kernel

private theorem box30328_11_gram194_run : box30328_11_gram192_right.bind (run row30328Orientation.signs 85 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071a051ba21a1b071b0327021706520721092a6a2b572b5b1a571a5a672a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b2512150) = box30328_11_gram194_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071a051ba21a1b071b0327021706520721092a6a2b572b5b1a571a5a672a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b2512150 box30328_11_gram194_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071 box30328_11_gram194_run32_eq (box30328_11_gram194_run64_eq))

def box30328_11_gram194 : Tree 12 := .close 85 0x63213160321061a963b821768673a172617272a0a6706370317071603160b31061a963b831b7a2b5b1a587658673a672a1729172a0726072b052b271b071a051ba21a1b071b072a0a670637061706520b310a2b5b1a5876597a26372a1723172a0726072b052b271b071a051ba21a1b071b0327021706520721092a6a2b572b5b1a571a5a672a172a0726072b052b271b071a051a1b07120721072b5a0b571a5b0a5a152b052b2512150
private theorem box30328_11_gram194_checked : box30328_11_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram194_run (by decide +kernel)

def box30328_11_gram192 : Tree 12 := .split 3 0xa051a1b2ba75 0 5 (194349441713822) box30328_11_gram193 box30328_11_gram194
private theorem box30328_11_gram192_checked : box30328_11_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram191_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram192_run box30328_11_gram192_left_eq box30328_11_gram192_right_eq box30328_11_gram193_checked box30328_11_gram194_checked

private def box30328_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram191_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_11_gram195_run0 : Option (Grid 12) := box30328_11_gram195_run0Rows.map Grid.ofRows
private theorem box30328_11_gram195_run0_eq : (box30328_11_gram191_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_11_gram195_run0 := by decide +kernel

private theorem box30328_11_gram195_run : box30328_11_gram191_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_11_gram195_run0 :=
  box30328_11_gram195_run0_eq

private def box30328_11_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram195_run0 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram195_left : Option (Grid 12) := box30328_11_gram195_leftRows.map Grid.ofRows
private theorem box30328_11_gram195_left_eq : splitChild? row30328Orientation.signs box30328_11_gram195_run0 0 0 0 5 (194349441713822) false = box30328_11_gram195_left := by decide +kernel

private def box30328_11_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram195_run0 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram195_right : Option (Grid 12) := box30328_11_gram195_rightRows.map Grid.ofRows
private theorem box30328_11_gram195_right_eq : splitChild? row30328Orientation.signs box30328_11_gram195_run0 0 0 0 5 (194349441713822) true = box30328_11_gram195_right := by decide +kernel

private def box30328_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram195_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_11_gram196_run0 : Option (Grid 12) := box30328_11_gram196_run0Rows.map Grid.ofRows
private theorem box30328_11_gram196_run0_eq : (box30328_11_gram195_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150)) = box30328_11_gram196_run0 := by decide +kernel

private theorem box30328_11_gram196_run : box30328_11_gram195_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150) = box30328_11_gram196_run0 :=
  box30328_11_gram196_run0_eq

def box30328_11_gram196 : Tree 12 := .close 9 0x217072507150712072b571a5a152b2512150
private theorem box30328_11_gram196_checked : box30328_11_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram196_run (by decide +kernel)

private def box30328_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram195_right.bind (run row30328Orientation.signs 31 0x61a9a1729172617271b072a0a67072b597a2a672a0726072b052b271a0512170721092a6a2b572b5b1a571a5a175b2717251712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_11_gram197_run0 : Option (Grid 12) := box30328_11_gram197_run0Rows.map Grid.ofRows
private theorem box30328_11_gram197_run0_eq : (box30328_11_gram195_right.bind (run row30328Orientation.signs 31 0x61a9a1729172617271b072a0a67072b597a2a672a0726072b052b271a0512170721092a6a2b572b5b1a571a5a175b2717251712072b571a5a152b2512150)) = box30328_11_gram197_run0 := by decide +kernel

private theorem box30328_11_gram197_run : box30328_11_gram195_right.bind (run row30328Orientation.signs 31 0x61a9a1729172617271b072a0a67072b597a2a672a0726072b052b271a0512170721092a6a2b572b5b1a571a5a175b2717251712072b571a5a152b2512150) = box30328_11_gram197_run0 :=
  box30328_11_gram197_run0_eq

def box30328_11_gram197 : Tree 12 := .close 31 0x61a9a1729172617271b072a0a67072b597a2a672a0726072b052b271a0512170721092a6a2b572b5b1a571a5a175b2717251712072b571a5a152b2512150
private theorem box30328_11_gram197_checked : box30328_11_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram197_run (by decide +kernel)

def box30328_11_gram195 : Tree 12 := .split 1 0xba75 0 5 (194349441713822) box30328_11_gram196 box30328_11_gram197
private theorem box30328_11_gram195_checked : box30328_11_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram191_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram195_run box30328_11_gram195_left_eq box30328_11_gram195_right_eq box30328_11_gram196_checked box30328_11_gram197_checked

def box30328_11_gram191 : Tree 12 := .split 0 0x0 5 7 (-139553239845029) box30328_11_gram192 box30328_11_gram195
private theorem box30328_11_gram191_checked : box30328_11_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram191_run box30328_11_gram191_left_eq box30328_11_gram191_right_eq box30328_11_gram192_checked box30328_11_gram195_checked

def box30328_11_gram187 : Tree 12 := .split 5 0xa0516120a152b2512150 0 7 (42833702452090) box30328_11_gram188 box30328_11_gram191
private theorem box30328_11_gram187_checked : box30328_11_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram187_run box30328_11_gram187_left_eq box30328_11_gram187_right_eq box30328_11_gram188_checked box30328_11_gram191_checked

def box30328_11_gram181 : Tree 12 := .split 0 0x0 0 5 (182694384847535) box30328_11_gram182 box30328_11_gram187
theorem box30328_11_gram181_checked : box30328_11_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram165_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram181_run box30328_11_gram181_left_eq box30328_11_gram181_right_eq box30328_11_gram182_checked box30328_11_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
