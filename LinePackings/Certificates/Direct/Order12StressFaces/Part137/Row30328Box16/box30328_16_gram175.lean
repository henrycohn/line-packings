module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram119_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_16_gram175_run0 : Option (Grid 12) := box30328_16_gram175_run0Rows.map Grid.ofRows
private theorem box30328_16_gram175_run0_eq : (box30328_16_gram119_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_16_gram175_run0 := by decide +kernel

private theorem box30328_16_gram175_run : box30328_16_gram119_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_16_gram175_run0 :=
  box30328_16_gram175_run0_eq

private def box30328_16_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram175_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram175_left : Option (Grid 12) := box30328_16_gram175_leftRows.map Grid.ofRows
private theorem box30328_16_gram175_left_eq : splitChild? row30328Orientation.signs box30328_16_gram175_run0 0 0 0 7 (91492429629098) false = box30328_16_gram175_left := by decide +kernel

private def box30328_16_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram175_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram175_right : Option (Grid 12) := box30328_16_gram175_rightRows.map Grid.ofRows
private theorem box30328_16_gram175_right_eq : splitChild? row30328Orientation.signs box30328_16_gram175_run0 0 0 0 7 (91492429629098) true = box30328_16_gram175_right := by decide +kernel

private theorem box30328_16_gram176_run : box30328_16_gram175_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram175_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram175_left

private def box30328_16_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram175_left 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram176_left : Option (Grid 12) := box30328_16_gram176_leftRows.map Grid.ofRows
private theorem box30328_16_gram176_left_eq : splitChild? row30328Orientation.signs box30328_16_gram175_left 0 0 0 5 (137666693116435) false = box30328_16_gram176_left := by decide +kernel

private def box30328_16_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram175_left 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram176_right : Option (Grid 12) := box30328_16_gram176_rightRows.map Grid.ofRows
private theorem box30328_16_gram176_right_eq : splitChild? row30328Orientation.signs box30328_16_gram175_left 0 0 0 5 (137666693116435) true = box30328_16_gram176_right := by decide +kernel

private def box30328_16_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram176_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_16_gram177_run0 : Option (Grid 12) := box30328_16_gram177_run0Rows.map Grid.ofRows
private theorem box30328_16_gram177_run0_eq : (box30328_16_gram176_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_16_gram177_run0 := by decide +kernel

private theorem box30328_16_gram177_run : box30328_16_gram176_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_16_gram177_run0 :=
  box30328_16_gram177_run0_eq

private def box30328_16_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram177_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram177_left : Option (Grid 12) := box30328_16_gram177_leftRows.map Grid.ofRows
private theorem box30328_16_gram177_left_eq : splitChild? row30328Orientation.signs box30328_16_gram177_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram177_left := by decide +kernel

private def box30328_16_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram177_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram177_right : Option (Grid 12) := box30328_16_gram177_rightRows.map Grid.ofRows
private theorem box30328_16_gram177_right_eq : splitChild? row30328Orientation.signs box30328_16_gram177_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram177_right := by decide +kernel

private def box30328_16_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram177_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram178_run0 : Option (Grid 12) := box30328_16_gram178_run0Rows.map Grid.ofRows
private theorem box30328_16_gram178_run0_eq : (box30328_16_gram177_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75)) = box30328_16_gram178_run0 := by decide +kernel

private theorem box30328_16_gram178_run : box30328_16_gram177_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75) = box30328_16_gram178_run0 :=
  box30328_16_gram178_run0_eq

def box30328_16_gram178 : Tree 12 := .close 9 0x70a5a075a051a120a0b7b052a0b5b2a5ba75
private theorem box30328_16_gram178_checked : box30328_16_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram178_run (by decide +kernel)

private def box30328_16_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram177_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_16_gram179_run0 : Option (Grid 12) := box30328_16_gram179_run0Rows.map Grid.ofRows
private theorem box30328_16_gram179_run0_eq : (box30328_16_gram177_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_16_gram179_run0 := by decide +kernel

private theorem box30328_16_gram179_run : box30328_16_gram177_right.bind (run row30328Orientation.signs 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_16_gram179_run0 :=
  box30328_16_gram179_run0_eq

def box30328_16_gram179 : Tree 12 := .close 14 0x70a5a075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_16_gram179_checked : box30328_16_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram177_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram179_run (by decide +kernel)

def box30328_16_gram177 : Tree 12 := .split 3 0xb052a0512150 5 7 (-142113432226200) box30328_16_gram178 box30328_16_gram179
private theorem box30328_16_gram177_checked : box30328_16_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram176_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram177_run box30328_16_gram177_left_eq box30328_16_gram177_right_eq box30328_16_gram178_checked box30328_16_gram179_checked

private def box30328_16_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram176_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram180_run0 : Option (Grid 12) := box30328_16_gram180_run0Rows.map Grid.ofRows
private theorem box30328_16_gram180_run0_eq : (box30328_16_gram176_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram180_run0 := by decide +kernel

private theorem box30328_16_gram180_run : box30328_16_gram176_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram180_run0 :=
  box30328_16_gram180_run0_eq

private def box30328_16_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram180_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram180_left : Option (Grid 12) := box30328_16_gram180_leftRows.map Grid.ofRows
private theorem box30328_16_gram180_left_eq : splitChild? row30328Orientation.signs box30328_16_gram180_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram180_left := by decide +kernel

private def box30328_16_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram180_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram180_right : Option (Grid 12) := box30328_16_gram180_rightRows.map Grid.ofRows
private theorem box30328_16_gram180_right_eq : splitChild? row30328Orientation.signs box30328_16_gram180_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram180_right := by decide +kernel

private def box30328_16_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram180_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b572b5b1a571a5b275a175a372b052b271a051a1b071b072a0327072b571a5a072b052b271b071a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram181_run0 : Option (Grid 12) := box30328_16_gram181_run0Rows.map Grid.ofRows
private theorem box30328_16_gram181_run0_eq : (box30328_16_gram180_left.bind (run row30328Orientation.signs 32 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b572b5b1a571a5b275a175a372b052b271a051a1b071b072a0327072b571a5a072b052b271b071a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_16_gram181_run0 := by decide +kernel

private def box30328_16_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram181_run0.bind (run row30328Orientation.signs 30 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b5))).map Grid.toRows)
private def box30328_16_gram181_run32 : Option (Grid 12) := box30328_16_gram181_run32Rows.map Grid.ofRows
private theorem box30328_16_gram181_run32_eq : (box30328_16_gram181_run0.bind (run row30328Orientation.signs 30 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b5)) = box30328_16_gram181_run32 := by decide +kernel

private theorem box30328_16_gram181_run : box30328_16_gram180_left.bind (run row30328Orientation.signs 62 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b572b5b1a571a5b275a175a372b052b271a051a1b071b072a0327072b571a5a072b052b271b071a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_16_gram181_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b572b5b1a571a5b275a175a372b052b271a051a1b071b072a0327072b571a5a072b052b271b071a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_16_gram181_run0_eq (box30328_16_gram181_run32_eq)

def box30328_16_gram181 : Tree 12 := .close 62 0x6583865365726372537276b053a072a032a063b8a2b586756572a3725372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a0b7b0a7a2b572b5b1a571a5b275a175a372b052b271a051a1b071b072a0327072b571a5a072b052b271b071a051a1b072a0a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_16_gram181_checked : box30328_16_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram181_run (by decide +kernel)

private def box30328_16_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram180_right.bind (run row30328Orientation.signs 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram182_run0 : Option (Grid 12) := box30328_16_gram182_run0Rows.map Grid.ofRows
private theorem box30328_16_gram182_run0_eq : (box30328_16_gram180_right.bind (run row30328Orientation.signs 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b5b2a5ba75)) = box30328_16_gram182_run0 := by decide +kernel

private theorem box30328_16_gram182_run : box30328_16_gram180_right.bind (run row30328Orientation.signs 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b5b2a5ba75) = box30328_16_gram182_run0 :=
  box30328_16_gram182_run0_eq

def box30328_16_gram182 : Tree 12 := .close 13 0x70a5a075a051a120a0b7b052b210b0a7b052a051a1b5b2a5ba75
private theorem box30328_16_gram182_checked : box30328_16_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram180_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram182_run (by decide +kernel)

def box30328_16_gram180 : Tree 12 := .split 1 0x2150 5 7 (-142113432226200) box30328_16_gram181 box30328_16_gram182
private theorem box30328_16_gram180_checked : box30328_16_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram176_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram180_run box30328_16_gram180_left_eq box30328_16_gram180_right_eq box30328_16_gram181_checked box30328_16_gram182_checked

def box30328_16_gram176 : Tree 12 := .split 0 0x0 0 5 (137666693116435) box30328_16_gram177 box30328_16_gram180
private theorem box30328_16_gram176_checked : box30328_16_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram175_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram176_run box30328_16_gram176_left_eq box30328_16_gram176_right_eq box30328_16_gram177_checked box30328_16_gram180_checked

private def box30328_16_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram175_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_16_gram183_run0 : Option (Grid 12) := box30328_16_gram183_run0Rows.map Grid.ofRows
private theorem box30328_16_gram183_run0_eq : (box30328_16_gram175_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_16_gram183_run0 := by decide +kernel

private theorem box30328_16_gram183_run : box30328_16_gram175_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_16_gram183_run0 :=
  box30328_16_gram183_run0_eq

private def box30328_16_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram183_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram183_left : Option (Grid 12) := box30328_16_gram183_leftRows.map Grid.ofRows
private theorem box30328_16_gram183_left_eq : splitChild? row30328Orientation.signs box30328_16_gram183_run0 0 0 0 5 (137666693116435) false = box30328_16_gram183_left := by decide +kernel

private def box30328_16_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram183_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram183_right : Option (Grid 12) := box30328_16_gram183_rightRows.map Grid.ofRows
private theorem box30328_16_gram183_right_eq : splitChild? row30328Orientation.signs box30328_16_gram183_run0 0 0 0 5 (137666693116435) true = box30328_16_gram183_right := by decide +kernel

private def box30328_16_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram183_left.bind (run row30328Orientation.signs 3 0x7120b0522150))).map Grid.toRows)
private def box30328_16_gram184_run0 : Option (Grid 12) := box30328_16_gram184_run0Rows.map Grid.ofRows
private theorem box30328_16_gram184_run0_eq : (box30328_16_gram183_left.bind (run row30328Orientation.signs 3 0x7120b0522150)) = box30328_16_gram184_run0 := by decide +kernel

private theorem box30328_16_gram184_run : box30328_16_gram183_left.bind (run row30328Orientation.signs 3 0x7120b0522150) = box30328_16_gram184_run0 :=
  box30328_16_gram184_run0_eq

private def box30328_16_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram184_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram184_left : Option (Grid 12) := box30328_16_gram184_leftRows.map Grid.ofRows
private theorem box30328_16_gram184_left_eq : splitChild? row30328Orientation.signs box30328_16_gram184_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram184_left := by decide +kernel

private def box30328_16_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram184_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram184_right : Option (Grid 12) := box30328_16_gram184_rightRows.map Grid.ofRows
private theorem box30328_16_gram184_right_eq : splitChild? row30328Orientation.signs box30328_16_gram184_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram184_right := by decide +kernel

private def box30328_16_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram184_left.bind (run row30328Orientation.signs 5 0x721071a572b5a1b5ba75))).map Grid.toRows)
private def box30328_16_gram185_run0 : Option (Grid 12) := box30328_16_gram185_run0Rows.map Grid.ofRows
private theorem box30328_16_gram185_run0_eq : (box30328_16_gram184_left.bind (run row30328Orientation.signs 5 0x721071a572b5a1b5ba75)) = box30328_16_gram185_run0 := by decide +kernel

private theorem box30328_16_gram185_run : box30328_16_gram184_left.bind (run row30328Orientation.signs 5 0x721071a572b5a1b5ba75) = box30328_16_gram185_run0 :=
  box30328_16_gram185_run0_eq

private def box30328_16_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram185_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram185_left : Option (Grid 12) := box30328_16_gram185_leftRows.map Grid.ofRows
private theorem box30328_16_gram185_left_eq : splitChild? row30328Orientation.signs box30328_16_gram185_run0 0 0 0 7 (103035995500932) false = box30328_16_gram185_left := by decide +kernel

private def box30328_16_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram185_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram185_right : Option (Grid 12) := box30328_16_gram185_rightRows.map Grid.ofRows
private theorem box30328_16_gram185_right_eq : splitChild? row30328Orientation.signs box30328_16_gram185_run0 0 0 0 7 (103035995500932) true = box30328_16_gram185_right := by decide +kernel

private def box30328_16_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram185_left.bind (run row30328Orientation.signs 21 0xa075a0725071a0517120721072b571a5b271a12071207210a0b772b571a5a172a072b052b27171207210))).map Grid.toRows)
private def box30328_16_gram186_run0 : Option (Grid 12) := box30328_16_gram186_run0Rows.map Grid.ofRows
private theorem box30328_16_gram186_run0_eq : (box30328_16_gram185_left.bind (run row30328Orientation.signs 21 0xa075a0725071a0517120721072b571a5b271a12071207210a0b772b571a5a172a072b052b27171207210)) = box30328_16_gram186_run0 := by decide +kernel

private theorem box30328_16_gram186_run : box30328_16_gram185_left.bind (run row30328Orientation.signs 21 0xa075a0725071a0517120721072b571a5b271a12071207210a0b772b571a5a172a072b052b27171207210) = box30328_16_gram186_run0 :=
  box30328_16_gram186_run0_eq

def box30328_16_gram186 : Tree 12 := .close 21 0xa075a0725071a0517120721072b571a5b271a12071207210a0b772b571a5a172a072b052b27171207210
private theorem box30328_16_gram186_checked : box30328_16_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram186_run (by decide +kernel)

private def box30328_16_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram185_right.bind (run row30328Orientation.signs 32 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b772b5b073a372b052a051a1b0b3a0b2a032a07210b0a771a5a372a172a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a073a0727230))).map Grid.toRows)
private def box30328_16_gram187_run0 : Option (Grid 12) := box30328_16_gram187_run0Rows.map Grid.ofRows
private theorem box30328_16_gram187_run0_eq : (box30328_16_gram185_right.bind (run row30328Orientation.signs 32 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b772b5b073a372b052a051a1b0b3a0b2a032a07210b0a771a5a372a172a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a073a0727230)) = box30328_16_gram187_run0 := by decide +kernel

private def box30328_16_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram187_run0.bind (run row30328Orientation.signs 32 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b7))).map Grid.toRows)
private def box30328_16_gram187_run32 : Option (Grid 12) := box30328_16_gram187_run32Rows.map Grid.ofRows
private theorem box30328_16_gram187_run32_eq : (box30328_16_gram187_run0.bind (run row30328Orientation.signs 32 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b7)) = box30328_16_gram187_run32 := by decide +kernel

private def box30328_16_gram187_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram187_run32.bind (run row30328Orientation.signs 26 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a3726372))).map Grid.toRows)
private def box30328_16_gram187_run64 : Option (Grid 12) := box30328_16_gram187_run64Rows.map Grid.ofRows
private theorem box30328_16_gram187_run64_eq : (box30328_16_gram187_run32.bind (run row30328Orientation.signs 26 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a3726372)) = box30328_16_gram187_run64 := by decide +kernel

private theorem box30328_16_gram187_run : box30328_16_gram185_right.bind (run row30328Orientation.signs 90 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b772b5b073a372b052a051a1b0b3a0b2a032a07210b0a771a5a372a172a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a073a0727230) = box30328_16_gram187_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b772b5b073a372b052a051a1b0b3a0b2a032a07210b0a771a5a372a172a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a073a0727230 box30328_16_gram187_run0_eq (run_from_eq row30328Orientation.signs 32 26 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b7 box30328_16_gram187_run32_eq (box30328_16_gram187_run64_eq))

def box30328_16_gram187 : Tree 12 := .close 90 0xb286b275b265826565838273865365726372876265b086a072a063b882b687a365a380a386738073a853a2538253a672a37263726072b07172a0713053203210a8b7a2b5b1a5b275a1758273875372a032a03170532053b731b772b571a5a372a072b052a051a1b071b0b3a0b2a072a032a0a0b772b5b073a372b052a051a1b0b3a0b2a032a07210b0a771a5a372a172a072b052b271a05172a03270a120721071a5a072a05172a0a12071203120a073a0727230
private theorem box30328_16_gram187_checked : box30328_16_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram187_run (by decide +kernel)

def box30328_16_gram185 : Tree 12 := .split 5 0x721071a572b5a1b5ba75 0 7 (103035995500932) box30328_16_gram186 box30328_16_gram187
private theorem box30328_16_gram185_checked : box30328_16_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram185_run box30328_16_gram185_left_eq box30328_16_gram185_right_eq box30328_16_gram186_checked box30328_16_gram187_checked

private def box30328_16_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram184_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_16_gram188_run0 : Option (Grid 12) := box30328_16_gram188_run0Rows.map Grid.ofRows
private theorem box30328_16_gram188_run0_eq : (box30328_16_gram184_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75)) = box30328_16_gram188_run0 := by decide +kernel

private theorem box30328_16_gram188_run : box30328_16_gram184_right.bind (run row30328Orientation.signs 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75) = box30328_16_gram188_run0 :=
  box30328_16_gram188_run0_eq

def box30328_16_gram188 : Tree 12 := .close 15 0xb0a7b075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a771a5ba75
private theorem box30328_16_gram188_checked : box30328_16_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram184_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram188_run (by decide +kernel)

def box30328_16_gram184 : Tree 12 := .split 3 0x7120b0522150 5 7 (-142113432226200) box30328_16_gram185 box30328_16_gram188
private theorem box30328_16_gram184_checked : box30328_16_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram184_run box30328_16_gram184_left_eq box30328_16_gram184_right_eq box30328_16_gram185_checked box30328_16_gram188_checked

private theorem box30328_16_gram189_run : box30328_16_gram183_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram183_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram183_right

private def box30328_16_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram183_right 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram189_left : Option (Grid 12) := box30328_16_gram189_leftRows.map Grid.ofRows
private theorem box30328_16_gram189_left_eq : splitChild? row30328Orientation.signs box30328_16_gram183_right 0 0 5 7 (-142113432226200) false = box30328_16_gram189_left := by decide +kernel

private def box30328_16_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram183_right 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram189_right : Option (Grid 12) := box30328_16_gram189_rightRows.map Grid.ofRows
private theorem box30328_16_gram189_right_eq : splitChild? row30328Orientation.signs box30328_16_gram183_right 0 0 5 7 (-142113432226200) true = box30328_16_gram189_right := by decide +kernel

private def box30328_16_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram189_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram190_run0 : Option (Grid 12) := box30328_16_gram190_run0Rows.map Grid.ofRows
private theorem box30328_16_gram190_run0_eq : (box30328_16_gram189_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_16_gram190_run0 := by decide +kernel

private theorem box30328_16_gram190_run : box30328_16_gram189_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_16_gram190_run0 :=
  box30328_16_gram190_run0_eq

private def box30328_16_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram190_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram190_left : Option (Grid 12) := box30328_16_gram190_leftRows.map Grid.ofRows
private theorem box30328_16_gram190_left_eq : splitChild? row30328Orientation.signs box30328_16_gram190_run0 0 0 0 5 (149210258988269) false = box30328_16_gram190_left := by decide +kernel

private def box30328_16_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram190_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram190_right : Option (Grid 12) := box30328_16_gram190_rightRows.map Grid.ofRows
private theorem box30328_16_gram190_right_eq : splitChild? row30328Orientation.signs box30328_16_gram190_run0 0 0 0 5 (149210258988269) true = box30328_16_gram190_right := by decide +kernel

private def box30328_16_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram190_left.bind (run row30328Orientation.signs 32 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_16_gram191_run0 : Option (Grid 12) := box30328_16_gram191_run0Rows.map Grid.ofRows
private theorem box30328_16_gram191_run0_eq : (box30328_16_gram190_left.bind (run row30328Orientation.signs 32 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150)) = box30328_16_gram191_run0 := by decide +kernel

private def box30328_16_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram191_run0.bind (run row30328Orientation.signs 32 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b5))).map Grid.toRows)
private def box30328_16_gram191_run32 : Option (Grid 12) := box30328_16_gram191_run32Rows.map Grid.ofRows
private theorem box30328_16_gram191_run32_eq : (box30328_16_gram191_run0.bind (run row30328Orientation.signs 32 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b5)) = box30328_16_gram191_run32 := by decide +kernel

private def box30328_16_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram191_run32.bind (run row30328Orientation.signs 32 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b0))).map Grid.toRows)
private def box30328_16_gram191_run64 : Option (Grid 12) := box30328_16_gram191_run64Rows.map Grid.ofRows
private theorem box30328_16_gram191_run64_eq : (box30328_16_gram191_run32.bind (run row30328Orientation.signs 32 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b0)) = box30328_16_gram191_run64 := by decide +kernel

private def box30328_16_gram191_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram191_run64.bind (run row30328Orientation.signs 4 0x60b880b660856583))).map Grid.toRows)
private def box30328_16_gram191_run96 : Option (Grid 12) := box30328_16_gram191_run96Rows.map Grid.ofRows
private theorem box30328_16_gram191_run96_eq : (box30328_16_gram191_run64.bind (run row30328Orientation.signs 4 0x60b880b660856583)) = box30328_16_gram191_run96 := by decide +kernel

private theorem box30328_16_gram191_run : box30328_16_gram190_left.bind (run row30328Orientation.signs 100 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150) = box30328_16_gram191_run96 :=
  run_from_eq row30328Orientation.signs 32 68 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150 box30328_16_gram191_run0_eq (run_from_eq row30328Orientation.signs 32 36 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b5 box30328_16_gram191_run32_eq (run_from_eq row30328Orientation.signs 32 4 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b0 box30328_16_gram191_run64_eq (box30328_16_gram191_run96_eq)))

def box30328_16_gram191 : Tree 12 := .close 100 0x60b880b660856583807386536572876286a072a080a3a853a2538253a372a0726072657171b072a0a8b782b6b1a5a1758673827380738753a253a672a37263726172a072b07171b072a05310321053b7a2b5b1a5b275a175a072b07171b0b3a072a0317072b5b1a571a5a175a3723172a072b052b271b071a051a1b071b072a032a0b0a772b5a0b571a5a372a172b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a0512150
private theorem box30328_16_gram191_checked : box30328_16_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram190_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram191_run (by decide +kernel)

private def box30328_16_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram190_right.bind (run row30328Orientation.signs 32 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b072a032a072b5a0b571a5b0a5b052b271a051a1b071b072a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_16_gram192_run0 : Option (Grid 12) := box30328_16_gram192_run0Rows.map Grid.ofRows
private theorem box30328_16_gram192_run0_eq : (box30328_16_gram190_right.bind (run row30328Orientation.signs 32 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b072a032a072b5a0b571a5b0a5b052b271a051a1b071b072a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_16_gram192_run0 := by decide +kernel

private def box30328_16_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram192_run0.bind (run row30328Orientation.signs 32 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b0))).map Grid.toRows)
private def box30328_16_gram192_run32 : Option (Grid 12) := box30328_16_gram192_run32Rows.map Grid.ofRows
private theorem box30328_16_gram192_run32_eq : (box30328_16_gram192_run0.bind (run row30328Orientation.signs 32 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b0)) = box30328_16_gram192_run32 := by decide +kernel

private def box30328_16_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram192_run32.bind (run row30328Orientation.signs 28 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672))).map Grid.toRows)
private def box30328_16_gram192_run64 : Option (Grid 12) := box30328_16_gram192_run64Rows.map Grid.ofRows
private theorem box30328_16_gram192_run64_eq : (box30328_16_gram192_run32.bind (run row30328Orientation.signs 28 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672)) = box30328_16_gram192_run64 := by decide +kernel

private theorem box30328_16_gram192_run : box30328_16_gram190_right.bind (run row30328Orientation.signs 92 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b072a032a072b5a0b571a5b0a5b052b271a051a1b071b072a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_16_gram192_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b072a032a072b5a0b571a5b0a5b052b271a051a1b071b072a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_16_gram192_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b0 box30328_16_gram192_run32_eq (box30328_16_gram192_run64_eq))

def box30328_16_gram192 : Tree 12 := .close 92 0x8276768572856583726386538253538287328532653263b882b686728732873082b686736372805263b882b6825386a0b3a082a3a853a672a37272a0a8b7a2b5827380738753a072b271a05171b072a053103210a172a0726072b052b271b071a05171b072a03170a1723172a072b052b271a051a1b071b072a032a072b5a0b571a5b0a5b052b271a051a1b071b072a0a370712072b5a0b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_16_gram192_checked : box30328_16_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram190_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram192_run (by decide +kernel)

def box30328_16_gram190 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (149210258988269) box30328_16_gram191 box30328_16_gram192
private theorem box30328_16_gram190_checked : box30328_16_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram189_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram190_run box30328_16_gram190_left_eq box30328_16_gram190_right_eq box30328_16_gram191_checked box30328_16_gram192_checked

private def box30328_16_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram189_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75))).map Grid.toRows)
private def box30328_16_gram193_run0 : Option (Grid 12) := box30328_16_gram193_run0Rows.map Grid.ofRows
private theorem box30328_16_gram193_run0_eq : (box30328_16_gram189_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75)) = box30328_16_gram193_run0 := by decide +kernel

private theorem box30328_16_gram193_run : box30328_16_gram189_right.bind (run row30328Orientation.signs 4 0x71a5b3a7a1b5ba75) = box30328_16_gram193_run0 :=
  box30328_16_gram193_run0_eq

private def box30328_16_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram193_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram193_left : Option (Grid 12) := box30328_16_gram193_leftRows.map Grid.ofRows
private theorem box30328_16_gram193_left_eq : splitChild? row30328Orientation.signs box30328_16_gram193_run0 0 0 0 5 (149210258988269) false = box30328_16_gram193_left := by decide +kernel

private def box30328_16_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram193_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram193_right : Option (Grid 12) := box30328_16_gram193_rightRows.map Grid.ofRows
private theorem box30328_16_gram193_right_eq : splitChild? row30328Orientation.signs box30328_16_gram193_run0 0 0 0 5 (149210258988269) true = box30328_16_gram193_right := by decide +kernel

private def box30328_16_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram193_left.bind (run row30328Orientation.signs 3 0x72a0a0b52150))).map Grid.toRows)
private def box30328_16_gram194_run0 : Option (Grid 12) := box30328_16_gram194_run0Rows.map Grid.ofRows
private theorem box30328_16_gram194_run0_eq : (box30328_16_gram193_left.bind (run row30328Orientation.signs 3 0x72a0a0b52150)) = box30328_16_gram194_run0 := by decide +kernel

private theorem box30328_16_gram194_run : box30328_16_gram193_left.bind (run row30328Orientation.signs 3 0x72a0a0b52150) = box30328_16_gram194_run0 :=
  box30328_16_gram194_run0_eq

private def box30328_16_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram194_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram194_left : Option (Grid 12) := box30328_16_gram194_leftRows.map Grid.ofRows
private theorem box30328_16_gram194_left_eq : splitChild? row30328Orientation.signs box30328_16_gram194_run0 0 0 0 7 (103035995500932) false = box30328_16_gram194_left := by decide +kernel

private def box30328_16_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram194_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram194_right : Option (Grid 12) := box30328_16_gram194_rightRows.map Grid.ofRows
private theorem box30328_16_gram194_right_eq : splitChild? row30328Orientation.signs box30328_16_gram194_run0 0 0 0 7 (103035995500932) true = box30328_16_gram194_right := by decide +kernel

private def box30328_16_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram194_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17271207210))).map Grid.toRows)
private def box30328_16_gram195_run0 : Option (Grid 12) := box30328_16_gram195_run0Rows.map Grid.ofRows
private theorem box30328_16_gram195_run0_eq : (box30328_16_gram194_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17271207210)) = box30328_16_gram195_run0 := by decide +kernel

private theorem box30328_16_gram195_run : box30328_16_gram194_left.bind (run row30328Orientation.signs 7 0x52707250721071a5a17271207210) = box30328_16_gram195_run0 :=
  box30328_16_gram195_run0_eq

def box30328_16_gram195 : Tree 12 := .close 7 0x52707250721071a5a17271207210
private theorem box30328_16_gram195_checked : box30328_16_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram195_run (by decide +kernel)

private def box30328_16_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram194_right.bind (run row30328Orientation.signs 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230))).map Grid.toRows)
private def box30328_16_gram196_run0 : Option (Grid 12) := box30328_16_gram196_run0Rows.map Grid.ofRows
private theorem box30328_16_gram196_run0_eq : (box30328_16_gram194_right.bind (run row30328Orientation.signs 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230)) = box30328_16_gram196_run0 := by decide +kernel

private theorem box30328_16_gram196_run : box30328_16_gram194_right.bind (run row30328Orientation.signs 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230) = box30328_16_gram196_run0 :=
  box30328_16_gram196_run0_eq

def box30328_16_gram196 : Tree 12 := .close 12 0x51707150712072b571a5a17272a07120b210b0a7a0737230
private theorem box30328_16_gram196_checked : box30328_16_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram194_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram196_run (by decide +kernel)

def box30328_16_gram194 : Tree 12 := .split 3 0x72a0a0b52150 0 7 (103035995500932) box30328_16_gram195 box30328_16_gram196
private theorem box30328_16_gram194_checked : box30328_16_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram193_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram194_run box30328_16_gram194_left_eq box30328_16_gram194_right_eq box30328_16_gram195_checked box30328_16_gram196_checked

private def box30328_16_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram193_right.bind (run row30328Orientation.signs 3 0xb052b2512150))).map Grid.toRows)
private def box30328_16_gram197_run0 : Option (Grid 12) := box30328_16_gram197_run0Rows.map Grid.ofRows
private theorem box30328_16_gram197_run0_eq : (box30328_16_gram193_right.bind (run row30328Orientation.signs 3 0xb052b2512150)) = box30328_16_gram197_run0 := by decide +kernel

private theorem box30328_16_gram197_run : box30328_16_gram193_right.bind (run row30328Orientation.signs 3 0xb052b2512150) = box30328_16_gram197_run0 :=
  box30328_16_gram197_run0_eq

private def box30328_16_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram197_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram197_left : Option (Grid 12) := box30328_16_gram197_leftRows.map Grid.ofRows
private theorem box30328_16_gram197_left_eq : splitChild? row30328Orientation.signs box30328_16_gram197_run0 0 0 0 7 (103035995500932) false = box30328_16_gram197_left := by decide +kernel

private def box30328_16_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram197_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram197_right : Option (Grid 12) := box30328_16_gram197_rightRows.map Grid.ofRows
private theorem box30328_16_gram197_right_eq : splitChild? row30328Orientation.signs box30328_16_gram197_run0 0 0 0 7 (103035995500932) true = box30328_16_gram197_right := by decide +kernel

private def box30328_16_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram197_left.bind (run row30328Orientation.signs 15 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a77120))).map Grid.toRows)
private def box30328_16_gram198_run0 : Option (Grid 12) := box30328_16_gram198_run0Rows.map Grid.ofRows
private theorem box30328_16_gram198_run0_eq : (box30328_16_gram197_left.bind (run row30328Orientation.signs 15 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a77120)) = box30328_16_gram198_run0 := by decide +kernel

private theorem box30328_16_gram198_run : box30328_16_gram197_left.bind (run row30328Orientation.signs 15 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a77120) = box30328_16_gram198_run0 :=
  box30328_16_gram198_run0_eq

def box30328_16_gram198 : Tree 12 := .close 15 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051b210a1b7b0a77120
private theorem box30328_16_gram198_checked : box30328_16_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram197_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram198_run (by decide +kernel)

private def box30328_16_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram197_right.bind (run row30328Orientation.signs 32 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572b3a072a0a37031707120a0b7b0a7a2b572b571a5b275a1753172b052b271a051a1b071b072a03270a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230))).map Grid.toRows)
private def box30328_16_gram199_run0 : Option (Grid 12) := box30328_16_gram199_run0Rows.map Grid.ofRows
private theorem box30328_16_gram199_run0_eq : (box30328_16_gram197_right.bind (run row30328Orientation.signs 32 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572b3a072a0a37031707120a0b7b0a7a2b572b571a5b275a1753172b052b271a051a1b071b072a03270a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230)) = box30328_16_gram199_run0 := by decide +kernel

private def box30328_16_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram199_run0.bind (run row30328Orientation.signs 16 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572))).map Grid.toRows)
private def box30328_16_gram199_run32 : Option (Grid 12) := box30328_16_gram199_run32Rows.map Grid.ofRows
private theorem box30328_16_gram199_run32_eq : (box30328_16_gram199_run0.bind (run row30328Orientation.signs 16 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572)) = box30328_16_gram199_run32 := by decide +kernel

private theorem box30328_16_gram199_run : box30328_16_gram197_right.bind (run row30328Orientation.signs 48 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572b3a072a0a37031707120a0b7b0a7a2b572b571a5b275a1753172b052b271a051a1b071b072a03270a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230) = box30328_16_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572b3a072a0a37031707120a0b7b0a7a2b572b571a5b275a1753172b052b271a051a1b071b072a03270a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230 box30328_16_gram199_run0_eq (box30328_16_gram199_run32_eq)

def box30328_16_gram199 : Tree 12 := .close 48 0x2065658360738653637260727632653272a05310321063b8a2b58675b2756572b3a072a0a37031707120a0b7b0a7a2b572b571a5b275a1753172b052b271a051a1b071b072a03270a0b772b571a5a172b05272a07120b210b0a7a0b5a0737230
private theorem box30328_16_gram199_checked : box30328_16_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram199_run (by decide +kernel)

def box30328_16_gram197 : Tree 12 := .split 3 0xb052b2512150 0 7 (103035995500932) box30328_16_gram198 box30328_16_gram199
private theorem box30328_16_gram197_checked : box30328_16_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram197_run box30328_16_gram197_left_eq box30328_16_gram197_right_eq box30328_16_gram198_checked box30328_16_gram199_checked

def box30328_16_gram193 : Tree 12 := .split 4 0x71a5b3a7a1b5ba75 0 5 (149210258988269) box30328_16_gram194 box30328_16_gram197
private theorem box30328_16_gram193_checked : box30328_16_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram189_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram193_run box30328_16_gram193_left_eq box30328_16_gram193_right_eq box30328_16_gram194_checked box30328_16_gram197_checked

def box30328_16_gram189 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram190 box30328_16_gram193
private theorem box30328_16_gram189_checked : box30328_16_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram189_run box30328_16_gram189_left_eq box30328_16_gram189_right_eq box30328_16_gram190_checked box30328_16_gram193_checked

def box30328_16_gram183 : Tree 12 := .split 2 0xa0737230 0 5 (137666693116435) box30328_16_gram184 box30328_16_gram189
private theorem box30328_16_gram183_checked : box30328_16_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram175_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram183_run box30328_16_gram183_left_eq box30328_16_gram183_right_eq box30328_16_gram184_checked box30328_16_gram189_checked

def box30328_16_gram175 : Tree 12 := .split 2 0xa1b5ba75 0 7 (91492429629098) box30328_16_gram176 box30328_16_gram183
theorem box30328_16_gram175_checked : box30328_16_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram119_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram175_run box30328_16_gram175_left_eq box30328_16_gram175_right_eq box30328_16_gram176_checked box30328_16_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
