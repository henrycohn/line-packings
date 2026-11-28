module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12898_4_start : Option (Grid 12) := box12898_4_startRows.map Grid.ofRows
private theorem box12898_4_start_eq : (some (angleStart row12898Pattern row12898Cuts (205265626766245, 205635062673177))) = box12898_4_start := by decide +kernel

private def box12898_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_start.bind (run row12898Orientation.signs 7 0x603232602130b295a94260323260))).map Grid.toRows)
private def box12898_4_gram0_run0 : Option (Grid 12) := box12898_4_gram0_run0Rows.map Grid.ofRows
private theorem box12898_4_gram0_run0_eq : (box12898_4_start.bind (run row12898Orientation.signs 7 0x603232602130b295a94260323260)) = box12898_4_gram0_run0 := by decide +kernel

private theorem box12898_4_gram0_run : box12898_4_start.bind (run row12898Orientation.signs 7 0x603232602130b295a94260323260) = box12898_4_gram0_run0 :=
  box12898_4_gram0_run0_eq

private def box12898_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram0_run0 0 0 6 7 (111770001300543) false).map Grid.toRows)
private def box12898_4_gram0_left : Option (Grid 12) := box12898_4_gram0_leftRows.map Grid.ofRows
private theorem box12898_4_gram0_left_eq : splitChild? row12898Orientation.signs box12898_4_gram0_run0 0 0 6 7 (111770001300543) false = box12898_4_gram0_left := by decide +kernel

private def box12898_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram0_run0 0 0 6 7 (111770001300543) true).map Grid.toRows)
private def box12898_4_gram0_right : Option (Grid 12) := box12898_4_gram0_rightRows.map Grid.ofRows
private theorem box12898_4_gram0_right_eq : splitChild? row12898Orientation.signs box12898_4_gram0_run0 0 0 6 7 (111770001300543) true = box12898_4_gram0_right := by decide +kernel

private theorem box12898_4_gram1_run : box12898_4_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_4_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_4_gram0_left

private def box12898_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram0_left 0 0 7 8 (124565922722060) false).map Grid.toRows)
private def box12898_4_gram1_left : Option (Grid 12) := box12898_4_gram1_leftRows.map Grid.ofRows
private theorem box12898_4_gram1_left_eq : splitChild? row12898Orientation.signs box12898_4_gram0_left 0 0 7 8 (124565922722060) false = box12898_4_gram1_left := by decide +kernel

private def box12898_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram0_left 0 0 7 8 (124565922722060) true).map Grid.toRows)
private def box12898_4_gram1_right : Option (Grid 12) := box12898_4_gram1_rightRows.map Grid.ofRows
private theorem box12898_4_gram1_right_eq : splitChild? row12898Orientation.signs box12898_4_gram0_left 0 0 7 8 (124565922722060) true = box12898_4_gram1_right := by decide +kernel

private def box12898_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173))).map Grid.toRows)
private def box12898_4_gram2_run0 : Option (Grid 12) := box12898_4_gram2_run0Rows.map Grid.ofRows
private theorem box12898_4_gram2_run0_eq : (box12898_4_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173)) = box12898_4_gram2_run0 := by decide +kernel

private theorem box12898_4_gram2_run : box12898_4_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173) = box12898_4_gram2_run0 :=
  box12898_4_gram2_run0_eq

private def box12898_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram2_run0 0 0 6 7 (64837470614226) false).map Grid.toRows)
private def box12898_4_gram2_left : Option (Grid 12) := box12898_4_gram2_leftRows.map Grid.ofRows
private theorem box12898_4_gram2_left_eq : splitChild? row12898Orientation.signs box12898_4_gram2_run0 0 0 6 7 (64837470614226) false = box12898_4_gram2_left := by decide +kernel

private def box12898_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram2_run0 0 0 6 7 (64837470614226) true).map Grid.toRows)
private def box12898_4_gram2_right : Option (Grid 12) := box12898_4_gram2_rightRows.map Grid.ofRows
private theorem box12898_4_gram2_right_eq : splitChild? row12898Orientation.signs box12898_4_gram2_run0 0 0 6 7 (64837470614226) true = box12898_4_gram2_right := by decide +kernel

private theorem box12898_4_gram3_run : box12898_4_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_4_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_4_gram2_left

private def box12898_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram2_left 0 0 7 8 (86742634716684) false).map Grid.toRows)
private def box12898_4_gram3_left : Option (Grid 12) := box12898_4_gram3_leftRows.map Grid.ofRows
private theorem box12898_4_gram3_left_eq : splitChild? row12898Orientation.signs box12898_4_gram2_left 0 0 7 8 (86742634716684) false = box12898_4_gram3_left := by decide +kernel

private def box12898_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram2_left 0 0 7 8 (86742634716684) true).map Grid.toRows)
private def box12898_4_gram3_right : Option (Grid 12) := box12898_4_gram3_rightRows.map Grid.ofRows
private theorem box12898_4_gram3_right_eq : splitChild? row12898Orientation.signs box12898_4_gram2_left 0 0 7 8 (86742634716684) true = box12898_4_gram3_right := by decide +kernel

private def box12898_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram3_left.bind (run row12898Orientation.signs 3 0x71a881a7a187))).map Grid.toRows)
private def box12898_4_gram4_run0 : Option (Grid 12) := box12898_4_gram4_run0Rows.map Grid.ofRows
private theorem box12898_4_gram4_run0_eq : (box12898_4_gram3_left.bind (run row12898Orientation.signs 3 0x71a881a7a187)) = box12898_4_gram4_run0 := by decide +kernel

private theorem box12898_4_gram4_run : box12898_4_gram3_left.bind (run row12898Orientation.signs 3 0x71a881a7a187) = box12898_4_gram4_run0 :=
  box12898_4_gram4_run0_eq

def box12898_4_gram4 : Tree 12 := .close 3 0x71a881a7a187
private theorem box12898_4_gram4_checked : box12898_4_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram4_run (by decide +kernel)

private def box12898_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram3_right.bind (run row12898Orientation.signs 2 0xb183b387))).map Grid.toRows)
private def box12898_4_gram5_run0 : Option (Grid 12) := box12898_4_gram5_run0Rows.map Grid.ofRows
private theorem box12898_4_gram5_run0_eq : (box12898_4_gram3_right.bind (run row12898Orientation.signs 2 0xb183b387)) = box12898_4_gram5_run0 := by decide +kernel

private theorem box12898_4_gram5_run : box12898_4_gram3_right.bind (run row12898Orientation.signs 2 0xb183b387) = box12898_4_gram5_run0 :=
  box12898_4_gram5_run0_eq

private def box12898_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram5_run0 0 0 6 7 (41371205271068) false).map Grid.toRows)
private def box12898_4_gram5_left : Option (Grid 12) := box12898_4_gram5_leftRows.map Grid.ofRows
private theorem box12898_4_gram5_left_eq : splitChild? row12898Orientation.signs box12898_4_gram5_run0 0 0 6 7 (41371205271068) false = box12898_4_gram5_left := by decide +kernel

private def box12898_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram5_run0 0 0 6 7 (41371205271068) true).map Grid.toRows)
private def box12898_4_gram5_right : Option (Grid 12) := box12898_4_gram5_rightRows.map Grid.ofRows
private theorem box12898_4_gram5_right_eq : splitChild? row12898Orientation.signs box12898_4_gram5_run0 0 0 6 7 (41371205271068) true = box12898_4_gram5_right := by decide +kernel

private def box12898_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram5_left.bind (run row12898Orientation.signs 2 0x97a6b673))).map Grid.toRows)
private def box12898_4_gram6_run0 : Option (Grid 12) := box12898_4_gram6_run0Rows.map Grid.ofRows
private theorem box12898_4_gram6_run0_eq : (box12898_4_gram5_left.bind (run row12898Orientation.signs 2 0x97a6b673)) = box12898_4_gram6_run0 := by decide +kernel

private theorem box12898_4_gram6_run : box12898_4_gram5_left.bind (run row12898Orientation.signs 2 0x97a6b673) = box12898_4_gram6_run0 :=
  box12898_4_gram6_run0_eq

private def box12898_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram6_run0 0 0 7 8 (105654278719372) false).map Grid.toRows)
private def box12898_4_gram6_left : Option (Grid 12) := box12898_4_gram6_leftRows.map Grid.ofRows
private theorem box12898_4_gram6_left_eq : splitChild? row12898Orientation.signs box12898_4_gram6_run0 0 0 7 8 (105654278719372) false = box12898_4_gram6_left := by decide +kernel

private def box12898_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram6_run0 0 0 7 8 (105654278719372) true).map Grid.toRows)
private def box12898_4_gram6_right : Option (Grid 12) := box12898_4_gram6_rightRows.map Grid.ofRows
private theorem box12898_4_gram6_right_eq : splitChild? row12898Orientation.signs box12898_4_gram6_run0 0 0 7 8 (105654278719372) true = box12898_4_gram6_right := by decide +kernel

private def box12898_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram6_left.bind (run row12898Orientation.signs 16 0x312021b932767295b18372633260723075b981a7b38763876087978697837083))).map Grid.toRows)
private def box12898_4_gram7_run0 : Option (Grid 12) := box12898_4_gram7_run0Rows.map Grid.ofRows
private theorem box12898_4_gram7_run0_eq : (box12898_4_gram6_left.bind (run row12898Orientation.signs 16 0x312021b932767295b18372633260723075b981a7b38763876087978697837083)) = box12898_4_gram7_run0 := by decide +kernel

private theorem box12898_4_gram7_run : box12898_4_gram6_left.bind (run row12898Orientation.signs 16 0x312021b932767295b18372633260723075b981a7b38763876087978697837083) = box12898_4_gram7_run0 :=
  box12898_4_gram7_run0_eq

def box12898_4_gram7 : Tree 12 := .close 16 0x312021b932767295b18372633260723075b981a7b38763876087978697837083
private theorem box12898_4_gram7_checked : box12898_4_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram7_run (by decide +kernel)

private def box12898_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram6_right.bind (run row12898Orientation.signs 32 0x763272a1a2413241432121306320321072b932b921b9608743a6a37693767295b18380737263b1638163706391b2603242a172306130213075b932b963b893b7b687b38797869783))).map Grid.toRows)
private def box12898_4_gram8_run0 : Option (Grid 12) := box12898_4_gram8_run0Rows.map Grid.ofRows
private theorem box12898_4_gram8_run0_eq : (box12898_4_gram6_right.bind (run row12898Orientation.signs 32 0x763272a1a2413241432121306320321072b932b921b9608743a6a37693767295b18380737263b1638163706391b2603242a172306130213075b932b963b893b7b687b38797869783)) = box12898_4_gram8_run0 := by decide +kernel

private def box12898_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram8_run0.bind (run row12898Orientation.signs 4 0x763272a1a2413241))).map Grid.toRows)
private def box12898_4_gram8_run32 : Option (Grid 12) := box12898_4_gram8_run32Rows.map Grid.ofRows
private theorem box12898_4_gram8_run32_eq : (box12898_4_gram8_run0.bind (run row12898Orientation.signs 4 0x763272a1a2413241)) = box12898_4_gram8_run32 := by decide +kernel

private theorem box12898_4_gram8_run : box12898_4_gram6_right.bind (run row12898Orientation.signs 36 0x763272a1a2413241432121306320321072b932b921b9608743a6a37693767295b18380737263b1638163706391b2603242a172306130213075b932b963b893b7b687b38797869783) = box12898_4_gram8_run32 :=
  run_from_eq row12898Orientation.signs 32 4 0x763272a1a2413241432121306320321072b932b921b9608743a6a37693767295b18380737263b1638163706391b2603242a172306130213075b932b963b893b7b687b38797869783 box12898_4_gram8_run0_eq (box12898_4_gram8_run32_eq)

def box12898_4_gram8 : Tree 12 := .close 36 0x763272a1a2413241432121306320321072b932b921b9608743a6a37693767295b18380737263b1638163706391b2603242a172306130213075b932b963b893b7b687b38797869783
private theorem box12898_4_gram8_checked : box12898_4_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram8_run (by decide +kernel)

def box12898_4_gram6 : Tree 12 := .split 2 0x97a6b673 7 8 (105654278719372) box12898_4_gram7 box12898_4_gram8
private theorem box12898_4_gram6_checked : box12898_4_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram6_run box12898_4_gram6_left_eq box12898_4_gram6_right_eq box12898_4_gram7_checked box12898_4_gram8_checked

private def box12898_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram5_right.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_4_gram9_run0 : Option (Grid 12) := box12898_4_gram9_run0Rows.map Grid.ofRows
private theorem box12898_4_gram9_run0_eq : (box12898_4_gram5_right.bind (run row12898Orientation.signs 1 0xa376)) = box12898_4_gram9_run0 := by decide +kernel

private theorem box12898_4_gram9_run : box12898_4_gram5_right.bind (run row12898Orientation.signs 1 0xa376) = box12898_4_gram9_run0 :=
  box12898_4_gram9_run0_eq

private def box12898_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram9_run0 0 0 7 8 (105654278719372) false).map Grid.toRows)
private def box12898_4_gram9_left : Option (Grid 12) := box12898_4_gram9_leftRows.map Grid.ofRows
private theorem box12898_4_gram9_left_eq : splitChild? row12898Orientation.signs box12898_4_gram9_run0 0 0 7 8 (105654278719372) false = box12898_4_gram9_left := by decide +kernel

private def box12898_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram9_run0 0 0 7 8 (105654278719372) true).map Grid.toRows)
private def box12898_4_gram9_right : Option (Grid 12) := box12898_4_gram9_rightRows.map Grid.ofRows
private theorem box12898_4_gram9_right_eq : splitChild? row12898Orientation.signs box12898_4_gram9_run0 0 0 7 8 (105654278719372) true = box12898_4_gram9_right := by decide +kernel

private def box12898_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram9_left.bind (run row12898Orientation.signs 4 0xa83181a7a387a876))).map Grid.toRows)
private def box12898_4_gram10_run0 : Option (Grid 12) := box12898_4_gram10_run0Rows.map Grid.ofRows
private theorem box12898_4_gram10_run0_eq : (box12898_4_gram9_left.bind (run row12898Orientation.signs 4 0xa83181a7a387a876)) = box12898_4_gram10_run0 := by decide +kernel

private theorem box12898_4_gram10_run : box12898_4_gram9_left.bind (run row12898Orientation.signs 4 0xa83181a7a387a876) = box12898_4_gram10_run0 :=
  box12898_4_gram10_run0_eq

def box12898_4_gram10 : Tree 12 := .close 4 0xa83181a7a387a876
private theorem box12898_4_gram10_checked : box12898_4_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram10_run (by decide +kernel)

private def box12898_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram9_right.bind (run row12898Orientation.signs 26 0x6321213061203210619881a72176726360312130321072b921b971a861a86198b187a18781a39783b183726391b2b387a38797a6))).map Grid.toRows)
private def box12898_4_gram11_run0 : Option (Grid 12) := box12898_4_gram11_run0Rows.map Grid.ofRows
private theorem box12898_4_gram11_run0_eq : (box12898_4_gram9_right.bind (run row12898Orientation.signs 26 0x6321213061203210619881a72176726360312130321072b921b971a861a86198b187a18781a39783b183726391b2b387a38797a6)) = box12898_4_gram11_run0 := by decide +kernel

private theorem box12898_4_gram11_run : box12898_4_gram9_right.bind (run row12898Orientation.signs 26 0x6321213061203210619881a72176726360312130321072b921b971a861a86198b187a18781a39783b183726391b2b387a38797a6) = box12898_4_gram11_run0 :=
  box12898_4_gram11_run0_eq

def box12898_4_gram11 : Tree 12 := .close 26 0x6321213061203210619881a72176726360312130321072b921b971a861a86198b187a18781a39783b183726391b2b387a38797a6
private theorem box12898_4_gram11_checked : box12898_4_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram11_run (by decide +kernel)

def box12898_4_gram9 : Tree 12 := .split 1 0xa376 7 8 (105654278719372) box12898_4_gram10 box12898_4_gram11
private theorem box12898_4_gram9_checked : box12898_4_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram9_run box12898_4_gram9_left_eq box12898_4_gram9_right_eq box12898_4_gram10_checked box12898_4_gram11_checked

def box12898_4_gram5 : Tree 12 := .split 2 0xb183b387 6 7 (41371205271068) box12898_4_gram6 box12898_4_gram9
private theorem box12898_4_gram5_checked : box12898_4_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram5_run box12898_4_gram5_left_eq box12898_4_gram5_right_eq box12898_4_gram6_checked box12898_4_gram9_checked

def box12898_4_gram3 : Tree 12 := .split 0 0x0 7 8 (86742634716684) box12898_4_gram4 box12898_4_gram5
private theorem box12898_4_gram3_checked : box12898_4_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram3_run box12898_4_gram3_left_eq box12898_4_gram3_right_eq box12898_4_gram4_checked box12898_4_gram5_checked

private def box12898_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram2_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_4_gram12_run0 : Option (Grid 12) := box12898_4_gram12_run0Rows.map Grid.ofRows
private theorem box12898_4_gram12_run0_eq : (box12898_4_gram2_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_4_gram12_run0 := by decide +kernel

private theorem box12898_4_gram12_run : box12898_4_gram2_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_4_gram12_run0 :=
  box12898_4_gram12_run0_eq

private def box12898_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram12_run0 0 0 7 8 (86742634716684) false).map Grid.toRows)
private def box12898_4_gram12_left : Option (Grid 12) := box12898_4_gram12_leftRows.map Grid.ofRows
private theorem box12898_4_gram12_left_eq : splitChild? row12898Orientation.signs box12898_4_gram12_run0 0 0 7 8 (86742634716684) false = box12898_4_gram12_left := by decide +kernel

private def box12898_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram12_run0 0 0 7 8 (86742634716684) true).map Grid.toRows)
private def box12898_4_gram12_right : Option (Grid 12) := box12898_4_gram12_rightRows.map Grid.ofRows
private theorem box12898_4_gram12_right_eq : splitChild? row12898Orientation.signs box12898_4_gram12_run0 0 0 7 8 (86742634716684) true = box12898_4_gram12_right := by decide +kernel

private def box12898_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram12_left.bind (run row12898Orientation.signs 3 0x71a881a7a187))).map Grid.toRows)
private def box12898_4_gram13_run0 : Option (Grid 12) := box12898_4_gram13_run0Rows.map Grid.ofRows
private theorem box12898_4_gram13_run0_eq : (box12898_4_gram12_left.bind (run row12898Orientation.signs 3 0x71a881a7a187)) = box12898_4_gram13_run0 := by decide +kernel

private theorem box12898_4_gram13_run : box12898_4_gram12_left.bind (run row12898Orientation.signs 3 0x71a881a7a187) = box12898_4_gram13_run0 :=
  box12898_4_gram13_run0_eq

def box12898_4_gram13 : Tree 12 := .close 3 0x71a881a7a187
private theorem box12898_4_gram13_checked : box12898_4_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram13_run (by decide +kernel)

private def box12898_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram12_right.bind (run row12898Orientation.signs 1 0x9783))).map Grid.toRows)
private def box12898_4_gram14_run0 : Option (Grid 12) := box12898_4_gram14_run0Rows.map Grid.ofRows
private theorem box12898_4_gram14_run0_eq : (box12898_4_gram12_right.bind (run row12898Orientation.signs 1 0x9783)) = box12898_4_gram14_run0 := by decide +kernel

private theorem box12898_4_gram14_run : box12898_4_gram12_right.bind (run row12898Orientation.signs 1 0x9783) = box12898_4_gram14_run0 :=
  box12898_4_gram14_run0_eq

private def box12898_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram14_run0 0 0 6 7 (88303735957384) false).map Grid.toRows)
private def box12898_4_gram14_left : Option (Grid 12) := box12898_4_gram14_leftRows.map Grid.ofRows
private theorem box12898_4_gram14_left_eq : splitChild? row12898Orientation.signs box12898_4_gram14_run0 0 0 6 7 (88303735957384) false = box12898_4_gram14_left := by decide +kernel

private def box12898_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram14_run0 0 0 6 7 (88303735957384) true).map Grid.toRows)
private def box12898_4_gram14_right : Option (Grid 12) := box12898_4_gram14_rightRows.map Grid.ofRows
private theorem box12898_4_gram14_right_eq : splitChild? row12898Orientation.signs box12898_4_gram14_run0 0 0 6 7 (88303735957384) true = box12898_4_gram14_right := by decide +kernel

private def box12898_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram14_left.bind (run row12898Orientation.signs 17 0x6032326160312130612032102176603161a861a771a86198a18781a372b997a6a376))).map Grid.toRows)
private def box12898_4_gram15_run0 : Option (Grid 12) := box12898_4_gram15_run0Rows.map Grid.ofRows
private theorem box12898_4_gram15_run0_eq : (box12898_4_gram14_left.bind (run row12898Orientation.signs 17 0x6032326160312130612032102176603161a861a771a86198a18781a372b997a6a376)) = box12898_4_gram15_run0 := by decide +kernel

private theorem box12898_4_gram15_run : box12898_4_gram14_left.bind (run row12898Orientation.signs 17 0x6032326160312130612032102176603161a861a771a86198a18781a372b997a6a376) = box12898_4_gram15_run0 :=
  box12898_4_gram15_run0_eq

def box12898_4_gram15 : Tree 12 := .close 17 0x6032326160312130612032102176603161a861a771a86198a18781a372b997a6a376
private theorem box12898_4_gram15_checked : box12898_4_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram15_run (by decide +kernel)

private def box12898_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram14_right.bind (run row12898Orientation.signs 9 0x62102176603161a7619881a3a37661737263))).map Grid.toRows)
private def box12898_4_gram16_run0 : Option (Grid 12) := box12898_4_gram16_run0Rows.map Grid.ofRows
private theorem box12898_4_gram16_run0_eq : (box12898_4_gram14_right.bind (run row12898Orientation.signs 9 0x62102176603161a7619881a3a37661737263)) = box12898_4_gram16_run0 := by decide +kernel

private theorem box12898_4_gram16_run : box12898_4_gram14_right.bind (run row12898Orientation.signs 9 0x62102176603161a7619881a3a37661737263) = box12898_4_gram16_run0 :=
  box12898_4_gram16_run0_eq

def box12898_4_gram16 : Tree 12 := .close 9 0x62102176603161a7619881a3a37661737263
private theorem box12898_4_gram16_checked : box12898_4_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram16_run (by decide +kernel)

def box12898_4_gram14 : Tree 12 := .split 1 0x9783 6 7 (88303735957384) box12898_4_gram15 box12898_4_gram16
private theorem box12898_4_gram14_checked : box12898_4_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram14_run box12898_4_gram14_left_eq box12898_4_gram14_right_eq box12898_4_gram15_checked box12898_4_gram16_checked

def box12898_4_gram12 : Tree 12 := .split 1 0x7263 7 8 (86742634716684) box12898_4_gram13 box12898_4_gram14
private theorem box12898_4_gram12_checked : box12898_4_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram12_run box12898_4_gram12_left_eq box12898_4_gram12_right_eq box12898_4_gram13_checked box12898_4_gram14_checked

def box12898_4_gram2 : Tree 12 := .split 3 0x87a170838173 6 7 (64837470614226) box12898_4_gram3 box12898_4_gram12
private theorem box12898_4_gram2_checked : box12898_4_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram2_run box12898_4_gram2_left_eq box12898_4_gram2_right_eq box12898_4_gram3_checked box12898_4_gram12_checked

private theorem box12898_4_gram17_run : box12898_4_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_4_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_4_gram1_right

private def box12898_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram1_right 0 0 6 7 (64837470614226) false).map Grid.toRows)
private def box12898_4_gram17_left : Option (Grid 12) := box12898_4_gram17_leftRows.map Grid.ofRows
private theorem box12898_4_gram17_left_eq : splitChild? row12898Orientation.signs box12898_4_gram1_right 0 0 6 7 (64837470614226) false = box12898_4_gram17_left := by decide +kernel

private def box12898_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram1_right 0 0 6 7 (64837470614226) true).map Grid.toRows)
private def box12898_4_gram17_right : Option (Grid 12) := box12898_4_gram17_rightRows.map Grid.ofRows
private theorem box12898_4_gram17_right_eq : splitChild? row12898Orientation.signs box12898_4_gram1_right 0 0 6 7 (64837470614226) true = box12898_4_gram17_right := by decide +kernel

private theorem box12898_4_gram18_run : box12898_4_gram17_left.bind (run row12898Orientation.signs 0 0x0) = box12898_4_gram17_left :=
  run_from_zero row12898Orientation.signs 0 box12898_4_gram17_left

private def box12898_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram17_left 0 0 7 8 (165100492697618) false).map Grid.toRows)
private def box12898_4_gram18_left : Option (Grid 12) := box12898_4_gram18_leftRows.map Grid.ofRows
private theorem box12898_4_gram18_left_eq : splitChild? row12898Orientation.signs box12898_4_gram17_left 0 0 7 8 (165100492697618) false = box12898_4_gram18_left := by decide +kernel

private def box12898_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram17_left 0 0 7 8 (165100492697618) true).map Grid.toRows)
private def box12898_4_gram18_right : Option (Grid 12) := box12898_4_gram18_rightRows.map Grid.ofRows
private theorem box12898_4_gram18_right_eq : splitChild? row12898Orientation.signs box12898_4_gram17_left 0 0 7 8 (165100492697618) true = box12898_4_gram18_right := by decide +kernel

private def box12898_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram18_left.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_4_gram19_run0 : Option (Grid 12) := box12898_4_gram19_run0Rows.map Grid.ofRows
private theorem box12898_4_gram19_run0_eq : (box12898_4_gram18_left.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_4_gram19_run0 := by decide +kernel

private theorem box12898_4_gram19_run : box12898_4_gram18_left.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_4_gram19_run0 :=
  box12898_4_gram19_run0_eq

private def box12898_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram19_run0 0 0 6 7 (41371205271068) false).map Grid.toRows)
private def box12898_4_gram19_left : Option (Grid 12) := box12898_4_gram19_leftRows.map Grid.ofRows
private theorem box12898_4_gram19_left_eq : splitChild? row12898Orientation.signs box12898_4_gram19_run0 0 0 6 7 (41371205271068) false = box12898_4_gram19_left := by decide +kernel

private def box12898_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram19_run0 0 0 6 7 (41371205271068) true).map Grid.toRows)
private def box12898_4_gram19_right : Option (Grid 12) := box12898_4_gram19_rightRows.map Grid.ofRows
private theorem box12898_4_gram19_right_eq : splitChild? row12898Orientation.signs box12898_4_gram19_run0 0 0 6 7 (41371205271068) true = box12898_4_gram19_right := by decide +kernel

private theorem box12898_4_gram20_run : box12898_4_gram19_left.bind (run row12898Orientation.signs 0 0x0) = box12898_4_gram19_left :=
  run_from_zero row12898Orientation.signs 0 box12898_4_gram19_left

private def box12898_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram19_left 0 0 7 8 (144833207709839) false).map Grid.toRows)
private def box12898_4_gram20_left : Option (Grid 12) := box12898_4_gram20_leftRows.map Grid.ofRows
private theorem box12898_4_gram20_left_eq : splitChild? row12898Orientation.signs box12898_4_gram19_left 0 0 7 8 (144833207709839) false = box12898_4_gram20_left := by decide +kernel

private def box12898_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram19_left 0 0 7 8 (144833207709839) true).map Grid.toRows)
private def box12898_4_gram20_right : Option (Grid 12) := box12898_4_gram20_rightRows.map Grid.ofRows
private theorem box12898_4_gram20_right_eq : splitChild? row12898Orientation.signs box12898_4_gram19_left 0 0 7 8 (144833207709839) true = box12898_4_gram20_right := by decide +kernel

private def box12898_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram20_left.bind (run row12898Orientation.signs 26 0x928782967296927692b59783b2738273726393b297212130321021977263321072b972b5213075b932b993b893b7b38797869783))).map Grid.toRows)
private def box12898_4_gram21_run0 : Option (Grid 12) := box12898_4_gram21_run0Rows.map Grid.ofRows
private theorem box12898_4_gram21_run0_eq : (box12898_4_gram20_left.bind (run row12898Orientation.signs 26 0x928782967296927692b59783b2738273726393b297212130321021977263321072b972b5213075b932b993b893b7b38797869783)) = box12898_4_gram21_run0 := by decide +kernel

private theorem box12898_4_gram21_run : box12898_4_gram20_left.bind (run row12898Orientation.signs 26 0x928782967296927692b59783b2738273726393b297212130321021977263321072b972b5213075b932b993b893b7b38797869783) = box12898_4_gram21_run0 :=
  box12898_4_gram21_run0_eq

def box12898_4_gram21 : Tree 12 := .close 26 0x928782967296927692b59783b2738273726393b297212130321021977263321072b972b5213075b932b993b893b7b38797869783
private theorem box12898_4_gram21_checked : box12898_4_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram21_run (by decide +kernel)

private def box12898_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram20_right.bind (run row12898Orientation.signs 9 0x72b99376978372639376978393b2b3879786))).map Grid.toRows)
private def box12898_4_gram22_run0 : Option (Grid 12) := box12898_4_gram22_run0Rows.map Grid.ofRows
private theorem box12898_4_gram22_run0_eq : (box12898_4_gram20_right.bind (run row12898Orientation.signs 9 0x72b99376978372639376978393b2b3879786)) = box12898_4_gram22_run0 := by decide +kernel

private theorem box12898_4_gram22_run : box12898_4_gram20_right.bind (run row12898Orientation.signs 9 0x72b99376978372639376978393b2b3879786) = box12898_4_gram22_run0 :=
  box12898_4_gram22_run0_eq

private def box12898_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram22_run0 0 0 6 7 (29638072599489) false).map Grid.toRows)
private def box12898_4_gram22_left : Option (Grid 12) := box12898_4_gram22_leftRows.map Grid.ofRows
private theorem box12898_4_gram22_left_eq : splitChild? row12898Orientation.signs box12898_4_gram22_run0 0 0 6 7 (29638072599489) false = box12898_4_gram22_left := by decide +kernel

private def box12898_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram22_run0 0 0 6 7 (29638072599489) true).map Grid.toRows)
private def box12898_4_gram22_right : Option (Grid 12) := box12898_4_gram22_rightRows.map Grid.ofRows
private theorem box12898_4_gram22_right_eq : splitChild? row12898Orientation.signs box12898_4_gram22_run0 0 0 6 7 (29638072599489) true = box12898_4_gram22_right := by decide +kernel

private def box12898_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram22_left.bind (run row12898Orientation.signs 6 0x7263321072b9219772a69786))).map Grid.toRows)
private def box12898_4_gram23_run0 : Option (Grid 12) := box12898_4_gram23_run0Rows.map Grid.ofRows
private theorem box12898_4_gram23_run0_eq : (box12898_4_gram22_left.bind (run row12898Orientation.signs 6 0x7263321072b9219772a69786)) = box12898_4_gram23_run0 := by decide +kernel

private theorem box12898_4_gram23_run : box12898_4_gram22_left.bind (run row12898Orientation.signs 6 0x7263321072b9219772a69786) = box12898_4_gram23_run0 :=
  box12898_4_gram23_run0_eq

def box12898_4_gram23 : Tree 12 := .close 6 0x7263321072b9219772a69786
private theorem box12898_4_gram23_checked : box12898_4_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram23_run (by decide +kernel)

private def box12898_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram22_right.bind (run row12898Orientation.signs 9 0x3120219732767263321072b9219797869783))).map Grid.toRows)
private def box12898_4_gram24_run0 : Option (Grid 12) := box12898_4_gram24_run0Rows.map Grid.ofRows
private theorem box12898_4_gram24_run0_eq : (box12898_4_gram22_right.bind (run row12898Orientation.signs 9 0x3120219732767263321072b9219797869783)) = box12898_4_gram24_run0 := by decide +kernel

private theorem box12898_4_gram24_run : box12898_4_gram22_right.bind (run row12898Orientation.signs 9 0x3120219732767263321072b9219797869783) = box12898_4_gram24_run0 :=
  box12898_4_gram24_run0_eq

def box12898_4_gram24 : Tree 12 := .close 9 0x3120219732767263321072b9219797869783
private theorem box12898_4_gram24_checked : box12898_4_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram24_run (by decide +kernel)

def box12898_4_gram22 : Tree 12 := .split 9 0x72b99376978372639376978393b2b3879786 6 7 (29638072599489) box12898_4_gram23 box12898_4_gram24
private theorem box12898_4_gram22_checked : box12898_4_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram22_run box12898_4_gram22_left_eq box12898_4_gram22_right_eq box12898_4_gram23_checked box12898_4_gram24_checked

def box12898_4_gram20 : Tree 12 := .split 0 0x0 7 8 (144833207709839) box12898_4_gram21 box12898_4_gram22
private theorem box12898_4_gram20_checked : box12898_4_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram20_run box12898_4_gram20_left_eq box12898_4_gram20_right_eq box12898_4_gram21_checked box12898_4_gram22_checked

private def box12898_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram19_right.bind (run row12898Orientation.signs 2 0x97867263))).map Grid.toRows)
private def box12898_4_gram25_run0 : Option (Grid 12) := box12898_4_gram25_run0Rows.map Grid.ofRows
private theorem box12898_4_gram25_run0_eq : (box12898_4_gram19_right.bind (run row12898Orientation.signs 2 0x97867263)) = box12898_4_gram25_run0 := by decide +kernel

private theorem box12898_4_gram25_run : box12898_4_gram19_right.bind (run row12898Orientation.signs 2 0x97867263) = box12898_4_gram25_run0 :=
  box12898_4_gram25_run0_eq

private def box12898_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram25_run0 0 0 7 8 (144833207709839) false).map Grid.toRows)
private def box12898_4_gram25_left : Option (Grid 12) := box12898_4_gram25_leftRows.map Grid.ofRows
private theorem box12898_4_gram25_left_eq : splitChild? row12898Orientation.signs box12898_4_gram25_run0 0 0 7 8 (144833207709839) false = box12898_4_gram25_left := by decide +kernel

private def box12898_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram25_run0 0 0 7 8 (144833207709839) true).map Grid.toRows)
private def box12898_4_gram25_right : Option (Grid 12) := box12898_4_gram25_rightRows.map Grid.ofRows
private theorem box12898_4_gram25_right_eq : splitChild? row12898Orientation.signs box12898_4_gram25_run0 0 0 7 8 (144833207709839) true = box12898_4_gram25_right := by decide +kernel

private def box12898_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram25_left.bind (run row12898Orientation.signs 7 0x978391b293b8b387b187b1838173))).map Grid.toRows)
private def box12898_4_gram26_run0 : Option (Grid 12) := box12898_4_gram26_run0Rows.map Grid.ofRows
private theorem box12898_4_gram26_run0_eq : (box12898_4_gram25_left.bind (run row12898Orientation.signs 7 0x978391b293b8b387b187b1838173)) = box12898_4_gram26_run0 := by decide +kernel

private theorem box12898_4_gram26_run : box12898_4_gram25_left.bind (run row12898Orientation.signs 7 0x978391b293b8b387b187b1838173) = box12898_4_gram26_run0 :=
  box12898_4_gram26_run0_eq

private def box12898_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram26_run0 0 0 6 7 (53104337942647) false).map Grid.toRows)
private def box12898_4_gram26_left : Option (Grid 12) := box12898_4_gram26_leftRows.map Grid.ofRows
private theorem box12898_4_gram26_left_eq : splitChild? row12898Orientation.signs box12898_4_gram26_run0 0 0 6 7 (53104337942647) false = box12898_4_gram26_left := by decide +kernel

private def box12898_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram26_run0 0 0 6 7 (53104337942647) true).map Grid.toRows)
private def box12898_4_gram26_right : Option (Grid 12) := box12898_4_gram26_rightRows.map Grid.ofRows
private theorem box12898_4_gram26_right_eq : splitChild? row12898Orientation.signs box12898_4_gram26_run0 0 0 6 7 (53104337942647) true = box12898_4_gram26_right := by decide +kernel

private def box12898_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram26_left.bind (run row12898Orientation.signs 13 0x321021979276327672632130321072b921979786978372b99376))).map Grid.toRows)
private def box12898_4_gram27_run0 : Option (Grid 12) := box12898_4_gram27_run0Rows.map Grid.ofRows
private theorem box12898_4_gram27_run0_eq : (box12898_4_gram26_left.bind (run row12898Orientation.signs 13 0x321021979276327672632130321072b921979786978372b99376)) = box12898_4_gram27_run0 := by decide +kernel

private theorem box12898_4_gram27_run : box12898_4_gram26_left.bind (run row12898Orientation.signs 13 0x321021979276327672632130321072b921979786978372b99376) = box12898_4_gram27_run0 :=
  box12898_4_gram27_run0_eq

def box12898_4_gram27 : Tree 12 := .close 13 0x321021979276327672632130321072b921979786978372b99376
private theorem box12898_4_gram27_checked : box12898_4_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram27_run (by decide +kernel)

private def box12898_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram26_right.bind (run row12898Orientation.signs 22 0x1063617260727062726160312130612032102176726360313260613061a760737081619881a372b99786a376))).map Grid.toRows)
private def box12898_4_gram28_run0 : Option (Grid 12) := box12898_4_gram28_run0Rows.map Grid.ofRows
private theorem box12898_4_gram28_run0_eq : (box12898_4_gram26_right.bind (run row12898Orientation.signs 22 0x1063617260727062726160312130612032102176726360313260613061a760737081619881a372b99786a376)) = box12898_4_gram28_run0 := by decide +kernel

private theorem box12898_4_gram28_run : box12898_4_gram26_right.bind (run row12898Orientation.signs 22 0x1063617260727062726160312130612032102176726360313260613061a760737081619881a372b99786a376) = box12898_4_gram28_run0 :=
  box12898_4_gram28_run0_eq

def box12898_4_gram28 : Tree 12 := .close 22 0x1063617260727062726160312130612032102176726360313260613061a760737081619881a372b99786a376
private theorem box12898_4_gram28_checked : box12898_4_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram28_run (by decide +kernel)

def box12898_4_gram26 : Tree 12 := .split 7 0x978391b293b8b387b187b1838173 6 7 (53104337942647) box12898_4_gram27 box12898_4_gram28
private theorem box12898_4_gram26_checked : box12898_4_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram26_run box12898_4_gram26_left_eq box12898_4_gram26_right_eq box12898_4_gram27_checked box12898_4_gram28_checked

private def box12898_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram25_right.bind (run row12898Orientation.signs 4 0x978393b8b3879786))).map Grid.toRows)
private def box12898_4_gram29_run0 : Option (Grid 12) := box12898_4_gram29_run0Rows.map Grid.ofRows
private theorem box12898_4_gram29_run0_eq : (box12898_4_gram25_right.bind (run row12898Orientation.signs 4 0x978393b8b3879786)) = box12898_4_gram29_run0 := by decide +kernel

private theorem box12898_4_gram29_run : box12898_4_gram25_right.bind (run row12898Orientation.signs 4 0x978393b8b3879786) = box12898_4_gram29_run0 :=
  box12898_4_gram29_run0_eq

private def box12898_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram29_run0 0 0 6 7 (53104337942647) false).map Grid.toRows)
private def box12898_4_gram29_left : Option (Grid 12) := box12898_4_gram29_leftRows.map Grid.ofRows
private theorem box12898_4_gram29_left_eq : splitChild? row12898Orientation.signs box12898_4_gram29_run0 0 0 6 7 (53104337942647) false = box12898_4_gram29_left := by decide +kernel

private def box12898_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram29_run0 0 0 6 7 (53104337942647) true).map Grid.toRows)
private def box12898_4_gram29_right : Option (Grid 12) := box12898_4_gram29_rightRows.map Grid.ofRows
private theorem box12898_4_gram29_right_eq : splitChild? row12898Orientation.signs box12898_4_gram29_run0 0 0 6 7 (53104337942647) true = box12898_4_gram29_right := by decide +kernel

private def box12898_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram29_left.bind (run row12898Orientation.signs 15 0x219792769783726393b22130321021979783213072b932b9978693767263))).map Grid.toRows)
private def box12898_4_gram30_run0 : Option (Grid 12) := box12898_4_gram30_run0Rows.map Grid.ofRows
private theorem box12898_4_gram30_run0_eq : (box12898_4_gram29_left.bind (run row12898Orientation.signs 15 0x219792769783726393b22130321021979783213072b932b9978693767263)) = box12898_4_gram30_run0 := by decide +kernel

private theorem box12898_4_gram30_run : box12898_4_gram29_left.bind (run row12898Orientation.signs 15 0x219792769783726393b22130321021979783213072b932b9978693767263) = box12898_4_gram30_run0 :=
  box12898_4_gram30_run0_eq

def box12898_4_gram30 : Tree 12 := .close 15 0x219792769783726393b22130321021979783213072b932b9978693767263
private theorem box12898_4_gram30_checked : box12898_4_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram30_run (by decide +kernel)

private def box12898_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram29_right.bind (run row12898Orientation.signs 22 0x4192914242a1a23121303210219732b6a376729591759783b68372633260213075b932b963b893b7b6879786))).map Grid.toRows)
private def box12898_4_gram31_run0 : Option (Grid 12) := box12898_4_gram31_run0Rows.map Grid.ofRows
private theorem box12898_4_gram31_run0_eq : (box12898_4_gram29_right.bind (run row12898Orientation.signs 22 0x4192914242a1a23121303210219732b6a376729591759783b68372633260213075b932b963b893b7b6879786)) = box12898_4_gram31_run0 := by decide +kernel

private theorem box12898_4_gram31_run : box12898_4_gram29_right.bind (run row12898Orientation.signs 22 0x4192914242a1a23121303210219732b6a376729591759783b68372633260213075b932b963b893b7b6879786) = box12898_4_gram31_run0 :=
  box12898_4_gram31_run0_eq

def box12898_4_gram31 : Tree 12 := .close 22 0x4192914242a1a23121303210219732b6a376729591759783b68372633260213075b932b963b893b7b6879786
private theorem box12898_4_gram31_checked : box12898_4_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram31_run (by decide +kernel)

def box12898_4_gram29 : Tree 12 := .split 4 0x978393b8b3879786 6 7 (53104337942647) box12898_4_gram30 box12898_4_gram31
private theorem box12898_4_gram29_checked : box12898_4_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram29_run box12898_4_gram29_left_eq box12898_4_gram29_right_eq box12898_4_gram30_checked box12898_4_gram31_checked

def box12898_4_gram25 : Tree 12 := .split 2 0x97867263 7 8 (144833207709839) box12898_4_gram26 box12898_4_gram29
private theorem box12898_4_gram25_checked : box12898_4_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram25_run box12898_4_gram25_left_eq box12898_4_gram25_right_eq box12898_4_gram26_checked box12898_4_gram29_checked

def box12898_4_gram19 : Tree 12 := .split 2 0x93b8b387 6 7 (41371205271068) box12898_4_gram20 box12898_4_gram25
private theorem box12898_4_gram19_checked : box12898_4_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram19_run box12898_4_gram19_left_eq box12898_4_gram19_right_eq box12898_4_gram20_checked box12898_4_gram25_checked

private def box12898_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram18_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_4_gram32_run0 : Option (Grid 12) := box12898_4_gram32_run0Rows.map Grid.ofRows
private theorem box12898_4_gram32_run0_eq : (box12898_4_gram18_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_4_gram32_run0 := by decide +kernel

private theorem box12898_4_gram32_run : box12898_4_gram18_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_4_gram32_run0 :=
  box12898_4_gram32_run0_eq

private def box12898_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram32_run0 0 0 6 7 (41371205271068) false).map Grid.toRows)
private def box12898_4_gram32_left : Option (Grid 12) := box12898_4_gram32_leftRows.map Grid.ofRows
private theorem box12898_4_gram32_left_eq : splitChild? row12898Orientation.signs box12898_4_gram32_run0 0 0 6 7 (41371205271068) false = box12898_4_gram32_left := by decide +kernel

private def box12898_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram32_run0 0 0 6 7 (41371205271068) true).map Grid.toRows)
private def box12898_4_gram32_right : Option (Grid 12) := box12898_4_gram32_rightRows.map Grid.ofRows
private theorem box12898_4_gram32_right_eq : splitChild? row12898Orientation.signs box12898_4_gram32_run0 0 0 6 7 (41371205271068) true = box12898_4_gram32_right := by decide +kernel

private def box12898_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram32_left.bind (run row12898Orientation.signs 5 0xa27672b99786a8767263))).map Grid.toRows)
private def box12898_4_gram33_run0 : Option (Grid 12) := box12898_4_gram33_run0Rows.map Grid.ofRows
private theorem box12898_4_gram33_run0_eq : (box12898_4_gram32_left.bind (run row12898Orientation.signs 5 0xa27672b99786a8767263)) = box12898_4_gram33_run0 := by decide +kernel

private theorem box12898_4_gram33_run : box12898_4_gram32_left.bind (run row12898Orientation.signs 5 0xa27672b99786a8767263) = box12898_4_gram33_run0 :=
  box12898_4_gram33_run0_eq

private def box12898_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram33_run0 0 0 7 8 (185367777685397) false).map Grid.toRows)
private def box12898_4_gram33_left : Option (Grid 12) := box12898_4_gram33_leftRows.map Grid.ofRows
private theorem box12898_4_gram33_left_eq : splitChild? row12898Orientation.signs box12898_4_gram33_run0 0 0 7 8 (185367777685397) false = box12898_4_gram33_left := by decide +kernel

private def box12898_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram33_run0 0 0 7 8 (185367777685397) true).map Grid.toRows)
private def box12898_4_gram33_right : Option (Grid 12) := box12898_4_gram33_rightRows.map Grid.ofRows
private theorem box12898_4_gram33_right_eq : splitChild? row12898Orientation.signs box12898_4_gram33_run0 0 0 7 8 (185367777685397) true = box12898_4_gram33_right := by decide +kernel

private def box12898_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram33_left.bind (run row12898Orientation.signs 15 0x312032b9219793769783726393b2917232419721213032b993b842a8b387))).map Grid.toRows)
private def box12898_4_gram34_run0 : Option (Grid 12) := box12898_4_gram34_run0Rows.map Grid.ofRows
private theorem box12898_4_gram34_run0_eq : (box12898_4_gram33_left.bind (run row12898Orientation.signs 15 0x312032b9219793769783726393b2917232419721213032b993b842a8b387)) = box12898_4_gram34_run0 := by decide +kernel

private theorem box12898_4_gram34_run : box12898_4_gram33_left.bind (run row12898Orientation.signs 15 0x312032b9219793769783726393b2917232419721213032b993b842a8b387) = box12898_4_gram34_run0 :=
  box12898_4_gram34_run0_eq

def box12898_4_gram34 : Tree 12 := .close 15 0x312032b9219793769783726393b2917232419721213032b993b842a8b387
private theorem box12898_4_gram34_checked : box12898_4_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram34_run (by decide +kernel)

private def box12898_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram33_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_4_gram35_run0 : Option (Grid 12) := box12898_4_gram35_run0Rows.map Grid.ofRows
private theorem box12898_4_gram35_run0_eq : (box12898_4_gram33_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_4_gram35_run0 := by decide +kernel

private theorem box12898_4_gram35_run : box12898_4_gram33_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_4_gram35_run0 :=
  box12898_4_gram35_run0_eq

def box12898_4_gram35 : Tree 12 := .close 1 0x8076
private theorem box12898_4_gram35_checked : box12898_4_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram35_run (by decide +kernel)

def box12898_4_gram33 : Tree 12 := .split 5 0xa27672b99786a8767263 7 8 (185367777685397) box12898_4_gram34 box12898_4_gram35
private theorem box12898_4_gram33_checked : box12898_4_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram33_run box12898_4_gram33_left_eq box12898_4_gram33_right_eq box12898_4_gram34_checked box12898_4_gram35_checked

private def box12898_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram32_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_4_gram36_run0 : Option (Grid 12) := box12898_4_gram36_run0Rows.map Grid.ofRows
private theorem box12898_4_gram36_run0_eq : (box12898_4_gram32_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_4_gram36_run0 := by decide +kernel

private theorem box12898_4_gram36_run : box12898_4_gram32_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_4_gram36_run0 :=
  box12898_4_gram36_run0_eq

def box12898_4_gram36 : Tree 12 := .close 1 0x8076
private theorem box12898_4_gram36_checked : box12898_4_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram36_run (by decide +kernel)

def box12898_4_gram32 : Tree 12 := .split 3 0x978393b8b387 6 7 (41371205271068) box12898_4_gram33 box12898_4_gram36
private theorem box12898_4_gram32_checked : box12898_4_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram32_run box12898_4_gram32_left_eq box12898_4_gram32_right_eq box12898_4_gram33_checked box12898_4_gram36_checked

def box12898_4_gram18 : Tree 12 := .split 0 0x0 7 8 (165100492697618) box12898_4_gram19 box12898_4_gram32
private theorem box12898_4_gram18_checked : box12898_4_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram18_run box12898_4_gram18_left_eq box12898_4_gram18_right_eq box12898_4_gram19_checked box12898_4_gram32_checked

private def box12898_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram17_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_4_gram37_run0 : Option (Grid 12) := box12898_4_gram37_run0Rows.map Grid.ofRows
private theorem box12898_4_gram37_run0_eq : (box12898_4_gram17_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_4_gram37_run0 := by decide +kernel

private theorem box12898_4_gram37_run : box12898_4_gram17_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_4_gram37_run0 :=
  box12898_4_gram37_run0_eq

private def box12898_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram37_run0 0 0 7 8 (150892187136592) false).map Grid.toRows)
private def box12898_4_gram37_left : Option (Grid 12) := box12898_4_gram37_leftRows.map Grid.ofRows
private theorem box12898_4_gram37_left_eq : splitChild? row12898Orientation.signs box12898_4_gram37_run0 0 0 7 8 (150892187136592) false = box12898_4_gram37_left := by decide +kernel

private def box12898_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram37_run0 0 0 7 8 (150892187136592) true).map Grid.toRows)
private def box12898_4_gram37_right : Option (Grid 12) := box12898_4_gram37_rightRows.map Grid.ofRows
private theorem box12898_4_gram37_right_eq : splitChild? row12898Orientation.signs box12898_4_gram37_run0 0 0 7 8 (150892187136592) true = box12898_4_gram37_right := by decide +kernel

private def box12898_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram37_left.bind (run row12898Orientation.signs 4 0x91b2b183b3878173))).map Grid.toRows)
private def box12898_4_gram38_run0 : Option (Grid 12) := box12898_4_gram38_run0Rows.map Grid.ofRows
private theorem box12898_4_gram38_run0_eq : (box12898_4_gram37_left.bind (run row12898Orientation.signs 4 0x91b2b183b3878173)) = box12898_4_gram38_run0 := by decide +kernel

private theorem box12898_4_gram38_run : box12898_4_gram37_left.bind (run row12898Orientation.signs 4 0x91b2b183b3878173) = box12898_4_gram38_run0 :=
  box12898_4_gram38_run0_eq

private def box12898_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram38_run0 0 0 6 7 (88303735957384) false).map Grid.toRows)
private def box12898_4_gram38_left : Option (Grid 12) := box12898_4_gram38_leftRows.map Grid.ofRows
private theorem box12898_4_gram38_left_eq : splitChild? row12898Orientation.signs box12898_4_gram38_run0 0 0 6 7 (88303735957384) false = box12898_4_gram38_left := by decide +kernel

private def box12898_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_4_gram38_run0 0 0 6 7 (88303735957384) true).map Grid.toRows)
private def box12898_4_gram38_right : Option (Grid 12) := box12898_4_gram38_rightRows.map Grid.ofRows
private theorem box12898_4_gram38_right_eq : splitChild? row12898Orientation.signs box12898_4_gram38_run0 0 0 6 7 (88303735957384) true = box12898_4_gram38_right := by decide +kernel

private def box12898_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram38_left.bind (run row12898Orientation.signs 16 0x103232612130612032102176603172b961a79783619893b681a3b6879786a376))).map Grid.toRows)
private def box12898_4_gram39_run0 : Option (Grid 12) := box12898_4_gram39_run0Rows.map Grid.ofRows
private theorem box12898_4_gram39_run0_eq : (box12898_4_gram38_left.bind (run row12898Orientation.signs 16 0x103232612130612032102176603172b961a79783619893b681a3b6879786a376)) = box12898_4_gram39_run0 := by decide +kernel

private theorem box12898_4_gram39_run : box12898_4_gram38_left.bind (run row12898Orientation.signs 16 0x103232612130612032102176603172b961a79783619893b681a3b6879786a376) = box12898_4_gram39_run0 :=
  box12898_4_gram39_run0_eq

def box12898_4_gram39 : Tree 12 := .close 16 0x103232612130612032102176603172b961a79783619893b681a3b6879786a376
private theorem box12898_4_gram39_checked : box12898_4_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box12898_4_gram39_run (by decide +kernel)

private def box12898_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram38_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_4_gram40_run0 : Option (Grid 12) := box12898_4_gram40_run0Rows.map Grid.ofRows
private theorem box12898_4_gram40_run0_eq : (box12898_4_gram38_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_4_gram40_run0 := by decide +kernel

private theorem box12898_4_gram40_run : box12898_4_gram38_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_4_gram40_run0 :=
  box12898_4_gram40_run0_eq

def box12898_4_gram40 : Tree 12 := .close 1 0x8076
private theorem box12898_4_gram40_checked : box12898_4_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram40_run (by decide +kernel)

def box12898_4_gram38 : Tree 12 := .split 4 0x91b2b183b3878173 6 7 (88303735957384) box12898_4_gram39 box12898_4_gram40
private theorem box12898_4_gram38_checked : box12898_4_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram38_run box12898_4_gram38_left_eq box12898_4_gram38_right_eq box12898_4_gram39_checked box12898_4_gram40_checked

private def box12898_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram37_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_4_gram41_run0 : Option (Grid 12) := box12898_4_gram41_run0Rows.map Grid.ofRows
private theorem box12898_4_gram41_run0_eq : (box12898_4_gram37_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_4_gram41_run0 := by decide +kernel

private theorem box12898_4_gram41_run : box12898_4_gram37_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_4_gram41_run0 :=
  box12898_4_gram41_run0_eq

def box12898_4_gram41 : Tree 12 := .close 1 0x8076
private theorem box12898_4_gram41_checked : box12898_4_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram41_run (by decide +kernel)

def box12898_4_gram37 : Tree 12 := .split 2 0x61737263 7 8 (150892187136592) box12898_4_gram38 box12898_4_gram41
private theorem box12898_4_gram37_checked : box12898_4_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram37_run box12898_4_gram37_left_eq box12898_4_gram37_right_eq box12898_4_gram38_checked box12898_4_gram41_checked

def box12898_4_gram17 : Tree 12 := .split 0 0x0 6 7 (64837470614226) box12898_4_gram18 box12898_4_gram37
private theorem box12898_4_gram17_checked : box12898_4_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_4_gram17_run box12898_4_gram17_left_eq box12898_4_gram17_right_eq box12898_4_gram18_checked box12898_4_gram37_checked

def box12898_4_gram1 : Tree 12 := .split 0 0x0 7 8 (124565922722060) box12898_4_gram2 box12898_4_gram17
private theorem box12898_4_gram1_checked : box12898_4_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_4_gram1_run box12898_4_gram1_left_eq box12898_4_gram1_right_eq box12898_4_gram2_checked box12898_4_gram17_checked

private def box12898_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_4_gram0_right.bind (run row12898Orientation.signs 10 0x619491b264988496b183816364a161a7b3766173))).map Grid.toRows)
private def box12898_4_gram42_run0 : Option (Grid 12) := box12898_4_gram42_run0Rows.map Grid.ofRows
private theorem box12898_4_gram42_run0_eq : (box12898_4_gram0_right.bind (run row12898Orientation.signs 10 0x619491b264988496b183816364a161a7b3766173)) = box12898_4_gram42_run0 := by decide +kernel

private theorem box12898_4_gram42_run : box12898_4_gram0_right.bind (run row12898Orientation.signs 10 0x619491b264988496b183816364a161a7b3766173) = box12898_4_gram42_run0 :=
  box12898_4_gram42_run0_eq

def box12898_4_gram42 : Tree 12 := .close 10 0x619491b264988496b183816364a161a7b3766173
private theorem box12898_4_gram42_checked : box12898_4_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_4_gram42_run (by decide +kernel)

def box12898_4_gram0 : Tree 12 := .split 7 0x603232602130b295a94260323260 6 7 (111770001300543) box12898_4_gram1 box12898_4_gram42
private theorem box12898_4_gram0_checked : box12898_4_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_4_start = true :=
  Tree.checkToFrom_split_eq box12898_4_gram0_run box12898_4_gram0_left_eq box12898_4_gram0_right_eq box12898_4_gram1_checked box12898_4_gram42_checked

def box12898_4 : CoherenceTree 12 := .box box12898_4_gram0

theorem box12898_4_checked : box12898_4.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12898_4_gram0)
    box12898_4_start_eq box12898_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
