module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12898_0_start : Option (Grid 12) := box12898_0_startRows.map Grid.ofRows
private theorem box12898_0_start_eq : (some (angleStart row12898Pattern row12898Cuts (203787883138514, 204157319045446))) = box12898_0_start := by decide +kernel

private def box12898_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_start.bind (run row12898Orientation.signs 6 0x613021303260b29560323260))).map Grid.toRows)
private def box12898_0_gram0_run0 : Option (Grid 12) := box12898_0_gram0_run0Rows.map Grid.ofRows
private theorem box12898_0_gram0_run0_eq : (box12898_0_start.bind (run row12898Orientation.signs 6 0x613021303260b29560323260)) = box12898_0_gram0_run0 := by decide +kernel

private theorem box12898_0_gram0_run : box12898_0_start.bind (run row12898Orientation.signs 6 0x613021303260b29560323260) = box12898_0_gram0_run0 :=
  box12898_0_gram0_run0_eq

private def box12898_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram0_run0 0 0 6 7 (108883598559678) false).map Grid.toRows)
private def box12898_0_gram0_left : Option (Grid 12) := box12898_0_gram0_leftRows.map Grid.ofRows
private theorem box12898_0_gram0_left_eq : splitChild? row12898Orientation.signs box12898_0_gram0_run0 0 0 6 7 (108883598559678) false = box12898_0_gram0_left := by decide +kernel

private def box12898_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram0_run0 0 0 6 7 (108883598559678) true).map Grid.toRows)
private def box12898_0_gram0_right : Option (Grid 12) := box12898_0_gram0_rightRows.map Grid.ofRows
private theorem box12898_0_gram0_right_eq : splitChild? row12898Orientation.signs box12898_0_gram0_run0 0 0 6 7 (108883598559678) true = box12898_0_gram0_right := by decide +kernel

private theorem box12898_0_gram1_run : box12898_0_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_0_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_0_gram0_left

private def box12898_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram0_left 0 0 7 8 (128625469059547) false).map Grid.toRows)
private def box12898_0_gram1_left : Option (Grid 12) := box12898_0_gram1_leftRows.map Grid.ofRows
private theorem box12898_0_gram1_left_eq : splitChild? row12898Orientation.signs box12898_0_gram0_left 0 0 7 8 (128625469059547) false = box12898_0_gram1_left := by decide +kernel

private def box12898_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram0_left 0 0 7 8 (128625469059547) true).map Grid.toRows)
private def box12898_0_gram1_right : Option (Grid 12) := box12898_0_gram1_rightRows.map Grid.ofRows
private theorem box12898_0_gram1_right_eq : splitChild? row12898Orientation.signs box12898_0_gram0_left 0 0 7 8 (128625469059547) true = box12898_0_gram1_right := by decide +kernel

private def box12898_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram1_left.bind (run row12898Orientation.signs 2 0x87a18173))).map Grid.toRows)
private def box12898_0_gram2_run0 : Option (Grid 12) := box12898_0_gram2_run0Rows.map Grid.ofRows
private theorem box12898_0_gram2_run0_eq : (box12898_0_gram1_left.bind (run row12898Orientation.signs 2 0x87a18173)) = box12898_0_gram2_run0 := by decide +kernel

private theorem box12898_0_gram2_run : box12898_0_gram1_left.bind (run row12898Orientation.signs 2 0x87a18173) = box12898_0_gram2_run0 :=
  box12898_0_gram2_run0_eq

private def box12898_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram2_run0 0 0 6 7 (61246738316794) false).map Grid.toRows)
private def box12898_0_gram2_left : Option (Grid 12) := box12898_0_gram2_leftRows.map Grid.ofRows
private theorem box12898_0_gram2_left_eq : splitChild? row12898Orientation.signs box12898_0_gram2_run0 0 0 6 7 (61246738316794) false = box12898_0_gram2_left := by decide +kernel

private def box12898_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram2_run0 0 0 6 7 (61246738316794) true).map Grid.toRows)
private def box12898_0_gram2_right : Option (Grid 12) := box12898_0_gram2_rightRows.map Grid.ofRows
private theorem box12898_0_gram2_right_eq : splitChild? row12898Orientation.signs box12898_0_gram2_run0 0 0 6 7 (61246738316794) true = box12898_0_gram2_right := by decide +kernel

private theorem box12898_0_gram3_run : box12898_0_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_0_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_0_gram2_left

private def box12898_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram2_left 0 0 7 8 (92705073197700) false).map Grid.toRows)
private def box12898_0_gram3_left : Option (Grid 12) := box12898_0_gram3_leftRows.map Grid.ofRows
private theorem box12898_0_gram3_left_eq : splitChild? row12898Orientation.signs box12898_0_gram2_left 0 0 7 8 (92705073197700) false = box12898_0_gram3_left := by decide +kernel

private def box12898_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram2_left 0 0 7 8 (92705073197700) true).map Grid.toRows)
private def box12898_0_gram3_right : Option (Grid 12) := box12898_0_gram3_rightRows.map Grid.ofRows
private theorem box12898_0_gram3_right_eq : splitChild? row12898Orientation.signs box12898_0_gram2_left 0 0 7 8 (92705073197700) true = box12898_0_gram3_right := by decide +kernel

private def box12898_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7))).map Grid.toRows)
private def box12898_0_gram4_run0 : Option (Grid 12) := box12898_0_gram4_run0Rows.map Grid.ofRows
private theorem box12898_0_gram4_run0_eq : (box12898_0_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7)) = box12898_0_gram4_run0 := by decide +kernel

private theorem box12898_0_gram4_run : box12898_0_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7) = box12898_0_gram4_run0 :=
  box12898_0_gram4_run0_eq

def box12898_0_gram4 : Tree 12 := .close 2 0x71a881a7
private theorem box12898_0_gram4_checked : box12898_0_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram4_run (by decide +kernel)

private def box12898_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram3_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783))).map Grid.toRows)
private def box12898_0_gram5_run0 : Option (Grid 12) := box12898_0_gram5_run0Rows.map Grid.ofRows
private theorem box12898_0_gram5_run0_eq : (box12898_0_gram3_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783)) = box12898_0_gram5_run0 := by decide +kernel

private theorem box12898_0_gram5_run : box12898_0_gram3_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783) = box12898_0_gram5_run0 :=
  box12898_0_gram5_run0_eq

private def box12898_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram5_run0 0 0 6 7 (37428308195352) false).map Grid.toRows)
private def box12898_0_gram5_left : Option (Grid 12) := box12898_0_gram5_leftRows.map Grid.ofRows
private theorem box12898_0_gram5_left_eq : splitChild? row12898Orientation.signs box12898_0_gram5_run0 0 0 6 7 (37428308195352) false = box12898_0_gram5_left := by decide +kernel

private def box12898_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram5_run0 0 0 6 7 (37428308195352) true).map Grid.toRows)
private def box12898_0_gram5_right : Option (Grid 12) := box12898_0_gram5_rightRows.map Grid.ofRows
private theorem box12898_0_gram5_right_eq : splitChild? row12898Orientation.signs box12898_0_gram5_run0 0 0 6 7 (37428308195352) true = box12898_0_gram5_right := by decide +kernel

private def box12898_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram5_left.bind (run row12898Orientation.signs 14 0x70636072706272b972b8608782b67263706363b8b68797a69786b673))).map Grid.toRows)
private def box12898_0_gram6_run0 : Option (Grid 12) := box12898_0_gram6_run0Rows.map Grid.ofRows
private theorem box12898_0_gram6_run0_eq : (box12898_0_gram5_left.bind (run row12898Orientation.signs 14 0x70636072706272b972b8608782b67263706363b8b68797a69786b673)) = box12898_0_gram6_run0 := by decide +kernel

private theorem box12898_0_gram6_run : box12898_0_gram5_left.bind (run row12898Orientation.signs 14 0x70636072706272b972b8608782b67263706363b8b68797a69786b673) = box12898_0_gram6_run0 :=
  box12898_0_gram6_run0_eq

def box12898_0_gram6 : Tree 12 := .close 14 0x70636072706272b972b8608782b67263706363b8b68797a69786b673
private theorem box12898_0_gram6_checked : box12898_0_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram6_run (by decide +kernel)

private def box12898_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram5_right.bind (run row12898Orientation.signs 16 0xb29797a69786a9839783726393b2321021767263326061a76031619881a3a376))).map Grid.toRows)
private def box12898_0_gram7_run0 : Option (Grid 12) := box12898_0_gram7_run0Rows.map Grid.ofRows
private theorem box12898_0_gram7_run0_eq : (box12898_0_gram5_right.bind (run row12898Orientation.signs 16 0xb29797a69786a9839783726393b2321021767263326061a76031619881a3a376)) = box12898_0_gram7_run0 := by decide +kernel

private theorem box12898_0_gram7_run : box12898_0_gram5_right.bind (run row12898Orientation.signs 16 0xb29797a69786a9839783726393b2321021767263326061a76031619881a3a376) = box12898_0_gram7_run0 :=
  box12898_0_gram7_run0_eq

def box12898_0_gram7 : Tree 12 := .close 16 0xb29797a69786a9839783726393b2321021767263326061a76031619881a3a376
private theorem box12898_0_gram7_checked : box12898_0_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram7_run (by decide +kernel)

def box12898_0_gram5 : Tree 12 := .split 4 0x91b2b183b3879783 6 7 (37428308195352) box12898_0_gram6 box12898_0_gram7
private theorem box12898_0_gram5_checked : box12898_0_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_0_gram5_run box12898_0_gram5_left_eq box12898_0_gram5_right_eq box12898_0_gram6_checked box12898_0_gram7_checked

def box12898_0_gram3 : Tree 12 := .split 0 0x0 7 8 (92705073197700) box12898_0_gram4 box12898_0_gram5
private theorem box12898_0_gram3_checked : box12898_0_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_0_gram3_run box12898_0_gram3_left_eq box12898_0_gram3_right_eq box12898_0_gram4_checked box12898_0_gram5_checked

private def box12898_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram2_right.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_0_gram8_run0 : Option (Grid 12) := box12898_0_gram8_run0Rows.map Grid.ofRows
private theorem box12898_0_gram8_run0_eq : (box12898_0_gram2_right.bind (run row12898Orientation.signs 1 0xa376)) = box12898_0_gram8_run0 := by decide +kernel

private theorem box12898_0_gram8_run : box12898_0_gram2_right.bind (run row12898Orientation.signs 1 0xa376) = box12898_0_gram8_run0 :=
  box12898_0_gram8_run0_eq

private def box12898_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram8_run0 0 0 7 8 (92705073197700) false).map Grid.toRows)
private def box12898_0_gram8_left : Option (Grid 12) := box12898_0_gram8_leftRows.map Grid.ofRows
private theorem box12898_0_gram8_left_eq : splitChild? row12898Orientation.signs box12898_0_gram8_run0 0 0 7 8 (92705073197700) false = box12898_0_gram8_left := by decide +kernel

private def box12898_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram8_run0 0 0 7 8 (92705073197700) true).map Grid.toRows)
private def box12898_0_gram8_right : Option (Grid 12) := box12898_0_gram8_rightRows.map Grid.ofRows
private theorem box12898_0_gram8_right_eq : splitChild? row12898Orientation.signs box12898_0_gram8_run0 0 0 7 8 (92705073197700) true = box12898_0_gram8_right := by decide +kernel

private def box12898_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram8_left.bind (run row12898Orientation.signs 5 0x31a881a7a387a187a871))).map Grid.toRows)
private def box12898_0_gram9_run0 : Option (Grid 12) := box12898_0_gram9_run0Rows.map Grid.ofRows
private theorem box12898_0_gram9_run0_eq : (box12898_0_gram8_left.bind (run row12898Orientation.signs 5 0x31a881a7a387a187a871)) = box12898_0_gram9_run0 := by decide +kernel

private theorem box12898_0_gram9_run : box12898_0_gram8_left.bind (run row12898Orientation.signs 5 0x31a881a7a387a187a871) = box12898_0_gram9_run0 :=
  box12898_0_gram9_run0_eq

def box12898_0_gram9 : Tree 12 := .close 5 0x31a881a7a387a187a871
private theorem box12898_0_gram9_checked : box12898_0_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram9_run (by decide +kernel)

private def box12898_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram8_right.bind (run row12898Orientation.signs 1 0x9783))).map Grid.toRows)
private def box12898_0_gram10_run0 : Option (Grid 12) := box12898_0_gram10_run0Rows.map Grid.ofRows
private theorem box12898_0_gram10_run0_eq : (box12898_0_gram8_right.bind (run row12898Orientation.signs 1 0x9783)) = box12898_0_gram10_run0 := by decide +kernel

private theorem box12898_0_gram10_run : box12898_0_gram8_right.bind (run row12898Orientation.signs 1 0x9783) = box12898_0_gram10_run0 :=
  box12898_0_gram10_run0_eq

private def box12898_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram10_run0 0 0 6 7 (85065168438236) false).map Grid.toRows)
private def box12898_0_gram10_left : Option (Grid 12) := box12898_0_gram10_leftRows.map Grid.ofRows
private theorem box12898_0_gram10_left_eq : splitChild? row12898Orientation.signs box12898_0_gram10_run0 0 0 6 7 (85065168438236) false = box12898_0_gram10_left := by decide +kernel

private def box12898_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram10_run0 0 0 6 7 (85065168438236) true).map Grid.toRows)
private def box12898_0_gram10_right : Option (Grid 12) := box12898_0_gram10_rightRows.map Grid.ofRows
private theorem box12898_0_gram10_right_eq : splitChild? row12898Orientation.signs box12898_0_gram10_run0 0 0 6 7 (85065168438236) true = box12898_0_gram10_right := by decide +kernel

private def box12898_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram10_left.bind (run row12898Orientation.signs 22 0x72a1a2617261a23161302130321061a7a387a187217661a3a871603171a8619881a372b997a6a376a2767263))).map Grid.toRows)
private def box12898_0_gram11_run0 : Option (Grid 12) := box12898_0_gram11_run0Rows.map Grid.ofRows
private theorem box12898_0_gram11_run0_eq : (box12898_0_gram10_left.bind (run row12898Orientation.signs 22 0x72a1a2617261a23161302130321061a7a387a187217661a3a871603171a8619881a372b997a6a376a2767263)) = box12898_0_gram11_run0 := by decide +kernel

private theorem box12898_0_gram11_run : box12898_0_gram10_left.bind (run row12898Orientation.signs 22 0x72a1a2617261a23161302130321061a7a387a187217661a3a871603171a8619881a372b997a6a376a2767263) = box12898_0_gram11_run0 :=
  box12898_0_gram11_run0_eq

def box12898_0_gram11 : Tree 12 := .close 22 0x72a1a2617261a23161302130321061a7a387a187217661a3a871603171a8619881a372b997a6a376a2767263
private theorem box12898_0_gram11_checked : box12898_0_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram11_run (by decide +kernel)

private def box12898_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram10_right.bind (run row12898Orientation.signs 14 0x761071a881a761a760a787a176a1a081708171a8619881a3a063a376))).map Grid.toRows)
private def box12898_0_gram12_run0 : Option (Grid 12) := box12898_0_gram12_run0Rows.map Grid.ofRows
private theorem box12898_0_gram12_run0_eq : (box12898_0_gram10_right.bind (run row12898Orientation.signs 14 0x761071a881a761a760a787a176a1a081708171a8619881a3a063a376)) = box12898_0_gram12_run0 := by decide +kernel

private theorem box12898_0_gram12_run : box12898_0_gram10_right.bind (run row12898Orientation.signs 14 0x761071a881a761a760a787a176a1a081708171a8619881a3a063a376) = box12898_0_gram12_run0 :=
  box12898_0_gram12_run0_eq

def box12898_0_gram12 : Tree 12 := .close 14 0x761071a881a761a760a787a176a1a081708171a8619881a3a063a376
private theorem box12898_0_gram12_checked : box12898_0_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram12_run (by decide +kernel)

def box12898_0_gram10 : Tree 12 := .split 1 0x9783 6 7 (85065168438236) box12898_0_gram11 box12898_0_gram12
private theorem box12898_0_gram10_checked : box12898_0_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box12898_0_gram10_run box12898_0_gram10_left_eq box12898_0_gram10_right_eq box12898_0_gram11_checked box12898_0_gram12_checked

def box12898_0_gram8 : Tree 12 := .split 1 0xa376 7 8 (92705073197700) box12898_0_gram9 box12898_0_gram10
private theorem box12898_0_gram8_checked : box12898_0_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_0_gram8_run box12898_0_gram8_left_eq box12898_0_gram8_right_eq box12898_0_gram9_checked box12898_0_gram10_checked

def box12898_0_gram2 : Tree 12 := .split 2 0x87a18173 6 7 (61246738316794) box12898_0_gram3 box12898_0_gram8
private theorem box12898_0_gram2_checked : box12898_0_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_0_gram2_run box12898_0_gram2_left_eq box12898_0_gram2_right_eq box12898_0_gram3_checked box12898_0_gram8_checked

private theorem box12898_0_gram13_run : box12898_0_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_0_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_0_gram1_right

private def box12898_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram1_right 0 0 6 7 (61246738316794) false).map Grid.toRows)
private def box12898_0_gram13_left : Option (Grid 12) := box12898_0_gram13_leftRows.map Grid.ofRows
private theorem box12898_0_gram13_left_eq : splitChild? row12898Orientation.signs box12898_0_gram1_right 0 0 6 7 (61246738316794) false = box12898_0_gram13_left := by decide +kernel

private def box12898_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram1_right 0 0 6 7 (61246738316794) true).map Grid.toRows)
private def box12898_0_gram13_right : Option (Grid 12) := box12898_0_gram13_rightRows.map Grid.ofRows
private theorem box12898_0_gram13_right_eq : splitChild? row12898Orientation.signs box12898_0_gram1_right 0 0 6 7 (61246738316794) true = box12898_0_gram13_right := by decide +kernel

private theorem box12898_0_gram14_run : box12898_0_gram13_left.bind (run row12898Orientation.signs 0 0x0) = box12898_0_gram13_left :=
  run_from_zero row12898Orientation.signs 0 box12898_0_gram13_left

private def box12898_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram13_left 0 0 7 8 (166391394052496) false).map Grid.toRows)
private def box12898_0_gram14_left : Option (Grid 12) := box12898_0_gram14_leftRows.map Grid.ofRows
private theorem box12898_0_gram14_left_eq : splitChild? row12898Orientation.signs box12898_0_gram13_left 0 0 7 8 (166391394052496) false = box12898_0_gram14_left := by decide +kernel

private def box12898_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram13_left 0 0 7 8 (166391394052496) true).map Grid.toRows)
private def box12898_0_gram14_right : Option (Grid 12) := box12898_0_gram14_rightRows.map Grid.ofRows
private theorem box12898_0_gram14_right_eq : splitChild? row12898Orientation.signs box12898_0_gram13_left 0 0 7 8 (166391394052496) true = box12898_0_gram14_right := by decide +kernel

private def box12898_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram14_left.bind (run row12898Orientation.signs 3 0x978393b2b387))).map Grid.toRows)
private def box12898_0_gram15_run0 : Option (Grid 12) := box12898_0_gram15_run0Rows.map Grid.ofRows
private theorem box12898_0_gram15_run0_eq : (box12898_0_gram14_left.bind (run row12898Orientation.signs 3 0x978393b2b387)) = box12898_0_gram15_run0 := by decide +kernel

private theorem box12898_0_gram15_run : box12898_0_gram14_left.bind (run row12898Orientation.signs 3 0x978393b2b387) = box12898_0_gram15_run0 :=
  box12898_0_gram15_run0_eq

private def box12898_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram15_run0 0 0 6 7 (37428308195352) false).map Grid.toRows)
private def box12898_0_gram15_left : Option (Grid 12) := box12898_0_gram15_leftRows.map Grid.ofRows
private theorem box12898_0_gram15_left_eq : splitChild? row12898Orientation.signs box12898_0_gram15_run0 0 0 6 7 (37428308195352) false = box12898_0_gram15_left := by decide +kernel

private def box12898_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram15_run0 0 0 6 7 (37428308195352) true).map Grid.toRows)
private def box12898_0_gram15_right : Option (Grid 12) := box12898_0_gram15_rightRows.map Grid.ofRows
private theorem box12898_0_gram15_right_eq : splitChild? row12898Orientation.signs box12898_0_gram15_run0 0 0 6 7 (37428308195352) true = box12898_0_gram15_right := by decide +kernel

private def box12898_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram15_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_0_gram16_run0 : Option (Grid 12) := box12898_0_gram16_run0Rows.map Grid.ofRows
private theorem box12898_0_gram16_run0_eq : (box12898_0_gram15_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_0_gram16_run0 := by decide +kernel

private theorem box12898_0_gram16_run : box12898_0_gram15_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_0_gram16_run0 :=
  box12898_0_gram16_run0_eq

private def box12898_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram16_run0 0 0 7 8 (147508431556021) false).map Grid.toRows)
private def box12898_0_gram16_left : Option (Grid 12) := box12898_0_gram16_leftRows.map Grid.ofRows
private theorem box12898_0_gram16_left_eq : splitChild? row12898Orientation.signs box12898_0_gram16_run0 0 0 7 8 (147508431556021) false = box12898_0_gram16_left := by decide +kernel

private def box12898_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram16_run0 0 0 7 8 (147508431556021) true).map Grid.toRows)
private def box12898_0_gram16_right : Option (Grid 12) := box12898_0_gram16_rightRows.map Grid.ofRows
private theorem box12898_0_gram16_right_eq : splitChild? row12898Orientation.signs box12898_0_gram16_run0 0 0 7 8 (147508431556021) true = box12898_0_gram16_right := by decide +kernel

private def box12898_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram16_left.bind (run row12898Orientation.signs 12 0x618381736173719261727230213032b993b7b38797867083))).map Grid.toRows)
private def box12898_0_gram17_run0 : Option (Grid 12) := box12898_0_gram17_run0Rows.map Grid.ofRows
private theorem box12898_0_gram17_run0_eq : (box12898_0_gram16_left.bind (run row12898Orientation.signs 12 0x618381736173719261727230213032b993b7b38797867083)) = box12898_0_gram17_run0 := by decide +kernel

private theorem box12898_0_gram17_run : box12898_0_gram16_left.bind (run row12898Orientation.signs 12 0x618381736173719261727230213032b993b7b38797867083) = box12898_0_gram17_run0 :=
  box12898_0_gram17_run0_eq

def box12898_0_gram17 : Tree 12 := .close 12 0x618381736173719261727230213032b993b7b38797867083
private theorem box12898_0_gram17_checked : box12898_0_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram17_run (by decide +kernel)

private def box12898_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram16_right.bind (run row12898Orientation.signs 9 0x9762729192719721213072b932b9b3879786))).map Grid.toRows)
private def box12898_0_gram18_run0 : Option (Grid 12) := box12898_0_gram18_run0Rows.map Grid.ofRows
private theorem box12898_0_gram18_run0_eq : (box12898_0_gram16_right.bind (run row12898Orientation.signs 9 0x9762729192719721213072b932b9b3879786)) = box12898_0_gram18_run0 := by decide +kernel

private theorem box12898_0_gram18_run : box12898_0_gram16_right.bind (run row12898Orientation.signs 9 0x9762729192719721213072b932b9b3879786) = box12898_0_gram18_run0 :=
  box12898_0_gram18_run0_eq

def box12898_0_gram18 : Tree 12 := .close 9 0x9762729192719721213072b932b9b3879786
private theorem box12898_0_gram18_checked : box12898_0_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram18_run (by decide +kernel)

def box12898_0_gram16 : Tree 12 := .split 1 0x7263 7 8 (147508431556021) box12898_0_gram17 box12898_0_gram18
private theorem box12898_0_gram16_checked : box12898_0_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box12898_0_gram16_run box12898_0_gram16_left_eq box12898_0_gram16_right_eq box12898_0_gram17_checked box12898_0_gram18_checked

private def box12898_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram15_right.bind (run row12898Orientation.signs 8 0x619881a39172617272b99786a3767263))).map Grid.toRows)
private def box12898_0_gram19_run0 : Option (Grid 12) := box12898_0_gram19_run0Rows.map Grid.ofRows
private theorem box12898_0_gram19_run0_eq : (box12898_0_gram15_right.bind (run row12898Orientation.signs 8 0x619881a39172617272b99786a3767263)) = box12898_0_gram19_run0 := by decide +kernel

private theorem box12898_0_gram19_run : box12898_0_gram15_right.bind (run row12898Orientation.signs 8 0x619881a39172617272b99786a3767263) = box12898_0_gram19_run0 :=
  box12898_0_gram19_run0_eq

private def box12898_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram19_run0 0 0 7 8 (147508431556021) false).map Grid.toRows)
private def box12898_0_gram19_left : Option (Grid 12) := box12898_0_gram19_leftRows.map Grid.ofRows
private theorem box12898_0_gram19_left_eq : splitChild? row12898Orientation.signs box12898_0_gram19_run0 0 0 7 8 (147508431556021) false = box12898_0_gram19_left := by decide +kernel

private def box12898_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram19_run0 0 0 7 8 (147508431556021) true).map Grid.toRows)
private def box12898_0_gram19_right : Option (Grid 12) := box12898_0_gram19_rightRows.map Grid.ofRows
private theorem box12898_0_gram19_right_eq : splitChild? row12898Orientation.signs box12898_0_gram19_run0 0 0 7 8 (147508431556021) true = box12898_0_gram19_right := by decide +kernel

private def box12898_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram19_left.bind (run row12898Orientation.signs 13 0x914242a1a27172612130321032b961982197b387917697838173))).map Grid.toRows)
private def box12898_0_gram20_run0 : Option (Grid 12) := box12898_0_gram20_run0Rows.map Grid.ofRows
private theorem box12898_0_gram20_run0_eq : (box12898_0_gram19_left.bind (run row12898Orientation.signs 13 0x914242a1a27172612130321032b961982197b387917697838173)) = box12898_0_gram20_run0 := by decide +kernel

private theorem box12898_0_gram20_run : box12898_0_gram19_left.bind (run row12898Orientation.signs 13 0x914242a1a27172612130321032b961982197b387917697838173) = box12898_0_gram20_run0 :=
  box12898_0_gram20_run0_eq

def box12898_0_gram20 : Tree 12 := .close 13 0x914242a1a27172612130321032b961982197b387917697838173
private theorem box12898_0_gram20_checked : box12898_0_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram20_run (by decide +kernel)

private def box12898_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram19_right.bind (run row12898Orientation.signs 5 0x312032b92197b3879786))).map Grid.toRows)
private def box12898_0_gram21_run0 : Option (Grid 12) := box12898_0_gram21_run0Rows.map Grid.ofRows
private theorem box12898_0_gram21_run0_eq : (box12898_0_gram19_right.bind (run row12898Orientation.signs 5 0x312032b92197b3879786)) = box12898_0_gram21_run0 := by decide +kernel

private theorem box12898_0_gram21_run : box12898_0_gram19_right.bind (run row12898Orientation.signs 5 0x312032b92197b3879786) = box12898_0_gram21_run0 :=
  box12898_0_gram21_run0_eq

def box12898_0_gram21 : Tree 12 := .close 5 0x312032b92197b3879786
private theorem box12898_0_gram21_checked : box12898_0_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram21_run (by decide +kernel)

def box12898_0_gram19 : Tree 12 := .split 8 0x619881a39172617272b99786a3767263 7 8 (147508431556021) box12898_0_gram20 box12898_0_gram21
private theorem box12898_0_gram19_checked : box12898_0_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box12898_0_gram19_run box12898_0_gram19_left_eq box12898_0_gram19_right_eq box12898_0_gram20_checked box12898_0_gram21_checked

def box12898_0_gram15 : Tree 12 := .split 3 0x978393b2b387 6 7 (37428308195352) box12898_0_gram16 box12898_0_gram19
private theorem box12898_0_gram15_checked : box12898_0_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box12898_0_gram15_run box12898_0_gram15_left_eq box12898_0_gram15_right_eq box12898_0_gram16_checked box12898_0_gram19_checked

private def box12898_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram14_right.bind (run row12898Orientation.signs 15 0x9172914242a1a2712130321072b932b99783726393b2213032b9b3879786))).map Grid.toRows)
private def box12898_0_gram22_run0 : Option (Grid 12) := box12898_0_gram22_run0Rows.map Grid.ofRows
private theorem box12898_0_gram22_run0_eq : (box12898_0_gram14_right.bind (run row12898Orientation.signs 15 0x9172914242a1a2712130321072b932b99783726393b2213032b9b3879786)) = box12898_0_gram22_run0 := by decide +kernel

private theorem box12898_0_gram22_run : box12898_0_gram14_right.bind (run row12898Orientation.signs 15 0x9172914242a1a2712130321072b932b99783726393b2213032b9b3879786) = box12898_0_gram22_run0 :=
  box12898_0_gram22_run0_eq

def box12898_0_gram22 : Tree 12 := .close 15 0x9172914242a1a2712130321072b932b99783726393b2213032b9b3879786
private theorem box12898_0_gram22_checked : box12898_0_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram22_run (by decide +kernel)

def box12898_0_gram14 : Tree 12 := .split 0 0x0 7 8 (166391394052496) box12898_0_gram15 box12898_0_gram22
private theorem box12898_0_gram14_checked : box12898_0_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box12898_0_gram14_run box12898_0_gram14_left_eq box12898_0_gram14_right_eq box12898_0_gram15_checked box12898_0_gram22_checked

private def box12898_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram13_right.bind (run row12898Orientation.signs 2 0x97867263))).map Grid.toRows)
private def box12898_0_gram23_run0 : Option (Grid 12) := box12898_0_gram23_run0Rows.map Grid.ofRows
private theorem box12898_0_gram23_run0_eq : (box12898_0_gram13_right.bind (run row12898Orientation.signs 2 0x97867263)) = box12898_0_gram23_run0 := by decide +kernel

private theorem box12898_0_gram23_run : box12898_0_gram13_right.bind (run row12898Orientation.signs 2 0x97867263) = box12898_0_gram23_run0 :=
  box12898_0_gram23_run0_eq

private def box12898_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram23_run0 0 0 7 8 (154681701932027) false).map Grid.toRows)
private def box12898_0_gram23_left : Option (Grid 12) := box12898_0_gram23_leftRows.map Grid.ofRows
private theorem box12898_0_gram23_left_eq : splitChild? row12898Orientation.signs box12898_0_gram23_run0 0 0 7 8 (154681701932027) false = box12898_0_gram23_left := by decide +kernel

private def box12898_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_0_gram23_run0 0 0 7 8 (154681701932027) true).map Grid.toRows)
private def box12898_0_gram23_right : Option (Grid 12) := box12898_0_gram23_rightRows.map Grid.ofRows
private theorem box12898_0_gram23_right_eq : splitChild? row12898Orientation.signs box12898_0_gram23_run0 0 0 7 8 (154681701932027) true = box12898_0_gram23_right := by decide +kernel

private def box12898_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram23_left.bind (run row12898Orientation.signs 32 0x927197212130321032b921979783726393b272912130321032b921979783726393b272912130321072b932b9978393b291b22130321032b9b17393b2213032b993b8b387))).map Grid.toRows)
private def box12898_0_gram24_run0 : Option (Grid 12) := box12898_0_gram24_run0Rows.map Grid.ofRows
private theorem box12898_0_gram24_run0_eq : (box12898_0_gram23_left.bind (run row12898Orientation.signs 32 0x927197212130321032b921979783726393b272912130321032b921979783726393b272912130321072b932b9978393b291b22130321032b9b17393b2213032b993b8b387)) = box12898_0_gram24_run0 := by decide +kernel

private def box12898_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram24_run0.bind (run row12898Orientation.signs 2 0x92719721))).map Grid.toRows)
private def box12898_0_gram24_run32 : Option (Grid 12) := box12898_0_gram24_run32Rows.map Grid.ofRows
private theorem box12898_0_gram24_run32_eq : (box12898_0_gram24_run0.bind (run row12898Orientation.signs 2 0x92719721)) = box12898_0_gram24_run32 := by decide +kernel

private theorem box12898_0_gram24_run : box12898_0_gram23_left.bind (run row12898Orientation.signs 34 0x927197212130321032b921979783726393b272912130321032b921979783726393b272912130321072b932b9978393b291b22130321032b9b17393b2213032b993b8b387) = box12898_0_gram24_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x927197212130321032b921979783726393b272912130321032b921979783726393b272912130321072b932b9978393b291b22130321032b9b17393b2213032b993b8b387 box12898_0_gram24_run0_eq (box12898_0_gram24_run32_eq)

def box12898_0_gram24 : Tree 12 := .close 34 0x927197212130321032b921979783726393b272912130321032b921979783726393b272912130321072b932b9978393b291b22130321032b9b17393b2213032b993b8b387
private theorem box12898_0_gram24_checked : box12898_0_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box12898_0_gram24_run (by decide +kernel)

private def box12898_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram23_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_0_gram25_run0 : Option (Grid 12) := box12898_0_gram25_run0Rows.map Grid.ofRows
private theorem box12898_0_gram25_run0_eq : (box12898_0_gram23_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_0_gram25_run0 := by decide +kernel

private theorem box12898_0_gram25_run : box12898_0_gram23_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_0_gram25_run0 :=
  box12898_0_gram25_run0_eq

def box12898_0_gram25 : Tree 12 := .close 1 0x8076
private theorem box12898_0_gram25_checked : box12898_0_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram25_run (by decide +kernel)

def box12898_0_gram23 : Tree 12 := .split 2 0x97867263 7 8 (154681701932027) box12898_0_gram24 box12898_0_gram25
private theorem box12898_0_gram23_checked : box12898_0_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_0_gram23_run box12898_0_gram23_left_eq box12898_0_gram23_right_eq box12898_0_gram24_checked box12898_0_gram25_checked

def box12898_0_gram13 : Tree 12 := .split 0 0x0 6 7 (61246738316794) box12898_0_gram14 box12898_0_gram23
private theorem box12898_0_gram13_checked : box12898_0_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_0_gram13_run box12898_0_gram13_left_eq box12898_0_gram13_right_eq box12898_0_gram14_checked box12898_0_gram23_checked

def box12898_0_gram1 : Tree 12 := .split 0 0x0 7 8 (128625469059547) box12898_0_gram2 box12898_0_gram13
private theorem box12898_0_gram1_checked : box12898_0_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_0_gram1_run box12898_0_gram1_left_eq box12898_0_gram1_right_eq box12898_0_gram2_checked box12898_0_gram13_checked

private def box12898_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_0_gram0_right.bind (run row12898Orientation.signs 8 0x619491b264a1b183816361a7b3766173))).map Grid.toRows)
private def box12898_0_gram26_run0 : Option (Grid 12) := box12898_0_gram26_run0Rows.map Grid.ofRows
private theorem box12898_0_gram26_run0_eq : (box12898_0_gram0_right.bind (run row12898Orientation.signs 8 0x619491b264a1b183816361a7b3766173)) = box12898_0_gram26_run0 := by decide +kernel

private theorem box12898_0_gram26_run : box12898_0_gram0_right.bind (run row12898Orientation.signs 8 0x619491b264a1b183816361a7b3766173) = box12898_0_gram26_run0 :=
  box12898_0_gram26_run0_eq

def box12898_0_gram26 : Tree 12 := .close 8 0x619491b264a1b183816361a7b3766173
private theorem box12898_0_gram26_checked : box12898_0_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_0_gram26_run (by decide +kernel)

def box12898_0_gram0 : Tree 12 := .split 6 0x613021303260b29560323260 6 7 (108883598559678) box12898_0_gram1 box12898_0_gram26
private theorem box12898_0_gram0_checked : box12898_0_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_0_start = true :=
  Tree.checkToFrom_split_eq box12898_0_gram0_run box12898_0_gram0_left_eq box12898_0_gram0_right_eq box12898_0_gram1_checked box12898_0_gram26_checked

def box12898_0 : CoherenceTree 12 := .box box12898_0_gram0

theorem box12898_0_checked : box12898_0.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12898_0_gram0)
    box12898_0_start_eq box12898_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
