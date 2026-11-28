module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173))).map Grid.toRows)
private def box12898_13_gram2_run0 : Option (Grid 12) := box12898_13_gram2_run0Rows.map Grid.ofRows
private theorem box12898_13_gram2_run0_eq : (box12898_13_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173)) = box12898_13_gram2_run0 := by decide +kernel

private theorem box12898_13_gram2_run : box12898_13_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173) = box12898_13_gram2_run0 :=
  box12898_13_gram2_run0_eq

private def box12898_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram2_run0 0 0 6 7 (73001715535639) false).map Grid.toRows)
private def box12898_13_gram2_left : Option (Grid 12) := box12898_13_gram2_leftRows.map Grid.ofRows
private theorem box12898_13_gram2_left_eq : splitChild? row12898Orientation.signs box12898_13_gram2_run0 0 0 6 7 (73001715535639) false = box12898_13_gram2_left := by decide +kernel

private def box12898_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram2_run0 0 0 6 7 (73001715535639) true).map Grid.toRows)
private def box12898_13_gram2_right : Option (Grid 12) := box12898_13_gram2_rightRows.map Grid.ofRows
private theorem box12898_13_gram2_right_eq : splitChild? row12898Orientation.signs box12898_13_gram2_run0 0 0 6 7 (73001715535639) true = box12898_13_gram2_right := by decide +kernel

private theorem box12898_13_gram3_run : box12898_13_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram2_left

private def box12898_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram2_left 0 0 7 8 (74447340409643) false).map Grid.toRows)
private def box12898_13_gram3_left : Option (Grid 12) := box12898_13_gram3_leftRows.map Grid.ofRows
private theorem box12898_13_gram3_left_eq : splitChild? row12898Orientation.signs box12898_13_gram2_left 0 0 7 8 (74447340409643) false = box12898_13_gram3_left := by decide +kernel

private def box12898_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram2_left 0 0 7 8 (74447340409643) true).map Grid.toRows)
private def box12898_13_gram3_right : Option (Grid 12) := box12898_13_gram3_rightRows.map Grid.ofRows
private theorem box12898_13_gram3_right_eq : splitChild? row12898Orientation.signs box12898_13_gram2_left 0 0 7 8 (74447340409643) true = box12898_13_gram3_right := by decide +kernel

private def box12898_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram3_left.bind (run row12898Orientation.signs 6 0xa18787a1a87171a881a7a187))).map Grid.toRows)
private def box12898_13_gram4_run0 : Option (Grid 12) := box12898_13_gram4_run0Rows.map Grid.ofRows
private theorem box12898_13_gram4_run0_eq : (box12898_13_gram3_left.bind (run row12898Orientation.signs 6 0xa18787a1a87171a881a7a187)) = box12898_13_gram4_run0 := by decide +kernel

private theorem box12898_13_gram4_run : box12898_13_gram3_left.bind (run row12898Orientation.signs 6 0xa18787a1a87171a881a7a187) = box12898_13_gram4_run0 :=
  box12898_13_gram4_run0_eq

def box12898_13_gram4 : Tree 12 := .close 6 0xa18787a1a87171a881a7a187
private theorem box12898_13_gram4_checked : box12898_13_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram4_run (by decide +kernel)

private theorem box12898_13_gram5_run : box12898_13_gram3_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram3_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram3_right

private def box12898_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram3_right 0 0 6 7 (50342003818983) false).map Grid.toRows)
private def box12898_13_gram5_left : Option (Grid 12) := box12898_13_gram5_leftRows.map Grid.ofRows
private theorem box12898_13_gram5_left_eq : splitChild? row12898Orientation.signs box12898_13_gram3_right 0 0 6 7 (50342003818983) false = box12898_13_gram5_left := by decide +kernel

private def box12898_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram3_right 0 0 6 7 (50342003818983) true).map Grid.toRows)
private def box12898_13_gram5_right : Option (Grid 12) := box12898_13_gram5_rightRows.map Grid.ofRows
private theorem box12898_13_gram5_right_eq : splitChild? row12898Orientation.signs box12898_13_gram3_right 0 0 6 7 (50342003818983) true = box12898_13_gram5_right := by decide +kernel

private def box12898_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram5_left.bind (run row12898Orientation.signs 1 0x97a6))).map Grid.toRows)
private def box12898_13_gram6_run0 : Option (Grid 12) := box12898_13_gram6_run0Rows.map Grid.ofRows
private theorem box12898_13_gram6_run0_eq : (box12898_13_gram5_left.bind (run row12898Orientation.signs 1 0x97a6)) = box12898_13_gram6_run0 := by decide +kernel

private theorem box12898_13_gram6_run : box12898_13_gram5_left.bind (run row12898Orientation.signs 1 0x97a6) = box12898_13_gram6_run0 :=
  box12898_13_gram6_run0_eq

private def box12898_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram6_run0 0 0 7 8 (95829129543431) false).map Grid.toRows)
private def box12898_13_gram6_left : Option (Grid 12) := box12898_13_gram6_leftRows.map Grid.ofRows
private theorem box12898_13_gram6_left_eq : splitChild? row12898Orientation.signs box12898_13_gram6_run0 0 0 7 8 (95829129543431) false = box12898_13_gram6_left := by decide +kernel

private def box12898_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram6_run0 0 0 7 8 (95829129543431) true).map Grid.toRows)
private def box12898_13_gram6_right : Option (Grid 12) := box12898_13_gram6_rightRows.map Grid.ofRows
private theorem box12898_13_gram6_right_eq : splitChild? row12898Orientation.signs box12898_13_gram6_run0 0 0 7 8 (95829129543431) true = box12898_13_gram6_right := by decide +kernel

private def box12898_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram6_left.bind (run row12898Orientation.signs 15 0x3260618763b860b86198b6879176b673b07361a8619881a7b38797867083))).map Grid.toRows)
private def box12898_13_gram7_run0 : Option (Grid 12) := box12898_13_gram7_run0Rows.map Grid.ofRows
private theorem box12898_13_gram7_run0_eq : (box12898_13_gram6_left.bind (run row12898Orientation.signs 15 0x3260618763b860b86198b6879176b673b07361a8619881a7b38797867083)) = box12898_13_gram7_run0 := by decide +kernel

private theorem box12898_13_gram7_run : box12898_13_gram6_left.bind (run row12898Orientation.signs 15 0x3260618763b860b86198b6879176b673b07361a8619881a7b38797867083) = box12898_13_gram7_run0 :=
  box12898_13_gram7_run0_eq

private def box12898_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram7_run0 0 0 6 7 (39012147960655) false).map Grid.toRows)
private def box12898_13_gram7_left : Option (Grid 12) := box12898_13_gram7_leftRows.map Grid.ofRows
private theorem box12898_13_gram7_left_eq : splitChild? row12898Orientation.signs box12898_13_gram7_run0 0 0 6 7 (39012147960655) false = box12898_13_gram7_left := by decide +kernel

private def box12898_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram7_run0 0 0 6 7 (39012147960655) true).map Grid.toRows)
private def box12898_13_gram7_right : Option (Grid 12) := box12898_13_gram7_rightRows.map Grid.ofRows
private theorem box12898_13_gram7_right_eq : splitChild? row12898Orientation.signs box12898_13_gram7_run0 0 0 6 7 (39012147960655) true = box12898_13_gram7_right := by decide +kernel

private def box12898_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram7_left.bind (run row12898Orientation.signs 16 0x703171a881a7a187a8968796a97670636032321063b8b68797a6978621767263))).map Grid.toRows)
private def box12898_13_gram8_run0 : Option (Grid 12) := box12898_13_gram8_run0Rows.map Grid.ofRows
private theorem box12898_13_gram8_run0_eq : (box12898_13_gram7_left.bind (run row12898Orientation.signs 16 0x703171a881a7a187a8968796a97670636032321063b8b68797a6978621767263)) = box12898_13_gram8_run0 := by decide +kernel

private theorem box12898_13_gram8_run : box12898_13_gram7_left.bind (run row12898Orientation.signs 16 0x703171a881a7a187a8968796a97670636032321063b8b68797a6978621767263) = box12898_13_gram8_run0 :=
  box12898_13_gram8_run0_eq

def box12898_13_gram8 : Tree 12 := .close 16 0x703171a881a7a187a8968796a97670636032321063b8b68797a6978621767263
private theorem box12898_13_gram8_checked : box12898_13_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram8_run (by decide +kernel)

private def box12898_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram7_right.bind (run row12898Orientation.signs 2 0x97a69786))).map Grid.toRows)
private def box12898_13_gram9_run0 : Option (Grid 12) := box12898_13_gram9_run0Rows.map Grid.ofRows
private theorem box12898_13_gram9_run0_eq : (box12898_13_gram7_right.bind (run row12898Orientation.signs 2 0x97a69786)) = box12898_13_gram9_run0 := by decide +kernel

private theorem box12898_13_gram9_run : box12898_13_gram7_right.bind (run row12898Orientation.signs 2 0x97a69786) = box12898_13_gram9_run0 :=
  box12898_13_gram9_run0_eq

def box12898_13_gram9 : Tree 12 := .close 2 0x97a69786
private theorem box12898_13_gram9_checked : box12898_13_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram9_run (by decide +kernel)

def box12898_13_gram7 : Tree 12 := .split 15 0x3260618763b860b86198b6879176b673b07361a8619881a7b38797867083 6 7 (39012147960655) box12898_13_gram8 box12898_13_gram9
private theorem box12898_13_gram7_checked : box12898_13_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram7_run box12898_13_gram7_left_eq box12898_13_gram7_right_eq box12898_13_gram8_checked box12898_13_gram9_checked

private def box12898_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram6_right.bind (run row12898Orientation.signs 9 0x978697837063938663b8b687b673b3876387))).map Grid.toRows)
private def box12898_13_gram10_run0 : Option (Grid 12) := box12898_13_gram10_run0Rows.map Grid.ofRows
private theorem box12898_13_gram10_run0_eq : (box12898_13_gram6_right.bind (run row12898Orientation.signs 9 0x978697837063938663b8b687b673b3876387)) = box12898_13_gram10_run0 := by decide +kernel

private theorem box12898_13_gram10_run : box12898_13_gram6_right.bind (run row12898Orientation.signs 9 0x978697837063938663b8b687b673b3876387) = box12898_13_gram10_run0 :=
  box12898_13_gram10_run0_eq

private def box12898_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram10_run0 0 0 6 7 (39012147960655) false).map Grid.toRows)
private def box12898_13_gram10_left : Option (Grid 12) := box12898_13_gram10_leftRows.map Grid.ofRows
private theorem box12898_13_gram10_left_eq : splitChild? row12898Orientation.signs box12898_13_gram10_run0 0 0 6 7 (39012147960655) false = box12898_13_gram10_left := by decide +kernel

private def box12898_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram10_run0 0 0 6 7 (39012147960655) true).map Grid.toRows)
private def box12898_13_gram10_right : Option (Grid 12) := box12898_13_gram10_rightRows.map Grid.ofRows
private theorem box12898_13_gram10_right_eq : splitChild? row12898Orientation.signs box12898_13_gram10_run0 0 0 6 7 (39012147960655) true = box12898_13_gram10_right := by decide +kernel

private def box12898_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram10_left.bind (run row12898Orientation.signs 22 0x987697a4769474838496749697a4a96464a36493649843b784967496a376937664a363b8b68797a69786a376))).map Grid.toRows)
private def box12898_13_gram11_run0 : Option (Grid 12) := box12898_13_gram11_run0Rows.map Grid.ofRows
private theorem box12898_13_gram11_run0_eq : (box12898_13_gram10_left.bind (run row12898Orientation.signs 22 0x987697a4769474838496749697a4a96464a36493649843b784967496a376937664a363b8b68797a69786a376)) = box12898_13_gram11_run0 := by decide +kernel

private theorem box12898_13_gram11_run : box12898_13_gram10_left.bind (run row12898Orientation.signs 22 0x987697a4769474838496749697a4a96464a36493649843b784967496a376937664a363b8b68797a69786a376) = box12898_13_gram11_run0 :=
  box12898_13_gram11_run0_eq

def box12898_13_gram11 : Tree 12 := .close 22 0x987697a4769474838496749697a4a96464a36493649843b784967496a376937664a363b8b68797a69786a376
private theorem box12898_13_gram11_checked : box12898_13_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram11_run (by decide +kernel)

private def box12898_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram10_right.bind (run row12898Orientation.signs 27 0x765353626532321075b953b963b893b753b765972197b987b687b3878796927672957263326075b963b8b697b987608797a69786a976))).map Grid.toRows)
private def box12898_13_gram12_run0 : Option (Grid 12) := box12898_13_gram12_run0Rows.map Grid.ofRows
private theorem box12898_13_gram12_run0_eq : (box12898_13_gram10_right.bind (run row12898Orientation.signs 27 0x765353626532321075b953b963b893b753b765972197b987b687b3878796927672957263326075b963b8b697b987608797a69786a976)) = box12898_13_gram12_run0 := by decide +kernel

private theorem box12898_13_gram12_run : box12898_13_gram10_right.bind (run row12898Orientation.signs 27 0x765353626532321075b953b963b893b753b765972197b987b687b3878796927672957263326075b963b8b697b987608797a69786a976) = box12898_13_gram12_run0 :=
  box12898_13_gram12_run0_eq

def box12898_13_gram12 : Tree 12 := .close 27 0x765353626532321075b953b963b893b753b765972197b987b687b3878796927672957263326075b963b8b697b987608797a69786a976
private theorem box12898_13_gram12_checked : box12898_13_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram12_run (by decide +kernel)

def box12898_13_gram10 : Tree 12 := .split 9 0x978697837063938663b8b687b673b3876387 6 7 (39012147960655) box12898_13_gram11 box12898_13_gram12
private theorem box12898_13_gram10_checked : box12898_13_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram10_run box12898_13_gram10_left_eq box12898_13_gram10_right_eq box12898_13_gram11_checked box12898_13_gram12_checked

def box12898_13_gram6 : Tree 12 := .split 1 0x97a6 7 8 (95829129543431) box12898_13_gram7 box12898_13_gram10
private theorem box12898_13_gram6_checked : box12898_13_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram6_run box12898_13_gram6_left_eq box12898_13_gram6_right_eq box12898_13_gram7_checked box12898_13_gram10_checked

private theorem box12898_13_gram13_run : box12898_13_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram5_right

private def box12898_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram5_right 0 0 7 8 (95829129543431) false).map Grid.toRows)
private def box12898_13_gram13_left : Option (Grid 12) := box12898_13_gram13_leftRows.map Grid.ofRows
private theorem box12898_13_gram13_left_eq : splitChild? row12898Orientation.signs box12898_13_gram5_right 0 0 7 8 (95829129543431) false = box12898_13_gram13_left := by decide +kernel

private def box12898_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram5_right 0 0 7 8 (95829129543431) true).map Grid.toRows)
private def box12898_13_gram13_right : Option (Grid 12) := box12898_13_gram13_rightRows.map Grid.ofRows
private theorem box12898_13_gram13_right_eq : splitChild? row12898Orientation.signs box12898_13_gram5_right 0 0 7 8 (95829129543431) true = box12898_13_gram13_right := by decide +kernel

private def box12898_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram13_left.bind (run row12898Orientation.signs 6 0x817371a881a7a187a8768173))).map Grid.toRows)
private def box12898_13_gram14_run0 : Option (Grid 12) := box12898_13_gram14_run0Rows.map Grid.ofRows
private theorem box12898_13_gram14_run0_eq : (box12898_13_gram13_left.bind (run row12898Orientation.signs 6 0x817371a881a7a187a8768173)) = box12898_13_gram14_run0 := by decide +kernel

private theorem box12898_13_gram14_run : box12898_13_gram13_left.bind (run row12898Orientation.signs 6 0x817371a881a7a187a8768173) = box12898_13_gram14_run0 :=
  box12898_13_gram14_run0_eq

def box12898_13_gram14 : Tree 12 := .close 6 0x817371a881a7a187a8768173
private theorem box12898_13_gram14_checked : box12898_13_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram14_run (by decide +kernel)

private def box12898_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram13_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_13_gram15_run0 : Option (Grid 12) := box12898_13_gram15_run0Rows.map Grid.ofRows
private theorem box12898_13_gram15_run0_eq : (box12898_13_gram13_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_13_gram15_run0 := by decide +kernel

private theorem box12898_13_gram15_run : box12898_13_gram13_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_13_gram15_run0 :=
  box12898_13_gram15_run0_eq

private def box12898_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram15_run0 0 0 6 7 (61671859677311) false).map Grid.toRows)
private def box12898_13_gram15_left : Option (Grid 12) := box12898_13_gram15_leftRows.map Grid.ofRows
private theorem box12898_13_gram15_left_eq : splitChild? row12898Orientation.signs box12898_13_gram15_run0 0 0 6 7 (61671859677311) false = box12898_13_gram15_left := by decide +kernel

private def box12898_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram15_run0 0 0 6 7 (61671859677311) true).map Grid.toRows)
private def box12898_13_gram15_right : Option (Grid 12) := box12898_13_gram15_rightRows.map Grid.ofRows
private theorem box12898_13_gram15_right_eq : splitChild? row12898Orientation.signs box12898_13_gram15_run0 0 0 6 7 (61671859677311) true = box12898_13_gram15_right := by decide +kernel

private def box12898_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram15_left.bind (run row12898Orientation.signs 25 0x76a8a8968796a976a963a97163b8b697b987938797a693a6a97687969786a376978363b893b7b6879783b67393b7638797a6))).map Grid.toRows)
private def box12898_13_gram16_run0 : Option (Grid 12) := box12898_13_gram16_run0Rows.map Grid.ofRows
private theorem box12898_13_gram16_run0_eq : (box12898_13_gram15_left.bind (run row12898Orientation.signs 25 0x76a8a8968796a976a963a97163b8b697b987938797a693a6a97687969786a376978363b893b7b6879783b67393b7638797a6)) = box12898_13_gram16_run0 := by decide +kernel

private theorem box12898_13_gram16_run : box12898_13_gram15_left.bind (run row12898Orientation.signs 25 0x76a8a8968796a976a963a97163b8b697b987938797a693a6a97687969786a376978363b893b7b6879783b67393b7638797a6) = box12898_13_gram16_run0 :=
  box12898_13_gram16_run0_eq

def box12898_13_gram16 : Tree 12 := .close 25 0x76a8a8968796a976a963a97163b8b697b987938797a693a6a97687969786a376978363b893b7b6879783b67393b7638797a6
private theorem box12898_13_gram16_checked : box12898_13_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram16_run (by decide +kernel)

private def box12898_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram15_right.bind (run row12898Orientation.signs 3 0x93b797a6a376))).map Grid.toRows)
private def box12898_13_gram17_run0 : Option (Grid 12) := box12898_13_gram17_run0Rows.map Grid.ofRows
private theorem box12898_13_gram17_run0_eq : (box12898_13_gram15_right.bind (run row12898Orientation.signs 3 0x93b797a6a376)) = box12898_13_gram17_run0 := by decide +kernel

private theorem box12898_13_gram17_run : box12898_13_gram15_right.bind (run row12898Orientation.signs 3 0x93b797a6a376) = box12898_13_gram17_run0 :=
  box12898_13_gram17_run0_eq

private def box12898_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram17_run0 0 0 7 8 (106520024110325) false).map Grid.toRows)
private def box12898_13_gram17_left : Option (Grid 12) := box12898_13_gram17_leftRows.map Grid.ofRows
private theorem box12898_13_gram17_left_eq : splitChild? row12898Orientation.signs box12898_13_gram17_run0 0 0 7 8 (106520024110325) false = box12898_13_gram17_left := by decide +kernel

private def box12898_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram17_run0 0 0 7 8 (106520024110325) true).map Grid.toRows)
private def box12898_13_gram17_right : Option (Grid 12) := box12898_13_gram17_rightRows.map Grid.ofRows
private theorem box12898_13_gram17_right_eq : splitChild? row12898Orientation.signs box12898_13_gram17_run0 0 0 7 8 (106520024110325) true = box12898_13_gram17_right := by decide +kernel

private def box12898_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram17_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783))).map Grid.toRows)
private def box12898_13_gram18_run0 : Option (Grid 12) := box12898_13_gram18_run0Rows.map Grid.ofRows
private theorem box12898_13_gram18_run0_eq : (box12898_13_gram17_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783)) = box12898_13_gram18_run0 := by decide +kernel

private theorem box12898_13_gram18_run : box12898_13_gram17_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783) = box12898_13_gram18_run0 :=
  box12898_13_gram18_run0_eq

def box12898_13_gram18 : Tree 12 := .close 5 0x97a6a9869786a8769783
private theorem box12898_13_gram18_checked : box12898_13_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram18_run (by decide +kernel)

private def box12898_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram17_right.bind (run row12898Orientation.signs 32 0x63212130612032106197219797a692767295a98372632130321075b997a6b986a976a3769376217661a360a3718361837263a063a03163b8b687978681a39783b67393b7b387a3876387))).map Grid.toRows)
private def box12898_13_gram19_run0 : Option (Grid 12) := box12898_13_gram19_run0Rows.map Grid.ofRows
private theorem box12898_13_gram19_run0_eq : (box12898_13_gram17_right.bind (run row12898Orientation.signs 32 0x63212130612032106197219797a692767295a98372632130321075b997a6b986a976a3769376217661a360a3718361837263a063a03163b8b687978681a39783b67393b7b387a3876387)) = box12898_13_gram19_run0 := by decide +kernel

private def box12898_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram19_run0.bind (run row12898Orientation.signs 5 0x63212130612032106197))).map Grid.toRows)
private def box12898_13_gram19_run32 : Option (Grid 12) := box12898_13_gram19_run32Rows.map Grid.ofRows
private theorem box12898_13_gram19_run32_eq : (box12898_13_gram19_run0.bind (run row12898Orientation.signs 5 0x63212130612032106197)) = box12898_13_gram19_run32 := by decide +kernel

private theorem box12898_13_gram19_run : box12898_13_gram17_right.bind (run row12898Orientation.signs 37 0x63212130612032106197219797a692767295a98372632130321075b997a6b986a976a3769376217661a360a3718361837263a063a03163b8b687978681a39783b67393b7b387a3876387) = box12898_13_gram19_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x63212130612032106197219797a692767295a98372632130321075b997a6b986a976a3769376217661a360a3718361837263a063a03163b8b687978681a39783b67393b7b387a3876387 box12898_13_gram19_run0_eq (box12898_13_gram19_run32_eq)

def box12898_13_gram19 : Tree 12 := .close 37 0x63212130612032106197219797a692767295a98372632130321075b997a6b986a976a3769376217661a360a3718361837263a063a03163b8b687978681a39783b67393b7b387a3876387
private theorem box12898_13_gram19_checked : box12898_13_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram19_run (by decide +kernel)

def box12898_13_gram17 : Tree 12 := .split 3 0x93b797a6a376 7 8 (106520024110325) box12898_13_gram18 box12898_13_gram19
private theorem box12898_13_gram17_checked : box12898_13_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram17_run box12898_13_gram17_left_eq box12898_13_gram17_right_eq box12898_13_gram18_checked box12898_13_gram19_checked

def box12898_13_gram15 : Tree 12 := .split 1 0xb387 6 7 (61671859677311) box12898_13_gram16 box12898_13_gram17
private theorem box12898_13_gram15_checked : box12898_13_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram15_run box12898_13_gram15_left_eq box12898_13_gram15_right_eq box12898_13_gram16_checked box12898_13_gram17_checked

def box12898_13_gram13 : Tree 12 := .split 0 0x0 7 8 (95829129543431) box12898_13_gram14 box12898_13_gram15
private theorem box12898_13_gram13_checked : box12898_13_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram13_run box12898_13_gram13_left_eq box12898_13_gram13_right_eq box12898_13_gram14_checked box12898_13_gram15_checked

def box12898_13_gram5 : Tree 12 := .split 0 0x0 6 7 (50342003818983) box12898_13_gram6 box12898_13_gram13
private theorem box12898_13_gram5_checked : box12898_13_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram5_run box12898_13_gram5_left_eq box12898_13_gram5_right_eq box12898_13_gram6_checked box12898_13_gram13_checked

def box12898_13_gram3 : Tree 12 := .split 0 0x0 7 8 (74447340409643) box12898_13_gram4 box12898_13_gram5
private theorem box12898_13_gram3_checked : box12898_13_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram3_run box12898_13_gram3_left_eq box12898_13_gram3_right_eq box12898_13_gram4_checked box12898_13_gram5_checked

private def box12898_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram2_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_13_gram20_run0 : Option (Grid 12) := box12898_13_gram20_run0Rows.map Grid.ofRows
private theorem box12898_13_gram20_run0_eq : (box12898_13_gram2_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_13_gram20_run0 := by decide +kernel

private theorem box12898_13_gram20_run : box12898_13_gram2_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_13_gram20_run0 :=
  box12898_13_gram20_run0_eq

private def box12898_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram20_run0 0 0 7 8 (74447340409643) false).map Grid.toRows)
private def box12898_13_gram20_left : Option (Grid 12) := box12898_13_gram20_leftRows.map Grid.ofRows
private theorem box12898_13_gram20_left_eq : splitChild? row12898Orientation.signs box12898_13_gram20_run0 0 0 7 8 (74447340409643) false = box12898_13_gram20_left := by decide +kernel

private def box12898_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram20_run0 0 0 7 8 (74447340409643) true).map Grid.toRows)
private def box12898_13_gram20_right : Option (Grid 12) := box12898_13_gram20_rightRows.map Grid.ofRows
private theorem box12898_13_gram20_right_eq : splitChild? row12898Orientation.signs box12898_13_gram20_run0 0 0 7 8 (74447340409643) true = box12898_13_gram20_right := by decide +kernel

private def box12898_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram20_left.bind (run row12898Orientation.signs 6 0xa18787a1a87171a881a7a187))).map Grid.toRows)
private def box12898_13_gram21_run0 : Option (Grid 12) := box12898_13_gram21_run0Rows.map Grid.ofRows
private theorem box12898_13_gram21_run0_eq : (box12898_13_gram20_left.bind (run row12898Orientation.signs 6 0xa18787a1a87171a881a7a187)) = box12898_13_gram21_run0 := by decide +kernel

private theorem box12898_13_gram21_run : box12898_13_gram20_left.bind (run row12898Orientation.signs 6 0xa18787a1a87171a881a7a187) = box12898_13_gram21_run0 :=
  box12898_13_gram21_run0_eq

def box12898_13_gram21 : Tree 12 := .close 6 0xa18787a1a87171a881a7a187
private theorem box12898_13_gram21_checked : box12898_13_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram21_run (by decide +kernel)

private theorem box12898_13_gram22_run : box12898_13_gram20_right.bind (run row12898Orientation.signs 0 0x0) = box12898_13_gram20_right :=
  run_from_zero row12898Orientation.signs 0 box12898_13_gram20_right

private def box12898_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram20_right 0 0 6 7 (95661427252294) false).map Grid.toRows)
private def box12898_13_gram22_left : Option (Grid 12) := box12898_13_gram22_leftRows.map Grid.ofRows
private theorem box12898_13_gram22_left_eq : splitChild? row12898Orientation.signs box12898_13_gram20_right 0 0 6 7 (95661427252294) false = box12898_13_gram22_left := by decide +kernel

private def box12898_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram20_right 0 0 6 7 (95661427252294) true).map Grid.toRows)
private def box12898_13_gram22_right : Option (Grid 12) := box12898_13_gram22_rightRows.map Grid.ofRows
private theorem box12898_13_gram22_right_eq : splitChild? row12898Orientation.signs box12898_13_gram20_right 0 0 6 7 (95661427252294) true = box12898_13_gram22_right := by decide +kernel

private def box12898_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram22_left.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_13_gram23_run0 : Option (Grid 12) := box12898_13_gram23_run0Rows.map Grid.ofRows
private theorem box12898_13_gram23_run0_eq : (box12898_13_gram22_left.bind (run row12898Orientation.signs 1 0xa376)) = box12898_13_gram23_run0 := by decide +kernel

private theorem box12898_13_gram23_run : box12898_13_gram22_left.bind (run row12898Orientation.signs 1 0xa376) = box12898_13_gram23_run0 :=
  box12898_13_gram23_run0_eq

private def box12898_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram23_run0 0 0 7 8 (95829129543431) false).map Grid.toRows)
private def box12898_13_gram23_left : Option (Grid 12) := box12898_13_gram23_leftRows.map Grid.ofRows
private theorem box12898_13_gram23_left_eq : splitChild? row12898Orientation.signs box12898_13_gram23_run0 0 0 7 8 (95829129543431) false = box12898_13_gram23_left := by decide +kernel

private def box12898_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram23_run0 0 0 7 8 (95829129543431) true).map Grid.toRows)
private def box12898_13_gram23_right : Option (Grid 12) := box12898_13_gram23_rightRows.map Grid.ofRows
private theorem box12898_13_gram23_right_eq : splitChild? row12898Orientation.signs box12898_13_gram23_run0 0 0 7 8 (95829129543431) true = box12898_13_gram23_right := by decide +kernel

private def box12898_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram23_left.bind (run row12898Orientation.signs 7 0x873171a881a7a18781a3a3878173))).map Grid.toRows)
private def box12898_13_gram24_run0 : Option (Grid 12) := box12898_13_gram24_run0Rows.map Grid.ofRows
private theorem box12898_13_gram24_run0_eq : (box12898_13_gram23_left.bind (run row12898Orientation.signs 7 0x873171a881a7a18781a3a3878173)) = box12898_13_gram24_run0 := by decide +kernel

private theorem box12898_13_gram24_run : box12898_13_gram23_left.bind (run row12898Orientation.signs 7 0x873171a881a7a18781a3a3878173) = box12898_13_gram24_run0 :=
  box12898_13_gram24_run0_eq

def box12898_13_gram24 : Tree 12 := .close 7 0x873171a881a7a18781a3a3878173
private theorem box12898_13_gram24_checked : box12898_13_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram24_run (by decide +kernel)

private def box12898_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram23_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_13_gram25_run0 : Option (Grid 12) := box12898_13_gram25_run0Rows.map Grid.ofRows
private theorem box12898_13_gram25_run0_eq : (box12898_13_gram23_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_13_gram25_run0 := by decide +kernel

private theorem box12898_13_gram25_run : box12898_13_gram23_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_13_gram25_run0 :=
  box12898_13_gram25_run0_eq

private def box12898_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram25_run0 0 0 6 7 (84331571393966) false).map Grid.toRows)
private def box12898_13_gram25_left : Option (Grid 12) := box12898_13_gram25_leftRows.map Grid.ofRows
private theorem box12898_13_gram25_left_eq : splitChild? row12898Orientation.signs box12898_13_gram25_run0 0 0 6 7 (84331571393966) false = box12898_13_gram25_left := by decide +kernel

private def box12898_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram25_run0 0 0 6 7 (84331571393966) true).map Grid.toRows)
private def box12898_13_gram25_right : Option (Grid 12) := box12898_13_gram25_rightRows.map Grid.ofRows
private theorem box12898_13_gram25_right_eq : splitChild? row12898Orientation.signs box12898_13_gram25_run0 0 0 6 7 (84331571393966) true = box12898_13_gram25_right := by decide +kernel

private def box12898_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram25_left.bind (run row12898Orientation.signs 4 0xb183619881a3a376))).map Grid.toRows)
private def box12898_13_gram26_run0 : Option (Grid 12) := box12898_13_gram26_run0Rows.map Grid.ofRows
private theorem box12898_13_gram26_run0_eq : (box12898_13_gram25_left.bind (run row12898Orientation.signs 4 0xb183619881a3a376)) = box12898_13_gram26_run0 := by decide +kernel

private theorem box12898_13_gram26_run : box12898_13_gram25_left.bind (run row12898Orientation.signs 4 0xb183619881a3a376) = box12898_13_gram26_run0 :=
  box12898_13_gram26_run0_eq

private def box12898_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram26_run0 0 0 7 8 (106520024110325) false).map Grid.toRows)
private def box12898_13_gram26_left : Option (Grid 12) := box12898_13_gram26_leftRows.map Grid.ofRows
private theorem box12898_13_gram26_left_eq : splitChild? row12898Orientation.signs box12898_13_gram26_run0 0 0 7 8 (106520024110325) false = box12898_13_gram26_left := by decide +kernel

private def box12898_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram26_run0 0 0 7 8 (106520024110325) true).map Grid.toRows)
private def box12898_13_gram26_right : Option (Grid 12) := box12898_13_gram26_rightRows.map Grid.ofRows
private theorem box12898_13_gram26_right_eq : splitChild? row12898Orientation.signs box12898_13_gram26_run0 0 0 7 8 (106520024110325) true = box12898_13_gram26_right := by decide +kernel

private def box12898_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram26_left.bind (run row12898Orientation.signs 23 0x708660737063603270818031321063b871a881a7b687217681a3b673726371a861a7b387a3876387a18771838173))).map Grid.toRows)
private def box12898_13_gram27_run0 : Option (Grid 12) := box12898_13_gram27_run0Rows.map Grid.ofRows
private theorem box12898_13_gram27_run0_eq : (box12898_13_gram26_left.bind (run row12898Orientation.signs 23 0x708660737063603270818031321063b871a881a7b687217681a3b673726371a861a7b387a3876387a18771838173)) = box12898_13_gram27_run0 := by decide +kernel

private theorem box12898_13_gram27_run : box12898_13_gram26_left.bind (run row12898Orientation.signs 23 0x708660737063603270818031321063b871a881a7b687217681a3b673726371a861a7b387a3876387a18771838173) = box12898_13_gram27_run0 :=
  box12898_13_gram27_run0_eq

def box12898_13_gram27 : Tree 12 := .close 23 0x708660737063603270818031321063b871a881a7b687217681a3b673726371a861a7b387a3876387a18771838173
private theorem box12898_13_gram27_checked : box12898_13_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram27_run (by decide +kernel)

private def box12898_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram26_right.bind (run row12898Orientation.signs 32 0x6321213061203210217672636032603121306120321021767263603221303210217672632130321021b9918797a6a98397832130321021b993b7918797a69176a983978360312130321021b961a7b1837183619893b681a391b2b687b387a387b1879786))).map Grid.toRows)
private def box12898_13_gram28_run0 : Option (Grid 12) := box12898_13_gram28_run0Rows.map Grid.ofRows
private theorem box12898_13_gram28_run0_eq : (box12898_13_gram26_right.bind (run row12898Orientation.signs 32 0x6321213061203210217672636032603121306120321021767263603221303210217672632130321021b9918797a6a98397832130321021b993b7918797a69176a983978360312130321021b961a7b1837183619893b681a391b2b687b387a387b1879786)) = box12898_13_gram28_run0 := by decide +kernel

private def box12898_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram28_run0.bind (run row12898Orientation.signs 18 0x632121306120321021767263603260312130612032102176726360322130321021767263))).map Grid.toRows)
private def box12898_13_gram28_run32 : Option (Grid 12) := box12898_13_gram28_run32Rows.map Grid.ofRows
private theorem box12898_13_gram28_run32_eq : (box12898_13_gram28_run0.bind (run row12898Orientation.signs 18 0x632121306120321021767263603260312130612032102176726360322130321021767263)) = box12898_13_gram28_run32 := by decide +kernel

private theorem box12898_13_gram28_run : box12898_13_gram26_right.bind (run row12898Orientation.signs 50 0x6321213061203210217672636032603121306120321021767263603221303210217672632130321021b9918797a6a98397832130321021b993b7918797a69176a983978360312130321021b961a7b1837183619893b681a391b2b687b387a387b1879786) = box12898_13_gram28_run32 :=
  run_from_eq row12898Orientation.signs 32 18 0x6321213061203210217672636032603121306120321021767263603221303210217672632130321021b9918797a6a98397832130321021b993b7918797a69176a983978360312130321021b961a7b1837183619893b681a391b2b687b387a387b1879786 box12898_13_gram28_run0_eq (box12898_13_gram28_run32_eq)

def box12898_13_gram28 : Tree 12 := .close 50 0x6321213061203210217672636032603121306120321021767263603221303210217672632130321021b9918797a6a98397832130321021b993b7918797a69176a983978360312130321021b961a7b1837183619893b681a391b2b687b387a387b1879786
private theorem box12898_13_gram28_checked : box12898_13_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram28_run (by decide +kernel)

def box12898_13_gram26 : Tree 12 := .split 4 0xb183619881a3a376 7 8 (106520024110325) box12898_13_gram27 box12898_13_gram28
private theorem box12898_13_gram26_checked : box12898_13_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram26_run box12898_13_gram26_left_eq box12898_13_gram26_right_eq box12898_13_gram27_checked box12898_13_gram28_checked

private def box12898_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram25_right.bind (run row12898Orientation.signs 5 0x619881a397a6a3767263))).map Grid.toRows)
private def box12898_13_gram29_run0 : Option (Grid 12) := box12898_13_gram29_run0Rows.map Grid.ofRows
private theorem box12898_13_gram29_run0_eq : (box12898_13_gram25_right.bind (run row12898Orientation.signs 5 0x619881a397a6a3767263)) = box12898_13_gram29_run0 := by decide +kernel

private theorem box12898_13_gram29_run : box12898_13_gram25_right.bind (run row12898Orientation.signs 5 0x619881a397a6a3767263) = box12898_13_gram29_run0 :=
  box12898_13_gram29_run0_eq

private def box12898_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram29_run0 0 0 7 8 (106520024110325) false).map Grid.toRows)
private def box12898_13_gram29_left : Option (Grid 12) := box12898_13_gram29_leftRows.map Grid.ofRows
private theorem box12898_13_gram29_left_eq : splitChild? row12898Orientation.signs box12898_13_gram29_run0 0 0 7 8 (106520024110325) false = box12898_13_gram29_left := by decide +kernel

private def box12898_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram29_run0 0 0 7 8 (106520024110325) true).map Grid.toRows)
private def box12898_13_gram29_right : Option (Grid 12) := box12898_13_gram29_rightRows.map Grid.ofRows
private theorem box12898_13_gram29_right_eq : splitChild? row12898Orientation.signs box12898_13_gram29_run0 0 0 7 8 (106520024110325) true = box12898_13_gram29_right := by decide +kernel

private def box12898_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram29_left.bind (run row12898Orientation.signs 32 0x612061a760a721767183603272b1a0817081a871b261b1802130321071a861a881a761a7217681a3b183b0738073703172b971a861a7b687b387a387a187718370838173))).map Grid.toRows)
private def box12898_13_gram30_run0 : Option (Grid 12) := box12898_13_gram30_run0Rows.map Grid.ofRows
private theorem box12898_13_gram30_run0_eq : (box12898_13_gram29_left.bind (run row12898Orientation.signs 32 0x612061a760a721767183603272b1a0817081a871b261b1802130321071a861a881a761a7217681a3b183b0738073703172b971a861a7b687b387a387a187718370838173)) = box12898_13_gram30_run0 := by decide +kernel

private def box12898_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram30_run0.bind (run row12898Orientation.signs 2 0x612061a7))).map Grid.toRows)
private def box12898_13_gram30_run32 : Option (Grid 12) := box12898_13_gram30_run32Rows.map Grid.ofRows
private theorem box12898_13_gram30_run32_eq : (box12898_13_gram30_run0.bind (run row12898Orientation.signs 2 0x612061a7)) = box12898_13_gram30_run32 := by decide +kernel

private theorem box12898_13_gram30_run : box12898_13_gram29_left.bind (run row12898Orientation.signs 34 0x612061a760a721767183603272b1a0817081a871b261b1802130321071a861a881a761a7217681a3b183b0738073703172b971a861a7b687b387a387a187718370838173) = box12898_13_gram30_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x612061a760a721767183603272b1a0817081a871b261b1802130321071a861a881a761a7217681a3b183b0738073703172b971a861a7b687b387a387a187718370838173 box12898_13_gram30_run0_eq (box12898_13_gram30_run32_eq)

def box12898_13_gram30 : Tree 12 := .close 34 0x612061a760a721767183603272b1a0817081a871b261b1802130321071a861a881a761a7217681a3b183b0738073703172b971a861a7b687b387a387a187718370838173
private theorem box12898_13_gram30_checked : box12898_13_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram30_run (by decide +kernel)

private def box12898_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram29_right.bind (run row12898Orientation.signs 25 0x312021767263321061a72176729571632130321021b961a7918797a6a983619893b6b183918393b7b687b387a38797867183))).map Grid.toRows)
private def box12898_13_gram31_run0 : Option (Grid 12) := box12898_13_gram31_run0Rows.map Grid.ofRows
private theorem box12898_13_gram31_run0_eq : (box12898_13_gram29_right.bind (run row12898Orientation.signs 25 0x312021767263321061a72176729571632130321021b961a7918797a6a983619893b6b183918393b7b687b387a38797867183)) = box12898_13_gram31_run0 := by decide +kernel

private theorem box12898_13_gram31_run : box12898_13_gram29_right.bind (run row12898Orientation.signs 25 0x312021767263321061a72176729571632130321021b961a7918797a6a983619893b6b183918393b7b687b387a38797867183) = box12898_13_gram31_run0 :=
  box12898_13_gram31_run0_eq

def box12898_13_gram31 : Tree 12 := .close 25 0x312021767263321061a72176729571632130321021b961a7918797a6a983619893b6b183918393b7b687b387a38797867183
private theorem box12898_13_gram31_checked : box12898_13_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram31_run (by decide +kernel)

def box12898_13_gram29 : Tree 12 := .split 5 0x619881a397a6a3767263 7 8 (106520024110325) box12898_13_gram30 box12898_13_gram31
private theorem box12898_13_gram29_checked : box12898_13_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram29_run box12898_13_gram29_left_eq box12898_13_gram29_right_eq box12898_13_gram30_checked box12898_13_gram31_checked

def box12898_13_gram25 : Tree 12 := .split 1 0xb387 6 7 (84331571393966) box12898_13_gram26 box12898_13_gram29
private theorem box12898_13_gram25_checked : box12898_13_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram25_run box12898_13_gram25_left_eq box12898_13_gram25_right_eq box12898_13_gram26_checked box12898_13_gram29_checked

def box12898_13_gram23 : Tree 12 := .split 1 0xa376 7 8 (95829129543431) box12898_13_gram24 box12898_13_gram25
private theorem box12898_13_gram23_checked : box12898_13_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram23_run box12898_13_gram23_left_eq box12898_13_gram23_right_eq box12898_13_gram24_checked box12898_13_gram25_checked

private def box12898_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram22_right.bind (run row12898Orientation.signs 4 0xa37663a761737263))).map Grid.toRows)
private def box12898_13_gram32_run0 : Option (Grid 12) := box12898_13_gram32_run0Rows.map Grid.ofRows
private theorem box12898_13_gram32_run0_eq : (box12898_13_gram22_right.bind (run row12898Orientation.signs 4 0xa37663a761737263)) = box12898_13_gram32_run0 := by decide +kernel

private theorem box12898_13_gram32_run : box12898_13_gram22_right.bind (run row12898Orientation.signs 4 0xa37663a761737263) = box12898_13_gram32_run0 :=
  box12898_13_gram32_run0_eq

private def box12898_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram32_run0 0 0 7 8 (95829129543431) false).map Grid.toRows)
private def box12898_13_gram32_left : Option (Grid 12) := box12898_13_gram32_leftRows.map Grid.ofRows
private theorem box12898_13_gram32_left_eq : splitChild? row12898Orientation.signs box12898_13_gram32_run0 0 0 7 8 (95829129543431) false = box12898_13_gram32_left := by decide +kernel

private def box12898_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram32_run0 0 0 7 8 (95829129543431) true).map Grid.toRows)
private def box12898_13_gram32_right : Option (Grid 12) := box12898_13_gram32_rightRows.map Grid.ofRows
private theorem box12898_13_gram32_right_eq : splitChild? row12898Orientation.signs box12898_13_gram32_run0 0 0 7 8 (95829129543431) true = box12898_13_gram32_right := by decide +kernel

private def box12898_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram32_left.bind (run row12898Orientation.signs 7 0x873171a881a7a18781a3a3878173))).map Grid.toRows)
private def box12898_13_gram33_run0 : Option (Grid 12) := box12898_13_gram33_run0Rows.map Grid.ofRows
private theorem box12898_13_gram33_run0_eq : (box12898_13_gram32_left.bind (run row12898Orientation.signs 7 0x873171a881a7a18781a3a3878173)) = box12898_13_gram33_run0 := by decide +kernel

private theorem box12898_13_gram33_run : box12898_13_gram32_left.bind (run row12898Orientation.signs 7 0x873171a881a7a18781a3a3878173) = box12898_13_gram33_run0 :=
  box12898_13_gram33_run0_eq

def box12898_13_gram33 : Tree 12 := .close 7 0x873171a881a7a18781a3a3878173
private theorem box12898_13_gram33_checked : box12898_13_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram33_run (by decide +kernel)

private def box12898_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram32_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_13_gram34_run0 : Option (Grid 12) := box12898_13_gram34_run0Rows.map Grid.ofRows
private theorem box12898_13_gram34_run0_eq : (box12898_13_gram32_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_13_gram34_run0 := by decide +kernel

private theorem box12898_13_gram34_run : box12898_13_gram32_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_13_gram34_run0 :=
  box12898_13_gram34_run0_eq

private def box12898_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram34_run0 0 0 6 7 (106991283110622) false).map Grid.toRows)
private def box12898_13_gram34_left : Option (Grid 12) := box12898_13_gram34_leftRows.map Grid.ofRows
private theorem box12898_13_gram34_left_eq : splitChild? row12898Orientation.signs box12898_13_gram34_run0 0 0 6 7 (106991283110622) false = box12898_13_gram34_left := by decide +kernel

private def box12898_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_13_gram34_run0 0 0 6 7 (106991283110622) true).map Grid.toRows)
private def box12898_13_gram34_right : Option (Grid 12) := box12898_13_gram34_rightRows.map Grid.ofRows
private theorem box12898_13_gram34_right_eq : splitChild? row12898Orientation.signs box12898_13_gram34_run0 0 0 6 7 (106991283110622) true = box12898_13_gram34_right := by decide +kernel

private def box12898_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram34_left.bind (run row12898Orientation.signs 17 0x216021306120321061a7217672957163603161a797a6a983619893b681a3b687a376))).map Grid.toRows)
private def box12898_13_gram35_run0 : Option (Grid 12) := box12898_13_gram35_run0Rows.map Grid.ofRows
private theorem box12898_13_gram35_run0_eq : (box12898_13_gram34_left.bind (run row12898Orientation.signs 17 0x216021306120321061a7217672957163603161a797a6a983619893b681a3b687a376)) = box12898_13_gram35_run0 := by decide +kernel

private theorem box12898_13_gram35_run : box12898_13_gram34_left.bind (run row12898Orientation.signs 17 0x216021306120321061a7217672957163603161a797a6a983619893b681a3b687a376) = box12898_13_gram35_run0 :=
  box12898_13_gram35_run0_eq

def box12898_13_gram35 : Tree 12 := .close 17 0x216021306120321061a7217672957163603161a797a6a983619893b681a3b687a376
private theorem box12898_13_gram35_checked : box12898_13_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box12898_13_gram35_run (by decide +kernel)

private def box12898_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_13_gram34_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_13_gram36_run0 : Option (Grid 12) := box12898_13_gram36_run0Rows.map Grid.ofRows
private theorem box12898_13_gram36_run0_eq : (box12898_13_gram34_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_13_gram36_run0 := by decide +kernel

private theorem box12898_13_gram36_run : box12898_13_gram34_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_13_gram36_run0 :=
  box12898_13_gram36_run0_eq

def box12898_13_gram36 : Tree 12 := .close 1 0x8076
private theorem box12898_13_gram36_checked : box12898_13_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box12898_13_gram36_run (by decide +kernel)

def box12898_13_gram34 : Tree 12 := .split 1 0xb387 6 7 (106991283110622) box12898_13_gram35 box12898_13_gram36
private theorem box12898_13_gram34_checked : box12898_13_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram34_run box12898_13_gram34_left_eq box12898_13_gram34_right_eq box12898_13_gram35_checked box12898_13_gram36_checked

def box12898_13_gram32 : Tree 12 := .split 4 0xa37663a761737263 7 8 (95829129543431) box12898_13_gram33 box12898_13_gram34
private theorem box12898_13_gram32_checked : box12898_13_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram32_run box12898_13_gram32_left_eq box12898_13_gram32_right_eq box12898_13_gram33_checked box12898_13_gram34_checked

def box12898_13_gram22 : Tree 12 := .split 0 0x0 6 7 (95661427252294) box12898_13_gram23 box12898_13_gram32
private theorem box12898_13_gram22_checked : box12898_13_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram22_run box12898_13_gram22_left_eq box12898_13_gram22_right_eq box12898_13_gram23_checked box12898_13_gram32_checked

def box12898_13_gram20 : Tree 12 := .split 1 0x6173 7 8 (74447340409643) box12898_13_gram21 box12898_13_gram22
private theorem box12898_13_gram20_checked : box12898_13_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram20_run box12898_13_gram20_left_eq box12898_13_gram20_right_eq box12898_13_gram21_checked box12898_13_gram22_checked

def box12898_13_gram2 : Tree 12 := .split 3 0x97b870838173 6 7 (73001715535639) box12898_13_gram3 box12898_13_gram20
theorem box12898_13_gram2_checked : box12898_13_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram2_run box12898_13_gram2_left_eq box12898_13_gram2_right_eq box12898_13_gram3_checked box12898_13_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
