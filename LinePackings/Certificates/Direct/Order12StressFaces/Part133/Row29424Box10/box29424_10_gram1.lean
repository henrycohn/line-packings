module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10.Bounds

/-! # Gram checks for row 29424 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720))).map Grid.toRows)
private def box29424_10_gram1_run0 : Option (Grid 12) := box29424_10_gram1_run0Rows.map Grid.ofRows
private theorem box29424_10_gram1_run0_eq : (box29424_10_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720)) = box29424_10_gram1_run0 := by decide +kernel

private theorem box29424_10_gram1_run : box29424_10_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720) = box29424_10_gram1_run0 :=
  box29424_10_gram1_run0_eq

private def box29424_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram1_run0 0 0 2 4 (-102570999380163) false).map Grid.toRows)
private def box29424_10_gram1_left : Option (Grid 12) := box29424_10_gram1_leftRows.map Grid.ofRows
private theorem box29424_10_gram1_left_eq : splitChild? row29424Orientation.signs box29424_10_gram1_run0 0 0 2 4 (-102570999380163) false = box29424_10_gram1_left := by decide +kernel

private def box29424_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram1_run0 0 0 2 4 (-102570999380163) true).map Grid.toRows)
private def box29424_10_gram1_right : Option (Grid 12) := box29424_10_gram1_rightRows.map Grid.ofRows
private theorem box29424_10_gram1_right_eq : splitChild? row29424Orientation.signs box29424_10_gram1_run0 0 0 2 4 (-102570999380163) true = box29424_10_gram1_right := by decide +kernel

private def box29424_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram1_left.bind (run row29424Orientation.signs 11 0x84728062423160218320812021748764847232408420))).map Grid.toRows)
private def box29424_10_gram2_run0 : Option (Grid 12) := box29424_10_gram2_run0Rows.map Grid.ofRows
private theorem box29424_10_gram2_run0_eq : (box29424_10_gram1_left.bind (run row29424Orientation.signs 11 0x84728062423160218320812021748764847232408420)) = box29424_10_gram2_run0 := by decide +kernel

private theorem box29424_10_gram2_run : box29424_10_gram1_left.bind (run row29424Orientation.signs 11 0x84728062423160218320812021748764847232408420) = box29424_10_gram2_run0 :=
  box29424_10_gram2_run0_eq

private def box29424_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram2_run0 0 0 0 8 (90654974651738) false).map Grid.toRows)
private def box29424_10_gram2_left : Option (Grid 12) := box29424_10_gram2_leftRows.map Grid.ofRows
private theorem box29424_10_gram2_left_eq : splitChild? row29424Orientation.signs box29424_10_gram2_run0 0 0 0 8 (90654974651738) false = box29424_10_gram2_left := by decide +kernel

private def box29424_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram2_run0 0 0 0 8 (90654974651738) true).map Grid.toRows)
private def box29424_10_gram2_right : Option (Grid 12) := box29424_10_gram2_rightRows.map Grid.ofRows
private theorem box29424_10_gram2_right_eq : splitChild? row29424Orientation.signs box29424_10_gram2_run0 0 0 0 8 (90654974651738) true = box29424_10_gram2_right := by decide +kernel

private def box29424_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram2_left.bind (run row29424Orientation.signs 4 0x8472428087408420))).map Grid.toRows)
private def box29424_10_gram3_run0 : Option (Grid 12) := box29424_10_gram3_run0Rows.map Grid.ofRows
private theorem box29424_10_gram3_run0_eq : (box29424_10_gram2_left.bind (run row29424Orientation.signs 4 0x8472428087408420)) = box29424_10_gram3_run0 := by decide +kernel

private theorem box29424_10_gram3_run : box29424_10_gram2_left.bind (run row29424Orientation.signs 4 0x8472428087408420) = box29424_10_gram3_run0 :=
  box29424_10_gram3_run0_eq

def box29424_10_gram3 : Tree 12 := .close 4 0x8472428087408420
private theorem box29424_10_gram3_checked : box29424_10_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram3_run (by decide +kernel)

private def box29424_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram2_right.bind (run row29424Orientation.signs 12 0xa28784708740a082708287408470a2879083708287408340))).map Grid.toRows)
private def box29424_10_gram4_run0 : Option (Grid 12) := box29424_10_gram4_run0Rows.map Grid.ofRows
private theorem box29424_10_gram4_run0_eq : (box29424_10_gram2_right.bind (run row29424Orientation.signs 12 0xa28784708740a082708287408470a2879083708287408340)) = box29424_10_gram4_run0 := by decide +kernel

private theorem box29424_10_gram4_run : box29424_10_gram2_right.bind (run row29424Orientation.signs 12 0xa28784708740a082708287408470a2879083708287408340) = box29424_10_gram4_run0 :=
  box29424_10_gram4_run0_eq

private def box29424_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram4_run0 0 0 2 4 (-128077457877579) false).map Grid.toRows)
private def box29424_10_gram4_left : Option (Grid 12) := box29424_10_gram4_leftRows.map Grid.ofRows
private theorem box29424_10_gram4_left_eq : splitChild? row29424Orientation.signs box29424_10_gram4_run0 0 0 2 4 (-128077457877579) false = box29424_10_gram4_left := by decide +kernel

private def box29424_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram4_run0 0 0 2 4 (-128077457877579) true).map Grid.toRows)
private def box29424_10_gram4_right : Option (Grid 12) := box29424_10_gram4_rightRows.map Grid.ofRows
private theorem box29424_10_gram4_right_eq : splitChild? row29424Orientation.signs box29424_10_gram4_run0 0 0 2 4 (-128077457877579) true = box29424_10_gram4_right := by decide +kernel

private def box29424_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram4_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_10_gram5_run0 : Option (Grid 12) := box29424_10_gram5_run0Rows.map Grid.ofRows
private theorem box29424_10_gram5_run0_eq : (box29424_10_gram4_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_10_gram5_run0 := by decide +kernel

private theorem box29424_10_gram5_run : box29424_10_gram4_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_10_gram5_run0 :=
  box29424_10_gram5_run0_eq

def box29424_10_gram5 : Tree 12 := .close 1 0x8420
private theorem box29424_10_gram5_checked : box29424_10_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram5_run (by decide +kernel)

private def box29424_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram4_right.bind (run row29424Orientation.signs 32 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386a186a6848764904376827082814280425061754186219480a470834081406310a687a08760846174b8648764a682768270828672847287427642862181407140))).map Grid.toRows)
private def box29424_10_gram6_run0 : Option (Grid 12) := box29424_10_gram6_run0Rows.map Grid.ofRows
private theorem box29424_10_gram6_run0_eq : (box29424_10_gram4_right.bind (run row29424Orientation.signs 32 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386a186a6848764904376827082814280425061754186219480a470834081406310a687a08760846174b8648764a682768270828672847287427642862181407140)) = box29424_10_gram6_run0 := by decide +kernel

private def box29424_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram6_run0.bind (run row29424Orientation.signs 32 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386))).map Grid.toRows)
private def box29424_10_gram6_run32 : Option (Grid 12) := box29424_10_gram6_run32Rows.map Grid.ofRows
private theorem box29424_10_gram6_run32_eq : (box29424_10_gram6_run0.bind (run row29424Orientation.signs 32 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386)) = box29424_10_gram6_run32 := by decide +kernel

private def box29424_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram6_run32.bind (run row29424Orientation.signs 32 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470))).map Grid.toRows)
private def box29424_10_gram6_run64 : Option (Grid 12) := box29424_10_gram6_run64Rows.map Grid.ofRows
private theorem box29424_10_gram6_run64_eq : (box29424_10_gram6_run32.bind (run row29424Orientation.signs 32 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470)) = box29424_10_gram6_run64 := by decide +kernel

private def box29424_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram6_run64.bind (run row29424Orientation.signs 9 0x95b6b185b16585a46584968165815481a470))).map Grid.toRows)
private def box29424_10_gram6_run96 : Option (Grid 12) := box29424_10_gram6_run96Rows.map Grid.ofRows
private theorem box29424_10_gram6_run96_eq : (box29424_10_gram6_run64.bind (run row29424Orientation.signs 9 0x95b6b185b16585a46584968165815481a470)) = box29424_10_gram6_run96 := by decide +kernel

private theorem box29424_10_gram6_run : box29424_10_gram4_right.bind (run row29424Orientation.signs 105 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386a186a6848764904376827082814280425061754186219480a470834081406310a687a08760846174b8648764a682768270828672847287427642862181407140) = box29424_10_gram6_run96 :=
  run_from_eq row29424Orientation.signs 32 73 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386a186a6848764904376827082814280425061754186219480a470834081406310a687a08760846174b8648764a682768270828672847287427642862181407140 box29424_10_gram6_run0_eq (run_from_eq row29424Orientation.signs 32 41 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386 box29424_10_gram6_run32_eq (run_from_eq row29424Orientation.signs 32 9 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470 box29424_10_gram6_run64_eq (box29424_10_gram6_run96_eq)))

private def box29424_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram6_run96 0 0 0 8 (110251151072809) false).map Grid.toRows)
private def box29424_10_gram6_left : Option (Grid 12) := box29424_10_gram6_leftRows.map Grid.ofRows
private theorem box29424_10_gram6_left_eq : splitChild? row29424Orientation.signs box29424_10_gram6_run96 0 0 0 8 (110251151072809) false = box29424_10_gram6_left := by decide +kernel

private def box29424_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram6_run96 0 0 0 8 (110251151072809) true).map Grid.toRows)
private def box29424_10_gram6_right : Option (Grid 12) := box29424_10_gram6_rightRows.map Grid.ofRows
private theorem box29424_10_gram6_right_eq : splitChild? row29424Orientation.signs box29424_10_gram6_run96 0 0 0 8 (110251151072809) true = box29424_10_gram6_right := by decide +kernel

private def box29424_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420))).map Grid.toRows)
private def box29424_10_gram7_run0 : Option (Grid 12) := box29424_10_gram7_run0Rows.map Grid.ofRows
private theorem box29424_10_gram7_run0_eq : (box29424_10_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420)) = box29424_10_gram7_run0 := by decide +kernel

private theorem box29424_10_gram7_run : box29424_10_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420) = box29424_10_gram7_run0 :=
  box29424_10_gram7_run0_eq

def box29424_10_gram7 : Tree 12 := .close 3 0x807470828420
private theorem box29424_10_gram7_checked : box29424_10_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram7_run (by decide +kernel)

private def box29424_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram6_right.bind (run row29424Orientation.signs 11 0x65b995b696b5954365b1968165815481942194808140))).map Grid.toRows)
private def box29424_10_gram8_run0 : Option (Grid 12) := box29424_10_gram8_run0Rows.map Grid.ofRows
private theorem box29424_10_gram8_run0_eq : (box29424_10_gram6_right.bind (run row29424Orientation.signs 11 0x65b995b696b5954365b1968165815481942194808140)) = box29424_10_gram8_run0 := by decide +kernel

private theorem box29424_10_gram8_run : box29424_10_gram6_right.bind (run row29424Orientation.signs 11 0x65b995b696b5954365b1968165815481942194808140) = box29424_10_gram8_run0 :=
  box29424_10_gram8_run0_eq

def box29424_10_gram8 : Tree 12 := .close 11 0x65b995b696b5954365b1968165815481942194808140
private theorem box29424_10_gram8_checked : box29424_10_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram8_run (by decide +kernel)

def box29424_10_gram6 : Tree 12 := .split 105 0x95b6b185b16585a46584968165815481a4708540541085a750a4a08475a3a051a4707540a340a140541050a4a084a354a051a470a3705410a18650a4a684a084a051a4705410a18650a4a684a084a051a470a18650a4a684a084a0519621a47050a4a084a051a470a18650a4a684a05150a46174a470734071402140a087a18661742174708292815471a05181407140a386a186a6848764904376827082814280425061754186219480a470834081406310a687a08760846174b8648764a682768270828672847287427642862181407140 0 8 (110251151072809) box29424_10_gram7 box29424_10_gram8
private theorem box29424_10_gram6_checked : box29424_10_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram6_run box29424_10_gram6_left_eq box29424_10_gram6_right_eq box29424_10_gram7_checked box29424_10_gram8_checked

def box29424_10_gram4 : Tree 12 := .split 12 0xa28784708740a082708287408470a2879083708287408340 2 4 (-128077457877579) box29424_10_gram5 box29424_10_gram6
private theorem box29424_10_gram4_checked : box29424_10_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram4_run box29424_10_gram4_left_eq box29424_10_gram4_right_eq box29424_10_gram5_checked box29424_10_gram6_checked

def box29424_10_gram2 : Tree 12 := .split 11 0x84728062423160218320812021748764847232408420 0 8 (90654974651738) box29424_10_gram3 box29424_10_gram4
private theorem box29424_10_gram2_checked : box29424_10_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram2_run box29424_10_gram2_left_eq box29424_10_gram2_right_eq box29424_10_gram3_checked box29424_10_gram4_checked

private def box29424_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram1_right.bind (run row29424Orientation.signs 5 0x80626031217061748462))).map Grid.toRows)
private def box29424_10_gram9_run0 : Option (Grid 12) := box29424_10_gram9_run0Rows.map Grid.ofRows
private theorem box29424_10_gram9_run0_eq : (box29424_10_gram1_right.bind (run row29424Orientation.signs 5 0x80626031217061748462)) = box29424_10_gram9_run0 := by decide +kernel

private theorem box29424_10_gram9_run : box29424_10_gram1_right.bind (run row29424Orientation.signs 5 0x80626031217061748462) = box29424_10_gram9_run0 :=
  box29424_10_gram9_run0_eq

private def box29424_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram9_run0 0 0 0 8 (86495930424291) false).map Grid.toRows)
private def box29424_10_gram9_left : Option (Grid 12) := box29424_10_gram9_leftRows.map Grid.ofRows
private theorem box29424_10_gram9_left_eq : splitChild? row29424Orientation.signs box29424_10_gram9_run0 0 0 0 8 (86495930424291) false = box29424_10_gram9_left := by decide +kernel

private def box29424_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram9_run0 0 0 0 8 (86495930424291) true).map Grid.toRows)
private def box29424_10_gram9_right : Option (Grid 12) := box29424_10_gram9_rightRows.map Grid.ofRows
private theorem box29424_10_gram9_right_eq : splitChild? row29424Orientation.signs box29424_10_gram9_run0 0 0 0 8 (86495930424291) true = box29424_10_gram9_right := by decide +kernel

private def box29424_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram9_left.bind (run row29424Orientation.signs 27 0x704373828372832032108740734032402140843042303210806270627642602132808340213083203210608232808470834087208420))).map Grid.toRows)
private def box29424_10_gram10_run0 : Option (Grid 12) := box29424_10_gram10_run0Rows.map Grid.ofRows
private theorem box29424_10_gram10_run0_eq : (box29424_10_gram9_left.bind (run row29424Orientation.signs 27 0x704373828372832032108740734032402140843042303210806270627642602132808340213083203210608232808470834087208420)) = box29424_10_gram10_run0 := by decide +kernel

private theorem box29424_10_gram10_run : box29424_10_gram9_left.bind (run row29424Orientation.signs 27 0x704373828372832032108740734032402140843042303210806270627642602132808340213083203210608232808470834087208420) = box29424_10_gram10_run0 :=
  box29424_10_gram10_run0_eq

def box29424_10_gram10 : Tree 12 := .close 27 0x704373828372832032108740734032402140843042303210806270627642602132808340213083203210608232808470834087208420
private theorem box29424_10_gram10_checked : box29424_10_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram10_run (by decide +kernel)

private theorem box29424_10_gram11_run : box29424_10_gram9_right.bind (run row29424Orientation.signs 0 0x0) = box29424_10_gram9_right :=
  run_from_zero row29424Orientation.signs 0 box29424_10_gram9_right

private def box29424_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram9_right 0 0 2 4 (-63488359122207) false).map Grid.toRows)
private def box29424_10_gram11_left : Option (Grid 12) := box29424_10_gram11_leftRows.map Grid.ofRows
private theorem box29424_10_gram11_left_eq : splitChild? row29424Orientation.signs box29424_10_gram9_right 0 0 2 4 (-63488359122207) false = box29424_10_gram11_left := by decide +kernel

private def box29424_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_10_gram9_right 0 0 2 4 (-63488359122207) true).map Grid.toRows)
private def box29424_10_gram11_right : Option (Grid 12) := box29424_10_gram11_rightRows.map Grid.ofRows
private theorem box29424_10_gram11_right_eq : splitChild? row29424Orientation.signs box29424_10_gram9_right 0 0 2 4 (-63488359122207) true = box29424_10_gram11_right := by decide +kernel

private def box29424_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram11_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b7627062764260429132903292818140423021303210a287b1659782847287329281876083407340324021404230832081203210b26192613241602121402174814071407062764260428420))).map Grid.toRows)
private def box29424_10_gram12_run0 : Option (Grid 12) := box29424_10_gram12_run0Rows.map Grid.ofRows
private theorem box29424_10_gram12_run0_eq : (box29424_10_gram11_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b7627062764260429132903292818140423021303210a287b1659782847287329281876083407340324021404230832081203210b26192613241602121402174814071407062764260428420)) = box29424_10_gram12_run0 := by decide +kernel

private def box29424_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram12_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b76270627642604291329032))).map Grid.toRows)
private def box29424_10_gram12_run32 : Option (Grid 12) := box29424_10_gram12_run32Rows.map Grid.ofRows
private theorem box29424_10_gram12_run32_eq : (box29424_10_gram12_run0.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b76270627642604291329032)) = box29424_10_gram12_run32 := by decide +kernel

private def box29424_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram12_run32.bind (run row29424Orientation.signs 27 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a3828672))).map Grid.toRows)
private def box29424_10_gram12_run64 : Option (Grid 12) := box29424_10_gram12_run64Rows.map Grid.ofRows
private theorem box29424_10_gram12_run64_eq : (box29424_10_gram12_run32.bind (run row29424Orientation.signs 27 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a3828672)) = box29424_10_gram12_run64 := by decide +kernel

private theorem box29424_10_gram12_run : box29424_10_gram11_left.bind (run row29424Orientation.signs 91 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b7627062764260429132903292818140423021303210a287b1659782847287329281876083407340324021404230832081203210b26192613241602121402174814071407062764260428420) = box29424_10_gram12_run64 :=
  run_from_eq row29424Orientation.signs 32 59 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b7627062764260429132903292818140423021303210a287b1659782847287329281876083407340324021404230832081203210b26192613241602121402174814071407062764260428420 box29424_10_gram12_run0_eq (run_from_eq row29424Orientation.signs 32 27 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b76270627642604291329032 box29424_10_gram12_run32_eq (box29424_10_gram12_run64_eq))

def box29424_10_gram12 : Tree 12 := .close 91 0x91b6b1a56174ba73b7637642913296819281a371a3616321a3707340714042303210b397a687a087a1866174a673b763a682a382867283727062764281426042873291329281976196218621b321632197807340814071404230213083208120321061748472a372a072b7627062764260429132903292818140423021303210a287b1659782847287329281876083407340324021404230832081203210b26192613241602121402174814071407062764260428420
private theorem box29424_10_gram12_checked : box29424_10_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box29424_10_gram12_run (by decide +kernel)

private def box29424_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_10_gram11_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_10_gram13_run0 : Option (Grid 12) := box29424_10_gram13_run0Rows.map Grid.ofRows
private theorem box29424_10_gram13_run0_eq : (box29424_10_gram11_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_10_gram13_run0 := by decide +kernel

private theorem box29424_10_gram13_run : box29424_10_gram11_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_10_gram13_run0 :=
  box29424_10_gram13_run0_eq

def box29424_10_gram13 : Tree 12 := .close 1 0x7642
private theorem box29424_10_gram13_checked : box29424_10_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box29424_10_gram13_run (by decide +kernel)

def box29424_10_gram11 : Tree 12 := .split 0 0x0 2 4 (-63488359122207) box29424_10_gram12 box29424_10_gram13
private theorem box29424_10_gram11_checked : box29424_10_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram11_run box29424_10_gram11_left_eq box29424_10_gram11_right_eq box29424_10_gram12_checked box29424_10_gram13_checked

def box29424_10_gram9 : Tree 12 := .split 5 0x80626031217061748462 0 8 (86495930424291) box29424_10_gram10 box29424_10_gram11
private theorem box29424_10_gram9_checked : box29424_10_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_10_gram9_run box29424_10_gram9_left_eq box29424_10_gram9_right_eq box29424_10_gram10_checked box29424_10_gram11_checked

def box29424_10_gram1 : Tree 12 := .split 3 0x764060828720 2 4 (-102570999380163) box29424_10_gram2 box29424_10_gram9
theorem box29424_10_gram1_checked : box29424_10_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_10_gram1_run box29424_10_gram1_left_eq box29424_10_gram1_right_eq box29424_10_gram2_checked box29424_10_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
