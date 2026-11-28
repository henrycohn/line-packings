module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11412_1_start : Option (Grid 12) := box11412_1_startRows.map Grid.ofRows
private theorem box11412_1_start_eq : (some (angleStart row11412Pattern row11412Cuts (204157319045446, 204526754952379))) = box11412_1_start := by decide +kernel

private def box11412_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_start.bind (run row11412Orientation.signs 18 0x85a787a585a787a585a787a58753706264526032b4a985a7537632766573875376534031))).map Grid.toRows)
private def box11412_1_gram0_run0 : Option (Grid 12) := box11412_1_gram0_run0Rows.map Grid.ofRows
private theorem box11412_1_gram0_run0_eq : (box11412_1_start.bind (run row11412Orientation.signs 18 0x85a787a585a787a585a787a58753706264526032b4a985a7537632766573875376534031)) = box11412_1_gram0_run0 := by decide +kernel

private theorem box11412_1_gram0_run : box11412_1_start.bind (run row11412Orientation.signs 18 0x85a787a585a787a585a787a58753706264526032b4a985a7537632766573875376534031) = box11412_1_gram0_run0 :=
  box11412_1_gram0_run0_eq

private def box11412_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram0_run0 0 0 6 10 (112005162850217) false).map Grid.toRows)
private def box11412_1_gram0_left : Option (Grid 12) := box11412_1_gram0_leftRows.map Grid.ofRows
private theorem box11412_1_gram0_left_eq : splitChild? row11412Orientation.signs box11412_1_gram0_run0 0 0 6 10 (112005162850217) false = box11412_1_gram0_left := by decide +kernel

private def box11412_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram0_run0 0 0 6 10 (112005162850217) true).map Grid.toRows)
private def box11412_1_gram0_right : Option (Grid 12) := box11412_1_gram0_rightRows.map Grid.ofRows
private theorem box11412_1_gram0_right_eq : splitChild? row11412Orientation.signs box11412_1_gram0_run0 0 0 6 10 (112005162850217) true = box11412_1_gram0_right := by decide +kernel

private def box11412_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram0_left.bind (run row11412Orientation.signs 18 0x4031431043a640a6a083a073403164ba64a943a6a365708364b9a69887a596ba85a787a5))).map Grid.toRows)
private def box11412_1_gram1_run0 : Option (Grid 12) := box11412_1_gram1_run0Rows.map Grid.ofRows
private theorem box11412_1_gram1_run0_eq : (box11412_1_gram0_left.bind (run row11412Orientation.signs 18 0x4031431043a640a6a083a073403164ba64a943a6a365708364b9a69887a596ba85a787a5)) = box11412_1_gram1_run0 := by decide +kernel

private theorem box11412_1_gram1_run : box11412_1_gram0_left.bind (run row11412Orientation.signs 18 0x4031431043a640a6a083a073403164ba64a943a6a365708364b9a69887a596ba85a787a5) = box11412_1_gram1_run0 :=
  box11412_1_gram1_run0_eq

def box11412_1_gram1 : Tree 12 := .close 18 0x4031431043a640a6a083a073403164ba64a943a6a365708364b9a69887a596ba85a787a5
private theorem box11412_1_gram1_checked : box11412_1_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box11412_1_gram1_run (by decide +kernel)

private def box11412_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram0_right.bind (run row11412Orientation.signs 2 0x85a787a5))).map Grid.toRows)
private def box11412_1_gram2_run0 : Option (Grid 12) := box11412_1_gram2_run0Rows.map Grid.ofRows
private theorem box11412_1_gram2_run0_eq : (box11412_1_gram0_right.bind (run row11412Orientation.signs 2 0x85a787a5)) = box11412_1_gram2_run0 := by decide +kernel

private theorem box11412_1_gram2_run : box11412_1_gram0_right.bind (run row11412Orientation.signs 2 0x85a787a5) = box11412_1_gram2_run0 :=
  box11412_1_gram2_run0_eq

private def box11412_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram2_run0 0 0 6 10 (158265958901298) false).map Grid.toRows)
private def box11412_1_gram2_left : Option (Grid 12) := box11412_1_gram2_leftRows.map Grid.ofRows
private theorem box11412_1_gram2_left_eq : splitChild? row11412Orientation.signs box11412_1_gram2_run0 0 0 6 10 (158265958901298) false = box11412_1_gram2_left := by decide +kernel

private def box11412_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram2_run0 0 0 6 10 (158265958901298) true).map Grid.toRows)
private def box11412_1_gram2_right : Option (Grid 12) := box11412_1_gram2_rightRows.map Grid.ofRows
private theorem box11412_1_gram2_right_eq : splitChild? row11412Orientation.signs box11412_1_gram2_run0 0 0 6 10 (158265958901298) true = box11412_1_gram2_right := by decide +kernel

private def box11412_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram2_left.bind (run row11412Orientation.signs 8 0x63a8708387a5a36585a787a585a787a5))).map Grid.toRows)
private def box11412_1_gram3_run0 : Option (Grid 12) := box11412_1_gram3_run0Rows.map Grid.ofRows
private theorem box11412_1_gram3_run0_eq : (box11412_1_gram2_left.bind (run row11412Orientation.signs 8 0x63a8708387a5a36585a787a585a787a5)) = box11412_1_gram3_run0 := by decide +kernel

private theorem box11412_1_gram3_run : box11412_1_gram2_left.bind (run row11412Orientation.signs 8 0x63a8708387a5a36585a787a585a787a5) = box11412_1_gram3_run0 :=
  box11412_1_gram3_run0_eq

private def box11412_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram3_run0 0 0 6 7 (59610880230185) false).map Grid.toRows)
private def box11412_1_gram3_left : Option (Grid 12) := box11412_1_gram3_leftRows.map Grid.ofRows
private theorem box11412_1_gram3_left_eq : splitChild? row11412Orientation.signs box11412_1_gram3_run0 0 0 6 7 (59610880230185) false = box11412_1_gram3_left := by decide +kernel

private def box11412_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram3_run0 0 0 6 7 (59610880230185) true).map Grid.toRows)
private def box11412_1_gram3_right : Option (Grid 12) := box11412_1_gram3_rightRows.map Grid.ofRows
private theorem box11412_1_gram3_right_eq : splitChild? row11412Orientation.signs box11412_1_gram3_run0 0 0 6 7 (59610880230185) true = box11412_1_gram3_right := by decide +kernel

private theorem box11412_1_gram4_run : box11412_1_gram3_left.bind (run row11412Orientation.signs 0 0x0) = box11412_1_gram3_left :=
  run_from_zero row11412Orientation.signs 0 box11412_1_gram3_left

private def box11412_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram3_left 0 0 6 10 (135135560875757) false).map Grid.toRows)
private def box11412_1_gram4_left : Option (Grid 12) := box11412_1_gram4_leftRows.map Grid.ofRows
private theorem box11412_1_gram4_left_eq : splitChild? row11412Orientation.signs box11412_1_gram3_left 0 0 6 10 (135135560875757) false = box11412_1_gram4_left := by decide +kernel

private def box11412_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram3_left 0 0 6 10 (135135560875757) true).map Grid.toRows)
private def box11412_1_gram4_right : Option (Grid 12) := box11412_1_gram4_rightRows.map Grid.ofRows
private theorem box11412_1_gram4_right_eq : splitChild? row11412Orientation.signs box11412_1_gram3_left 0 0 6 10 (135135560875757) true = box11412_1_gram4_right := by decide +kernel

private def box11412_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram4_left.bind (run row11412Orientation.signs 29 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376a365a26563a865a7a365))).map Grid.toRows)
private def box11412_1_gram5_run0 : Option (Grid 12) := box11412_1_gram5_run0Rows.map Grid.ofRows
private theorem box11412_1_gram5_run0_eq : (box11412_1_gram4_left.bind (run row11412Orientation.signs 29 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376a365a26563a865a7a365)) = box11412_1_gram5_run0 := by decide +kernel

private theorem box11412_1_gram5_run : box11412_1_gram4_left.bind (run row11412Orientation.signs 29 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376a365a26563a865a7a365) = box11412_1_gram5_run0 :=
  box11412_1_gram5_run0_eq

def box11412_1_gram5 : Tree 12 := .close 29 0xb231b3212130321021ba21a7b376b27676a5a265b1a4b154a18351836573b173b563a16381726130213063a882a6b376a365a26563a865a7a365
private theorem box11412_1_gram5_checked : box11412_1_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11412_1_gram5_run (by decide +kernel)

private def box11412_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram4_right.bind (run row11412Orientation.signs 13 0xa06263a8a3656083657363a8a365657363a8a365657396ba63a8))).map Grid.toRows)
private def box11412_1_gram6_run0 : Option (Grid 12) := box11412_1_gram6_run0Rows.map Grid.ofRows
private theorem box11412_1_gram6_run0_eq : (box11412_1_gram4_right.bind (run row11412Orientation.signs 13 0xa06263a8a3656083657363a8a365657363a8a365657396ba63a8)) = box11412_1_gram6_run0 := by decide +kernel

private theorem box11412_1_gram6_run : box11412_1_gram4_right.bind (run row11412Orientation.signs 13 0xa06263a8a3656083657363a8a365657363a8a365657396ba63a8) = box11412_1_gram6_run0 :=
  box11412_1_gram6_run0_eq

private def box11412_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram6_run0 0 0 6 7 (37145807229912) false).map Grid.toRows)
private def box11412_1_gram6_left : Option (Grid 12) := box11412_1_gram6_leftRows.map Grid.ofRows
private theorem box11412_1_gram6_left_eq : splitChild? row11412Orientation.signs box11412_1_gram6_run0 0 0 6 7 (37145807229912) false = box11412_1_gram6_left := by decide +kernel

private def box11412_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram6_run0 0 0 6 7 (37145807229912) true).map Grid.toRows)
private def box11412_1_gram6_right : Option (Grid 12) := box11412_1_gram6_rightRows.map Grid.ofRows
private theorem box11412_1_gram6_right_eq : splitChild? row11412Orientation.signs box11412_1_gram6_run0 0 0 6 7 (37145807229912) true = box11412_1_gram6_right := by decide +kernel

private def box11412_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram6_left.bind (run row11412Orientation.signs 32 0xa09890a6a0b490a4a073b063603240313260b430b320431090ba40ba60a870b6b0a4a073a0624031432060a870b6b0a4a0624031432060b7b0a440314320a073b063706342536032403143bab376b2763276))).map Grid.toRows)
private def box11412_1_gram7_run0 : Option (Grid 12) := box11412_1_gram7_run0Rows.map Grid.ofRows
private theorem box11412_1_gram7_run0_eq : (box11412_1_gram6_left.bind (run row11412Orientation.signs 32 0xa09890a6a0b490a4a073b063603240313260b430b320431090ba40ba60a870b6b0a4a073a0624031432060a870b6b0a4a0624031432060b7b0a440314320a073b063706342536032403143bab376b2763276)) = box11412_1_gram7_run0 := by decide +kernel

private def box11412_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram7_run0.bind (run row11412Orientation.signs 9 0xa09890a6a0b490a4a073b063603240313260))).map Grid.toRows)
private def box11412_1_gram7_run32 : Option (Grid 12) := box11412_1_gram7_run32Rows.map Grid.ofRows
private theorem box11412_1_gram7_run32_eq : (box11412_1_gram7_run0.bind (run row11412Orientation.signs 9 0xa09890a6a0b490a4a073b063603240313260)) = box11412_1_gram7_run32 := by decide +kernel

private theorem box11412_1_gram7_run : box11412_1_gram6_left.bind (run row11412Orientation.signs 41 0xa09890a6a0b490a4a073b063603240313260b430b320431090ba40ba60a870b6b0a4a073a0624031432060a870b6b0a4a0624031432060b7b0a440314320a073b063706342536032403143bab376b2763276) = box11412_1_gram7_run32 :=
  run_from_eq row11412Orientation.signs 32 9 0xa09890a6a0b490a4a073b063603240313260b430b320431090ba40ba60a870b6b0a4a073a0624031432060a870b6b0a4a0624031432060b7b0a440314320a073b063706342536032403143bab376b2763276 box11412_1_gram7_run0_eq (box11412_1_gram7_run32_eq)

def box11412_1_gram7 : Tree 12 := .close 41 0xa09890a6a0b490a4a073b063603240313260b430b320431090ba40ba60a870b6b0a4a073a0624031432060a870b6b0a4a0624031432060b7b0a440314320a073b063706342536032403143bab376b2763276
private theorem box11412_1_gram7_checked : box11412_1_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_1_gram7_run (by decide +kernel)

private def box11412_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram6_right.bind (run row11412Orientation.signs 7 0xb0a4a073b0637063403143bab376))).map Grid.toRows)
private def box11412_1_gram8_run0 : Option (Grid 12) := box11412_1_gram8_run0Rows.map Grid.ofRows
private theorem box11412_1_gram8_run0_eq : (box11412_1_gram6_right.bind (run row11412Orientation.signs 7 0xb0a4a073b0637063403143bab376)) = box11412_1_gram8_run0 := by decide +kernel

private theorem box11412_1_gram8_run : box11412_1_gram6_right.bind (run row11412Orientation.signs 7 0xb0a4a073b0637063403143bab376) = box11412_1_gram8_run0 :=
  box11412_1_gram8_run0_eq

def box11412_1_gram8 : Tree 12 := .close 7 0xb0a4a073b0637063403143bab376
private theorem box11412_1_gram8_checked : box11412_1_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_1_gram8_run (by decide +kernel)

def box11412_1_gram6 : Tree 12 := .split 13 0xa06263a8a3656083657363a8a365657363a8a365657396ba63a8 6 7 (37145807229912) box11412_1_gram7 box11412_1_gram8
private theorem box11412_1_gram6_checked : box11412_1_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_1_gram6_run box11412_1_gram6_left_eq box11412_1_gram6_right_eq box11412_1_gram7_checked box11412_1_gram8_checked

def box11412_1_gram4 : Tree 12 := .split 0 0x0 6 10 (135135560875757) box11412_1_gram5 box11412_1_gram6
private theorem box11412_1_gram4_checked : box11412_1_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11412_1_gram4_run box11412_1_gram4_left_eq box11412_1_gram4_right_eq box11412_1_gram5_checked box11412_1_gram6_checked

private def box11412_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram3_right.bind (run row11412Orientation.signs 23 0x30a5a375a0b4b0a4a073b063706350426032423140312130432043ba42ba63a8b3765376b2763276a365a2656573))).map Grid.toRows)
private def box11412_1_gram9_run0 : Option (Grid 12) := box11412_1_gram9_run0Rows.map Grid.ofRows
private theorem box11412_1_gram9_run0_eq : (box11412_1_gram3_right.bind (run row11412Orientation.signs 23 0x30a5a375a0b4b0a4a073b063706350426032423140312130432043ba42ba63a8b3765376b2763276a365a2656573)) = box11412_1_gram9_run0 := by decide +kernel

private theorem box11412_1_gram9_run : box11412_1_gram3_right.bind (run row11412Orientation.signs 23 0x30a5a375a0b4b0a4a073b063706350426032423140312130432043ba42ba63a8b3765376b2763276a365a2656573) = box11412_1_gram9_run0 :=
  box11412_1_gram9_run0_eq

def box11412_1_gram9 : Tree 12 := .close 23 0x30a5a375a0b4b0a4a073b063706350426032423140312130432043ba42ba63a8b3765376b2763276a365a2656573
private theorem box11412_1_gram9_checked : box11412_1_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_1_gram9_run (by decide +kernel)

def box11412_1_gram3 : Tree 12 := .split 8 0x63a8708387a5a36585a787a585a787a5 6 7 (59610880230185) box11412_1_gram4 box11412_1_gram9
private theorem box11412_1_gram3_checked : box11412_1_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11412_1_gram3_run box11412_1_gram3_left_eq box11412_1_gram3_right_eq box11412_1_gram4_checked box11412_1_gram9_checked

private def box11412_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram2_right.bind (run row11412Orientation.signs 2 0xa3766130))).map Grid.toRows)
private def box11412_1_gram10_run0 : Option (Grid 12) := box11412_1_gram10_run0Rows.map Grid.ofRows
private theorem box11412_1_gram10_run0_eq : (box11412_1_gram2_right.bind (run row11412Orientation.signs 2 0xa3766130)) = box11412_1_gram10_run0 := by decide +kernel

private theorem box11412_1_gram10_run : box11412_1_gram2_right.bind (run row11412Orientation.signs 2 0xa3766130) = box11412_1_gram10_run0 :=
  box11412_1_gram10_run0_eq

private def box11412_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram10_run0 0 0 6 7 (54419008736598) false).map Grid.toRows)
private def box11412_1_gram10_left : Option (Grid 12) := box11412_1_gram10_leftRows.map Grid.ofRows
private theorem box11412_1_gram10_left_eq : splitChild? row11412Orientation.signs box11412_1_gram10_run0 0 0 6 7 (54419008736598) false = box11412_1_gram10_left := by decide +kernel

private def box11412_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram10_run0 0 0 6 7 (54419008736598) true).map Grid.toRows)
private def box11412_1_gram10_right : Option (Grid 12) := box11412_1_gram10_rightRows.map Grid.ofRows
private theorem box11412_1_gram10_right_eq : splitChild? row11412Orientation.signs box11412_1_gram10_run0 0 0 6 7 (54419008736598) true = box11412_1_gram10_right := by decide +kernel

private def box11412_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram10_left.bind (run row11412Orientation.signs 12 0xa083a3755376b1736172b0727032213065a8b376a2763276))).map Grid.toRows)
private def box11412_1_gram11_run0 : Option (Grid 12) := box11412_1_gram11_run0Rows.map Grid.ofRows
private theorem box11412_1_gram11_run0_eq : (box11412_1_gram10_left.bind (run row11412Orientation.signs 12 0xa083a3755376b1736172b0727032213065a8b376a2763276)) = box11412_1_gram11_run0 := by decide +kernel

private theorem box11412_1_gram11_run : box11412_1_gram10_left.bind (run row11412Orientation.signs 12 0xa083a3755376b1736172b0727032213065a8b376a2763276) = box11412_1_gram11_run0 :=
  box11412_1_gram11_run0_eq

private def box11412_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram11_run0 0 0 6 10 (181396356926838) false).map Grid.toRows)
private def box11412_1_gram11_left : Option (Grid 12) := box11412_1_gram11_leftRows.map Grid.ofRows
private theorem box11412_1_gram11_left_eq : splitChild? row11412Orientation.signs box11412_1_gram11_run0 0 0 6 10 (181396356926838) false = box11412_1_gram11_left := by decide +kernel

private def box11412_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram11_run0 0 0 6 10 (181396356926838) true).map Grid.toRows)
private def box11412_1_gram11_right : Option (Grid 12) := box11412_1_gram11_rightRows.map Grid.ofRows
private theorem box11412_1_gram11_right_eq : splitChild? row11412Orientation.signs box11412_1_gram11_run0 0 0 6 10 (181396356926838) true = box11412_1_gram11_right := by decide +kernel

private def box11412_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram11_left.bind (run row11412Orientation.signs 5 0xa1835183817263a882a6))).map Grid.toRows)
private def box11412_1_gram12_run0 : Option (Grid 12) := box11412_1_gram12_run0Rows.map Grid.ofRows
private theorem box11412_1_gram12_run0_eq : (box11412_1_gram11_left.bind (run row11412Orientation.signs 5 0xa1835183817263a882a6)) = box11412_1_gram12_run0 := by decide +kernel

private theorem box11412_1_gram12_run : box11412_1_gram11_left.bind (run row11412Orientation.signs 5 0xa1835183817263a882a6) = box11412_1_gram12_run0 :=
  box11412_1_gram12_run0_eq

private def box11412_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram12_run0 0 0 6 7 (34549871483119) false).map Grid.toRows)
private def box11412_1_gram12_left : Option (Grid 12) := box11412_1_gram12_leftRows.map Grid.ofRows
private theorem box11412_1_gram12_left_eq : splitChild? row11412Orientation.signs box11412_1_gram12_run0 0 0 6 7 (34549871483119) false = box11412_1_gram12_left := by decide +kernel

private def box11412_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_1_gram12_run0 0 0 6 7 (34549871483119) true).map Grid.toRows)
private def box11412_1_gram12_right : Option (Grid 12) := box11412_1_gram12_rightRows.map Grid.ofRows
private theorem box11412_1_gram12_right_eq : splitChild? row11412Orientation.signs box11412_1_gram12_run0 0 0 6 7 (34549871483119) true = box11412_1_gram12_right := by decide +kernel

private def box11412_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram12_left.bind (run row11412Orientation.signs 20 0x312021b332b1b231b321b130b1a4b0a4b154403143bab576b376b2763276a1765176a07370636172))).map Grid.toRows)
private def box11412_1_gram13_run0 : Option (Grid 12) := box11412_1_gram13_run0Rows.map Grid.ofRows
private theorem box11412_1_gram13_run0_eq : (box11412_1_gram12_left.bind (run row11412Orientation.signs 20 0x312021b332b1b231b321b130b1a4b0a4b154403143bab576b376b2763276a1765176a07370636172)) = box11412_1_gram13_run0 := by decide +kernel

private theorem box11412_1_gram13_run : box11412_1_gram12_left.bind (run row11412Orientation.signs 20 0x312021b332b1b231b321b130b1a4b0a4b154403143bab576b376b2763276a1765176a07370636172) = box11412_1_gram13_run0 :=
  box11412_1_gram13_run0_eq

def box11412_1_gram13 : Tree 12 := .close 20 0x312021b332b1b231b321b130b1a4b0a4b154403143bab576b376b2763276a1765176a07370636172
private theorem box11412_1_gram13_checked : box11412_1_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box11412_1_gram13_run (by decide +kernel)

private def box11412_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram12_right.bind (run row11412Orientation.signs 20 0xb0a4a073b06370637082a0525042603242314031432043ba42ba87a6b376b276a276827632765063))).map Grid.toRows)
private def box11412_1_gram14_run0 : Option (Grid 12) := box11412_1_gram14_run0Rows.map Grid.ofRows
private theorem box11412_1_gram14_run0_eq : (box11412_1_gram12_right.bind (run row11412Orientation.signs 20 0xb0a4a073b06370637082a0525042603242314031432043ba42ba87a6b376b276a276827632765063)) = box11412_1_gram14_run0 := by decide +kernel

private theorem box11412_1_gram14_run : box11412_1_gram12_right.bind (run row11412Orientation.signs 20 0xb0a4a073b06370637082a0525042603242314031432043ba42ba87a6b376b276a276827632765063) = box11412_1_gram14_run0 :=
  box11412_1_gram14_run0_eq

def box11412_1_gram14 : Tree 12 := .close 20 0xb0a4a073b06370637082a0525042603242314031432043ba42ba87a6b376b276a276827632765063
private theorem box11412_1_gram14_checked : box11412_1_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box11412_1_gram14_run (by decide +kernel)

def box11412_1_gram12 : Tree 12 := .split 5 0xa1835183817263a882a6 6 7 (34549871483119) box11412_1_gram13 box11412_1_gram14
private theorem box11412_1_gram12_checked : box11412_1_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box11412_1_gram12_run box11412_1_gram12_left_eq box11412_1_gram12_right_eq box11412_1_gram13_checked box11412_1_gram14_checked

private def box11412_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram11_right.bind (run row11412Orientation.signs 32 0xb031b321b230b1302130b32021baa1b6ba76b376b276327672a5b1a4b0a4b154a1835183a083a073b26370828172403176ba43bab4a963a8b5a787a682a6ba76a376a276a176))).map Grid.toRows)
private def box11412_1_gram15_run0 : Option (Grid 12) := box11412_1_gram15_run0Rows.map Grid.ofRows
private theorem box11412_1_gram15_run0_eq : (box11412_1_gram11_right.bind (run row11412Orientation.signs 32 0xb031b321b230b1302130b32021baa1b6ba76b376b276327672a5b1a4b0a4b154a1835183a083a073b26370828172403176ba43bab4a963a8b5a787a682a6ba76a376a276a176)) = box11412_1_gram15_run0 := by decide +kernel

private def box11412_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram15_run0.bind (run row11412Orientation.signs 3 0xb031b321b230))).map Grid.toRows)
private def box11412_1_gram15_run32 : Option (Grid 12) := box11412_1_gram15_run32Rows.map Grid.ofRows
private theorem box11412_1_gram15_run32_eq : (box11412_1_gram15_run0.bind (run row11412Orientation.signs 3 0xb031b321b230)) = box11412_1_gram15_run32 := by decide +kernel

private theorem box11412_1_gram15_run : box11412_1_gram11_right.bind (run row11412Orientation.signs 35 0xb031b321b230b1302130b32021baa1b6ba76b376b276327672a5b1a4b0a4b154a1835183a083a073b26370828172403176ba43bab4a963a8b5a787a682a6ba76a376a276a176) = box11412_1_gram15_run32 :=
  run_from_eq row11412Orientation.signs 32 3 0xb031b321b230b1302130b32021baa1b6ba76b376b276327672a5b1a4b0a4b154a1835183a083a073b26370828172403176ba43bab4a963a8b5a787a682a6ba76a376a276a176 box11412_1_gram15_run0_eq (box11412_1_gram15_run32_eq)

def box11412_1_gram15 : Tree 12 := .close 35 0xb031b321b230b1302130b32021baa1b6ba76b376b276327672a5b1a4b0a4b154a1835183a083a073b26370828172403176ba43bab4a963a8b5a787a682a6ba76a376a276a176
private theorem box11412_1_gram15_checked : box11412_1_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box11412_1_gram15_run (by decide +kernel)

def box11412_1_gram11 : Tree 12 := .split 12 0xa083a3755376b1736172b0727032213065a8b376a2763276 6 10 (181396356926838) box11412_1_gram12 box11412_1_gram15
private theorem box11412_1_gram11_checked : box11412_1_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box11412_1_gram11_run box11412_1_gram11_left_eq box11412_1_gram11_right_eq box11412_1_gram12_checked box11412_1_gram15_checked

private def box11412_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_1_gram10_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_1_gram16_run0 : Option (Grid 12) := box11412_1_gram16_run0Rows.map Grid.ofRows
private theorem box11412_1_gram16_run0_eq : (box11412_1_gram10_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_1_gram16_run0 := by decide +kernel

private theorem box11412_1_gram16_run : box11412_1_gram10_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_1_gram16_run0 :=
  box11412_1_gram16_run0_eq

def box11412_1_gram16 : Tree 12 := .close 1 0xa076
private theorem box11412_1_gram16_checked : box11412_1_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_1_gram16_run (by decide +kernel)

def box11412_1_gram10 : Tree 12 := .split 2 0xa3766130 6 7 (54419008736598) box11412_1_gram11 box11412_1_gram16
private theorem box11412_1_gram10_checked : box11412_1_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11412_1_gram10_run box11412_1_gram10_left_eq box11412_1_gram10_right_eq box11412_1_gram11_checked box11412_1_gram16_checked

def box11412_1_gram2 : Tree 12 := .split 2 0x85a787a5 6 10 (158265958901298) box11412_1_gram3 box11412_1_gram10
private theorem box11412_1_gram2_checked : box11412_1_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_1_gram2_run box11412_1_gram2_left_eq box11412_1_gram2_right_eq box11412_1_gram3_checked box11412_1_gram10_checked

def box11412_1_gram0 : Tree 12 := .split 18 0x85a787a585a787a585a787a58753706264526032b4a985a7537632766573875376534031 6 10 (112005162850217) box11412_1_gram1 box11412_1_gram2
private theorem box11412_1_gram0_checked : box11412_1_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_1_start = true :=
  Tree.checkToFrom_split_eq box11412_1_gram0_run box11412_1_gram0_left_eq box11412_1_gram0_right_eq box11412_1_gram1_checked box11412_1_gram2_checked

def box11412_1 : CoherenceTree 12 := .box box11412_1_gram0

theorem box11412_1_checked : box11412_1.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11412_1_gram0)
    box11412_1_start_eq box11412_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
