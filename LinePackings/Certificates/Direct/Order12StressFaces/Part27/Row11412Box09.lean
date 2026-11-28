module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11412_9_start : Option (Grid 12) := box11412_9_startRows.map Grid.ofRows
private theorem box11412_9_start_eq : (some (angleStart row11412Pattern row11412Cuts (207112806300908, 207482242207841))) = box11412_9_start := by decide +kernel

private def box11412_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_start.bind (run row11412Orientation.signs 15 0x6532537665325376327676326532603240316130b4a95376327665737653))).map Grid.toRows)
private def box11412_9_gram0_run0 : Option (Grid 12) := box11412_9_gram0_run0Rows.map Grid.ofRows
private theorem box11412_9_gram0_run0_eq : (box11412_9_start.bind (run row11412Orientation.signs 15 0x6532537665325376327676326532603240316130b4a95376327665737653)) = box11412_9_gram0_run0 := by decide +kernel

private theorem box11412_9_gram0_run : box11412_9_start.bind (run row11412Orientation.signs 15 0x6532537665325376327676326532603240316130b4a95376327665737653) = box11412_9_gram0_run0 :=
  box11412_9_gram0_run0_eq

private def box11412_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram0_run0 0 0 6 10 (117528569079968) false).map Grid.toRows)
private def box11412_9_gram0_left : Option (Grid 12) := box11412_9_gram0_leftRows.map Grid.ofRows
private theorem box11412_9_gram0_left_eq : splitChild? row11412Orientation.signs box11412_9_gram0_run0 0 0 6 10 (117528569079968) false = box11412_9_gram0_left := by decide +kernel

private def box11412_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram0_run0 0 0 6 10 (117528569079968) true).map Grid.toRows)
private def box11412_9_gram0_right : Option (Grid 12) := box11412_9_gram0_rightRows.map Grid.ofRows
private theorem box11412_9_gram0_right_eq : splitChild? row11412Orientation.signs box11412_9_gram0_run0 0 0 6 10 (117528569079968) true = box11412_9_gram0_right := by decide +kernel

private theorem box11412_9_gram1_run : box11412_9_gram0_left.bind (run row11412Orientation.signs 0 0x0) = box11412_9_gram0_left :=
  run_from_zero row11412Orientation.signs 0 box11412_9_gram0_left

private def box11412_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram0_left 0 0 6 10 (72551732516032) false).map Grid.toRows)
private def box11412_9_gram1_left : Option (Grid 12) := box11412_9_gram1_leftRows.map Grid.ofRows
private theorem box11412_9_gram1_left_eq : splitChild? row11412Orientation.signs box11412_9_gram0_left 0 0 6 10 (72551732516032) false = box11412_9_gram1_left := by decide +kernel

private def box11412_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram0_left 0 0 6 10 (72551732516032) true).map Grid.toRows)
private def box11412_9_gram1_right : Option (Grid 12) := box11412_9_gram1_rightRows.map Grid.ofRows
private theorem box11412_9_gram1_right_eq : splitChild? row11412Orientation.signs box11412_9_gram0_left 0 0 6 10 (72551732516032) true = box11412_9_gram1_right := by decide +kernel

private def box11412_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram1_left.bind (run row11412Orientation.signs 2 0x53a6a376))).map Grid.toRows)
private def box11412_9_gram2_run0 : Option (Grid 12) := box11412_9_gram2_run0Rows.map Grid.ofRows
private theorem box11412_9_gram2_run0_eq : (box11412_9_gram1_left.bind (run row11412Orientation.signs 2 0x53a6a376)) = box11412_9_gram2_run0 := by decide +kernel

private theorem box11412_9_gram2_run : box11412_9_gram1_left.bind (run row11412Orientation.signs 2 0x53a6a376) = box11412_9_gram2_run0 :=
  box11412_9_gram2_run0_eq

def box11412_9_gram2 : Tree 12 := .close 2 0x53a6a376
private theorem box11412_9_gram2_checked : box11412_9_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_9_gram2_run (by decide +kernel)

private def box11412_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram1_right.bind (run row11412Orientation.signs 32 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8a365657363a8a365657363a8a365))).map Grid.toRows)
private def box11412_9_gram3_run0 : Option (Grid 12) := box11412_9_gram3_run0Rows.map Grid.ofRows
private theorem box11412_9_gram3_run0_eq : (box11412_9_gram1_right.bind (run row11412Orientation.signs 32 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8a365657363a8a365657363a8a365)) = box11412_9_gram3_run0 := by decide +kernel

private def box11412_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram3_run0.bind (run row11412Orientation.signs 32 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a3656573))).map Grid.toRows)
private def box11412_9_gram3_run32 : Option (Grid 12) := box11412_9_gram3_run32Rows.map Grid.ofRows
private theorem box11412_9_gram3_run32_eq : (box11412_9_gram3_run0.bind (run row11412Orientation.signs 32 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a3656573)) = box11412_9_gram3_run32 := by decide +kernel

private def box11412_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram3_run32.bind (run row11412Orientation.signs 11 0x63a85376327676a5a36565737632653263a853763276))).map Grid.toRows)
private def box11412_9_gram3_run64 : Option (Grid 12) := box11412_9_gram3_run64Rows.map Grid.ofRows
private theorem box11412_9_gram3_run64_eq : (box11412_9_gram3_run32.bind (run row11412Orientation.signs 11 0x63a85376327676a5a36565737632653263a853763276)) = box11412_9_gram3_run64 := by decide +kernel

private theorem box11412_9_gram3_run : box11412_9_gram1_right.bind (run row11412Orientation.signs 75 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8a365657363a8a365657363a8a365) = box11412_9_gram3_run64 :=
  run_from_eq row11412Orientation.signs 32 43 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8a365657363a8a365657363a8a365 box11412_9_gram3_run0_eq (run_from_eq row11412Orientation.signs 32 11 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a3656573 box11412_9_gram3_run32_eq (box11412_9_gram3_run64_eq))

private def box11412_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram3_run64 0 0 6 7 (55875142520108) false).map Grid.toRows)
private def box11412_9_gram3_left : Option (Grid 12) := box11412_9_gram3_leftRows.map Grid.ofRows
private theorem box11412_9_gram3_left_eq : splitChild? row11412Orientation.signs box11412_9_gram3_run64 0 0 6 7 (55875142520108) false = box11412_9_gram3_left := by decide +kernel

private def box11412_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram3_run64 0 0 6 7 (55875142520108) true).map Grid.toRows)
private def box11412_9_gram3_right : Option (Grid 12) := box11412_9_gram3_rightRows.map Grid.ofRows
private theorem box11412_9_gram3_right_eq : splitChild? row11412Orientation.signs box11412_9_gram3_run64 0 0 6 7 (55875142520108) true = box11412_9_gram3_right := by decide +kernel

private def box11412_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram3_left.bind (run row11412Orientation.signs 5 0xa376a365a67365736532))).map Grid.toRows)
private def box11412_9_gram4_run0 : Option (Grid 12) := box11412_9_gram4_run0Rows.map Grid.ofRows
private theorem box11412_9_gram4_run0_eq : (box11412_9_gram3_left.bind (run row11412Orientation.signs 5 0xa376a365a67365736532)) = box11412_9_gram4_run0 := by decide +kernel

private theorem box11412_9_gram4_run : box11412_9_gram3_left.bind (run row11412Orientation.signs 5 0xa376a365a67365736532) = box11412_9_gram4_run0 :=
  box11412_9_gram4_run0_eq

def box11412_9_gram4 : Tree 12 := .close 5 0xa376a365a67365736532
private theorem box11412_9_gram4_checked : box11412_9_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11412_9_gram4_run (by decide +kernel)

private def box11412_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram3_right.bind (run row11412Orientation.signs 15 0x2041423140312130432043ba42bab376b276327676a5a275657372636372))).map Grid.toRows)
private def box11412_9_gram5_run0 : Option (Grid 12) := box11412_9_gram5_run0Rows.map Grid.ofRows
private theorem box11412_9_gram5_run0_eq : (box11412_9_gram3_right.bind (run row11412Orientation.signs 15 0x2041423140312130432043ba42bab376b276327676a5a275657372636372)) = box11412_9_gram5_run0 := by decide +kernel

private theorem box11412_9_gram5_run : box11412_9_gram3_right.bind (run row11412Orientation.signs 15 0x2041423140312130432043ba42bab376b276327676a5a275657372636372) = box11412_9_gram5_run0 :=
  box11412_9_gram5_run0_eq

def box11412_9_gram5 : Tree 12 := .close 15 0x2041423140312130432043ba42bab376b276327676a5a275657372636372
private theorem box11412_9_gram5_checked : box11412_9_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_9_gram5_run (by decide +kernel)

def box11412_9_gram3 : Tree 12 := .split 75 0x63a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8537676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a36565737632653263a85376327676a5a365657363a8a365657363a8a365657363a8a365 6 7 (55875142520108) box11412_9_gram4 box11412_9_gram5
private theorem box11412_9_gram3_checked : box11412_9_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11412_9_gram3_run box11412_9_gram3_left_eq box11412_9_gram3_right_eq box11412_9_gram4_checked box11412_9_gram5_checked

def box11412_9_gram1 : Tree 12 := .split 0 0x0 6 10 (72551732516032) box11412_9_gram2 box11412_9_gram3
private theorem box11412_9_gram1_checked : box11412_9_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_9_gram1_run box11412_9_gram1_left_eq box11412_9_gram1_right_eq box11412_9_gram2_checked box11412_9_gram3_checked

private def box11412_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376))).map Grid.toRows)
private def box11412_9_gram6_run0 : Option (Grid 12) := box11412_9_gram6_run0Rows.map Grid.ofRows
private theorem box11412_9_gram6_run0_eq : (box11412_9_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376)) = box11412_9_gram6_run0 := by decide +kernel

private theorem box11412_9_gram6_run : box11412_9_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376) = box11412_9_gram6_run0 :=
  box11412_9_gram6_run0_eq

private def box11412_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram6_run0 0 0 6 10 (162505405643904) false).map Grid.toRows)
private def box11412_9_gram6_left : Option (Grid 12) := box11412_9_gram6_leftRows.map Grid.ofRows
private theorem box11412_9_gram6_left_eq : splitChild? row11412Orientation.signs box11412_9_gram6_run0 0 0 6 10 (162505405643904) false = box11412_9_gram6_left := by decide +kernel

private def box11412_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram6_run0 0 0 6 10 (162505405643904) true).map Grid.toRows)
private def box11412_9_gram6_right : Option (Grid 12) := box11412_9_gram6_rightRows.map Grid.ofRows
private theorem box11412_9_gram6_right_eq : splitChild? row11412Orientation.signs box11412_9_gram6_run0 0 0 6 10 (162505405643904) true = box11412_9_gram6_right := by decide +kernel

private def box11412_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram6_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8))).map Grid.toRows)
private def box11412_9_gram7_run0 : Option (Grid 12) := box11412_9_gram7_run0Rows.map Grid.ofRows
private theorem box11412_9_gram7_run0_eq : (box11412_9_gram6_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8)) = box11412_9_gram7_run0 := by decide +kernel

private theorem box11412_9_gram7_run : box11412_9_gram6_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8) = box11412_9_gram7_run0 :=
  box11412_9_gram7_run0_eq

private def box11412_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram7_run0 0 0 6 7 (53777430150672) false).map Grid.toRows)
private def box11412_9_gram7_left : Option (Grid 12) := box11412_9_gram7_leftRows.map Grid.ofRows
private theorem box11412_9_gram7_left_eq : splitChild? row11412Orientation.signs box11412_9_gram7_run0 0 0 6 7 (53777430150672) false = box11412_9_gram7_left := by decide +kernel

private def box11412_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram7_run0 0 0 6 7 (53777430150672) true).map Grid.toRows)
private def box11412_9_gram7_right : Option (Grid 12) := box11412_9_gram7_rightRows.map Grid.ofRows
private theorem box11412_9_gram7_right_eq : splitChild? row11412Orientation.signs box11412_9_gram7_run0 0 0 6 7 (53777430150672) true = box11412_9_gram7_right := by decide +kernel

private def box11412_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram7_left.bind (run row11412Orientation.signs 4 0xa375537665323276))).map Grid.toRows)
private def box11412_9_gram8_run0 : Option (Grid 12) := box11412_9_gram8_run0Rows.map Grid.ofRows
private theorem box11412_9_gram8_run0_eq : (box11412_9_gram7_left.bind (run row11412Orientation.signs 4 0xa375537665323276)) = box11412_9_gram8_run0 := by decide +kernel

private theorem box11412_9_gram8_run : box11412_9_gram7_left.bind (run row11412Orientation.signs 4 0xa375537665323276) = box11412_9_gram8_run0 :=
  box11412_9_gram8_run0_eq

private def box11412_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram8_run0 0 0 6 10 (140016987361936) false).map Grid.toRows)
private def box11412_9_gram8_left : Option (Grid 12) := box11412_9_gram8_leftRows.map Grid.ofRows
private theorem box11412_9_gram8_left_eq : splitChild? row11412Orientation.signs box11412_9_gram8_run0 0 0 6 10 (140016987361936) false = box11412_9_gram8_left := by decide +kernel

private def box11412_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram8_run0 0 0 6 10 (140016987361936) true).map Grid.toRows)
private def box11412_9_gram8_right : Option (Grid 12) := box11412_9_gram8_rightRows.map Grid.ofRows
private theorem box11412_9_gram8_right_eq : splitChild? row11412Orientation.signs box11412_9_gram8_run0 0 0 6 10 (140016987361936) true = box11412_9_gram8_right := by decide +kernel

private def box11412_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram8_left.bind (run row11412Orientation.signs 8 0x63a7a376a36565a363a85376a36565a7))).map Grid.toRows)
private def box11412_9_gram9_run0 : Option (Grid 12) := box11412_9_gram9_run0Rows.map Grid.ofRows
private theorem box11412_9_gram9_run0_eq : (box11412_9_gram8_left.bind (run row11412Orientation.signs 8 0x63a7a376a36565a363a85376a36565a7)) = box11412_9_gram9_run0 := by decide +kernel

private theorem box11412_9_gram9_run : box11412_9_gram8_left.bind (run row11412Orientation.signs 8 0x63a7a376a36565a363a85376a36565a7) = box11412_9_gram9_run0 :=
  box11412_9_gram9_run0_eq

def box11412_9_gram9 : Tree 12 := .close 8 0x63a7a376a36565a363a85376a36565a7
private theorem box11412_9_gram9_checked : box11412_9_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_9_gram9_run (by decide +kernel)

private def box11412_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram8_right.bind (run row11412Orientation.signs 6 0xb173b376657396ba63a885a6))).map Grid.toRows)
private def box11412_9_gram10_run0 : Option (Grid 12) := box11412_9_gram10_run0Rows.map Grid.ofRows
private theorem box11412_9_gram10_run0_eq : (box11412_9_gram8_right.bind (run row11412Orientation.signs 6 0xb173b376657396ba63a885a6)) = box11412_9_gram10_run0 := by decide +kernel

private theorem box11412_9_gram10_run : box11412_9_gram8_right.bind (run row11412Orientation.signs 6 0xb173b376657396ba63a885a6) = box11412_9_gram10_run0 :=
  box11412_9_gram10_run0_eq

private def box11412_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram10_run0 0 0 6 7 (38547418506293) false).map Grid.toRows)
private def box11412_9_gram10_left : Option (Grid 12) := box11412_9_gram10_leftRows.map Grid.ofRows
private theorem box11412_9_gram10_left_eq : splitChild? row11412Orientation.signs box11412_9_gram10_run0 0 0 6 7 (38547418506293) false = box11412_9_gram10_left := by decide +kernel

private def box11412_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram10_run0 0 0 6 7 (38547418506293) true).map Grid.toRows)
private def box11412_9_gram10_right : Option (Grid 12) := box11412_9_gram10_rightRows.map Grid.ofRows
private theorem box11412_9_gram10_right_eq : splitChild? row11412Orientation.signs box11412_9_gram10_run0 0 0 6 7 (38547418506293) true = box11412_9_gram10_right := by decide +kernel

private def box11412_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram10_left.bind (run row11412Orientation.signs 30 0x92312130321091ba93b692b691a421b3a1838163613232b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b27632765176))).map Grid.toRows)
private def box11412_9_gram11_run0 : Option (Grid 12) := box11412_9_gram11_run0Rows.map Grid.ofRows
private theorem box11412_9_gram11_run0_eq : (box11412_9_gram10_left.bind (run row11412Orientation.signs 30 0x92312130321091ba93b692b691a421b3a1838163613232b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b27632765176)) = box11412_9_gram11_run0 := by decide +kernel

private theorem box11412_9_gram11_run : box11412_9_gram10_left.bind (run row11412Orientation.signs 30 0x92312130321091ba93b692b691a421b3a1838163613232b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b27632765176) = box11412_9_gram11_run0 :=
  box11412_9_gram11_run0_eq

def box11412_9_gram11 : Tree 12 := .close 30 0x92312130321091ba93b692b691a421b3a1838163613232b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b27632765176
private theorem box11412_9_gram11_checked : box11412_9_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11412_9_gram11_run (by decide +kernel)

private def box11412_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram10_right.bind (run row11412Orientation.signs 14 0xb1a4b154a1835183b573b563a16381635163b13261322130b376b276))).map Grid.toRows)
private def box11412_9_gram12_run0 : Option (Grid 12) := box11412_9_gram12_run0Rows.map Grid.ofRows
private theorem box11412_9_gram12_run0_eq : (box11412_9_gram10_right.bind (run row11412Orientation.signs 14 0xb1a4b154a1835183b573b563a16381635163b13261322130b376b276)) = box11412_9_gram12_run0 := by decide +kernel

private theorem box11412_9_gram12_run : box11412_9_gram10_right.bind (run row11412Orientation.signs 14 0xb1a4b154a1835183b573b563a16381635163b13261322130b376b276) = box11412_9_gram12_run0 :=
  box11412_9_gram12_run0_eq

def box11412_9_gram12 : Tree 12 := .close 14 0xb1a4b154a1835183b573b563a16381635163b13261322130b376b276
private theorem box11412_9_gram12_checked : box11412_9_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_9_gram12_run (by decide +kernel)

def box11412_9_gram10 : Tree 12 := .split 6 0xb173b376657396ba63a885a6 6 7 (38547418506293) box11412_9_gram11 box11412_9_gram12
private theorem box11412_9_gram10_checked : box11412_9_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11412_9_gram10_run box11412_9_gram10_left_eq box11412_9_gram10_right_eq box11412_9_gram11_checked box11412_9_gram12_checked

def box11412_9_gram8 : Tree 12 := .split 4 0xa375537665323276 6 10 (140016987361936) box11412_9_gram9 box11412_9_gram10
private theorem box11412_9_gram8_checked : box11412_9_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box11412_9_gram8_run box11412_9_gram8_left_eq box11412_9_gram8_right_eq box11412_9_gram9_checked box11412_9_gram10_checked

private def box11412_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram7_right.bind (run row11412Orientation.signs 21 0xb1545183b5635163b37281726172b1327132213085a682a6b3765376b27682763276a275657387637263))).map Grid.toRows)
private def box11412_9_gram13_run0 : Option (Grid 12) := box11412_9_gram13_run0Rows.map Grid.ofRows
private theorem box11412_9_gram13_run0_eq : (box11412_9_gram7_right.bind (run row11412Orientation.signs 21 0xb1545183b5635163b37281726172b1327132213085a682a6b3765376b27682763276a275657387637263)) = box11412_9_gram13_run0 := by decide +kernel

private theorem box11412_9_gram13_run : box11412_9_gram7_right.bind (run row11412Orientation.signs 21 0xb1545183b5635163b37281726172b1327132213085a682a6b3765376b27682763276a275657387637263) = box11412_9_gram13_run0 :=
  box11412_9_gram13_run0_eq

def box11412_9_gram13 : Tree 12 := .close 21 0xb1545183b5635163b37281726172b1327132213085a682a6b3765376b27682763276a275657387637263
private theorem box11412_9_gram13_checked : box11412_9_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_9_gram13_run (by decide +kernel)

def box11412_9_gram7 : Tree 12 := .split 4 0xb173b376613063a8 6 7 (53777430150672) box11412_9_gram8 box11412_9_gram13
private theorem box11412_9_gram7_checked : box11412_9_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_9_gram7_run box11412_9_gram7_left_eq box11412_9_gram7_right_eq box11412_9_gram8_checked box11412_9_gram13_checked

private def box11412_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram6_right.bind (run row11412Orientation.signs 1 0x96ba))).map Grid.toRows)
private def box11412_9_gram14_run0 : Option (Grid 12) := box11412_9_gram14_run0Rows.map Grid.ofRows
private theorem box11412_9_gram14_run0_eq : (box11412_9_gram6_right.bind (run row11412Orientation.signs 1 0x96ba)) = box11412_9_gram14_run0 := by decide +kernel

private theorem box11412_9_gram14_run : box11412_9_gram6_right.bind (run row11412Orientation.signs 1 0x96ba) = box11412_9_gram14_run0 :=
  box11412_9_gram14_run0_eq

private def box11412_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram14_run0 0 0 6 7 (52991035228487) false).map Grid.toRows)
private def box11412_9_gram14_left : Option (Grid 12) := box11412_9_gram14_leftRows.map Grid.ofRows
private theorem box11412_9_gram14_left_eq : splitChild? row11412Orientation.signs box11412_9_gram14_run0 0 0 6 7 (52991035228487) false = box11412_9_gram14_left := by decide +kernel

private def box11412_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram14_run0 0 0 6 7 (52991035228487) true).map Grid.toRows)
private def box11412_9_gram14_right : Option (Grid 12) := box11412_9_gram14_rightRows.map Grid.ofRows
private theorem box11412_9_gram14_right_eq : splitChild? row11412Orientation.signs box11412_9_gram14_run0 0 0 6 7 (52991035228487) true = box11412_9_gram14_right := by decide +kernel

private def box11412_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram14_left.bind (run row11412Orientation.signs 4 0x8753617221303276))).map Grid.toRows)
private def box11412_9_gram15_run0 : Option (Grid 12) := box11412_9_gram15_run0Rows.map Grid.ofRows
private theorem box11412_9_gram15_run0_eq : (box11412_9_gram14_left.bind (run row11412Orientation.signs 4 0x8753617221303276)) = box11412_9_gram15_run0 := by decide +kernel

private theorem box11412_9_gram15_run : box11412_9_gram14_left.bind (run row11412Orientation.signs 4 0x8753617221303276) = box11412_9_gram15_run0 :=
  box11412_9_gram15_run0_eq

private def box11412_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram15_run0 0 0 6 10 (184993823925872) false).map Grid.toRows)
private def box11412_9_gram15_left : Option (Grid 12) := box11412_9_gram15_leftRows.map Grid.ofRows
private theorem box11412_9_gram15_left_eq : splitChild? row11412Orientation.signs box11412_9_gram15_run0 0 0 6 10 (184993823925872) false = box11412_9_gram15_left := by decide +kernel

private def box11412_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram15_run0 0 0 6 10 (184993823925872) true).map Grid.toRows)
private def box11412_9_gram15_right : Option (Grid 12) := box11412_9_gram15_rightRows.map Grid.ofRows
private theorem box11412_9_gram15_right_eq : splitChild? row11412Orientation.signs box11412_9_gram15_run0 0 0 6 10 (184993823925872) true = box11412_9_gram15_right := by decide +kernel

private def box11412_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram15_left.bind (run row11412Orientation.signs 6 0xa1838172613263a887a682a6))).map Grid.toRows)
private def box11412_9_gram16_run0 : Option (Grid 12) := box11412_9_gram16_run0Rows.map Grid.ofRows
private theorem box11412_9_gram16_run0_eq : (box11412_9_gram15_left.bind (run row11412Orientation.signs 6 0xa1838172613263a887a682a6)) = box11412_9_gram16_run0 := by decide +kernel

private theorem box11412_9_gram16_run : box11412_9_gram15_left.bind (run row11412Orientation.signs 6 0xa1838172613263a887a682a6) = box11412_9_gram16_run0 :=
  box11412_9_gram16_run0_eq

private def box11412_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram16_run0 0 0 6 7 (38154221045200) false).map Grid.toRows)
private def box11412_9_gram16_left : Option (Grid 12) := box11412_9_gram16_leftRows.map Grid.ofRows
private theorem box11412_9_gram16_left_eq : splitChild? row11412Orientation.signs box11412_9_gram16_run0 0 0 6 7 (38154221045200) false = box11412_9_gram16_left := by decide +kernel

private def box11412_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_9_gram16_run0 0 0 6 7 (38154221045200) true).map Grid.toRows)
private def box11412_9_gram16_right : Option (Grid 12) := box11412_9_gram16_rightRows.map Grid.ofRows
private theorem box11412_9_gram16_right_eq : splitChild? row11412Orientation.signs box11412_9_gram16_run0 0 0 6 7 (38154221045200) true = box11412_9_gram16_right := by decide +kernel

private def box11412_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram16_left.bind (run row11412Orientation.signs 30 0x93212130321093b692b691a421b3a183a3b132b1b231b32191ba81a7a1b4b1a4b154a1838172b1322130b4a951a7ba76b576b376b2763276b176a176))).map Grid.toRows)
private def box11412_9_gram17_run0 : Option (Grid 12) := box11412_9_gram17_run0Rows.map Grid.ofRows
private theorem box11412_9_gram17_run0_eq : (box11412_9_gram16_left.bind (run row11412Orientation.signs 30 0x93212130321093b692b691a421b3a183a3b132b1b231b32191ba81a7a1b4b1a4b154a1838172b1322130b4a951a7ba76b576b376b2763276b176a176)) = box11412_9_gram17_run0 := by decide +kernel

private theorem box11412_9_gram17_run : box11412_9_gram16_left.bind (run row11412Orientation.signs 30 0x93212130321093b692b691a421b3a183a3b132b1b231b32191ba81a7a1b4b1a4b154a1838172b1322130b4a951a7ba76b576b376b2763276b176a176) = box11412_9_gram17_run0 :=
  box11412_9_gram17_run0_eq

def box11412_9_gram17 : Tree 12 := .close 30 0x93212130321093b692b691a421b3a183a3b132b1b231b32191ba81a7a1b4b1a4b154a1838172b1322130b4a951a7ba76b576b376b2763276b176a176
private theorem box11412_9_gram17_checked : box11412_9_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box11412_9_gram17_run (by decide +kernel)

private def box11412_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram16_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_9_gram18_run0 : Option (Grid 12) := box11412_9_gram18_run0Rows.map Grid.ofRows
private theorem box11412_9_gram18_run0_eq : (box11412_9_gram16_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_9_gram18_run0 := by decide +kernel

private theorem box11412_9_gram18_run : box11412_9_gram16_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_9_gram18_run0 :=
  box11412_9_gram18_run0_eq

def box11412_9_gram18 : Tree 12 := .close 1 0xa076
private theorem box11412_9_gram18_checked : box11412_9_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11412_9_gram18_run (by decide +kernel)

def box11412_9_gram16 : Tree 12 := .split 6 0xa1838172613263a887a682a6 6 7 (38154221045200) box11412_9_gram17 box11412_9_gram18
private theorem box11412_9_gram16_checked : box11412_9_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box11412_9_gram16_run box11412_9_gram16_left_eq box11412_9_gram16_right_eq box11412_9_gram17_checked box11412_9_gram18_checked

private def box11412_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram15_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_9_gram19_run0 : Option (Grid 12) := box11412_9_gram19_run0Rows.map Grid.ofRows
private theorem box11412_9_gram19_run0_eq : (box11412_9_gram15_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_9_gram19_run0 := by decide +kernel

private theorem box11412_9_gram19_run : box11412_9_gram15_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_9_gram19_run0 :=
  box11412_9_gram19_run0_eq

def box11412_9_gram19 : Tree 12 := .close 1 0xa076
private theorem box11412_9_gram19_checked : box11412_9_gram19.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11412_9_gram19_run (by decide +kernel)

def box11412_9_gram15 : Tree 12 := .split 4 0x8753617221303276 6 10 (184993823925872) box11412_9_gram16 box11412_9_gram19
private theorem box11412_9_gram15_checked : box11412_9_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11412_9_gram15_run box11412_9_gram15_left_eq box11412_9_gram15_right_eq box11412_9_gram16_checked box11412_9_gram19_checked

private def box11412_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_9_gram14_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_9_gram20_run0 : Option (Grid 12) := box11412_9_gram20_run0Rows.map Grid.ofRows
private theorem box11412_9_gram20_run0_eq : (box11412_9_gram14_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_9_gram20_run0 := by decide +kernel

private theorem box11412_9_gram20_run : box11412_9_gram14_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_9_gram20_run0 :=
  box11412_9_gram20_run0_eq

def box11412_9_gram20 : Tree 12 := .close 1 0xa076
private theorem box11412_9_gram20_checked : box11412_9_gram20.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_9_gram20_run (by decide +kernel)

def box11412_9_gram14 : Tree 12 := .split 1 0x96ba 6 7 (52991035228487) box11412_9_gram15 box11412_9_gram20
private theorem box11412_9_gram14_checked : box11412_9_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_9_gram14_run box11412_9_gram14_left_eq box11412_9_gram14_right_eq box11412_9_gram15_checked box11412_9_gram20_checked

def box11412_9_gram6 : Tree 12 := .split 2 0xa375a376 6 10 (162505405643904) box11412_9_gram7 box11412_9_gram14
private theorem box11412_9_gram6_checked : box11412_9_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_9_gram6_run box11412_9_gram6_left_eq box11412_9_gram6_right_eq box11412_9_gram7_checked box11412_9_gram14_checked

def box11412_9_gram0 : Tree 12 := .split 15 0x6532537665325376327676326532603240316130b4a95376327665737653 6 10 (117528569079968) box11412_9_gram1 box11412_9_gram6
private theorem box11412_9_gram0_checked : box11412_9_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_9_start = true :=
  Tree.checkToFrom_split_eq box11412_9_gram0_run box11412_9_gram0_left_eq box11412_9_gram0_right_eq box11412_9_gram1_checked box11412_9_gram6_checked

def box11412_9 : CoherenceTree 12 := .box box11412_9_gram0

theorem box11412_9_checked : box11412_9.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11412_9_gram0)
    box11412_9_start_eq box11412_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
