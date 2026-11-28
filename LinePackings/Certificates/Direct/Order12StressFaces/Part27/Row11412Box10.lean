module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11412_10_start : Option (Grid 12) := box11412_10_startRows.map Grid.ofRows
private theorem box11412_10_start_eq : (some (angleStart row11412Pattern row11412Cuts (207482242207841, 207851678114774))) = box11412_10_start := by decide +kernel

private def box11412_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_start.bind (run row11412Orientation.signs 11 0x653253763276763265326032b4a95376327665737653))).map Grid.toRows)
private def box11412_10_gram0_run0 : Option (Grid 12) := box11412_10_gram0_run0Rows.map Grid.ofRows
private theorem box11412_10_gram0_run0_eq : (box11412_10_start.bind (run row11412Orientation.signs 11 0x653253763276763265326032b4a95376327665737653)) = box11412_10_gram0_run0 := by decide +kernel

private theorem box11412_10_gram0_run : box11412_10_start.bind (run row11412Orientation.signs 11 0x653253763276763265326032b4a95376327665737653) = box11412_10_gram0_run0 :=
  box11412_10_gram0_run0_eq

private def box11412_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram0_run0 0 0 6 10 (118224929257558) false).map Grid.toRows)
private def box11412_10_gram0_left : Option (Grid 12) := box11412_10_gram0_leftRows.map Grid.ofRows
private theorem box11412_10_gram0_left_eq : splitChild? row11412Orientation.signs box11412_10_gram0_run0 0 0 6 10 (118224929257558) false = box11412_10_gram0_left := by decide +kernel

private def box11412_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram0_run0 0 0 6 10 (118224929257558) true).map Grid.toRows)
private def box11412_10_gram0_right : Option (Grid 12) := box11412_10_gram0_rightRows.map Grid.ofRows
private theorem box11412_10_gram0_right_eq : splitChild? row11412Orientation.signs box11412_10_gram0_run0 0 0 6 10 (118224929257558) true = box11412_10_gram0_right := by decide +kernel

private theorem box11412_10_gram1_run : box11412_10_gram0_left.bind (run row11412Orientation.signs 0 0x0) = box11412_10_gram0_left :=
  run_from_zero row11412Orientation.signs 0 box11412_10_gram0_left

private def box11412_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram0_left 0 0 6 10 (73411554828950) false).map Grid.toRows)
private def box11412_10_gram1_left : Option (Grid 12) := box11412_10_gram1_leftRows.map Grid.ofRows
private theorem box11412_10_gram1_left_eq : splitChild? row11412Orientation.signs box11412_10_gram0_left 0 0 6 10 (73411554828950) false = box11412_10_gram1_left := by decide +kernel

private def box11412_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram0_left 0 0 6 10 (73411554828950) true).map Grid.toRows)
private def box11412_10_gram1_right : Option (Grid 12) := box11412_10_gram1_rightRows.map Grid.ofRows
private theorem box11412_10_gram1_right_eq : splitChild? row11412Orientation.signs box11412_10_gram0_left 0 0 6 10 (73411554828950) true = box11412_10_gram1_right := by decide +kernel

private def box11412_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram1_left.bind (run row11412Orientation.signs 2 0xa376a365))).map Grid.toRows)
private def box11412_10_gram2_run0 : Option (Grid 12) := box11412_10_gram2_run0Rows.map Grid.ofRows
private theorem box11412_10_gram2_run0_eq : (box11412_10_gram1_left.bind (run row11412Orientation.signs 2 0xa376a365)) = box11412_10_gram2_run0 := by decide +kernel

private theorem box11412_10_gram2_run : box11412_10_gram1_left.bind (run row11412Orientation.signs 2 0xa376a365) = box11412_10_gram2_run0 :=
  box11412_10_gram2_run0_eq

def box11412_10_gram2 : Tree 12 := .close 2 0xa376a365
private theorem box11412_10_gram2_checked : box11412_10_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_10_gram2_run (by decide +kernel)

private def box11412_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram1_right.bind (run row11412Orientation.signs 32 0xa37676a563a5a36565a3a6537632653263a85376327676a5a3656573a6537632653263a85376327676a5a36565737632653263a85376327676a5a3656573653263a8537676a5a365))).map Grid.toRows)
private def box11412_10_gram3_run0 : Option (Grid 12) := box11412_10_gram3_run0Rows.map Grid.ofRows
private theorem box11412_10_gram3_run0_eq : (box11412_10_gram1_right.bind (run row11412Orientation.signs 32 0xa37676a563a5a36565a3a6537632653263a85376327676a5a3656573a6537632653263a85376327676a5a36565737632653263a85376327676a5a3656573653263a8537676a5a365)) = box11412_10_gram3_run0 := by decide +kernel

private def box11412_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram3_run0.bind (run row11412Orientation.signs 4 0xa37676a563a5a365))).map Grid.toRows)
private def box11412_10_gram3_run32 : Option (Grid 12) := box11412_10_gram3_run32Rows.map Grid.ofRows
private theorem box11412_10_gram3_run32_eq : (box11412_10_gram3_run0.bind (run row11412Orientation.signs 4 0xa37676a563a5a365)) = box11412_10_gram3_run32 := by decide +kernel

private theorem box11412_10_gram3_run : box11412_10_gram1_right.bind (run row11412Orientation.signs 36 0xa37676a563a5a36565a3a6537632653263a85376327676a5a3656573a6537632653263a85376327676a5a36565737632653263a85376327676a5a3656573653263a8537676a5a365) = box11412_10_gram3_run32 :=
  run_from_eq row11412Orientation.signs 32 4 0xa37676a563a5a36565a3a6537632653263a85376327676a5a3656573a6537632653263a85376327676a5a36565737632653263a85376327676a5a3656573653263a8537676a5a365 box11412_10_gram3_run0_eq (box11412_10_gram3_run32_eq)

def box11412_10_gram3 : Tree 12 := .close 36 0xa37676a563a5a36565a3a6537632653263a85376327676a5a3656573a6537632653263a85376327676a5a36565737632653263a85376327676a5a3656573653263a8537676a5a365
private theorem box11412_10_gram3_checked : box11412_10_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11412_10_gram3_run (by decide +kernel)

def box11412_10_gram1 : Tree 12 := .split 0 0x0 6 10 (73411554828950) box11412_10_gram2 box11412_10_gram3
private theorem box11412_10_gram1_checked : box11412_10_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_10_gram1_run box11412_10_gram1_left_eq box11412_10_gram1_right_eq box11412_10_gram2_checked box11412_10_gram3_checked

private def box11412_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376))).map Grid.toRows)
private def box11412_10_gram4_run0 : Option (Grid 12) := box11412_10_gram4_run0Rows.map Grid.ofRows
private theorem box11412_10_gram4_run0_eq : (box11412_10_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376)) = box11412_10_gram4_run0 := by decide +kernel

private theorem box11412_10_gram4_run : box11412_10_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376) = box11412_10_gram4_run0 :=
  box11412_10_gram4_run0_eq

private def box11412_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram4_run0 0 0 6 10 (163038303686166) false).map Grid.toRows)
private def box11412_10_gram4_left : Option (Grid 12) := box11412_10_gram4_leftRows.map Grid.ofRows
private theorem box11412_10_gram4_left_eq : splitChild? row11412Orientation.signs box11412_10_gram4_run0 0 0 6 10 (163038303686166) false = box11412_10_gram4_left := by decide +kernel

private def box11412_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram4_run0 0 0 6 10 (163038303686166) true).map Grid.toRows)
private def box11412_10_gram4_right : Option (Grid 12) := box11412_10_gram4_rightRows.map Grid.ofRows
private theorem box11412_10_gram4_right_eq : splitChild? row11412Orientation.signs box11412_10_gram4_run0 0 0 6 10 (163038303686166) true = box11412_10_gram4_right := by decide +kernel

private def box11412_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram4_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8))).map Grid.toRows)
private def box11412_10_gram5_run0 : Option (Grid 12) := box11412_10_gram5_run0Rows.map Grid.ofRows
private theorem box11412_10_gram5_run0_eq : (box11412_10_gram4_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8)) = box11412_10_gram5_run0 := by decide +kernel

private theorem box11412_10_gram5_run : box11412_10_gram4_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8) = box11412_10_gram5_run0 :=
  box11412_10_gram5_run0_eq

private def box11412_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram5_run0 0 0 6 7 (51883833014849) false).map Grid.toRows)
private def box11412_10_gram5_left : Option (Grid 12) := box11412_10_gram5_leftRows.map Grid.ofRows
private theorem box11412_10_gram5_left_eq : splitChild? row11412Orientation.signs box11412_10_gram5_run0 0 0 6 7 (51883833014849) false = box11412_10_gram5_left := by decide +kernel

private def box11412_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram5_run0 0 0 6 7 (51883833014849) true).map Grid.toRows)
private def box11412_10_gram5_right : Option (Grid 12) := box11412_10_gram5_rightRows.map Grid.ofRows
private theorem box11412_10_gram5_right_eq : splitChild? row11412Orientation.signs box11412_10_gram5_run0 0 0 6 7 (51883833014849) true = box11412_10_gram5_right := by decide +kernel

private def box11412_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram5_left.bind (run row11412Orientation.signs 2 0xa3755376))).map Grid.toRows)
private def box11412_10_gram6_run0 : Option (Grid 12) := box11412_10_gram6_run0Rows.map Grid.ofRows
private theorem box11412_10_gram6_run0_eq : (box11412_10_gram5_left.bind (run row11412Orientation.signs 2 0xa3755376)) = box11412_10_gram6_run0 := by decide +kernel

private theorem box11412_10_gram6_run : box11412_10_gram5_left.bind (run row11412Orientation.signs 2 0xa3755376) = box11412_10_gram6_run0 :=
  box11412_10_gram6_run0_eq

private def box11412_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram6_run0 0 0 6 10 (140631616471862) false).map Grid.toRows)
private def box11412_10_gram6_left : Option (Grid 12) := box11412_10_gram6_leftRows.map Grid.ofRows
private theorem box11412_10_gram6_left_eq : splitChild? row11412Orientation.signs box11412_10_gram6_run0 0 0 6 10 (140631616471862) false = box11412_10_gram6_left := by decide +kernel

private def box11412_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram6_run0 0 0 6 10 (140631616471862) true).map Grid.toRows)
private def box11412_10_gram6_right : Option (Grid 12) := box11412_10_gram6_rightRows.map Grid.ofRows
private theorem box11412_10_gram6_right_eq : splitChild? row11412Orientation.signs box11412_10_gram6_run0 0 0 6 10 (140631616471862) true = box11412_10_gram6_right := by decide +kernel

private def box11412_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram6_left.bind (run row11412Orientation.signs 12 0x537676a565a363a865a763a7537676a5a365657363a865a7))).map Grid.toRows)
private def box11412_10_gram7_run0 : Option (Grid 12) := box11412_10_gram7_run0Rows.map Grid.ofRows
private theorem box11412_10_gram7_run0_eq : (box11412_10_gram6_left.bind (run row11412Orientation.signs 12 0x537676a565a363a865a763a7537676a5a365657363a865a7)) = box11412_10_gram7_run0 := by decide +kernel

private theorem box11412_10_gram7_run : box11412_10_gram6_left.bind (run row11412Orientation.signs 12 0x537676a565a363a865a763a7537676a5a365657363a865a7) = box11412_10_gram7_run0 :=
  box11412_10_gram7_run0_eq

def box11412_10_gram7 : Tree 12 := .close 12 0x537676a565a363a865a763a7537676a5a365657363a865a7
private theorem box11412_10_gram7_checked : box11412_10_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_10_gram7_run (by decide +kernel)

private def box11412_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram6_right.bind (run row11412Orientation.signs 4 0x85a6657396ba63a8))).map Grid.toRows)
private def box11412_10_gram8_run0 : Option (Grid 12) := box11412_10_gram8_run0Rows.map Grid.ofRows
private theorem box11412_10_gram8_run0_eq : (box11412_10_gram6_right.bind (run row11412Orientation.signs 4 0x85a6657396ba63a8)) = box11412_10_gram8_run0 := by decide +kernel

private theorem box11412_10_gram8_run : box11412_10_gram6_right.bind (run row11412Orientation.signs 4 0x85a6657396ba63a8) = box11412_10_gram8_run0 :=
  box11412_10_gram8_run0_eq

private def box11412_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram8_run0 0 0 6 7 (38144775939549) false).map Grid.toRows)
private def box11412_10_gram8_left : Option (Grid 12) := box11412_10_gram8_leftRows.map Grid.ofRows
private theorem box11412_10_gram8_left_eq : splitChild? row11412Orientation.signs box11412_10_gram8_run0 0 0 6 7 (38144775939549) false = box11412_10_gram8_left := by decide +kernel

private def box11412_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram8_run0 0 0 6 7 (38144775939549) true).map Grid.toRows)
private def box11412_10_gram8_right : Option (Grid 12) := box11412_10_gram8_rightRows.map Grid.ofRows
private theorem box11412_10_gram8_right_eq : splitChild? row11412Orientation.signs box11412_10_gram8_run0 0 0 6 7 (38144775939549) true = box11412_10_gram8_right := by decide +kernel

private def box11412_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram8_left.bind (run row11412Orientation.signs 32 0x9362923193212130321092ba91ba93b692b691a421b3b132a2b132b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b2763276b176))).map Grid.toRows)
private def box11412_10_gram9_run0 : Option (Grid 12) := box11412_10_gram9_run0Rows.map Grid.ofRows
private theorem box11412_10_gram9_run0_eq : (box11412_10_gram8_left.bind (run row11412Orientation.signs 32 0x9362923193212130321092ba91ba93b692b691a421b3b132a2b132b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b2763276b176)) = box11412_10_gram9_run0 := by decide +kernel

private theorem box11412_10_gram9_run : box11412_10_gram8_left.bind (run row11412Orientation.signs 32 0x9362923193212130321092ba91ba93b692b691a421b3b132a2b132b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b2763276b176) = box11412_10_gram9_run0 :=
  box11412_10_gram9_run0_eq

def box11412_10_gram9 : Tree 12 := .close 32 0x9362923193212130321092ba91ba93b692b691a421b3b132a2b132b1b231b321a1b4b1a4b154a1835183b573a1638163b13261322130b576b376b2763276b176
private theorem box11412_10_gram9_checked : box11412_10_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_10_gram9_run (by decide +kernel)

private def box11412_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram8_right.bind (run row11412Orientation.signs 15 0xb1545183b57381635163b1326132213085a6b576b3765376b27632766573))).map Grid.toRows)
private def box11412_10_gram10_run0 : Option (Grid 12) := box11412_10_gram10_run0Rows.map Grid.ofRows
private theorem box11412_10_gram10_run0_eq : (box11412_10_gram8_right.bind (run row11412Orientation.signs 15 0xb1545183b57381635163b1326132213085a6b576b3765376b27632766573)) = box11412_10_gram10_run0 := by decide +kernel

private theorem box11412_10_gram10_run : box11412_10_gram8_right.bind (run row11412Orientation.signs 15 0xb1545183b57381635163b1326132213085a6b576b3765376b27632766573) = box11412_10_gram10_run0 :=
  box11412_10_gram10_run0_eq

def box11412_10_gram10 : Tree 12 := .close 15 0xb1545183b57381635163b1326132213085a6b576b3765376b27632766573
private theorem box11412_10_gram10_checked : box11412_10_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11412_10_gram10_run (by decide +kernel)

def box11412_10_gram8 : Tree 12 := .split 4 0x85a6657396ba63a8 6 7 (38144775939549) box11412_10_gram9 box11412_10_gram10
private theorem box11412_10_gram8_checked : box11412_10_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_10_gram8_run box11412_10_gram8_left_eq box11412_10_gram8_right_eq box11412_10_gram9_checked box11412_10_gram10_checked

def box11412_10_gram6 : Tree 12 := .split 2 0xa3755376 6 10 (140631616471862) box11412_10_gram7 box11412_10_gram8
private theorem box11412_10_gram6_checked : box11412_10_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box11412_10_gram6_run box11412_10_gram6_left_eq box11412_10_gram6_right_eq box11412_10_gram7_checked box11412_10_gram8_checked

private def box11412_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram5_right.bind (run row11412Orientation.signs 18 0xb1545183b563b3728172b1325132213085a682a6b3765376b2763276a275657387637263))).map Grid.toRows)
private def box11412_10_gram11_run0 : Option (Grid 12) := box11412_10_gram11_run0Rows.map Grid.ofRows
private theorem box11412_10_gram11_run0_eq : (box11412_10_gram5_right.bind (run row11412Orientation.signs 18 0xb1545183b563b3728172b1325132213085a682a6b3765376b2763276a275657387637263)) = box11412_10_gram11_run0 := by decide +kernel

private theorem box11412_10_gram11_run : box11412_10_gram5_right.bind (run row11412Orientation.signs 18 0xb1545183b563b3728172b1325132213085a682a6b3765376b2763276a275657387637263) = box11412_10_gram11_run0 :=
  box11412_10_gram11_run0_eq

def box11412_10_gram11 : Tree 12 := .close 18 0xb1545183b563b3728172b1325132213085a682a6b3765376b2763276a275657387637263
private theorem box11412_10_gram11_checked : box11412_10_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11412_10_gram11_run (by decide +kernel)

def box11412_10_gram5 : Tree 12 := .split 4 0xb173b376613063a8 6 7 (51883833014849) box11412_10_gram6 box11412_10_gram11
private theorem box11412_10_gram5_checked : box11412_10_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11412_10_gram5_run box11412_10_gram5_left_eq box11412_10_gram5_right_eq box11412_10_gram6_checked box11412_10_gram11_checked

private def box11412_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram4_right.bind (run row11412Orientation.signs 1 0x96ba))).map Grid.toRows)
private def box11412_10_gram12_run0 : Option (Grid 12) := box11412_10_gram12_run0Rows.map Grid.ofRows
private theorem box11412_10_gram12_run0_eq : (box11412_10_gram4_right.bind (run row11412Orientation.signs 1 0x96ba)) = box11412_10_gram12_run0 := by decide +kernel

private theorem box11412_10_gram12_run : box11412_10_gram4_right.bind (run row11412Orientation.signs 1 0x96ba) = box11412_10_gram12_run0 :=
  box11412_10_gram12_run0_eq

private def box11412_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram12_run0 0 0 6 7 (51883833014849) false).map Grid.toRows)
private def box11412_10_gram12_left : Option (Grid 12) := box11412_10_gram12_leftRows.map Grid.ofRows
private theorem box11412_10_gram12_left_eq : splitChild? row11412Orientation.signs box11412_10_gram12_run0 0 0 6 7 (51883833014849) false = box11412_10_gram12_left := by decide +kernel

private def box11412_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram12_run0 0 0 6 7 (51883833014849) true).map Grid.toRows)
private def box11412_10_gram12_right : Option (Grid 12) := box11412_10_gram12_rightRows.map Grid.ofRows
private theorem box11412_10_gram12_right_eq : splitChild? row11412Orientation.signs box11412_10_gram12_run0 0 0 6 7 (51883833014849) true = box11412_10_gram12_right := by decide +kernel

private def box11412_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram12_left.bind (run row11412Orientation.signs 2 0x2130a276))).map Grid.toRows)
private def box11412_10_gram13_run0 : Option (Grid 12) := box11412_10_gram13_run0Rows.map Grid.ofRows
private theorem box11412_10_gram13_run0_eq : (box11412_10_gram12_left.bind (run row11412Orientation.signs 2 0x2130a276)) = box11412_10_gram13_run0 := by decide +kernel

private theorem box11412_10_gram13_run : box11412_10_gram12_left.bind (run row11412Orientation.signs 2 0x2130a276) = box11412_10_gram13_run0 :=
  box11412_10_gram13_run0_eq

private def box11412_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram13_run0 0 0 6 10 (185444990900470) false).map Grid.toRows)
private def box11412_10_gram13_left : Option (Grid 12) := box11412_10_gram13_leftRows.map Grid.ofRows
private theorem box11412_10_gram13_left_eq : splitChild? row11412Orientation.signs box11412_10_gram13_run0 0 0 6 10 (185444990900470) false = box11412_10_gram13_left := by decide +kernel

private def box11412_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram13_run0 0 0 6 10 (185444990900470) true).map Grid.toRows)
private def box11412_10_gram13_right : Option (Grid 12) := box11412_10_gram13_rightRows.map Grid.ofRows
private theorem box11412_10_gram13_right_eq : splitChild? row11412Orientation.signs box11412_10_gram13_run0 0 0 6 10 (185444990900470) true = box11412_10_gram13_right := by decide +kernel

private def box11412_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram13_left.bind (run row11412Orientation.signs 8 0xb173b3765183817263a887a685a682a6))).map Grid.toRows)
private def box11412_10_gram14_run0 : Option (Grid 12) := box11412_10_gram14_run0Rows.map Grid.ofRows
private theorem box11412_10_gram14_run0_eq : (box11412_10_gram13_left.bind (run row11412Orientation.signs 8 0xb173b3765183817263a887a685a682a6)) = box11412_10_gram14_run0 := by decide +kernel

private theorem box11412_10_gram14_run : box11412_10_gram13_left.bind (run row11412Orientation.signs 8 0xb173b3765183817263a887a685a682a6) = box11412_10_gram14_run0 :=
  box11412_10_gram14_run0_eq

private def box11412_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram14_run0 0 0 6 7 (38144775939549) false).map Grid.toRows)
private def box11412_10_gram14_left : Option (Grid 12) := box11412_10_gram14_leftRows.map Grid.ofRows
private theorem box11412_10_gram14_left_eq : splitChild? row11412Orientation.signs box11412_10_gram14_run0 0 0 6 7 (38144775939549) false = box11412_10_gram14_left := by decide +kernel

private def box11412_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_10_gram14_run0 0 0 6 7 (38144775939549) true).map Grid.toRows)
private def box11412_10_gram14_right : Option (Grid 12) := box11412_10_gram14_rightRows.map Grid.ofRows
private theorem box11412_10_gram14_right_eq : splitChild? row11412Orientation.signs box11412_10_gram14_run0 0 0 6 7 (38144775939549) true = box11412_10_gram14_right := by decide +kernel

private def box11412_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram14_left.bind (run row11412Orientation.signs 25 0x93212130321091ba93b692b691a421b332b1b231b321a1b4b1a4b154a1838172b1322130b4a987a6ba76b576b376b2763276))).map Grid.toRows)
private def box11412_10_gram15_run0 : Option (Grid 12) := box11412_10_gram15_run0Rows.map Grid.ofRows
private theorem box11412_10_gram15_run0_eq : (box11412_10_gram14_left.bind (run row11412Orientation.signs 25 0x93212130321091ba93b692b691a421b332b1b231b321a1b4b1a4b154a1838172b1322130b4a987a6ba76b576b376b2763276)) = box11412_10_gram15_run0 := by decide +kernel

private theorem box11412_10_gram15_run : box11412_10_gram14_left.bind (run row11412Orientation.signs 25 0x93212130321091ba93b692b691a421b332b1b231b321a1b4b1a4b154a1838172b1322130b4a987a6ba76b576b376b2763276) = box11412_10_gram15_run0 :=
  box11412_10_gram15_run0_eq

def box11412_10_gram15 : Tree 12 := .close 25 0x93212130321091ba93b692b691a421b332b1b231b321a1b4b1a4b154a1838172b1322130b4a987a6ba76b576b376b2763276
private theorem box11412_10_gram15_checked : box11412_10_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box11412_10_gram15_run (by decide +kernel)

private def box11412_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram14_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_10_gram16_run0 : Option (Grid 12) := box11412_10_gram16_run0Rows.map Grid.ofRows
private theorem box11412_10_gram16_run0_eq : (box11412_10_gram14_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_10_gram16_run0 := by decide +kernel

private theorem box11412_10_gram16_run : box11412_10_gram14_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_10_gram16_run0 :=
  box11412_10_gram16_run0_eq

def box11412_10_gram16 : Tree 12 := .close 1 0xa076
private theorem box11412_10_gram16_checked : box11412_10_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_10_gram16_run (by decide +kernel)

def box11412_10_gram14 : Tree 12 := .split 8 0xb173b3765183817263a887a685a682a6 6 7 (38144775939549) box11412_10_gram15 box11412_10_gram16
private theorem box11412_10_gram14_checked : box11412_10_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box11412_10_gram14_run box11412_10_gram14_left_eq box11412_10_gram14_right_eq box11412_10_gram15_checked box11412_10_gram16_checked

private def box11412_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram13_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_10_gram17_run0 : Option (Grid 12) := box11412_10_gram17_run0Rows.map Grid.ofRows
private theorem box11412_10_gram17_run0_eq : (box11412_10_gram13_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_10_gram17_run0 := by decide +kernel

private theorem box11412_10_gram17_run : box11412_10_gram13_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_10_gram17_run0 :=
  box11412_10_gram17_run0_eq

def box11412_10_gram17 : Tree 12 := .close 1 0xa076
private theorem box11412_10_gram17_checked : box11412_10_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box11412_10_gram17_run (by decide +kernel)

def box11412_10_gram13 : Tree 12 := .split 2 0x2130a276 6 10 (185444990900470) box11412_10_gram14 box11412_10_gram17
private theorem box11412_10_gram13_checked : box11412_10_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box11412_10_gram13_run box11412_10_gram13_left_eq box11412_10_gram13_right_eq box11412_10_gram14_checked box11412_10_gram17_checked

private def box11412_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_10_gram12_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_10_gram18_run0 : Option (Grid 12) := box11412_10_gram18_run0Rows.map Grid.ofRows
private theorem box11412_10_gram18_run0_eq : (box11412_10_gram12_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_10_gram18_run0 := by decide +kernel

private theorem box11412_10_gram18_run : box11412_10_gram12_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_10_gram18_run0 :=
  box11412_10_gram18_run0_eq

def box11412_10_gram18 : Tree 12 := .close 1 0xa076
private theorem box11412_10_gram18_checked : box11412_10_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11412_10_gram18_run (by decide +kernel)

def box11412_10_gram12 : Tree 12 := .split 1 0x96ba 6 7 (51883833014849) box11412_10_gram13 box11412_10_gram18
private theorem box11412_10_gram12_checked : box11412_10_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_10_gram12_run box11412_10_gram12_left_eq box11412_10_gram12_right_eq box11412_10_gram13_checked box11412_10_gram18_checked

def box11412_10_gram4 : Tree 12 := .split 2 0xa375a376 6 10 (163038303686166) box11412_10_gram5 box11412_10_gram12
private theorem box11412_10_gram4_checked : box11412_10_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_10_gram4_run box11412_10_gram4_left_eq box11412_10_gram4_right_eq box11412_10_gram5_checked box11412_10_gram12_checked

def box11412_10_gram0 : Tree 12 := .split 11 0x653253763276763265326032b4a95376327665737653 6 10 (118224929257558) box11412_10_gram1 box11412_10_gram4
private theorem box11412_10_gram0_checked : box11412_10_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_10_start = true :=
  Tree.checkToFrom_split_eq box11412_10_gram0_run box11412_10_gram0_left_eq box11412_10_gram0_right_eq box11412_10_gram1_checked box11412_10_gram4_checked

def box11412_10 : CoherenceTree 12 := .box box11412_10_gram0

theorem box11412_10_checked : box11412_10.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11412_10_gram0)
    box11412_10_start_eq box11412_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
