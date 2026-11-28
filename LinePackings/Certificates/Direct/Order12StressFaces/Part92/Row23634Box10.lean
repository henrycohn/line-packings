module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23634 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23634_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23634Pattern row23634Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23634_10_start : Option (Grid 12) := box23634_10_startRows.map Grid.ofRows
private theorem box23634_10_start_eq : (some (angleStart row23634Pattern row23634Cuts (208590549928640, 208959985835573))) = box23634_10_start := by decide +kernel

private def box23634_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_start.bind (run row23634Orientation.signs 18 0x94a797a42130321094a797a494602130321094a79753b3827382b6816481735121606420))).map Grid.toRows)
private def box23634_10_gram0_run0 : Option (Grid 12) := box23634_10_gram0_run0Rows.map Grid.ofRows
private theorem box23634_10_gram0_run0_eq : (box23634_10_start.bind (run row23634Orientation.signs 18 0x94a797a42130321094a797a494602130321094a79753b3827382b6816481735121606420)) = box23634_10_gram0_run0 := by decide +kernel

private theorem box23634_10_gram0_run : box23634_10_start.bind (run row23634Orientation.signs 18 0x94a797a42130321094a797a494602130321094a79753b3827382b6816481735121606420) = box23634_10_gram0_run0 :=
  box23634_10_gram0_run0_eq

private def box23634_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram0_run0 0 0 3 10 (118321138968950) false).map Grid.toRows)
private def box23634_10_gram0_left : Option (Grid 12) := box23634_10_gram0_leftRows.map Grid.ofRows
private theorem box23634_10_gram0_left_eq : splitChild? row23634Orientation.signs box23634_10_gram0_run0 0 0 3 10 (118321138968950) false = box23634_10_gram0_left := by decide +kernel

private def box23634_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram0_run0 0 0 3 10 (118321138968950) true).map Grid.toRows)
private def box23634_10_gram0_right : Option (Grid 12) := box23634_10_gram0_rightRows.map Grid.ofRows
private theorem box23634_10_gram0_right_eq : splitChild? row23634Orientation.signs box23634_10_gram0_run0 0 0 3 10 (118321138968950) true = box23634_10_gram0_right := by decide +kernel

private def box23634_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram0_left.bind (run row23634Orientation.signs 12 0x8061b2a7a2436152843280322130321043bab28721303210))).map Grid.toRows)
private def box23634_10_gram1_run0 : Option (Grid 12) := box23634_10_gram1_run0Rows.map Grid.ofRows
private theorem box23634_10_gram1_run0_eq : (box23634_10_gram0_left.bind (run row23634Orientation.signs 12 0x8061b2a7a2436152843280322130321043bab28721303210)) = box23634_10_gram1_run0 := by decide +kernel

private theorem box23634_10_gram1_run : box23634_10_gram0_left.bind (run row23634Orientation.signs 12 0x8061b2a7a2436152843280322130321043bab28721303210) = box23634_10_gram1_run0 :=
  box23634_10_gram1_run0_eq

private def box23634_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram1_run0 0 0 3 11 (-114963316148334) false).map Grid.toRows)
private def box23634_10_gram1_left : Option (Grid 12) := box23634_10_gram1_leftRows.map Grid.ofRows
private theorem box23634_10_gram1_left_eq : splitChild? row23634Orientation.signs box23634_10_gram1_run0 0 0 3 11 (-114963316148334) false = box23634_10_gram1_left := by decide +kernel

private def box23634_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram1_run0 0 0 3 11 (-114963316148334) true).map Grid.toRows)
private def box23634_10_gram1_right : Option (Grid 12) := box23634_10_gram1_rightRows.map Grid.ofRows
private theorem box23634_10_gram1_right_eq : splitChild? row23634Orientation.signs box23634_10_gram1_run0 0 0 3 11 (-114963316148334) true = box23634_10_gram1_right := by decide +kernel

private def box23634_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram1_left.bind (run row23634Orientation.signs 19 0xb2a7a24343baa1b4b683986387b2b382a3726352b1325371b2a773a4a24343ba63b8a0b4b083))).map Grid.toRows)
private def box23634_10_gram2_run0 : Option (Grid 12) := box23634_10_gram2_run0Rows.map Grid.ofRows
private theorem box23634_10_gram2_run0_eq : (box23634_10_gram1_left.bind (run row23634Orientation.signs 19 0xb2a7a24343baa1b4b683986387b2b382a3726352b1325371b2a773a4a24343ba63b8a0b4b083)) = box23634_10_gram2_run0 := by decide +kernel

private theorem box23634_10_gram2_run : box23634_10_gram1_left.bind (run row23634Orientation.signs 19 0xb2a7a24343baa1b4b683986387b2b382a3726352b1325371b2a773a4a24343ba63b8a0b4b083) = box23634_10_gram2_run0 :=
  box23634_10_gram2_run0_eq

private def box23634_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram2_run0 0 0 3 10 (74013126422021) false).map Grid.toRows)
private def box23634_10_gram2_left : Option (Grid 12) := box23634_10_gram2_leftRows.map Grid.ofRows
private theorem box23634_10_gram2_left_eq : splitChild? row23634Orientation.signs box23634_10_gram2_run0 0 0 3 10 (74013126422021) false = box23634_10_gram2_left := by decide +kernel

private def box23634_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram2_run0 0 0 3 10 (74013126422021) true).map Grid.toRows)
private def box23634_10_gram2_right : Option (Grid 12) := box23634_10_gram2_rightRows.map Grid.ofRows
private theorem box23634_10_gram2_right_eq : splitChild? row23634Orientation.signs box23634_10_gram2_run0 0 0 3 10 (74013126422021) true = box23634_10_gram2_right := by decide +kernel

private def box23634_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram2_left.bind (run row23634Orientation.signs 2 0x32a773a4))).map Grid.toRows)
private def box23634_10_gram3_run0 : Option (Grid 12) := box23634_10_gram3_run0Rows.map Grid.ofRows
private theorem box23634_10_gram3_run0_eq : (box23634_10_gram2_left.bind (run row23634Orientation.signs 2 0x32a773a4)) = box23634_10_gram3_run0 := by decide +kernel

private theorem box23634_10_gram3_run : box23634_10_gram2_left.bind (run row23634Orientation.signs 2 0x32a773a4) = box23634_10_gram3_run0 :=
  box23634_10_gram3_run0_eq

def box23634_10_gram3 : Tree 12 := .close 2 0x32a773a4
private theorem box23634_10_gram3_checked : box23634_10_gram3.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box23634_10_gram3_run (by decide +kernel)

private def box23634_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram2_right.bind (run row23634Orientation.signs 13 0xa0b8b0a8a0b6b0a6b0a4a874a6b3a893a693a04384b2a832a031))).map Grid.toRows)
private def box23634_10_gram4_run0 : Option (Grid 12) := box23634_10_gram4_run0Rows.map Grid.ofRows
private theorem box23634_10_gram4_run0_eq : (box23634_10_gram2_right.bind (run row23634Orientation.signs 13 0xa0b8b0a8a0b6b0a6b0a4a874a6b3a893a693a04384b2a832a031)) = box23634_10_gram4_run0 := by decide +kernel

private theorem box23634_10_gram4_run : box23634_10_gram2_right.bind (run row23634Orientation.signs 13 0xa0b8b0a8a0b6b0a6b0a4a874a6b3a893a693a04384b2a832a031) = box23634_10_gram4_run0 :=
  box23634_10_gram4_run0_eq

def box23634_10_gram4 : Tree 12 := .close 13 0xa0b8b0a8a0b6b0a6b0a4a874a6b3a893a693a04384b2a832a031
private theorem box23634_10_gram4_checked : box23634_10_gram4.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box23634_10_gram4_run (by decide +kernel)

def box23634_10_gram2 : Tree 12 := .split 19 0xb2a7a24343baa1b4b683986387b2b382a3726352b1325371b2a773a4a24343ba63b8a0b4b083 3 10 (74013126422021) box23634_10_gram3 box23634_10_gram4
private theorem box23634_10_gram2_checked : box23634_10_gram2.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box23634_10_gram2_run box23634_10_gram2_left_eq box23634_10_gram2_right_eq box23634_10_gram3_checked box23634_10_gram4_checked

private def box23634_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram1_right.bind (run row23634Orientation.signs 20 0x312032bab3a8b2a8b2a7a874a2b3a893986387b284b2a3b26352a8326321213032bab2a7a2b3a3b2))).map Grid.toRows)
private def box23634_10_gram5_run0 : Option (Grid 12) := box23634_10_gram5_run0Rows.map Grid.ofRows
private theorem box23634_10_gram5_run0_eq : (box23634_10_gram1_right.bind (run row23634Orientation.signs 20 0x312032bab3a8b2a8b2a7a874a2b3a893986387b284b2a3b26352a8326321213032bab2a7a2b3a3b2)) = box23634_10_gram5_run0 := by decide +kernel

private theorem box23634_10_gram5_run : box23634_10_gram1_right.bind (run row23634Orientation.signs 20 0x312032bab3a8b2a8b2a7a874a2b3a893986387b284b2a3b26352a8326321213032bab2a7a2b3a3b2) = box23634_10_gram5_run0 :=
  box23634_10_gram5_run0_eq

def box23634_10_gram5 : Tree 12 := .close 20 0x312032bab3a8b2a8b2a7a874a2b3a893986387b284b2a3b26352a8326321213032bab2a7a2b3a3b2
private theorem box23634_10_gram5_checked : box23634_10_gram5.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box23634_10_gram5_run (by decide +kernel)

def box23634_10_gram1 : Tree 12 := .split 12 0x8061b2a7a2436152843280322130321043bab28721303210 3 11 (-114963316148334) box23634_10_gram2 box23634_10_gram5
private theorem box23634_10_gram1_checked : box23634_10_gram1.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box23634_10_gram1_run box23634_10_gram1_left_eq box23634_10_gram1_right_eq box23634_10_gram2_checked box23634_10_gram5_checked

private def box23634_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram0_right.bind (run row23634Orientation.signs 30 0x6352946064203210b58185614061649021602130321094a7b28797a46152605287615021946021602130321094a797a4b18461526052502121303210))).map Grid.toRows)
private def box23634_10_gram6_run0 : Option (Grid 12) := box23634_10_gram6_run0Rows.map Grid.ofRows
private theorem box23634_10_gram6_run0_eq : (box23634_10_gram0_right.bind (run row23634Orientation.signs 30 0x6352946064203210b58185614061649021602130321094a7b28797a46152605287615021946021602130321094a797a4b18461526052502121303210)) = box23634_10_gram6_run0 := by decide +kernel

private theorem box23634_10_gram6_run : box23634_10_gram0_right.bind (run row23634Orientation.signs 30 0x6352946064203210b58185614061649021602130321094a7b28797a46152605287615021946021602130321094a797a4b18461526052502121303210) = box23634_10_gram6_run0 :=
  box23634_10_gram6_run0_eq

private def box23634_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram6_run0 0 0 3 11 (-127361702122170) false).map Grid.toRows)
private def box23634_10_gram6_left : Option (Grid 12) := box23634_10_gram6_leftRows.map Grid.ofRows
private theorem box23634_10_gram6_left_eq : splitChild? row23634Orientation.signs box23634_10_gram6_run0 0 0 3 11 (-127361702122170) false = box23634_10_gram6_left := by decide +kernel

private def box23634_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram6_run0 0 0 3 11 (-127361702122170) true).map Grid.toRows)
private def box23634_10_gram6_right : Option (Grid 12) := box23634_10_gram6_rightRows.map Grid.ofRows
private theorem box23634_10_gram6_right_eq : splitChild? row23634Orientation.signs box23634_10_gram6_run0 0 0 3 11 (-127361702122170) true = box23634_10_gram6_right := by decide +kernel

private def box23634_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram6_left.bind (run row23634Orientation.signs 5 0xb683986363b8a5b7b531))).map Grid.toRows)
private def box23634_10_gram7_run0 : Option (Grid 12) := box23634_10_gram7_run0Rows.map Grid.ofRows
private theorem box23634_10_gram7_run0_eq : (box23634_10_gram6_left.bind (run row23634Orientation.signs 5 0xb683986363b8a5b7b531)) = box23634_10_gram7_run0 := by decide +kernel

private theorem box23634_10_gram7_run : box23634_10_gram6_left.bind (run row23634Orientation.signs 5 0xb683986363b8a5b7b531) = box23634_10_gram7_run0 :=
  box23634_10_gram7_run0_eq

private def box23634_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram7_run0 0 0 3 10 (163640562402261) false).map Grid.toRows)
private def box23634_10_gram7_left : Option (Grid 12) := box23634_10_gram7_leftRows.map Grid.ofRows
private theorem box23634_10_gram7_left_eq : splitChild? row23634Orientation.signs box23634_10_gram7_run0 0 0 3 10 (163640562402261) false = box23634_10_gram7_left := by decide +kernel

private def box23634_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram7_run0 0 0 3 10 (163640562402261) true).map Grid.toRows)
private def box23634_10_gram7_right : Option (Grid 12) := box23634_10_gram7_rightRows.map Grid.ofRows
private theorem box23634_10_gram7_right_eq : splitChild? row23634Orientation.signs box23634_10_gram7_run0 0 0 3 10 (163640562402261) true = box23634_10_gram7_right := by decide +kernel

private def box23634_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram7_left.bind (run row23634Orientation.signs 19 0x816585ba61bab6a8b5a8b5a7a1b6a8b5b1a4a893a693a593b683b53263b8a1b6a596b3a4a693))).map Grid.toRows)
private def box23634_10_gram8_run0 : Option (Grid 12) := box23634_10_gram8_run0Rows.map Grid.ofRows
private theorem box23634_10_gram8_run0_eq : (box23634_10_gram7_left.bind (run row23634Orientation.signs 19 0x816585ba61bab6a8b5a8b5a7a1b6a8b5b1a4a893a693a593b683b53263b8a1b6a596b3a4a693)) = box23634_10_gram8_run0 := by decide +kernel

private theorem box23634_10_gram8_run : box23634_10_gram7_left.bind (run row23634Orientation.signs 19 0x816585ba61bab6a8b5a8b5a7a1b6a8b5b1a4a893a693a593b683b53263b8a1b6a596b3a4a693) = box23634_10_gram8_run0 :=
  box23634_10_gram8_run0_eq

def box23634_10_gram8 : Tree 12 := .close 19 0x816585ba61bab6a8b5a8b5a7a1b6a8b5b1a4a893a693a593b683b53263b8a1b6a596b3a4a693
private theorem box23634_10_gram8_checked : box23634_10_gram8.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23634_10_gram8_run (by decide +kernel)

private def box23634_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram7_right.bind (run row23634Orientation.signs 8 0x6251216061bab6a8b1a4a1b3a893a693))).map Grid.toRows)
private def box23634_10_gram9_run0 : Option (Grid 12) := box23634_10_gram9_run0Rows.map Grid.ofRows
private theorem box23634_10_gram9_run0_eq : (box23634_10_gram7_right.bind (run row23634Orientation.signs 8 0x6251216061bab6a8b1a4a1b3a893a693)) = box23634_10_gram9_run0 := by decide +kernel

private theorem box23634_10_gram9_run : box23634_10_gram7_right.bind (run row23634Orientation.signs 8 0x6251216061bab6a8b1a4a1b3a893a693) = box23634_10_gram9_run0 :=
  box23634_10_gram9_run0_eq

def box23634_10_gram9 : Tree 12 := .close 8 0x6251216061bab6a8b1a4a1b3a893a693
private theorem box23634_10_gram9_checked : box23634_10_gram9.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box23634_10_gram9_run (by decide +kernel)

def box23634_10_gram7 : Tree 12 := .split 5 0xb683986363b8a5b7b531 3 10 (163640562402261) box23634_10_gram8 box23634_10_gram9
private theorem box23634_10_gram7_checked : box23634_10_gram7.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23634_10_gram7_run box23634_10_gram7_left_eq box23634_10_gram7_right_eq box23634_10_gram8_checked box23634_10_gram9_checked

private def box23634_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram6_right.bind (run row23634Orientation.signs 32 0x94a797a49753753294a7739597a4753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a494a797a4))).map Grid.toRows)
private def box23634_10_gram10_run0 : Option (Grid 12) := box23634_10_gram10_run0Rows.map Grid.ofRows
private theorem box23634_10_gram10_run0_eq : (box23634_10_gram6_right.bind (run row23634Orientation.signs 32 0x94a797a49753753294a7739597a4753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a494a797a4)) = box23634_10_gram10_run0 := by decide +kernel

private def box23634_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram10_run0.bind (run row23634Orientation.signs 6 0x94a797a49753753294a77395))).map Grid.toRows)
private def box23634_10_gram10_run32 : Option (Grid 12) := box23634_10_gram10_run32Rows.map Grid.ofRows
private theorem box23634_10_gram10_run32_eq : (box23634_10_gram10_run0.bind (run row23634Orientation.signs 6 0x94a797a49753753294a77395)) = box23634_10_gram10_run32 := by decide +kernel

private theorem box23634_10_gram10_run : box23634_10_gram6_right.bind (run row23634Orientation.signs 38 0x94a797a49753753294a7739597a4753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a494a797a4) = box23634_10_gram10_run32 :=
  run_from_eq row23634Orientation.signs 32 6 0x94a797a49753753294a7739597a4753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a494a797a4 box23634_10_gram10_run0_eq (box23634_10_gram10_run32_eq)

private def box23634_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram10_run32 0 0 3 10 (163640562402261) false).map Grid.toRows)
private def box23634_10_gram10_left : Option (Grid 12) := box23634_10_gram10_leftRows.map Grid.ofRows
private theorem box23634_10_gram10_left_eq : splitChild? row23634Orientation.signs box23634_10_gram10_run32 0 0 3 10 (163640562402261) false = box23634_10_gram10_left := by decide +kernel

private def box23634_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram10_run32 0 0 3 10 (163640562402261) true).map Grid.toRows)
private def box23634_10_gram10_right : Option (Grid 12) := box23634_10_gram10_rightRows.map Grid.ofRows
private theorem box23634_10_gram10_right_eq : splitChild? row23634Orientation.signs box23634_10_gram10_run32 0 0 3 10 (163640562402261) true = box23634_10_gram10_right := by decide +kernel

private def box23634_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram10_left.bind (run row23634Orientation.signs 4 0xa5b7b573a596a693))).map Grid.toRows)
private def box23634_10_gram11_run0 : Option (Grid 12) := box23634_10_gram11_run0Rows.map Grid.ofRows
private theorem box23634_10_gram11_run0_eq : (box23634_10_gram10_left.bind (run row23634Orientation.signs 4 0xa5b7b573a596a693)) = box23634_10_gram11_run0 := by decide +kernel

private theorem box23634_10_gram11_run : box23634_10_gram10_left.bind (run row23634Orientation.signs 4 0xa5b7b573a596a693) = box23634_10_gram11_run0 :=
  box23634_10_gram11_run0_eq

private def box23634_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram11_run0 0 0 3 11 (-86562560265469) false).map Grid.toRows)
private def box23634_10_gram11_left : Option (Grid 12) := box23634_10_gram11_leftRows.map Grid.ofRows
private theorem box23634_10_gram11_left_eq : splitChild? row23634Orientation.signs box23634_10_gram11_run0 0 0 3 11 (-86562560265469) false = box23634_10_gram11_left := by decide +kernel

private def box23634_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_10_gram11_run0 0 0 3 11 (-86562560265469) true).map Grid.toRows)
private def box23634_10_gram11_right : Option (Grid 12) := box23634_10_gram11_rightRows.map Grid.ofRows
private theorem box23634_10_gram11_right_eq : splitChild? row23634Orientation.signs box23634_10_gram11_run0 0 0 3 11 (-86562560265469) true = box23634_10_gram11_right := by decide +kernel

private def box23634_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram11_left.bind (run row23634Orientation.signs 16 0x63a9a6b8a896a6b3b6a3a693b68398636352a832537173ba63a9a6b3a2b3b683))).map Grid.toRows)
private def box23634_10_gram12_run0 : Option (Grid 12) := box23634_10_gram12_run0Rows.map Grid.ofRows
private theorem box23634_10_gram12_run0_eq : (box23634_10_gram11_left.bind (run row23634Orientation.signs 16 0x63a9a6b8a896a6b3b6a3a693b68398636352a832537173ba63a9a6b3a2b3b683)) = box23634_10_gram12_run0 := by decide +kernel

private theorem box23634_10_gram12_run : box23634_10_gram11_left.bind (run row23634Orientation.signs 16 0x63a9a6b8a896a6b3b6a3a693b68398636352a832537173ba63a9a6b3a2b3b683) = box23634_10_gram12_run0 :=
  box23634_10_gram12_run0_eq

def box23634_10_gram12 : Tree 12 := .close 16 0x63a9a6b8a896a6b3b6a3a693b68398636352a832537173ba63a9a6b3a2b3b683
private theorem box23634_10_gram12_checked : box23634_10_gram12.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box23634_10_gram12_run (by decide +kernel)

private def box23634_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram11_right.bind (run row23634Orientation.signs 22 0x63a9a6b8b6a8b6a7a874a6b3b6a3a893a693b683986387b26352843243ba53a9b2a7a5b3a2b3b573b273b532))).map Grid.toRows)
private def box23634_10_gram13_run0 : Option (Grid 12) := box23634_10_gram13_run0Rows.map Grid.ofRows
private theorem box23634_10_gram13_run0_eq : (box23634_10_gram11_right.bind (run row23634Orientation.signs 22 0x63a9a6b8b6a8b6a7a874a6b3b6a3a893a693b683986387b26352843243ba53a9b2a7a5b3a2b3b573b273b532)) = box23634_10_gram13_run0 := by decide +kernel

private theorem box23634_10_gram13_run : box23634_10_gram11_right.bind (run row23634Orientation.signs 22 0x63a9a6b8b6a8b6a7a874a6b3b6a3a893a693b683986387b26352843243ba53a9b2a7a5b3a2b3b573b273b532) = box23634_10_gram13_run0 :=
  box23634_10_gram13_run0_eq

def box23634_10_gram13 : Tree 12 := .close 22 0x63a9a6b8b6a8b6a7a874a6b3b6a3a893a693b683986387b26352843243ba53a9b2a7a5b3a2b3b573b273b532
private theorem box23634_10_gram13_checked : box23634_10_gram13.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box23634_10_gram13_run (by decide +kernel)

def box23634_10_gram11 : Tree 12 := .split 4 0xa5b7b573a596a693 3 11 (-86562560265469) box23634_10_gram12 box23634_10_gram13
private theorem box23634_10_gram11_checked : box23634_10_gram11.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box23634_10_gram11_run box23634_10_gram11_left_eq box23634_10_gram11_right_eq box23634_10_gram12_checked box23634_10_gram13_checked

private def box23634_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram10_right.bind (run row23634Orientation.signs 32 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a54164905490946043a9b9a794a7739597a4b1a471a4b974a193975360427532b941649094a77395917597a4b1a4a1939753753273ba94a77395917597a491a3a193a832))).map Grid.toRows)
private def box23634_10_gram14_run0 : Option (Grid 12) := box23634_10_gram14_run0Rows.map Grid.ofRows
private theorem box23634_10_gram14_run0_eq : (box23634_10_gram10_right.bind (run row23634Orientation.signs 32 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a54164905490946043a9b9a794a7739597a4b1a471a4b974a193975360427532b941649094a77395917597a4b1a4a1939753753273ba94a77395917597a491a3a193a832)) = box23634_10_gram14_run0 := by decide +kernel

private def box23634_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_10_gram14_run0.bind (run row23634Orientation.signs 22 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a5416490))).map Grid.toRows)
private def box23634_10_gram14_run32 : Option (Grid 12) := box23634_10_gram14_run32Rows.map Grid.ofRows
private theorem box23634_10_gram14_run32_eq : (box23634_10_gram14_run0.bind (run row23634Orientation.signs 22 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a5416490)) = box23634_10_gram14_run32 := by decide +kernel

private theorem box23634_10_gram14_run : box23634_10_gram10_right.bind (run row23634Orientation.signs 54 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a54164905490946043a9b9a794a7739597a4b1a471a4b974a193975360427532b941649094a77395917597a4b1a4a1939753753273ba94a77395917597a491a3a193a832) = box23634_10_gram14_run32 :=
  run_from_eq row23634Orientation.signs 32 22 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a54164905490946043a9b9a794a7739597a4b1a471a4b974a193975360427532b941649094a77395917597a4b1a4a1939753753273ba94a77395917597a491a3a193a832 box23634_10_gram14_run0_eq (box23634_10_gram14_run32_eq)

def box23634_10_gram14 : Tree 12 := .close 54 0x53a9a5b8a5b7a3b7b5a7b3a7a597739597a4a893b593b98385739863975363526342753287b15371a54164905490946043a9b9a794a7739597a4b1a471a4b974a193975360427532b941649094a77395917597a4b1a4a1939753753273ba94a77395917597a491a3a193a832
private theorem box23634_10_gram14_checked : box23634_10_gram14.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box23634_10_gram14_run (by decide +kernel)

def box23634_10_gram10 : Tree 12 := .split 38 0x94a797a49753753294a7739597a4753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a49753753294a7739597a494a797a4 3 10 (163640562402261) box23634_10_gram11 box23634_10_gram14
private theorem box23634_10_gram10_checked : box23634_10_gram10.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box23634_10_gram10_run box23634_10_gram10_left_eq box23634_10_gram10_right_eq box23634_10_gram11_checked box23634_10_gram14_checked

def box23634_10_gram6 : Tree 12 := .split 30 0x6352946064203210b58185614061649021602130321094a7b28797a46152605287615021946021602130321094a797a4b18461526052502121303210 3 11 (-127361702122170) box23634_10_gram7 box23634_10_gram10
private theorem box23634_10_gram6_checked : box23634_10_gram6.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23634_10_gram6_run box23634_10_gram6_left_eq box23634_10_gram6_right_eq box23634_10_gram7_checked box23634_10_gram10_checked

def box23634_10_gram0 : Tree 12 := .split 18 0x94a797a42130321094a797a494602130321094a79753b3827382b6816481735121606420 3 10 (118321138968950) box23634_10_gram1 box23634_10_gram6
private theorem box23634_10_gram0_checked : box23634_10_gram0.checkToFrom row23634Orientation.signs (fun _ => false) box23634_10_start = true :=
  Tree.checkToFrom_split_eq box23634_10_gram0_run box23634_10_gram0_left_eq box23634_10_gram0_right_eq box23634_10_gram1_checked box23634_10_gram6_checked

def box23634_10 : CoherenceTree 12 := .box box23634_10_gram0

theorem box23634_10_checked : box23634_10.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23634Pattern) (s := row23634Orientation.signs) (cuts := row23634Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23634_10_gram0)
    box23634_10_start_eq box23634_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
