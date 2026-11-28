module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27789_1_start : Option (Grid 12) := box27789_1_startRows.map Grid.ofRows
private theorem box27789_1_start_eq : (some (angleStart row27789Pattern row27789Cuts (204157319045446, 204526754952379))) = box27789_1_start := by decide +kernel

private def box27789_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_start.bind (run row27789Orientation.signs 9 0xb29692b6b29661b892b6a395a1756184b041))).map Grid.toRows)
private def box27789_1_gram0_run0 : Option (Grid 12) := box27789_1_gram0_run0Rows.map Grid.ofRows
private theorem box27789_1_gram0_run0_eq : (box27789_1_start.bind (run row27789Orientation.signs 9 0xb29692b6b29661b892b6a395a1756184b041)) = box27789_1_gram0_run0 := by decide +kernel

private theorem box27789_1_gram0_run : box27789_1_start.bind (run row27789Orientation.signs 9 0xb29692b6b29661b892b6a395a1756184b041) = box27789_1_gram0_run0 :=
  box27789_1_gram0_run0_eq

private def box27789_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram0_run0 0 0 1 10 (124929373640300) false).map Grid.toRows)
private def box27789_1_gram0_left : Option (Grid 12) := box27789_1_gram0_leftRows.map Grid.ofRows
private theorem box27789_1_gram0_left_eq : splitChild? row27789Orientation.signs box27789_1_gram0_run0 0 0 1 10 (124929373640300) false = box27789_1_gram0_left := by decide +kernel

private def box27789_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram0_run0 0 0 1 10 (124929373640300) true).map Grid.toRows)
private def box27789_1_gram0_right : Option (Grid 12) := box27789_1_gram0_rightRows.map Grid.ofRows
private theorem box27789_1_gram0_right_eq : splitChild? row27789Orientation.signs box27789_1_gram0_run0 0 0 1 10 (124929373640300) true = box27789_1_gram0_right := by decide +kernel

private def box27789_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram0_left.bind (run row27789Orientation.signs 5 0x7395709497a191a591a4))).map Grid.toRows)
private def box27789_1_gram1_run0 : Option (Grid 12) := box27789_1_gram1_run0Rows.map Grid.ofRows
private theorem box27789_1_gram1_run0_eq : (box27789_1_gram0_left.bind (run row27789Orientation.signs 5 0x7395709497a191a591a4)) = box27789_1_gram1_run0 := by decide +kernel

private theorem box27789_1_gram1_run : box27789_1_gram0_left.bind (run row27789Orientation.signs 5 0x7395709497a191a591a4) = box27789_1_gram1_run0 :=
  box27789_1_gram1_run0_eq

private def box27789_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram1_run0 0 0 3 10 (-61116870325358) false).map Grid.toRows)
private def box27789_1_gram1_left : Option (Grid 12) := box27789_1_gram1_leftRows.map Grid.ofRows
private theorem box27789_1_gram1_left_eq : splitChild? row27789Orientation.signs box27789_1_gram1_run0 0 0 3 10 (-61116870325358) false = box27789_1_gram1_left := by decide +kernel

private def box27789_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram1_run0 0 0 3 10 (-61116870325358) true).map Grid.toRows)
private def box27789_1_gram1_right : Option (Grid 12) := box27789_1_gram1_rightRows.map Grid.ofRows
private theorem box27789_1_gram1_right_eq : splitChild? row27789Orientation.signs box27789_1_gram1_run0 0 0 3 10 (-61116870325358) true = box27789_1_gram1_right := by decide +kernel

private def box27789_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram1_left.bind (run row27789Orientation.signs 11 0x607270626094765364a965a3a68373a5a693a093a653))).map Grid.toRows)
private def box27789_1_gram2_run0 : Option (Grid 12) := box27789_1_gram2_run0Rows.map Grid.ofRows
private theorem box27789_1_gram2_run0_eq : (box27789_1_gram1_left.bind (run row27789Orientation.signs 11 0x607270626094765364a965a3a68373a5a693a093a653)) = box27789_1_gram2_run0 := by decide +kernel

private theorem box27789_1_gram2_run : box27789_1_gram1_left.bind (run row27789Orientation.signs 11 0x607270626094765364a965a3a68373a5a693a093a653) = box27789_1_gram2_run0 :=
  box27789_1_gram2_run0_eq

private def box27789_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram2_run0 0 0 1 10 (85130682984261) false).map Grid.toRows)
private def box27789_1_gram2_left : Option (Grid 12) := box27789_1_gram2_leftRows.map Grid.ofRows
private theorem box27789_1_gram2_left_eq : splitChild? row27789Orientation.signs box27789_1_gram2_run0 0 0 1 10 (85130682984261) false = box27789_1_gram2_left := by decide +kernel

private def box27789_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram2_run0 0 0 1 10 (85130682984261) true).map Grid.toRows)
private def box27789_1_gram2_right : Option (Grid 12) := box27789_1_gram2_rightRows.map Grid.ofRows
private theorem box27789_1_gram2_right_eq : splitChild? row27789Orientation.signs box27789_1_gram2_run0 0 0 1 10 (85130682984261) true = box27789_1_gram2_right := by decide +kernel

private def box27789_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram2_left.bind (run row27789Orientation.signs 19 0xa671a63161307620631076b961a9618797b6b79691a471a47094b7847684b75497a187a154a1))).map Grid.toRows)
private def box27789_1_gram3_run0 : Option (Grid 12) := box27789_1_gram3_run0Rows.map Grid.ofRows
private theorem box27789_1_gram3_run0_eq : (box27789_1_gram2_left.bind (run row27789Orientation.signs 19 0xa671a63161307620631076b961a9618797b6b79691a471a47094b7847684b75497a187a154a1)) = box27789_1_gram3_run0 := by decide +kernel

private theorem box27789_1_gram3_run : box27789_1_gram2_left.bind (run row27789Orientation.signs 19 0xa671a63161307620631076b961a9618797b6b79691a471a47094b7847684b75497a187a154a1) = box27789_1_gram3_run0 :=
  box27789_1_gram3_run0_eq

def box27789_1_gram3 : Tree 12 := .close 19 0xa671a63161307620631076b961a9618797b6b79691a471a47094b7847684b75497a187a154a1
private theorem box27789_1_gram3_checked : box27789_1_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27789_1_gram3_run (by decide +kernel)

private def box27789_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram2_right.bind (run row27789Orientation.signs 17 0xa671a641a69064906480618076206084806360726194709491a361a380a397a1a031))).map Grid.toRows)
private def box27789_1_gram4_run0 : Option (Grid 12) := box27789_1_gram4_run0Rows.map Grid.ofRows
private theorem box27789_1_gram4_run0_eq : (box27789_1_gram2_right.bind (run row27789Orientation.signs 17 0xa671a641a69064906480618076206084806360726194709491a361a380a397a1a031)) = box27789_1_gram4_run0 := by decide +kernel

private theorem box27789_1_gram4_run : box27789_1_gram2_right.bind (run row27789Orientation.signs 17 0xa671a641a69064906480618076206084806360726194709491a361a380a397a1a031) = box27789_1_gram4_run0 :=
  box27789_1_gram4_run0_eq

def box27789_1_gram4 : Tree 12 := .close 17 0xa671a641a69064906480618076206084806360726194709491a361a380a397a1a031
private theorem box27789_1_gram4_checked : box27789_1_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_1_gram4_run (by decide +kernel)

def box27789_1_gram2 : Tree 12 := .split 11 0x607270626094765364a965a3a68373a5a693a093a653 1 10 (85130682984261) box27789_1_gram3 box27789_1_gram4
private theorem box27789_1_gram2_checked : box27789_1_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27789_1_gram2_run box27789_1_gram2_left_eq box27789_1_gram2_right_eq box27789_1_gram3_checked box27789_1_gram4_checked

private def box27789_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram1_right.bind (run row27789Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27789_1_gram5_run0 : Option (Grid 12) := box27789_1_gram5_run0Rows.map Grid.ofRows
private theorem box27789_1_gram5_run0_eq : (box27789_1_gram1_right.bind (run row27789Orientation.signs 1 0xa072)) = box27789_1_gram5_run0 := by decide +kernel

private theorem box27789_1_gram5_run : box27789_1_gram1_right.bind (run row27789Orientation.signs 1 0xa072) = box27789_1_gram5_run0 :=
  box27789_1_gram5_run0_eq

private def box27789_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram5_run0 0 0 1 10 (85130682984261) false).map Grid.toRows)
private def box27789_1_gram5_left : Option (Grid 12) := box27789_1_gram5_leftRows.map Grid.ofRows
private theorem box27789_1_gram5_left_eq : splitChild? row27789Orientation.signs box27789_1_gram5_run0 0 0 1 10 (85130682984261) false = box27789_1_gram5_left := by decide +kernel

private def box27789_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram5_run0 0 0 1 10 (85130682984261) true).map Grid.toRows)
private def box27789_1_gram5_right : Option (Grid 12) := box27789_1_gram5_rightRows.map Grid.ofRows
private theorem box27789_1_gram5_right_eq : splitChild? row27789Orientation.signs box27789_1_gram5_run0 0 0 1 10 (85130682984261) true = box27789_1_gram5_right := by decide +kernel

private def box27789_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram5_left.bind (run row27789Orientation.signs 20 0x60536072703273a1509176815371954190317031732073a891a471a4a194709491a397a187a154a1))).map Grid.toRows)
private def box27789_1_gram6_run0 : Option (Grid 12) := box27789_1_gram6_run0Rows.map Grid.ofRows
private theorem box27789_1_gram6_run0_eq : (box27789_1_gram5_left.bind (run row27789Orientation.signs 20 0x60536072703273a1509176815371954190317031732073a891a471a4a194709491a397a187a154a1)) = box27789_1_gram6_run0 := by decide +kernel

private theorem box27789_1_gram6_run : box27789_1_gram5_left.bind (run row27789Orientation.signs 20 0x60536072703273a1509176815371954190317031732073a891a471a4a194709491a397a187a154a1) = box27789_1_gram6_run0 :=
  box27789_1_gram6_run0_eq

def box27789_1_gram6 : Tree 12 := .close 20 0x60536072703273a1509176815371954190317031732073a891a471a4a194709491a397a187a154a1
private theorem box27789_1_gram6_checked : box27789_1_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_1_gram6_run (by decide +kernel)

private def box27789_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram5_right.bind (run row27789Orientation.signs 2 0x71a4a091))).map Grid.toRows)
private def box27789_1_gram7_run0 : Option (Grid 12) := box27789_1_gram7_run0Rows.map Grid.ofRows
private theorem box27789_1_gram7_run0_eq : (box27789_1_gram5_right.bind (run row27789Orientation.signs 2 0x71a4a091)) = box27789_1_gram7_run0 := by decide +kernel

private theorem box27789_1_gram7_run : box27789_1_gram5_right.bind (run row27789Orientation.signs 2 0x71a4a091) = box27789_1_gram7_run0 :=
  box27789_1_gram7_run0_eq

private def box27789_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram7_run0 0 0 3 10 (-37898802277499) false).map Grid.toRows)
private def box27789_1_gram7_left : Option (Grid 12) := box27789_1_gram7_leftRows.map Grid.ofRows
private theorem box27789_1_gram7_left_eq : splitChild? row27789Orientation.signs box27789_1_gram7_run0 0 0 3 10 (-37898802277499) false = box27789_1_gram7_left := by decide +kernel

private def box27789_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram7_run0 0 0 3 10 (-37898802277499) true).map Grid.toRows)
private def box27789_1_gram7_right : Option (Grid 12) := box27789_1_gram7_rightRows.map Grid.ofRows
private theorem box27789_1_gram7_right_eq : splitChild? row27789Orientation.signs box27789_1_gram7_run0 0 0 3 10 (-37898802277499) true = box27789_1_gram7_right := by decide +kernel

private def box27789_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031))).map Grid.toRows)
private def box27789_1_gram8_run0 : Option (Grid 12) := box27789_1_gram8_run0Rows.map Grid.ofRows
private theorem box27789_1_gram8_run0_eq : (box27789_1_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031)) = box27789_1_gram8_run0 := by decide +kernel

private theorem box27789_1_gram8_run : box27789_1_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031) = box27789_1_gram8_run0 :=
  box27789_1_gram8_run0_eq

private def box27789_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram8_run0 0 0 1 10 (105030028312280) false).map Grid.toRows)
private def box27789_1_gram8_left : Option (Grid 12) := box27789_1_gram8_leftRows.map Grid.ofRows
private theorem box27789_1_gram8_left_eq : splitChild? row27789Orientation.signs box27789_1_gram8_run0 0 0 1 10 (105030028312280) false = box27789_1_gram8_left := by decide +kernel

private def box27789_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram8_run0 0 0 1 10 (105030028312280) true).map Grid.toRows)
private def box27789_1_gram8_right : Option (Grid 12) := box27789_1_gram8_rightRows.map Grid.ofRows
private theorem box27789_1_gram8_right_eq : splitChild? row27789Orientation.signs box27789_1_gram8_run0 0 0 1 10 (105030028312280) true = box27789_1_gram8_right := by decide +kernel

private def box27789_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram8_left.bind (run row27789Orientation.signs 5 0x70627681709497a187a1))).map Grid.toRows)
private def box27789_1_gram9_run0 : Option (Grid 12) := box27789_1_gram9_run0Rows.map Grid.ofRows
private theorem box27789_1_gram9_run0_eq : (box27789_1_gram8_left.bind (run row27789Orientation.signs 5 0x70627681709497a187a1)) = box27789_1_gram9_run0 := by decide +kernel

private theorem box27789_1_gram9_run : box27789_1_gram8_left.bind (run row27789Orientation.signs 5 0x70627681709497a187a1) = box27789_1_gram9_run0 :=
  box27789_1_gram9_run0_eq

def box27789_1_gram9 : Tree 12 := .close 5 0x70627681709497a187a1
private theorem box27789_1_gram9_checked : box27789_1_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27789_1_gram9_run (by decide +kernel)

private def box27789_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram8_right.bind (run row27789Orientation.signs 11 0x8074806360727062768171a4709480a397a187a1a031))).map Grid.toRows)
private def box27789_1_gram10_run0 : Option (Grid 12) := box27789_1_gram10_run0Rows.map Grid.ofRows
private theorem box27789_1_gram10_run0_eq : (box27789_1_gram8_right.bind (run row27789Orientation.signs 11 0x8074806360727062768171a4709480a397a187a1a031)) = box27789_1_gram10_run0 := by decide +kernel

private theorem box27789_1_gram10_run : box27789_1_gram8_right.bind (run row27789Orientation.signs 11 0x8074806360727062768171a4709480a397a187a1a031) = box27789_1_gram10_run0 :=
  box27789_1_gram10_run0_eq

def box27789_1_gram10 : Tree 12 := .close 11 0x8074806360727062768171a4709480a397a187a1a031
private theorem box27789_1_gram10_checked : box27789_1_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_1_gram10_run (by decide +kernel)

def box27789_1_gram8 : Tree 12 := .split 3 0x608380a3a031 1 10 (105030028312280) box27789_1_gram9 box27789_1_gram10
private theorem box27789_1_gram8_checked : box27789_1_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27789_1_gram8_run box27789_1_gram8_left_eq box27789_1_gram8_right_eq box27789_1_gram9_checked box27789_1_gram10_checked

private def box27789_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram7_right.bind (run row27789Orientation.signs 12 0x70627031765373a17394608397a143a1439191a380a3a031))).map Grid.toRows)
private def box27789_1_gram11_run0 : Option (Grid 12) := box27789_1_gram11_run0Rows.map Grid.ofRows
private theorem box27789_1_gram11_run0_eq : (box27789_1_gram7_right.bind (run row27789Orientation.signs 12 0x70627031765373a17394608397a143a1439191a380a3a031)) = box27789_1_gram11_run0 := by decide +kernel

private theorem box27789_1_gram11_run : box27789_1_gram7_right.bind (run row27789Orientation.signs 12 0x70627031765373a17394608397a143a1439191a380a3a031) = box27789_1_gram11_run0 :=
  box27789_1_gram11_run0_eq

def box27789_1_gram11 : Tree 12 := .close 12 0x70627031765373a17394608397a143a1439191a380a3a031
private theorem box27789_1_gram11_checked : box27789_1_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_1_gram11_run (by decide +kernel)

def box27789_1_gram7 : Tree 12 := .split 2 0x71a4a091 3 10 (-37898802277499) box27789_1_gram8 box27789_1_gram11
private theorem box27789_1_gram7_checked : box27789_1_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27789_1_gram7_run box27789_1_gram7_left_eq box27789_1_gram7_right_eq box27789_1_gram8_checked box27789_1_gram11_checked

def box27789_1_gram5 : Tree 12 := .split 1 0xa072 1 10 (85130682984261) box27789_1_gram6 box27789_1_gram7
private theorem box27789_1_gram5_checked : box27789_1_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_1_gram5_run box27789_1_gram5_left_eq box27789_1_gram5_right_eq box27789_1_gram6_checked box27789_1_gram7_checked

def box27789_1_gram1 : Tree 12 := .split 5 0x7395709497a191a591a4 3 10 (-61116870325358) box27789_1_gram2 box27789_1_gram5
private theorem box27789_1_gram1_checked : box27789_1_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_1_gram1_run box27789_1_gram1_left_eq box27789_1_gram1_right_eq box27789_1_gram2_checked box27789_1_gram5_checked

private def box27789_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81))).map Grid.toRows)
private def box27789_1_gram12_run0 : Option (Grid 12) := box27789_1_gram12_run0Rows.map Grid.ofRows
private theorem box27789_1_gram12_run0_eq : (box27789_1_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81)) = box27789_1_gram12_run0 := by decide +kernel

private theorem box27789_1_gram12_run : box27789_1_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81) = box27789_1_gram12_run0 :=
  box27789_1_gram12_run0_eq

private def box27789_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram12_run0 0 0 3 10 (-61116870325358) false).map Grid.toRows)
private def box27789_1_gram12_left : Option (Grid 12) := box27789_1_gram12_leftRows.map Grid.ofRows
private theorem box27789_1_gram12_left_eq : splitChild? row27789Orientation.signs box27789_1_gram12_run0 0 0 3 10 (-61116870325358) false = box27789_1_gram12_left := by decide +kernel

private def box27789_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram12_run0 0 0 3 10 (-61116870325358) true).map Grid.toRows)
private def box27789_1_gram12_right : Option (Grid 12) := box27789_1_gram12_rightRows.map Grid.ofRows
private theorem box27789_1_gram12_right_eq : splitChild? row27789Orientation.signs box27789_1_gram12_run0 0 0 3 10 (-61116870325358) true = box27789_1_gram12_right := by decide +kernel

private def box27789_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram12_left.bind (run row27789Orientation.signs 32 0xa07470627681a08160316130806360727681618060946184816380636072768170a4618464b361a380a3a683a03163b943b9b3a943b8b3a871a4a693a093a153))).map Grid.toRows)
private def box27789_1_gram13_run0 : Option (Grid 12) := box27789_1_gram13_run0Rows.map Grid.ofRows
private theorem box27789_1_gram13_run0_eq : (box27789_1_gram12_left.bind (run row27789Orientation.signs 32 0xa07470627681a08160316130806360727681618060946184816380636072768170a4618464b361a380a3a683a03163b943b9b3a943b8b3a871a4a693a093a153)) = box27789_1_gram13_run0 := by decide +kernel

private theorem box27789_1_gram13_run : box27789_1_gram12_left.bind (run row27789Orientation.signs 32 0xa07470627681a08160316130806360727681618060946184816380636072768170a4618464b361a380a3a683a03163b943b9b3a943b8b3a871a4a693a093a153) = box27789_1_gram13_run0 :=
  box27789_1_gram13_run0_eq

def box27789_1_gram13 : Tree 12 := .close 32 0xa07470627681a08160316130806360727681618060946184816380636072768170a4618464b361a380a3a683a03163b943b9b3a943b8b3a871a4a693a093a153
private theorem box27789_1_gram13_checked : box27789_1_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_1_gram13_run (by decide +kernel)

private theorem box27789_1_gram14_run : box27789_1_gram12_right.bind (run row27789Orientation.signs 0 0x0) = box27789_1_gram12_right :=
  run_from_zero row27789Orientation.signs 0 box27789_1_gram12_right

private def box27789_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram12_right 0 0 1 10 (164728064296339) false).map Grid.toRows)
private def box27789_1_gram14_left : Option (Grid 12) := box27789_1_gram14_leftRows.map Grid.ofRows
private theorem box27789_1_gram14_left_eq : splitChild? row27789Orientation.signs box27789_1_gram12_right 0 0 1 10 (164728064296339) false = box27789_1_gram14_left := by decide +kernel

private def box27789_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram12_right 0 0 1 10 (164728064296339) true).map Grid.toRows)
private def box27789_1_gram14_right : Option (Grid 12) := box27789_1_gram14_rightRows.map Grid.ofRows
private theorem box27789_1_gram14_right_eq : splitChild? row27789Orientation.signs box27789_1_gram12_right 0 0 1 10 (164728064296339) true = box27789_1_gram14_right := by decide +kernel

private def box27789_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram14_left.bind (run row27789Orientation.signs 28 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba415041b1a571a454a1))).map Grid.toRows)
private def box27789_1_gram15_run0 : Option (Grid 12) := box27789_1_gram15_run0Rows.map Grid.ofRows
private theorem box27789_1_gram15_run0_eq : (box27789_1_gram14_left.bind (run row27789Orientation.signs 28 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba415041b1a571a454a1)) = box27789_1_gram15_run0 := by decide +kernel

private theorem box27789_1_gram15_run : box27789_1_gram14_left.bind (run row27789Orientation.signs 28 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba415041b1a571a454a1) = box27789_1_gram15_run0 :=
  box27789_1_gram15_run0_eq

private def box27789_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram15_run0 0 0 3 10 (-37898802277499) false).map Grid.toRows)
private def box27789_1_gram15_left : Option (Grid 12) := box27789_1_gram15_leftRows.map Grid.ofRows
private theorem box27789_1_gram15_left_eq : splitChild? row27789Orientation.signs box27789_1_gram15_run0 0 0 3 10 (-37898802277499) false = box27789_1_gram15_left := by decide +kernel

private def box27789_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram15_run0 0 0 3 10 (-37898802277499) true).map Grid.toRows)
private def box27789_1_gram15_right : Option (Grid 12) := box27789_1_gram15_rightRows.map Grid.ofRows
private theorem box27789_1_gram15_right_eq : splitChild? row27789Orientation.signs box27789_1_gram15_run0 0 0 3 10 (-37898802277499) true = box27789_1_gram15_right := by decide +kernel

private def box27789_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram15_left.bind (run row27789Orientation.signs 26 0x706276816031618061a3a68380636072768170516184a6b364b3ba9343b150b1b03143b9b3a9b3a8b1a5b08480a3a693ba41a031))).map Grid.toRows)
private def box27789_1_gram16_run0 : Option (Grid 12) := box27789_1_gram16_run0Rows.map Grid.ofRows
private theorem box27789_1_gram16_run0_eq : (box27789_1_gram15_left.bind (run row27789Orientation.signs 26 0x706276816031618061a3a68380636072768170516184a6b364b3ba9343b150b1b03143b9b3a9b3a8b1a5b08480a3a693ba41a031)) = box27789_1_gram16_run0 := by decide +kernel

private theorem box27789_1_gram16_run : box27789_1_gram15_left.bind (run row27789Orientation.signs 26 0x706276816031618061a3a68380636072768170516184a6b364b3ba9343b150b1b03143b9b3a9b3a8b1a5b08480a3a693ba41a031) = box27789_1_gram16_run0 :=
  box27789_1_gram16_run0_eq

def box27789_1_gram16 : Tree 12 := .close 26 0x706276816031618061a3a68380636072768170516184a6b364b3ba9343b150b1b03143b9b3a9b3a8b1a5b08480a3a693ba41a031
private theorem box27789_1_gram16_checked : box27789_1_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27789_1_gram16_run (by decide +kernel)

private def box27789_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram15_right.bind (run row27789Orientation.signs 11 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba4143a5b1a5ba41))).map Grid.toRows)
private def box27789_1_gram17_run0 : Option (Grid 12) := box27789_1_gram17_run0Rows.map Grid.ofRows
private theorem box27789_1_gram17_run0_eq : (box27789_1_gram15_right.bind (run row27789Orientation.signs 11 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba4143a5b1a5ba41)) = box27789_1_gram17_run0 := by decide +kernel

private theorem box27789_1_gram17_run : box27789_1_gram15_right.bind (run row27789Orientation.signs 11 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba4143a5b1a5ba41) = box27789_1_gram17_run0 :=
  box27789_1_gram17_run0_eq

private def box27789_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram17_run0 0 0 1 10 (144828718968319) false).map Grid.toRows)
private def box27789_1_gram17_left : Option (Grid 12) := box27789_1_gram17_leftRows.map Grid.ofRows
private theorem box27789_1_gram17_left_eq : splitChild? row27789Orientation.signs box27789_1_gram17_run0 0 0 1 10 (144828718968319) false = box27789_1_gram17_left := by decide +kernel

private def box27789_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_1_gram17_run0 0 0 1 10 (144828718968319) true).map Grid.toRows)
private def box27789_1_gram17_right : Option (Grid 12) := box27789_1_gram17_rightRows.map Grid.ofRows
private theorem box27789_1_gram17_right_eq : splitChild? row27789Orientation.signs box27789_1_gram17_run0 0 0 1 10 (144828718968319) true = box27789_1_gram17_right := by decide +kernel

private def box27789_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram17_left.bind (run row27789Orientation.signs 9 0x706270316083765373a1734180a343a1a031))).map Grid.toRows)
private def box27789_1_gram18_run0 : Option (Grid 12) := box27789_1_gram18_run0Rows.map Grid.ofRows
private theorem box27789_1_gram18_run0_eq : (box27789_1_gram17_left.bind (run row27789Orientation.signs 9 0x706270316083765373a1734180a343a1a031)) = box27789_1_gram18_run0 := by decide +kernel

private theorem box27789_1_gram18_run : box27789_1_gram17_left.bind (run row27789Orientation.signs 9 0x706270316083765373a1734180a343a1a031) = box27789_1_gram18_run0 :=
  box27789_1_gram18_run0_eq

def box27789_1_gram18 : Tree 12 := .close 9 0x706270316083765373a1734180a343a1a031
private theorem box27789_1_gram18_checked : box27789_1_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27789_1_gram18_run (by decide +kernel)

private def box27789_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram17_right.bind (run row27789Orientation.signs 32 0xa640a6306430a6b963b9a6b8b3a84086b3a56084a0838063a072607276b1b7a1ba51b7517051ba4161b950a9b1a591a5439575a471a454a143a1ba51a051ba41a031))).map Grid.toRows)
private def box27789_1_gram19_run0 : Option (Grid 12) := box27789_1_gram19_run0Rows.map Grid.ofRows
private theorem box27789_1_gram19_run0_eq : (box27789_1_gram17_right.bind (run row27789Orientation.signs 32 0xa640a6306430a6b963b9a6b8b3a84086b3a56084a0838063a072607276b1b7a1ba51b7517051ba4161b950a9b1a591a5439575a471a454a143a1ba51a051ba41a031)) = box27789_1_gram19_run0 := by decide +kernel

private def box27789_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram19_run0.bind (run row27789Orientation.signs 1 0xa640))).map Grid.toRows)
private def box27789_1_gram19_run32 : Option (Grid 12) := box27789_1_gram19_run32Rows.map Grid.ofRows
private theorem box27789_1_gram19_run32_eq : (box27789_1_gram19_run0.bind (run row27789Orientation.signs 1 0xa640)) = box27789_1_gram19_run32 := by decide +kernel

private theorem box27789_1_gram19_run : box27789_1_gram17_right.bind (run row27789Orientation.signs 33 0xa640a6306430a6b963b9a6b8b3a84086b3a56084a0838063a072607276b1b7a1ba51b7517051ba4161b950a9b1a591a5439575a471a454a143a1ba51a051ba41a031) = box27789_1_gram19_run32 :=
  run_from_eq row27789Orientation.signs 32 1 0xa640a6306430a6b963b9a6b8b3a84086b3a56084a0838063a072607276b1b7a1ba51b7517051ba4161b950a9b1a591a5439575a471a454a143a1ba51a051ba41a031 box27789_1_gram19_run0_eq (box27789_1_gram19_run32_eq)

def box27789_1_gram19 : Tree 12 := .close 33 0xa640a6306430a6b963b9a6b8b3a84086b3a56084a0838063a072607276b1b7a1ba51b7517051ba4161b950a9b1a591a5439575a471a454a143a1ba51a051ba41a031
private theorem box27789_1_gram19_checked : box27789_1_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27789_1_gram19_run (by decide +kernel)

def box27789_1_gram17 : Tree 12 := .split 11 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba4143a5b1a5ba41 1 10 (144828718968319) box27789_1_gram18 box27789_1_gram19
private theorem box27789_1_gram17_checked : box27789_1_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27789_1_gram17_run box27789_1_gram17_left_eq box27789_1_gram17_right_eq box27789_1_gram18_checked box27789_1_gram19_checked

def box27789_1_gram15 : Tree 12 := .split 28 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba415041b1a571a454a1 3 10 (-37898802277499) box27789_1_gram16 box27789_1_gram17
private theorem box27789_1_gram15_checked : box27789_1_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27789_1_gram15_run box27789_1_gram15_left_eq box27789_1_gram15_right_eq box27789_1_gram16_checked box27789_1_gram17_checked

private def box27789_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram14_right.bind (run row27789Orientation.signs 32 0xb120b21021b7b096b1a571a4b08460848063607276b17051ba41b741b03161b950a9a1b8b7a8b1a571a487a1ba51a051a03150a9a1b5b3a5b1a591a3ba81ba51a031))).map Grid.toRows)
private def box27789_1_gram20_run0 : Option (Grid 12) := box27789_1_gram20_run0Rows.map Grid.ofRows
private theorem box27789_1_gram20_run0_eq : (box27789_1_gram14_right.bind (run row27789Orientation.signs 32 0xb120b21021b7b096b1a571a4b08460848063607276b17051ba41b741b03161b950a9a1b8b7a8b1a571a487a1ba51a051a03150a9a1b5b3a5b1a591a3ba81ba51a031)) = box27789_1_gram20_run0 := by decide +kernel

private def box27789_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_1_gram20_run0.bind (run row27789Orientation.signs 1 0xb120))).map Grid.toRows)
private def box27789_1_gram20_run32 : Option (Grid 12) := box27789_1_gram20_run32Rows.map Grid.ofRows
private theorem box27789_1_gram20_run32_eq : (box27789_1_gram20_run0.bind (run row27789Orientation.signs 1 0xb120)) = box27789_1_gram20_run32 := by decide +kernel

private theorem box27789_1_gram20_run : box27789_1_gram14_right.bind (run row27789Orientation.signs 33 0xb120b21021b7b096b1a571a4b08460848063607276b17051ba41b741b03161b950a9a1b8b7a8b1a571a487a1ba51a051a03150a9a1b5b3a5b1a591a3ba81ba51a031) = box27789_1_gram20_run32 :=
  run_from_eq row27789Orientation.signs 32 1 0xb120b21021b7b096b1a571a4b08460848063607276b17051ba41b741b03161b950a9a1b8b7a8b1a571a487a1ba51a051a03150a9a1b5b3a5b1a591a3ba81ba51a031 box27789_1_gram20_run0_eq (box27789_1_gram20_run32_eq)

def box27789_1_gram20 : Tree 12 := .close 33 0xb120b21021b7b096b1a571a4b08460848063607276b17051ba41b741b03161b950a9a1b8b7a8b1a571a487a1ba51a051a03150a9a1b5b3a5b1a591a3ba81ba51a031
private theorem box27789_1_gram20_checked : box27789_1_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_1_gram20_run (by decide +kernel)

def box27789_1_gram14 : Tree 12 := .split 0 0x0 1 10 (164728064296339) box27789_1_gram15 box27789_1_gram20
private theorem box27789_1_gram14_checked : box27789_1_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27789_1_gram14_run box27789_1_gram14_left_eq box27789_1_gram14_right_eq box27789_1_gram15_checked box27789_1_gram20_checked

def box27789_1_gram12 : Tree 12 := .split 2 0xb1a5ba81 3 10 (-61116870325358) box27789_1_gram13 box27789_1_gram14
private theorem box27789_1_gram12_checked : box27789_1_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_1_gram12_run box27789_1_gram12_left_eq box27789_1_gram12_right_eq box27789_1_gram13_checked box27789_1_gram14_checked

def box27789_1_gram0 : Tree 12 := .split 9 0xb29692b6b29661b892b6a395a1756184b041 1 10 (124929373640300) box27789_1_gram1 box27789_1_gram12
private theorem box27789_1_gram0_checked : box27789_1_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_1_start = true :=
  Tree.checkToFrom_split_eq box27789_1_gram0_run box27789_1_gram0_left_eq box27789_1_gram0_right_eq box27789_1_gram1_checked box27789_1_gram12_checked

def box27789_1 : CoherenceTree 12 := .box box27789_1_gram0

theorem box27789_1_checked : box27789_1.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27789_1_gram0)
    box27789_1_start_eq box27789_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
