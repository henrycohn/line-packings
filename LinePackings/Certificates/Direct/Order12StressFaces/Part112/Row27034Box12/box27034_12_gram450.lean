module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_12_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram386_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_12_gram450_run0 : Option (Grid 12) := box27034_12_gram450_run0Rows.map Grid.ofRows
private theorem box27034_12_gram450_run0_eq : (box27034_12_gram386_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_12_gram450_run0 := by decide +kernel

private theorem box27034_12_gram450_run : box27034_12_gram386_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_12_gram450_run0 :=
  box27034_12_gram450_run0_eq

private def box27034_12_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram450_run0 0 0 4 6 (-117589355706549) false).map Grid.toRows)
private def box27034_12_gram450_left : Option (Grid 12) := box27034_12_gram450_leftRows.map Grid.ofRows
private theorem box27034_12_gram450_left_eq : splitChild? row27034Orientation.signs box27034_12_gram450_run0 0 0 4 6 (-117589355706549) false = box27034_12_gram450_left := by decide +kernel

private def box27034_12_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram450_run0 0 0 4 6 (-117589355706549) true).map Grid.toRows)
private def box27034_12_gram450_right : Option (Grid 12) := box27034_12_gram450_rightRows.map Grid.ofRows
private theorem box27034_12_gram450_right_eq : splitChild? row27034Orientation.signs box27034_12_gram450_run0 0 0 4 6 (-117589355706549) true = box27034_12_gram450_right := by decide +kernel

private def box27034_12_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram450_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_12_gram451_run0 : Option (Grid 12) := box27034_12_gram451_run0Rows.map Grid.ofRows
private theorem box27034_12_gram451_run0_eq : (box27034_12_gram450_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_12_gram451_run0 := by decide +kernel

private theorem box27034_12_gram451_run : box27034_12_gram450_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_12_gram451_run0 :=
  box27034_12_gram451_run0_eq

private def box27034_12_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram451_run0 0 0 0 11 (161912834265273) false).map Grid.toRows)
private def box27034_12_gram451_left : Option (Grid 12) := box27034_12_gram451_leftRows.map Grid.ofRows
private theorem box27034_12_gram451_left_eq : splitChild? row27034Orientation.signs box27034_12_gram451_run0 0 0 0 11 (161912834265273) false = box27034_12_gram451_left := by decide +kernel

private def box27034_12_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram451_run0 0 0 0 11 (161912834265273) true).map Grid.toRows)
private def box27034_12_gram451_right : Option (Grid 12) := box27034_12_gram451_rightRows.map Grid.ofRows
private theorem box27034_12_gram451_right_eq : splitChild? row27034Orientation.signs box27034_12_gram451_run0 0 0 0 11 (161912834265273) true = box27034_12_gram451_right := by decide +kernel

private theorem box27034_12_gram452_run : box27034_12_gram451_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram451_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram451_left

private def box27034_12_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram451_left 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram452_left : Option (Grid 12) := box27034_12_gram452_leftRows.map Grid.ofRows
private theorem box27034_12_gram452_left_eq : splitChild? row27034Orientation.signs box27034_12_gram451_left 0 0 0 6 (163089952817594) false = box27034_12_gram452_left := by decide +kernel

private def box27034_12_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram451_left 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram452_right : Option (Grid 12) := box27034_12_gram452_rightRows.map Grid.ofRows
private theorem box27034_12_gram452_right_eq : splitChild? row27034Orientation.signs box27034_12_gram451_left 0 0 0 6 (163089952817594) true = box27034_12_gram452_right := by decide +kernel

private theorem box27034_12_gram453_run : box27034_12_gram452_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram452_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram452_left

private def box27034_12_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram452_left 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram453_left : Option (Grid 12) := box27034_12_gram453_leftRows.map Grid.ofRows
private theorem box27034_12_gram453_left_eq : splitChild? row27034Orientation.signs box27034_12_gram452_left 0 0 4 6 (-163089952817595) false = box27034_12_gram453_left := by decide +kernel

private def box27034_12_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram452_left 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram453_right : Option (Grid 12) := box27034_12_gram453_rightRows.map Grid.ofRows
private theorem box27034_12_gram453_right_eq : splitChild? row27034Orientation.signs box27034_12_gram452_left 0 0 4 6 (-163089952817595) true = box27034_12_gram453_right := by decide +kernel

private def box27034_12_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram453_left.bind (run row27034Orientation.signs 4 0x9364b49663946340))).map Grid.toRows)
private def box27034_12_gram454_run0 : Option (Grid 12) := box27034_12_gram454_run0Rows.map Grid.ofRows
private theorem box27034_12_gram454_run0_eq : (box27034_12_gram453_left.bind (run row27034Orientation.signs 4 0x9364b49663946340)) = box27034_12_gram454_run0 := by decide +kernel

private theorem box27034_12_gram454_run : box27034_12_gram453_left.bind (run row27034Orientation.signs 4 0x9364b49663946340) = box27034_12_gram454_run0 :=
  box27034_12_gram454_run0_eq

private def box27034_12_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram454_run0 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram454_left : Option (Grid 12) := box27034_12_gram454_leftRows.map Grid.ofRows
private theorem box27034_12_gram454_left_eq : splitChild? row27034Orientation.signs box27034_12_gram454_run0 0 0 0 11 (138573976433589) false = box27034_12_gram454_left := by decide +kernel

private def box27034_12_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram454_run0 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram454_right : Option (Grid 12) := box27034_12_gram454_rightRows.map Grid.ofRows
private theorem box27034_12_gram454_right_eq : splitChild? row27034Orientation.signs box27034_12_gram454_run0 0 0 0 11 (138573976433589) true = box27034_12_gram454_right := by decide +kernel

private def box27034_12_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram454_left.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_12_gram455_run0 : Option (Grid 12) := box27034_12_gram455_run0Rows.map Grid.ofRows
private theorem box27034_12_gram455_run0_eq : (box27034_12_gram454_left.bind (run row27034Orientation.signs 1 0xb140)) = box27034_12_gram455_run0 := by decide +kernel

private theorem box27034_12_gram455_run : box27034_12_gram454_left.bind (run row27034Orientation.signs 1 0xb140) = box27034_12_gram455_run0 :=
  box27034_12_gram455_run0_eq

private def box27034_12_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram455_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram455_left : Option (Grid 12) := box27034_12_gram455_leftRows.map Grid.ofRows
private theorem box27034_12_gram455_left_eq : splitChild? row27034Orientation.signs box27034_12_gram455_run0 0 0 0 6 (140339654262071) false = box27034_12_gram455_left := by decide +kernel

private def box27034_12_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram455_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram455_right : Option (Grid 12) := box27034_12_gram455_rightRows.map Grid.ofRows
private theorem box27034_12_gram455_right_eq : splitChild? row27034Orientation.signs box27034_12_gram455_run0 0 0 0 6 (140339654262071) true = box27034_12_gram455_right := by decide +kernel

private def box27034_12_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram455_left.bind (run row27034Orientation.signs 13 0x429692b3b9634231b410b3103210429621b0b1209364b2606340))).map Grid.toRows)
private def box27034_12_gram456_run0 : Option (Grid 12) := box27034_12_gram456_run0Rows.map Grid.ofRows
private theorem box27034_12_gram456_run0_eq : (box27034_12_gram455_left.bind (run row27034Orientation.signs 13 0x429692b3b9634231b410b3103210429621b0b1209364b2606340)) = box27034_12_gram456_run0 := by decide +kernel

private theorem box27034_12_gram456_run : box27034_12_gram455_left.bind (run row27034Orientation.signs 13 0x429692b3b9634231b410b3103210429621b0b1209364b2606340) = box27034_12_gram456_run0 :=
  box27034_12_gram456_run0_eq

private def box27034_12_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram456_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box27034_12_gram456_left : Option (Grid 12) := box27034_12_gram456_leftRows.map Grid.ofRows
private theorem box27034_12_gram456_left_eq : splitChild? row27034Orientation.signs box27034_12_gram456_run0 0 0 4 6 (-185840251373118) false = box27034_12_gram456_left := by decide +kernel

private def box27034_12_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram456_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box27034_12_gram456_right : Option (Grid 12) := box27034_12_gram456_rightRows.map Grid.ofRows
private theorem box27034_12_gram456_right_eq : splitChild? row27034Orientation.signs box27034_12_gram456_run0 0 0 4 6 (-185840251373118) true = box27034_12_gram456_right := by decide +kernel

private def box27034_12_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram456_left.bind (run row27034Orientation.signs 13 0x32403210429692b4324142312140b496429692b492b3b9636340))).map Grid.toRows)
private def box27034_12_gram457_run0 : Option (Grid 12) := box27034_12_gram457_run0Rows.map Grid.ofRows
private theorem box27034_12_gram457_run0_eq : (box27034_12_gram456_left.bind (run row27034Orientation.signs 13 0x32403210429692b4324142312140b496429692b492b3b9636340)) = box27034_12_gram457_run0 := by decide +kernel

private theorem box27034_12_gram457_run : box27034_12_gram456_left.bind (run row27034Orientation.signs 13 0x32403210429692b4324142312140b496429692b492b3b9636340) = box27034_12_gram457_run0 :=
  box27034_12_gram457_run0_eq

def box27034_12_gram457 : Tree 12 := .close 13 0x32403210429692b4324142312140b496429692b492b3b9636340
private theorem box27034_12_gram457_checked : box27034_12_gram457.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram456_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram457_run (by decide +kernel)

private def box27034_12_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram456_right.bind (run row27034Orientation.signs 5 0x429692b4b46342606340))).map Grid.toRows)
private def box27034_12_gram458_run0 : Option (Grid 12) := box27034_12_gram458_run0Rows.map Grid.ofRows
private theorem box27034_12_gram458_run0_eq : (box27034_12_gram456_right.bind (run row27034Orientation.signs 5 0x429692b4b46342606340)) = box27034_12_gram458_run0 := by decide +kernel

private theorem box27034_12_gram458_run : box27034_12_gram456_right.bind (run row27034Orientation.signs 5 0x429692b4b46342606340) = box27034_12_gram458_run0 :=
  box27034_12_gram458_run0_eq

def box27034_12_gram458 : Tree 12 := .close 5 0x429692b4b46342606340
private theorem box27034_12_gram458_checked : box27034_12_gram458.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram456_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram458_run (by decide +kernel)

def box27034_12_gram456 : Tree 12 := .split 13 0x429692b3b9634231b410b3103210429621b0b1209364b2606340 4 6 (-185840251373118) box27034_12_gram457 box27034_12_gram458
private theorem box27034_12_gram456_checked : box27034_12_gram456.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram455_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram456_run box27034_12_gram456_left_eq box27034_12_gram456_right_eq box27034_12_gram457_checked box27034_12_gram458_checked

private def box27034_12_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram455_right.bind (run row27034Orientation.signs 32 0x914393629162613263213240214042303210429693b492b4324142312140b410429692b3b963423121b0b120b310631032104296936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_12_gram459_run0 : Option (Grid 12) := box27034_12_gram459_run0Rows.map Grid.ofRows
private theorem box27034_12_gram459_run0_eq : (box27034_12_gram455_right.bind (run row27034Orientation.signs 32 0x914393629162613263213240214042303210429693b492b4324142312140b410429692b3b963423121b0b120b310631032104296936421b0b260b160634061406120)) = box27034_12_gram459_run0 := by decide +kernel

private def box27034_12_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram459_run0.bind (run row27034Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27034_12_gram459_run32 : Option (Grid 12) := box27034_12_gram459_run32Rows.map Grid.ofRows
private theorem box27034_12_gram459_run32_eq : (box27034_12_gram459_run0.bind (run row27034Orientation.signs 1 0x9143)) = box27034_12_gram459_run32 := by decide +kernel

private theorem box27034_12_gram459_run : box27034_12_gram455_right.bind (run row27034Orientation.signs 33 0x914393629162613263213240214042303210429693b492b4324142312140b410429692b3b963423121b0b120b310631032104296936421b0b260b160634061406120) = box27034_12_gram459_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x914393629162613263213240214042303210429693b492b4324142312140b410429692b3b963423121b0b120b310631032104296936421b0b260b160634061406120 box27034_12_gram459_run0_eq (box27034_12_gram459_run32_eq)

def box27034_12_gram459 : Tree 12 := .close 33 0x914393629162613263213240214042303210429693b492b4324142312140b410429692b3b963423121b0b120b310631032104296936421b0b260b160634061406120
private theorem box27034_12_gram459_checked : box27034_12_gram459.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram455_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram459_run (by decide +kernel)

def box27034_12_gram455 : Tree 12 := .split 1 0xb140 0 6 (140339654262071) box27034_12_gram456 box27034_12_gram459
private theorem box27034_12_gram455_checked : box27034_12_gram455.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram454_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram455_run box27034_12_gram455_left_eq box27034_12_gram455_right_eq box27034_12_gram456_checked box27034_12_gram459_checked

private def box27034_12_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram454_right.bind (run row27034Orientation.signs 7 0xb310321021b0b120b210b260b130))).map Grid.toRows)
private def box27034_12_gram460_run0 : Option (Grid 12) := box27034_12_gram460_run0Rows.map Grid.ofRows
private theorem box27034_12_gram460_run0_eq : (box27034_12_gram454_right.bind (run row27034Orientation.signs 7 0xb310321021b0b120b210b260b130)) = box27034_12_gram460_run0 := by decide +kernel

private theorem box27034_12_gram460_run : box27034_12_gram454_right.bind (run row27034Orientation.signs 7 0xb310321021b0b120b210b260b130) = box27034_12_gram460_run0 :=
  box27034_12_gram460_run0_eq

private def box27034_12_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram460_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram460_left : Option (Grid 12) := box27034_12_gram460_leftRows.map Grid.ofRows
private theorem box27034_12_gram460_left_eq : splitChild? row27034Orientation.signs box27034_12_gram460_run0 0 0 0 6 (140339654262071) false = box27034_12_gram460_left := by decide +kernel

private def box27034_12_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram460_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram460_right : Option (Grid 12) := box27034_12_gram460_rightRows.map Grid.ofRows
private theorem box27034_12_gram460_right_eq : splitChild? row27034Orientation.signs box27034_12_gram460_run0 0 0 0 6 (140339654262071) true = box27034_12_gram460_right := by decide +kernel

private def box27034_12_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram460_left.bind (run row27034Orientation.signs 32 0x319491626132924142313240214042303210429692b3b96391439162324161b021403210429693b492b442312140b410b3103210429692b3b963423121b0b120b31032104296936421b0b260b1606340))).map Grid.toRows)
private def box27034_12_gram461_run0 : Option (Grid 12) := box27034_12_gram461_run0Rows.map Grid.ofRows
private theorem box27034_12_gram461_run0_eq : (box27034_12_gram460_left.bind (run row27034Orientation.signs 32 0x319491626132924142313240214042303210429692b3b96391439162324161b021403210429693b492b442312140b410b3103210429692b3b963423121b0b120b31032104296936421b0b260b1606340)) = box27034_12_gram461_run0 := by decide +kernel

private def box27034_12_gram461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram461_run0.bind (run row27034Orientation.signs 8 0x31949162613292414231324021404230))).map Grid.toRows)
private def box27034_12_gram461_run32 : Option (Grid 12) := box27034_12_gram461_run32Rows.map Grid.ofRows
private theorem box27034_12_gram461_run32_eq : (box27034_12_gram461_run0.bind (run row27034Orientation.signs 8 0x31949162613292414231324021404230)) = box27034_12_gram461_run32 := by decide +kernel

private theorem box27034_12_gram461_run : box27034_12_gram460_left.bind (run row27034Orientation.signs 40 0x319491626132924142313240214042303210429692b3b96391439162324161b021403210429693b492b442312140b410b3103210429692b3b963423121b0b120b31032104296936421b0b260b1606340) = box27034_12_gram461_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0x319491626132924142313240214042303210429692b3b96391439162324161b021403210429693b492b442312140b410b3103210429692b3b963423121b0b120b31032104296936421b0b260b1606340 box27034_12_gram461_run0_eq (box27034_12_gram461_run32_eq)

def box27034_12_gram461 : Tree 12 := .close 40 0x319491626132924142313240214042303210429692b3b96391439162324161b021403210429693b492b442312140b410b3103210429692b3b963423121b0b120b31032104296936421b0b260b1606340
private theorem box27034_12_gram461_checked : box27034_12_gram461.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram460_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram461_run (by decide +kernel)

private def box27034_12_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram460_right.bind (run row27034Orientation.signs 21 0x31203240429692b4423132b021404230b410b3103210429692b3b963423132b021b0b260b16061206310))).map Grid.toRows)
private def box27034_12_gram462_run0 : Option (Grid 12) := box27034_12_gram462_run0Rows.map Grid.ofRows
private theorem box27034_12_gram462_run0_eq : (box27034_12_gram460_right.bind (run row27034Orientation.signs 21 0x31203240429692b4423132b021404230b410b3103210429692b3b963423132b021b0b260b16061206310)) = box27034_12_gram462_run0 := by decide +kernel

private theorem box27034_12_gram462_run : box27034_12_gram460_right.bind (run row27034Orientation.signs 21 0x31203240429692b4423132b021404230b410b3103210429692b3b963423132b021b0b260b16061206310) = box27034_12_gram462_run0 :=
  box27034_12_gram462_run0_eq

def box27034_12_gram462 : Tree 12 := .close 21 0x31203240429692b4423132b021404230b410b3103210429692b3b963423132b021b0b260b16061206310
private theorem box27034_12_gram462_checked : box27034_12_gram462.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram460_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram462_run (by decide +kernel)

def box27034_12_gram460 : Tree 12 := .split 7 0xb310321021b0b120b210b260b130 0 6 (140339654262071) box27034_12_gram461 box27034_12_gram462
private theorem box27034_12_gram460_checked : box27034_12_gram460.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram454_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram460_run box27034_12_gram460_left_eq box27034_12_gram460_right_eq box27034_12_gram461_checked box27034_12_gram462_checked

def box27034_12_gram454 : Tree 12 := .split 4 0x9364b49663946340 0 11 (138573976433589) box27034_12_gram455 box27034_12_gram460
private theorem box27034_12_gram454_checked : box27034_12_gram454.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram453_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram454_run box27034_12_gram454_left_eq box27034_12_gram454_right_eq box27034_12_gram455_checked box27034_12_gram460_checked

private theorem box27034_12_gram463_run : box27034_12_gram453_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram453_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram453_right

private def box27034_12_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram453_right 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram463_left : Option (Grid 12) := box27034_12_gram463_leftRows.map Grid.ofRows
private theorem box27034_12_gram463_left_eq : splitChild? row27034Orientation.signs box27034_12_gram453_right 0 0 0 11 (138573976433589) false = box27034_12_gram463_left := by decide +kernel

private def box27034_12_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram453_right 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram463_right : Option (Grid 12) := box27034_12_gram463_rightRows.map Grid.ofRows
private theorem box27034_12_gram463_right_eq : splitChild? row27034Orientation.signs box27034_12_gram453_right 0 0 0 11 (138573976433589) true = box27034_12_gram463_right := by decide +kernel

private def box27034_12_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram463_left.bind (run row27034Orientation.signs 9 0x4231b310b1204210321021b0b260b430b130))).map Grid.toRows)
private def box27034_12_gram464_run0 : Option (Grid 12) := box27034_12_gram464_run0Rows.map Grid.ofRows
private theorem box27034_12_gram464_run0_eq : (box27034_12_gram463_left.bind (run row27034Orientation.signs 9 0x4231b310b1204210321021b0b260b430b130)) = box27034_12_gram464_run0 := by decide +kernel

private theorem box27034_12_gram464_run : box27034_12_gram463_left.bind (run row27034Orientation.signs 9 0x4231b310b1204210321021b0b260b430b130) = box27034_12_gram464_run0 :=
  box27034_12_gram464_run0_eq

private def box27034_12_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram464_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram464_left : Option (Grid 12) := box27034_12_gram464_leftRows.map Grid.ofRows
private theorem box27034_12_gram464_left_eq : splitChild? row27034Orientation.signs box27034_12_gram464_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram464_left := by decide +kernel

private def box27034_12_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram464_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram464_right : Option (Grid 12) := box27034_12_gram464_rightRows.map Grid.ofRows
private theorem box27034_12_gram464_right_eq : splitChild? row27034Orientation.signs box27034_12_gram464_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram464_right := by decide +kernel

private def box27034_12_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram464_left.bind (run row27034Orientation.signs 13 0x6240423032106042324142312140429692b3b963936463946340))).map Grid.toRows)
private def box27034_12_gram465_run0 : Option (Grid 12) := box27034_12_gram465_run0Rows.map Grid.ofRows
private theorem box27034_12_gram465_run0_eq : (box27034_12_gram464_left.bind (run row27034Orientation.signs 13 0x6240423032106042324142312140429692b3b963936463946340)) = box27034_12_gram465_run0 := by decide +kernel

private theorem box27034_12_gram465_run : box27034_12_gram464_left.bind (run row27034Orientation.signs 13 0x6240423032106042324142312140429692b3b963936463946340) = box27034_12_gram465_run0 :=
  box27034_12_gram465_run0_eq

def box27034_12_gram465 : Tree 12 := .close 13 0x6240423032106042324142312140429692b3b963936463946340
private theorem box27034_12_gram465_checked : box27034_12_gram465.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram464_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram465_run (by decide +kernel)

private def box27034_12_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram464_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_12_gram466_run0 : Option (Grid 12) := box27034_12_gram466_run0Rows.map Grid.ofRows
private theorem box27034_12_gram466_run0_eq : (box27034_12_gram464_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_12_gram466_run0 := by decide +kernel

private theorem box27034_12_gram466_run : box27034_12_gram464_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_12_gram466_run0 :=
  box27034_12_gram466_run0_eq

private def box27034_12_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram466_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram466_left : Option (Grid 12) := box27034_12_gram466_leftRows.map Grid.ofRows
private theorem box27034_12_gram466_left_eq : splitChild? row27034Orientation.signs box27034_12_gram466_run0 0 0 0 6 (140339654262071) false = box27034_12_gram466_left := by decide +kernel

private def box27034_12_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram466_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram466_right : Option (Grid 12) := box27034_12_gram466_rightRows.map Grid.ofRows
private theorem box27034_12_gram466_right_eq : splitChild? row27034Orientation.signs box27034_12_gram466_run0 0 0 0 6 (140339654262071) true = box27034_12_gram466_right := by decide +kernel

private def box27034_12_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram466_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_12_gram467_run0 : Option (Grid 12) := box27034_12_gram467_run0Rows.map Grid.ofRows
private theorem box27034_12_gram467_run0_eq : (box27034_12_gram466_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_12_gram467_run0 := by decide +kernel

private theorem box27034_12_gram467_run : box27034_12_gram466_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_12_gram467_run0 :=
  box27034_12_gram467_run0_eq

def box27034_12_gram467 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_12_gram467_checked : box27034_12_gram467.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram466_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram467_run (by decide +kernel)

private def box27034_12_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram466_right.bind (run row27034Orientation.signs 6 0x429692b3b963b26042606340))).map Grid.toRows)
private def box27034_12_gram468_run0 : Option (Grid 12) := box27034_12_gram468_run0Rows.map Grid.ofRows
private theorem box27034_12_gram468_run0_eq : (box27034_12_gram466_right.bind (run row27034Orientation.signs 6 0x429692b3b963b26042606340)) = box27034_12_gram468_run0 := by decide +kernel

private theorem box27034_12_gram468_run : box27034_12_gram466_right.bind (run row27034Orientation.signs 6 0x429692b3b963b26042606340) = box27034_12_gram468_run0 :=
  box27034_12_gram468_run0_eq

def box27034_12_gram468 : Tree 12 := .close 6 0x429692b3b963b26042606340
private theorem box27034_12_gram468_checked : box27034_12_gram468.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram466_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram468_run (by decide +kernel)

def box27034_12_gram466 : Tree 12 := .split 2 0x93646340 0 6 (140339654262071) box27034_12_gram467 box27034_12_gram468
private theorem box27034_12_gram466_checked : box27034_12_gram466.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram464_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram466_run box27034_12_gram466_left_eq box27034_12_gram466_right_eq box27034_12_gram467_checked box27034_12_gram468_checked

def box27034_12_gram464 : Tree 12 := .split 9 0x4231b310b1204210321021b0b260b430b130 4 6 (-140339654262072) box27034_12_gram465 box27034_12_gram466
private theorem box27034_12_gram464_checked : box27034_12_gram464.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram463_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram464_run box27034_12_gram464_left_eq box27034_12_gram464_right_eq box27034_12_gram465_checked box27034_12_gram466_checked

private def box27034_12_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram463_right.bind (run row27034Orientation.signs 11 0x4231b310321021b0b120b210421021b0b260b430b130))).map Grid.toRows)
private def box27034_12_gram469_run0 : Option (Grid 12) := box27034_12_gram469_run0Rows.map Grid.ofRows
private theorem box27034_12_gram469_run0_eq : (box27034_12_gram463_right.bind (run row27034Orientation.signs 11 0x4231b310321021b0b120b210421021b0b260b430b130)) = box27034_12_gram469_run0 := by decide +kernel

private theorem box27034_12_gram469_run : box27034_12_gram463_right.bind (run row27034Orientation.signs 11 0x4231b310321021b0b120b210421021b0b260b430b130) = box27034_12_gram469_run0 :=
  box27034_12_gram469_run0_eq

private def box27034_12_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram469_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram469_left : Option (Grid 12) := box27034_12_gram469_leftRows.map Grid.ofRows
private theorem box27034_12_gram469_left_eq : splitChild? row27034Orientation.signs box27034_12_gram469_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram469_left := by decide +kernel

private def box27034_12_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram469_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram469_right : Option (Grid 12) := box27034_12_gram469_rightRows.map Grid.ofRows
private theorem box27034_12_gram469_right_eq : splitChild? row27034Orientation.signs box27034_12_gram469_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram469_right := by decide +kernel

private def box27034_12_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram469_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963936463946340))).map Grid.toRows)
private def box27034_12_gram470_run0 : Option (Grid 12) := box27034_12_gram470_run0Rows.map Grid.ofRows
private theorem box27034_12_gram470_run0_eq : (box27034_12_gram469_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963936463946340)) = box27034_12_gram470_run0 := by decide +kernel

private theorem box27034_12_gram470_run : box27034_12_gram469_left.bind (run row27034Orientation.signs 8 0x43213240429692b3b963936463946340) = box27034_12_gram470_run0 :=
  box27034_12_gram470_run0_eq

def box27034_12_gram470 : Tree 12 := .close 8 0x43213240429692b3b963936463946340
private theorem box27034_12_gram470_checked : box27034_12_gram470.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram469_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram470_run (by decide +kernel)

private def box27034_12_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram469_right.bind (run row27034Orientation.signs 3 0x42b6b4604260))).map Grid.toRows)
private def box27034_12_gram471_run0 : Option (Grid 12) := box27034_12_gram471_run0Rows.map Grid.ofRows
private theorem box27034_12_gram471_run0_eq : (box27034_12_gram469_right.bind (run row27034Orientation.signs 3 0x42b6b4604260)) = box27034_12_gram471_run0 := by decide +kernel

private theorem box27034_12_gram471_run : box27034_12_gram469_right.bind (run row27034Orientation.signs 3 0x42b6b4604260) = box27034_12_gram471_run0 :=
  box27034_12_gram471_run0_eq

def box27034_12_gram471 : Tree 12 := .close 3 0x42b6b4604260
private theorem box27034_12_gram471_checked : box27034_12_gram471.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram469_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram471_run (by decide +kernel)

def box27034_12_gram469 : Tree 12 := .split 11 0x4231b310321021b0b120b210421021b0b260b430b130 4 6 (-140339654262072) box27034_12_gram470 box27034_12_gram471
private theorem box27034_12_gram469_checked : box27034_12_gram469.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram463_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram469_run box27034_12_gram469_left_eq box27034_12_gram469_right_eq box27034_12_gram470_checked box27034_12_gram471_checked

def box27034_12_gram463 : Tree 12 := .split 0 0x0 0 11 (138573976433589) box27034_12_gram464 box27034_12_gram469
private theorem box27034_12_gram463_checked : box27034_12_gram463.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram453_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram463_run box27034_12_gram463_left_eq box27034_12_gram463_right_eq box27034_12_gram464_checked box27034_12_gram469_checked

def box27034_12_gram453 : Tree 12 := .split 0 0x0 4 6 (-163089952817595) box27034_12_gram454 box27034_12_gram463
private theorem box27034_12_gram453_checked : box27034_12_gram453.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram452_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram453_run box27034_12_gram453_left_eq box27034_12_gram453_right_eq box27034_12_gram454_checked box27034_12_gram463_checked

private def box27034_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram452_right.bind (run row27034Orientation.signs 2 0xb2606120))).map Grid.toRows)
private def box27034_12_gram472_run0 : Option (Grid 12) := box27034_12_gram472_run0Rows.map Grid.ofRows
private theorem box27034_12_gram472_run0_eq : (box27034_12_gram452_right.bind (run row27034Orientation.signs 2 0xb2606120)) = box27034_12_gram472_run0 := by decide +kernel

private theorem box27034_12_gram472_run : box27034_12_gram452_right.bind (run row27034Orientation.signs 2 0xb2606120) = box27034_12_gram472_run0 :=
  box27034_12_gram472_run0_eq

private def box27034_12_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram472_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram472_left : Option (Grid 12) := box27034_12_gram472_leftRows.map Grid.ofRows
private theorem box27034_12_gram472_left_eq : splitChild? row27034Orientation.signs box27034_12_gram472_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram472_left := by decide +kernel

private def box27034_12_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram472_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram472_right : Option (Grid 12) := box27034_12_gram472_rightRows.map Grid.ofRows
private theorem box27034_12_gram472_right_eq : splitChild? row27034Orientation.signs box27034_12_gram472_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram472_right := by decide +kernel

private def box27034_12_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram472_left.bind (run row27034Orientation.signs 1 0x1064))).map Grid.toRows)
private def box27034_12_gram473_run0 : Option (Grid 12) := box27034_12_gram473_run0Rows.map Grid.ofRows
private theorem box27034_12_gram473_run0_eq : (box27034_12_gram472_left.bind (run row27034Orientation.signs 1 0x1064)) = box27034_12_gram473_run0 := by decide +kernel

private theorem box27034_12_gram473_run : box27034_12_gram472_left.bind (run row27034Orientation.signs 1 0x1064) = box27034_12_gram473_run0 :=
  box27034_12_gram473_run0_eq

def box27034_12_gram473 : Tree 12 := .close 1 0x1064
private theorem box27034_12_gram473_checked : box27034_12_gram473.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram472_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram473_run (by decide +kernel)

private def box27034_12_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram472_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_12_gram474_run0 : Option (Grid 12) := box27034_12_gram474_run0Rows.map Grid.ofRows
private theorem box27034_12_gram474_run0_eq : (box27034_12_gram472_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_12_gram474_run0 := by decide +kernel

private theorem box27034_12_gram474_run : box27034_12_gram472_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_12_gram474_run0 :=
  box27034_12_gram474_run0_eq

private def box27034_12_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram474_run0 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram474_left : Option (Grid 12) := box27034_12_gram474_leftRows.map Grid.ofRows
private theorem box27034_12_gram474_left_eq : splitChild? row27034Orientation.signs box27034_12_gram474_run0 0 0 0 11 (138573976433589) false = box27034_12_gram474_left := by decide +kernel

private def box27034_12_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram474_run0 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram474_right : Option (Grid 12) := box27034_12_gram474_rightRows.map Grid.ofRows
private theorem box27034_12_gram474_right_eq : splitChild? row27034Orientation.signs box27034_12_gram474_run0 0 0 0 11 (138573976433589) true = box27034_12_gram474_right := by decide +kernel

private def box27034_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram474_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_12_gram475_run0 : Option (Grid 12) := box27034_12_gram475_run0Rows.map Grid.ofRows
private theorem box27034_12_gram475_run0_eq : (box27034_12_gram474_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_12_gram475_run0 := by decide +kernel

private theorem box27034_12_gram475_run : box27034_12_gram474_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_12_gram475_run0 :=
  box27034_12_gram475_run0_eq

private def box27034_12_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram475_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram475_left : Option (Grid 12) := box27034_12_gram475_leftRows.map Grid.ofRows
private theorem box27034_12_gram475_left_eq : splitChild? row27034Orientation.signs box27034_12_gram475_run0 0 0 0 6 (185840251373117) false = box27034_12_gram475_left := by decide +kernel

private def box27034_12_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram475_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram475_right : Option (Grid 12) := box27034_12_gram475_rightRows.map Grid.ofRows
private theorem box27034_12_gram475_right_eq : splitChild? row27034Orientation.signs box27034_12_gram475_run0 0 0 0 6 (185840251373117) true = box27034_12_gram475_right := by decide +kernel

private def box27034_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram475_left.bind (run row27034Orientation.signs 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340))).map Grid.toRows)
private def box27034_12_gram476_run0 : Option (Grid 12) := box27034_12_gram476_run0Rows.map Grid.ofRows
private theorem box27034_12_gram476_run0_eq : (box27034_12_gram475_left.bind (run row27034Orientation.signs 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340)) = box27034_12_gram476_run0 := by decide +kernel

private theorem box27034_12_gram476_run : box27034_12_gram475_left.bind (run row27034Orientation.signs 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340) = box27034_12_gram476_run0 :=
  box27034_12_gram476_run0_eq

private def box27034_12_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram476_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box27034_12_gram476_left : Option (Grid 12) := box27034_12_gram476_leftRows.map Grid.ofRows
private theorem box27034_12_gram476_left_eq : splitChild? row27034Orientation.signs box27034_12_gram476_run0 0 0 4 6 (-140339654262072) false = box27034_12_gram476_left := by decide +kernel

private def box27034_12_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram476_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box27034_12_gram476_right : Option (Grid 12) := box27034_12_gram476_rightRows.map Grid.ofRows
private theorem box27034_12_gram476_right_eq : splitChild? row27034Orientation.signs box27034_12_gram476_run0 0 0 4 6 (-140339654262072) true = box27034_12_gram476_right := by decide +kernel

private def box27034_12_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram476_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340))).map Grid.toRows)
private def box27034_12_gram477_run0 : Option (Grid 12) := box27034_12_gram477_run0Rows.map Grid.ofRows
private theorem box27034_12_gram477_run0_eq : (box27034_12_gram476_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340)) = box27034_12_gram477_run0 := by decide +kernel

private theorem box27034_12_gram477_run : box27034_12_gram476_left.bind (run row27034Orientation.signs 9 0x423042963296936492b3b963639493646340) = box27034_12_gram477_run0 :=
  box27034_12_gram477_run0_eq

def box27034_12_gram477 : Tree 12 := .close 9 0x423042963296936492b3b963639493646340
private theorem box27034_12_gram477_checked : box27034_12_gram477.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram476_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram477_run (by decide +kernel)

private def box27034_12_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram476_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340))).map Grid.toRows)
private def box27034_12_gram478_run0 : Option (Grid 12) := box27034_12_gram478_run0Rows.map Grid.ofRows
private theorem box27034_12_gram478_run0_eq : (box27034_12_gram476_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340)) = box27034_12_gram478_run0 := by decide +kernel

private theorem box27034_12_gram478_run : box27034_12_gram476_right.bind (run row27034Orientation.signs 8 0x429692b4b96492b3b963b46342606340) = box27034_12_gram478_run0 :=
  box27034_12_gram478_run0_eq

def box27034_12_gram478 : Tree 12 := .close 8 0x429692b4b96492b3b963b46342606340
private theorem box27034_12_gram478_checked : box27034_12_gram478.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram476_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram478_run (by decide +kernel)

def box27034_12_gram476 : Tree 12 := .split 13 0x429692b3b96442b0b410b310321021b0b120936421b0b2606340 4 6 (-140339654262072) box27034_12_gram477 box27034_12_gram478
private theorem box27034_12_gram476_checked : box27034_12_gram476.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram475_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram476_run box27034_12_gram476_left_eq box27034_12_gram476_right_eq box27034_12_gram477_checked box27034_12_gram478_checked

private def box27034_12_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram475_right.bind (run row27034Orientation.signs 25 0x42303210429692b4b963324142312140b420b410b310429692b3b9634231b320b1203210936432b021b0b260b16063406120))).map Grid.toRows)
private def box27034_12_gram479_run0 : Option (Grid 12) := box27034_12_gram479_run0Rows.map Grid.ofRows
private theorem box27034_12_gram479_run0_eq : (box27034_12_gram475_right.bind (run row27034Orientation.signs 25 0x42303210429692b4b963324142312140b420b410b310429692b3b9634231b320b1203210936432b021b0b260b16063406120)) = box27034_12_gram479_run0 := by decide +kernel

private theorem box27034_12_gram479_run : box27034_12_gram475_right.bind (run row27034Orientation.signs 25 0x42303210429692b4b963324142312140b420b410b310429692b3b9634231b320b1203210936432b021b0b260b16063406120) = box27034_12_gram479_run0 :=
  box27034_12_gram479_run0_eq

def box27034_12_gram479 : Tree 12 := .close 25 0x42303210429692b4b963324142312140b420b410b310429692b3b9634231b320b1203210936432b021b0b260b16063406120
private theorem box27034_12_gram479_checked : box27034_12_gram479.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram475_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram479_run (by decide +kernel)

def box27034_12_gram475 : Tree 12 := .split 2 0xb430b130 0 6 (185840251373117) box27034_12_gram476 box27034_12_gram479
private theorem box27034_12_gram475_checked : box27034_12_gram475.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram474_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram475_run box27034_12_gram475_left_eq box27034_12_gram475_right_eq box27034_12_gram476_checked box27034_12_gram479_checked

private def box27034_12_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram474_right.bind (run row27034Orientation.signs 20 0x43213240429692b3b9634231321093b4b96421b0b410b310b21042b6b120b410b260b430b130b120))).map Grid.toRows)
private def box27034_12_gram480_run0 : Option (Grid 12) := box27034_12_gram480_run0Rows.map Grid.ofRows
private theorem box27034_12_gram480_run0_eq : (box27034_12_gram474_right.bind (run row27034Orientation.signs 20 0x43213240429692b3b9634231321093b4b96421b0b410b310b21042b6b120b410b260b430b130b120)) = box27034_12_gram480_run0 := by decide +kernel

private theorem box27034_12_gram480_run : box27034_12_gram474_right.bind (run row27034Orientation.signs 20 0x43213240429692b3b9634231321093b4b96421b0b410b310b21042b6b120b410b260b430b130b120) = box27034_12_gram480_run0 :=
  box27034_12_gram480_run0_eq

def box27034_12_gram480 : Tree 12 := .close 20 0x43213240429692b3b9634231321093b4b96421b0b410b310b21042b6b120b410b260b430b130b120
private theorem box27034_12_gram480_checked : box27034_12_gram480.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram474_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram480_run (by decide +kernel)

def box27034_12_gram474 : Tree 12 := .split 1 0x6340 0 11 (138573976433589) box27034_12_gram475 box27034_12_gram480
private theorem box27034_12_gram474_checked : box27034_12_gram474.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram472_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram474_run box27034_12_gram474_left_eq box27034_12_gram474_right_eq box27034_12_gram475_checked box27034_12_gram480_checked

def box27034_12_gram472 : Tree 12 := .split 2 0xb2606120 4 6 (-163089952817595) box27034_12_gram473 box27034_12_gram474
private theorem box27034_12_gram472_checked : box27034_12_gram472.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram452_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram472_run box27034_12_gram472_left_eq box27034_12_gram472_right_eq box27034_12_gram473_checked box27034_12_gram474_checked

def box27034_12_gram452 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27034_12_gram453 box27034_12_gram472
private theorem box27034_12_gram452_checked : box27034_12_gram452.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram451_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram452_run box27034_12_gram452_left_eq box27034_12_gram452_right_eq box27034_12_gram453_checked box27034_12_gram472_checked

private def box27034_12_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram451_right.bind (run row27034Orientation.signs 9 0xb18080b3b143b310b18080b384b0b430b310))).map Grid.toRows)
private def box27034_12_gram481_run0 : Option (Grid 12) := box27034_12_gram481_run0Rows.map Grid.ofRows
private theorem box27034_12_gram481_run0_eq : (box27034_12_gram451_right.bind (run row27034Orientation.signs 9 0xb18080b3b143b310b18080b384b0b430b310)) = box27034_12_gram481_run0 := by decide +kernel

private theorem box27034_12_gram481_run : box27034_12_gram451_right.bind (run row27034Orientation.signs 9 0xb18080b3b143b310b18080b384b0b430b310) = box27034_12_gram481_run0 :=
  box27034_12_gram481_run0_eq

private def box27034_12_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram481_run0 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram481_left : Option (Grid 12) := box27034_12_gram481_leftRows.map Grid.ofRows
private theorem box27034_12_gram481_left_eq : splitChild? row27034Orientation.signs box27034_12_gram481_run0 0 0 0 6 (163089952817594) false = box27034_12_gram481_left := by decide +kernel

private def box27034_12_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram481_run0 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram481_right : Option (Grid 12) := box27034_12_gram481_rightRows.map Grid.ofRows
private theorem box27034_12_gram481_right_eq : splitChild? row27034Orientation.signs box27034_12_gram481_run0 0 0 0 6 (163089952817594) true = box27034_12_gram481_right := by decide +kernel

private def box27034_12_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram481_left.bind (run row27034Orientation.signs 10 0xb310321021b0b480b180b21080b3b143b260b310))).map Grid.toRows)
private def box27034_12_gram482_run0 : Option (Grid 12) := box27034_12_gram482_run0Rows.map Grid.ofRows
private theorem box27034_12_gram482_run0_eq : (box27034_12_gram481_left.bind (run row27034Orientation.signs 10 0xb310321021b0b480b180b21080b3b143b260b310)) = box27034_12_gram482_run0 := by decide +kernel

private theorem box27034_12_gram482_run : box27034_12_gram481_left.bind (run row27034Orientation.signs 10 0xb310321021b0b480b180b21080b3b143b260b310) = box27034_12_gram482_run0 :=
  box27034_12_gram482_run0_eq

private def box27034_12_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram482_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box27034_12_gram482_left : Option (Grid 12) := box27034_12_gram482_leftRows.map Grid.ofRows
private theorem box27034_12_gram482_left_eq : splitChild? row27034Orientation.signs box27034_12_gram482_run0 0 0 4 6 (-163089952817595) false = box27034_12_gram482_left := by decide +kernel

private def box27034_12_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram482_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box27034_12_gram482_right : Option (Grid 12) := box27034_12_gram482_rightRows.map Grid.ofRows
private theorem box27034_12_gram482_right_eq : splitChild? row27034Orientation.signs box27034_12_gram482_run0 0 0 4 6 (-163089952817595) true = box27034_12_gram482_right := by decide +kernel

private def box27034_12_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram482_left.bind (run row27034Orientation.signs 32 0x42b992b6b29692b4b963b943b462b261b4314231632132402140b2304230b3103210b16232412140423121402130321093644231213042b632b6639463406140))).map Grid.toRows)
private def box27034_12_gram483_run0 : Option (Grid 12) := box27034_12_gram483_run0Rows.map Grid.ofRows
private theorem box27034_12_gram483_run0_eq : (box27034_12_gram482_left.bind (run row27034Orientation.signs 32 0x42b992b6b29692b4b963b943b462b261b4314231632132402140b2304230b3103210b16232412140423121402130321093644231213042b632b6639463406140)) = box27034_12_gram483_run0 := by decide +kernel

private theorem box27034_12_gram483_run : box27034_12_gram482_left.bind (run row27034Orientation.signs 32 0x42b992b6b29692b4b963b943b462b261b4314231632132402140b2304230b3103210b16232412140423121402130321093644231213042b632b6639463406140) = box27034_12_gram483_run0 :=
  box27034_12_gram483_run0_eq

def box27034_12_gram483 : Tree 12 := .close 32 0x42b992b6b29692b4b963b943b462b261b4314231632132402140b2304230b3103210b16232412140423121402130321093644231213042b632b6639463406140
private theorem box27034_12_gram483_checked : box27034_12_gram483.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram482_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram483_run (by decide +kernel)

private def box27034_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram482_right.bind (run row27034Orientation.signs 10 0x423132402130421032103241213042b632b663b4))).map Grid.toRows)
private def box27034_12_gram484_run0 : Option (Grid 12) := box27034_12_gram484_run0Rows.map Grid.ofRows
private theorem box27034_12_gram484_run0_eq : (box27034_12_gram482_right.bind (run row27034Orientation.signs 10 0x423132402130421032103241213042b632b663b4)) = box27034_12_gram484_run0 := by decide +kernel

private theorem box27034_12_gram484_run : box27034_12_gram482_right.bind (run row27034Orientation.signs 10 0x423132402130421032103241213042b632b663b4) = box27034_12_gram484_run0 :=
  box27034_12_gram484_run0_eq

def box27034_12_gram484 : Tree 12 := .close 10 0x423132402130421032103241213042b632b663b4
private theorem box27034_12_gram484_checked : box27034_12_gram484.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram482_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram484_run (by decide +kernel)

def box27034_12_gram482 : Tree 12 := .split 10 0xb310321021b0b480b180b21080b3b143b260b310 4 6 (-163089952817595) box27034_12_gram483 box27034_12_gram484
private theorem box27034_12_gram482_checked : box27034_12_gram482.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram481_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram482_run box27034_12_gram482_left_eq box27034_12_gram482_right_eq box27034_12_gram483_checked box27034_12_gram484_checked

private def box27034_12_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram481_right.bind (run row27034Orientation.signs 3 0x10b3b062b210))).map Grid.toRows)
private def box27034_12_gram485_run0 : Option (Grid 12) := box27034_12_gram485_run0Rows.map Grid.ofRows
private theorem box27034_12_gram485_run0_eq : (box27034_12_gram481_right.bind (run row27034Orientation.signs 3 0x10b3b062b210)) = box27034_12_gram485_run0 := by decide +kernel

private theorem box27034_12_gram485_run : box27034_12_gram481_right.bind (run row27034Orientation.signs 3 0x10b3b062b210) = box27034_12_gram485_run0 :=
  box27034_12_gram485_run0_eq

def box27034_12_gram485 : Tree 12 := .close 3 0x10b3b062b210
private theorem box27034_12_gram485_checked : box27034_12_gram485.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram481_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram485_run (by decide +kernel)

def box27034_12_gram481 : Tree 12 := .split 9 0xb18080b3b143b310b18080b384b0b430b310 0 6 (163089952817594) box27034_12_gram482 box27034_12_gram485
private theorem box27034_12_gram481_checked : box27034_12_gram481.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram451_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram481_run box27034_12_gram481_left_eq box27034_12_gram481_right_eq box27034_12_gram482_checked box27034_12_gram485_checked

def box27034_12_gram451 : Tree 12 := .split 1 0x6394 0 11 (161912834265273) box27034_12_gram452 box27034_12_gram481
private theorem box27034_12_gram451_checked : box27034_12_gram451.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram450_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram451_run box27034_12_gram451_left_eq box27034_12_gram451_right_eq box27034_12_gram452_checked box27034_12_gram481_checked

private theorem box27034_12_gram486_run : box27034_12_gram450_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram450_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram450_right

private def box27034_12_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram450_right 0 0 0 11 (161912834265273) false).map Grid.toRows)
private def box27034_12_gram486_left : Option (Grid 12) := box27034_12_gram486_leftRows.map Grid.ofRows
private theorem box27034_12_gram486_left_eq : splitChild? row27034Orientation.signs box27034_12_gram450_right 0 0 0 11 (161912834265273) false = box27034_12_gram486_left := by decide +kernel

private def box27034_12_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram450_right 0 0 0 11 (161912834265273) true).map Grid.toRows)
private def box27034_12_gram486_right : Option (Grid 12) := box27034_12_gram486_rightRows.map Grid.ofRows
private theorem box27034_12_gram486_right_eq : splitChild? row27034Orientation.signs box27034_12_gram450_right 0 0 0 11 (161912834265273) true = box27034_12_gram486_right := by decide +kernel

private def box27034_12_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram486_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_12_gram487_run0 : Option (Grid 12) := box27034_12_gram487_run0Rows.map Grid.ofRows
private theorem box27034_12_gram487_run0_eq : (box27034_12_gram486_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_12_gram487_run0 := by decide +kernel

private theorem box27034_12_gram487_run : box27034_12_gram486_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_12_gram487_run0 :=
  box27034_12_gram487_run0_eq

private def box27034_12_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram487_run0 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram487_left : Option (Grid 12) := box27034_12_gram487_leftRows.map Grid.ofRows
private theorem box27034_12_gram487_left_eq : splitChild? row27034Orientation.signs box27034_12_gram487_run0 0 0 0 6 (163089952817594) false = box27034_12_gram487_left := by decide +kernel

private def box27034_12_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram487_run0 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram487_right : Option (Grid 12) := box27034_12_gram487_rightRows.map Grid.ofRows
private theorem box27034_12_gram487_right_eq : splitChild? row27034Orientation.signs box27034_12_gram487_run0 0 0 0 6 (163089952817594) true = box27034_12_gram487_right := by decide +kernel

private def box27034_12_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram487_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_12_gram488_run0 : Option (Grid 12) := box27034_12_gram488_run0Rows.map Grid.ofRows
private theorem box27034_12_gram488_run0_eq : (box27034_12_gram487_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_12_gram488_run0 := by decide +kernel

private theorem box27034_12_gram488_run : box27034_12_gram487_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_12_gram488_run0 :=
  box27034_12_gram488_run0_eq

private def box27034_12_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram488_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram488_left : Option (Grid 12) := box27034_12_gram488_leftRows.map Grid.ofRows
private theorem box27034_12_gram488_left_eq : splitChild? row27034Orientation.signs box27034_12_gram488_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram488_left := by decide +kernel

private def box27034_12_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram488_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram488_right : Option (Grid 12) := box27034_12_gram488_rightRows.map Grid.ofRows
private theorem box27034_12_gram488_right_eq : splitChild? row27034Orientation.signs box27034_12_gram488_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram488_right := by decide +kernel

private theorem box27034_12_gram489_run : box27034_12_gram488_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram488_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram488_left

private def box27034_12_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram488_left 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram489_left : Option (Grid 12) := box27034_12_gram489_leftRows.map Grid.ofRows
private theorem box27034_12_gram489_left_eq : splitChild? row27034Orientation.signs box27034_12_gram488_left 0 0 0 11 (138573976433589) false = box27034_12_gram489_left := by decide +kernel

private def box27034_12_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram488_left 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram489_right : Option (Grid 12) := box27034_12_gram489_rightRows.map Grid.ofRows
private theorem box27034_12_gram489_right_eq : splitChild? row27034Orientation.signs box27034_12_gram488_left 0 0 0 11 (138573976433589) true = box27034_12_gram489_right := by decide +kernel

private def box27034_12_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram489_left.bind (run row27034Orientation.signs 10 0x6042423121b0b1404210321042b621b0b460b260))).map Grid.toRows)
private def box27034_12_gram490_run0 : Option (Grid 12) := box27034_12_gram490_run0Rows.map Grid.ofRows
private theorem box27034_12_gram490_run0_eq : (box27034_12_gram489_left.bind (run row27034Orientation.signs 10 0x6042423121b0b1404210321042b621b0b460b260)) = box27034_12_gram490_run0 := by decide +kernel

private theorem box27034_12_gram490_run : box27034_12_gram489_left.bind (run row27034Orientation.signs 10 0x6042423121b0b1404210321042b621b0b460b260) = box27034_12_gram490_run0 :=
  box27034_12_gram490_run0_eq

def box27034_12_gram490 : Tree 12 := .close 10 0x6042423121b0b1404210321042b621b0b460b260
private theorem box27034_12_gram490_checked : box27034_12_gram490.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram489_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram490_run (by decide +kernel)

private def box27034_12_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram489_right.bind (run row27034Orientation.signs 12 0x6042423121b0b2104210321042b6b14321b0b460b130b120))).map Grid.toRows)
private def box27034_12_gram491_run0 : Option (Grid 12) := box27034_12_gram491_run0Rows.map Grid.ofRows
private theorem box27034_12_gram491_run0_eq : (box27034_12_gram489_right.bind (run row27034Orientation.signs 12 0x6042423121b0b2104210321042b6b14321b0b460b130b120)) = box27034_12_gram491_run0 := by decide +kernel

private theorem box27034_12_gram491_run : box27034_12_gram489_right.bind (run row27034Orientation.signs 12 0x6042423121b0b2104210321042b6b14321b0b460b130b120) = box27034_12_gram491_run0 :=
  box27034_12_gram491_run0_eq

def box27034_12_gram491 : Tree 12 := .close 12 0x6042423121b0b2104210321042b6b14321b0b460b130b120
private theorem box27034_12_gram491_checked : box27034_12_gram491.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram489_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram491_run (by decide +kernel)

def box27034_12_gram489 : Tree 12 := .split 0 0x0 0 11 (138573976433589) box27034_12_gram490 box27034_12_gram491
private theorem box27034_12_gram489_checked : box27034_12_gram489.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram488_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram489_run box27034_12_gram489_left_eq box27034_12_gram489_right_eq box27034_12_gram490_checked box27034_12_gram491_checked

private def box27034_12_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram488_right.bind (run row27034Orientation.signs 12 0x6042423121b0b2104210321021b0b140b21042b6b143b460))).map Grid.toRows)
private def box27034_12_gram492_run0 : Option (Grid 12) := box27034_12_gram492_run0Rows.map Grid.ofRows
private theorem box27034_12_gram492_run0_eq : (box27034_12_gram488_right.bind (run row27034Orientation.signs 12 0x6042423121b0b2104210321021b0b140b21042b6b143b460)) = box27034_12_gram492_run0 := by decide +kernel

private theorem box27034_12_gram492_run : box27034_12_gram488_right.bind (run row27034Orientation.signs 12 0x6042423121b0b2104210321021b0b140b21042b6b143b460) = box27034_12_gram492_run0 :=
  box27034_12_gram492_run0_eq

def box27034_12_gram492 : Tree 12 := .close 12 0x6042423121b0b2104210321021b0b140b21042b6b143b460
private theorem box27034_12_gram492_checked : box27034_12_gram492.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram488_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram492_run (by decide +kernel)

def box27034_12_gram488 : Tree 12 := .split 1 0xb260 4 6 (-72088758595504) box27034_12_gram489 box27034_12_gram492
private theorem box27034_12_gram488_checked : box27034_12_gram488.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram487_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram488_run box27034_12_gram488_left_eq box27034_12_gram488_right_eq box27034_12_gram489_checked box27034_12_gram492_checked

private def box27034_12_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram487_right.bind (run row27034Orientation.signs 7 0x4210321021b0b143b120b2606120))).map Grid.toRows)
private def box27034_12_gram493_run0 : Option (Grid 12) := box27034_12_gram493_run0Rows.map Grid.ofRows
private theorem box27034_12_gram493_run0_eq : (box27034_12_gram487_right.bind (run row27034Orientation.signs 7 0x4210321021b0b143b120b2606120)) = box27034_12_gram493_run0 := by decide +kernel

private theorem box27034_12_gram493_run : box27034_12_gram487_right.bind (run row27034Orientation.signs 7 0x4210321021b0b143b120b2606120) = box27034_12_gram493_run0 :=
  box27034_12_gram493_run0_eq

private def box27034_12_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram493_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram493_left : Option (Grid 12) := box27034_12_gram493_leftRows.map Grid.ofRows
private theorem box27034_12_gram493_left_eq : splitChild? row27034Orientation.signs box27034_12_gram493_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram493_left := by decide +kernel

private def box27034_12_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram493_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram493_right : Option (Grid 12) := box27034_12_gram493_rightRows.map Grid.ofRows
private theorem box27034_12_gram493_right_eq : splitChild? row27034Orientation.signs box27034_12_gram493_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram493_right := by decide +kernel

private theorem box27034_12_gram494_run : box27034_12_gram493_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram493_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram493_left

private def box27034_12_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram493_left 0 0 0 11 (138573976433589) false).map Grid.toRows)
private def box27034_12_gram494_left : Option (Grid 12) := box27034_12_gram494_leftRows.map Grid.ofRows
private theorem box27034_12_gram494_left_eq : splitChild? row27034Orientation.signs box27034_12_gram493_left 0 0 0 11 (138573976433589) false = box27034_12_gram494_left := by decide +kernel

private def box27034_12_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram493_left 0 0 0 11 (138573976433589) true).map Grid.toRows)
private def box27034_12_gram494_right : Option (Grid 12) := box27034_12_gram494_rightRows.map Grid.ofRows
private theorem box27034_12_gram494_right_eq : splitChild? row27034Orientation.signs box27034_12_gram493_left 0 0 0 11 (138573976433589) true = box27034_12_gram494_right := by decide +kernel

private def box27034_12_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram494_left.bind (run row27034Orientation.signs 3 0x61b0b430b130))).map Grid.toRows)
private def box27034_12_gram495_run0 : Option (Grid 12) := box27034_12_gram495_run0Rows.map Grid.ofRows
private theorem box27034_12_gram495_run0_eq : (box27034_12_gram494_left.bind (run row27034Orientation.signs 3 0x61b0b430b130)) = box27034_12_gram495_run0 := by decide +kernel

private theorem box27034_12_gram495_run : box27034_12_gram494_left.bind (run row27034Orientation.signs 3 0x61b0b430b130) = box27034_12_gram495_run0 :=
  box27034_12_gram495_run0_eq

private def box27034_12_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram495_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram495_left : Option (Grid 12) := box27034_12_gram495_leftRows.map Grid.ofRows
private theorem box27034_12_gram495_left_eq : splitChild? row27034Orientation.signs box27034_12_gram495_run0 0 0 0 6 (185840251373117) false = box27034_12_gram495_left := by decide +kernel

private def box27034_12_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram495_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram495_right : Option (Grid 12) := box27034_12_gram495_rightRows.map Grid.ofRows
private theorem box27034_12_gram495_right_eq : splitChild? row27034Orientation.signs box27034_12_gram495_run0 0 0 0 6 (185840251373117) true = box27034_12_gram495_right := by decide +kernel

private def box27034_12_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram495_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310))).map Grid.toRows)
private def box27034_12_gram496_run0 : Option (Grid 12) := box27034_12_gram496_run0Rows.map Grid.ofRows
private theorem box27034_12_gram496_run0_eq : (box27034_12_gram495_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310)) = box27034_12_gram496_run0 := by decide +kernel

private theorem box27034_12_gram496_run : box27034_12_gram495_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310) = box27034_12_gram496_run0 :=
  box27034_12_gram496_run0_eq

def box27034_12_gram496 : Tree 12 := .close 16 0x926492b3b96364b042b032b0b460b260b3109364b064b431b160634061406310
private theorem box27034_12_gram496_checked : box27034_12_gram496.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram495_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram496_run (by decide +kernel)

private def box27034_12_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram495_right.bind (run row27034Orientation.signs 21 0x324032104296324121406420429692b34231b3103210b964936421b0b120b4106310b260b16063406120))).map Grid.toRows)
private def box27034_12_gram497_run0 : Option (Grid 12) := box27034_12_gram497_run0Rows.map Grid.ofRows
private theorem box27034_12_gram497_run0_eq : (box27034_12_gram495_right.bind (run row27034Orientation.signs 21 0x324032104296324121406420429692b34231b3103210b964936421b0b120b4106310b260b16063406120)) = box27034_12_gram497_run0 := by decide +kernel

private theorem box27034_12_gram497_run : box27034_12_gram495_right.bind (run row27034Orientation.signs 21 0x324032104296324121406420429692b34231b3103210b964936421b0b120b4106310b260b16063406120) = box27034_12_gram497_run0 :=
  box27034_12_gram497_run0_eq

def box27034_12_gram497 : Tree 12 := .close 21 0x324032104296324121406420429692b34231b3103210b964936421b0b120b4106310b260b16063406120
private theorem box27034_12_gram497_checked : box27034_12_gram497.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram495_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram497_run (by decide +kernel)

def box27034_12_gram495 : Tree 12 := .split 3 0x61b0b430b130 0 6 (185840251373117) box27034_12_gram496 box27034_12_gram497
private theorem box27034_12_gram495_checked : box27034_12_gram495.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram494_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram495_run box27034_12_gram495_left_eq box27034_12_gram495_right_eq box27034_12_gram496_checked box27034_12_gram497_checked

private def box27034_12_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram494_right.bind (run row27034Orientation.signs 11 0x43213240321042b6423121b0b410b210b430b130b120))).map Grid.toRows)
private def box27034_12_gram498_run0 : Option (Grid 12) := box27034_12_gram498_run0Rows.map Grid.ofRows
private theorem box27034_12_gram498_run0_eq : (box27034_12_gram494_right.bind (run row27034Orientation.signs 11 0x43213240321042b6423121b0b410b210b430b130b120)) = box27034_12_gram498_run0 := by decide +kernel

private theorem box27034_12_gram498_run : box27034_12_gram494_right.bind (run row27034Orientation.signs 11 0x43213240321042b6423121b0b410b210b430b130b120) = box27034_12_gram498_run0 :=
  box27034_12_gram498_run0_eq

def box27034_12_gram498 : Tree 12 := .close 11 0x43213240321042b6423121b0b410b210b430b130b120
private theorem box27034_12_gram498_checked : box27034_12_gram498.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram494_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram498_run (by decide +kernel)

def box27034_12_gram494 : Tree 12 := .split 0 0x0 0 11 (138573976433589) box27034_12_gram495 box27034_12_gram498
private theorem box27034_12_gram494_checked : box27034_12_gram494.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram493_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram494_run box27034_12_gram494_left_eq box27034_12_gram494_right_eq box27034_12_gram495_checked box27034_12_gram498_checked

private def box27034_12_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram493_right.bind (run row27034Orientation.signs 8 0x604242313240421042b621b0b143b460))).map Grid.toRows)
private def box27034_12_gram499_run0 : Option (Grid 12) := box27034_12_gram499_run0Rows.map Grid.ofRows
private theorem box27034_12_gram499_run0_eq : (box27034_12_gram493_right.bind (run row27034Orientation.signs 8 0x604242313240421042b621b0b143b460)) = box27034_12_gram499_run0 := by decide +kernel

private theorem box27034_12_gram499_run : box27034_12_gram493_right.bind (run row27034Orientation.signs 8 0x604242313240421042b621b0b143b460) = box27034_12_gram499_run0 :=
  box27034_12_gram499_run0_eq

def box27034_12_gram499 : Tree 12 := .close 8 0x604242313240421042b621b0b143b460
private theorem box27034_12_gram499_checked : box27034_12_gram499.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram493_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram499_run (by decide +kernel)

def box27034_12_gram493 : Tree 12 := .split 7 0x4210321021b0b143b120b2606120 4 6 (-72088758595504) box27034_12_gram494 box27034_12_gram499
private theorem box27034_12_gram493_checked : box27034_12_gram493.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram487_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram493_run box27034_12_gram493_left_eq box27034_12_gram493_right_eq box27034_12_gram494_checked box27034_12_gram499_checked

def box27034_12_gram487 : Tree 12 := .split 2 0xb430b310 0 6 (163089952817594) box27034_12_gram488 box27034_12_gram493
private theorem box27034_12_gram487_checked : box27034_12_gram487.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram486_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram487_run box27034_12_gram487_left_eq box27034_12_gram487_right_eq box27034_12_gram488_checked box27034_12_gram493_checked

private def box27034_12_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram486_right.bind (run row27034Orientation.signs 12 0x80b3b143b180b31080b3b180b31080b384b0b430b120b310))).map Grid.toRows)
private def box27034_12_gram500_run0 : Option (Grid 12) := box27034_12_gram500_run0Rows.map Grid.ofRows
private theorem box27034_12_gram500_run0_eq : (box27034_12_gram486_right.bind (run row27034Orientation.signs 12 0x80b3b143b180b31080b3b180b31080b384b0b430b120b310)) = box27034_12_gram500_run0 := by decide +kernel

private theorem box27034_12_gram500_run : box27034_12_gram486_right.bind (run row27034Orientation.signs 12 0x80b3b143b180b31080b3b180b31080b384b0b430b120b310) = box27034_12_gram500_run0 :=
  box27034_12_gram500_run0_eq

private def box27034_12_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram500_run0 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram500_left : Option (Grid 12) := box27034_12_gram500_leftRows.map Grid.ofRows
private theorem box27034_12_gram500_left_eq : splitChild? row27034Orientation.signs box27034_12_gram500_run0 0 0 0 6 (163089952817594) false = box27034_12_gram500_left := by decide +kernel

private def box27034_12_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram500_run0 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram500_right : Option (Grid 12) := box27034_12_gram500_rightRows.map Grid.ofRows
private theorem box27034_12_gram500_right_eq : splitChild? row27034Orientation.signs box27034_12_gram500_run0 0 0 0 6 (163089952817594) true = box27034_12_gram500_right := by decide +kernel

private def box27034_12_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram500_left.bind (run row27034Orientation.signs 15 0x10b3b062604242314210321042b6b480218082b680b3b2608640b310b210))).map Grid.toRows)
private def box27034_12_gram501_run0 : Option (Grid 12) := box27034_12_gram501_run0Rows.map Grid.ofRows
private theorem box27034_12_gram501_run0_eq : (box27034_12_gram500_left.bind (run row27034Orientation.signs 15 0x10b3b062604242314210321042b6b480218082b680b3b2608640b310b210)) = box27034_12_gram501_run0 := by decide +kernel

private theorem box27034_12_gram501_run : box27034_12_gram500_left.bind (run row27034Orientation.signs 15 0x10b3b062604242314210321042b6b480218082b680b3b2608640b310b210) = box27034_12_gram501_run0 :=
  box27034_12_gram501_run0_eq

def box27034_12_gram501 : Tree 12 := .close 15 0x10b3b062604242314210321042b6b480218082b680b3b2608640b310b210
private theorem box27034_12_gram501_checked : box27034_12_gram501.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram500_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram501_run (by decide +kernel)

private def box27034_12_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram500_right.bind (run row27034Orientation.signs 3 0x10b3b062b210))).map Grid.toRows)
private def box27034_12_gram502_run0 : Option (Grid 12) := box27034_12_gram502_run0Rows.map Grid.ofRows
private theorem box27034_12_gram502_run0_eq : (box27034_12_gram500_right.bind (run row27034Orientation.signs 3 0x10b3b062b210)) = box27034_12_gram502_run0 := by decide +kernel

private theorem box27034_12_gram502_run : box27034_12_gram500_right.bind (run row27034Orientation.signs 3 0x10b3b062b210) = box27034_12_gram502_run0 :=
  box27034_12_gram502_run0_eq

def box27034_12_gram502 : Tree 12 := .close 3 0x10b3b062b210
private theorem box27034_12_gram502_checked : box27034_12_gram502.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram500_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram502_run (by decide +kernel)

def box27034_12_gram500 : Tree 12 := .split 12 0x80b3b143b180b31080b3b180b31080b384b0b430b120b310 0 6 (163089952817594) box27034_12_gram501 box27034_12_gram502
private theorem box27034_12_gram500_checked : box27034_12_gram500.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram486_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram500_run box27034_12_gram500_left_eq box27034_12_gram500_right_eq box27034_12_gram501_checked box27034_12_gram502_checked

def box27034_12_gram486 : Tree 12 := .split 0 0x0 0 11 (161912834265273) box27034_12_gram487 box27034_12_gram500
private theorem box27034_12_gram486_checked : box27034_12_gram486.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram450_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram486_run box27034_12_gram486_left_eq box27034_12_gram486_right_eq box27034_12_gram487_checked box27034_12_gram500_checked

def box27034_12_gram450 : Tree 12 := .split 1 0x6120 4 6 (-117589355706549) box27034_12_gram451 box27034_12_gram486
theorem box27034_12_gram450_checked : box27034_12_gram450.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram450_run box27034_12_gram450_left_eq box27034_12_gram450_right_eq box27034_12_gram451_checked box27034_12_gram486_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
