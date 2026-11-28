module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12266_7_start : Option (Grid 12) := box12266_7_startRows.map Grid.ofRows
private theorem box12266_7_start_eq : (some (angleStart row12266Pattern row12266Cuts (206373934487043, 206743370393976))) = box12266_7_start := by decide +kernel

private def box12266_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_start.bind (run row12266Orientation.signs 8 0x213032102130321021303210a7b22130))).map Grid.toRows)
private def box12266_7_gram0_run0 : Option (Grid 12) := box12266_7_gram0_run0Rows.map Grid.ofRows
private theorem box12266_7_gram0_run0_eq : (box12266_7_start.bind (run row12266Orientation.signs 8 0x213032102130321021303210a7b22130)) = box12266_7_gram0_run0 := by decide +kernel

private theorem box12266_7_gram0_run : box12266_7_start.bind (run row12266Orientation.signs 8 0x213032102130321021303210a7b22130) = box12266_7_gram0_run0 :=
  box12266_7_gram0_run0_eq

private def box12266_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram0_run0 0 0 3 4 (113944985933378) false).map Grid.toRows)
private def box12266_7_gram0_left : Option (Grid 12) := box12266_7_gram0_leftRows.map Grid.ofRows
private theorem box12266_7_gram0_left_eq : splitChild? row12266Orientation.signs box12266_7_gram0_run0 0 0 3 4 (113944985933378) false = box12266_7_gram0_left := by decide +kernel

private def box12266_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram0_run0 0 0 3 4 (113944985933378) true).map Grid.toRows)
private def box12266_7_gram0_right : Option (Grid 12) := box12266_7_gram0_rightRows.map Grid.ofRows
private theorem box12266_7_gram0_right_eq : splitChild? row12266Orientation.signs box12266_7_gram0_run0 0 0 3 4 (113944985933378) true = box12266_7_gram0_right := by decide +kernel

private theorem box12266_7_gram1_run : box12266_7_gram0_left.bind (run row12266Orientation.signs 0 0x0) = box12266_7_gram0_left :=
  run_from_zero row12266Orientation.signs 0 box12266_7_gram0_left

private def box12266_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram0_left 0 0 3 6 (113944985933378) false).map Grid.toRows)
private def box12266_7_gram1_left : Option (Grid 12) := box12266_7_gram1_leftRows.map Grid.ofRows
private theorem box12266_7_gram1_left_eq : splitChild? row12266Orientation.signs box12266_7_gram0_left 0 0 3 6 (113944985933378) false = box12266_7_gram1_left := by decide +kernel

private def box12266_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram0_left 0 0 3 6 (113944985933378) true).map Grid.toRows)
private def box12266_7_gram1_right : Option (Grid 12) := box12266_7_gram1_rightRows.map Grid.ofRows
private theorem box12266_7_gram1_right_eq : splitChild? row12266Orientation.signs box12266_7_gram0_left 0 0 3 6 (113944985933378) true = box12266_7_gram1_right := by decide +kernel

private theorem box12266_7_gram2_run : box12266_7_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_7_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_7_gram1_left

private def box12266_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram1_left 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box12266_7_gram2_left : Option (Grid 12) := box12266_7_gram2_leftRows.map Grid.ofRows
private theorem box12266_7_gram2_left_eq : splitChild? row12266Orientation.signs box12266_7_gram1_left 0 0 4 6 (-113944985933378) false = box12266_7_gram2_left := by decide +kernel

private def box12266_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram1_left 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box12266_7_gram2_right : Option (Grid 12) := box12266_7_gram2_rightRows.map Grid.ofRows
private theorem box12266_7_gram2_right_eq : splitChild? row12266Orientation.signs box12266_7_gram1_left 0 0 4 6 (-113944985933378) true = box12266_7_gram2_right := by decide +kernel

private theorem box12266_7_gram3_run : box12266_7_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_7_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_7_gram2_left

private def box12266_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram2_left 0 0 3 4 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram3_left : Option (Grid 12) := box12266_7_gram3_leftRows.map Grid.ofRows
private theorem box12266_7_gram3_left_eq : splitChild? row12266Orientation.signs box12266_7_gram2_left 0 0 3 4 (67545793703079) false = box12266_7_gram3_left := by decide +kernel

private def box12266_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram2_left 0 0 3 4 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram3_right : Option (Grid 12) := box12266_7_gram3_rightRows.map Grid.ofRows
private theorem box12266_7_gram3_right_eq : splitChild? row12266Orientation.signs box12266_7_gram2_left 0 0 3 4 (67545793703079) true = box12266_7_gram3_right := by decide +kernel

private def box12266_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_7_gram4_run0 : Option (Grid 12) := box12266_7_gram4_run0Rows.map Grid.ofRows
private theorem box12266_7_gram4_run0_eq : (box12266_7_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_7_gram4_run0 := by decide +kernel

private theorem box12266_7_gram4_run : box12266_7_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_7_gram4_run0 :=
  box12266_7_gram4_run0_eq

private def box12266_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram4_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram4_left : Option (Grid 12) := box12266_7_gram4_leftRows.map Grid.ofRows
private theorem box12266_7_gram4_left_eq : splitChild? row12266Orientation.signs box12266_7_gram4_run0 0 0 3 6 (67545793703079) false = box12266_7_gram4_left := by decide +kernel

private def box12266_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram4_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram4_right : Option (Grid 12) := box12266_7_gram4_rightRows.map Grid.ofRows
private theorem box12266_7_gram4_right_eq : splitChild? row12266Orientation.signs box12266_7_gram4_run0 0 0 3 6 (67545793703079) true = box12266_7_gram4_right := by decide +kernel

private def box12266_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram4_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_7_gram5_run0 : Option (Grid 12) := box12266_7_gram5_run0Rows.map Grid.ofRows
private theorem box12266_7_gram5_run0_eq : (box12266_7_gram4_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_7_gram5_run0 := by decide +kernel

private theorem box12266_7_gram5_run : box12266_7_gram4_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_7_gram5_run0 :=
  box12266_7_gram5_run0_eq

private def box12266_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram5_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12266_7_gram5_left : Option (Grid 12) := box12266_7_gram5_leftRows.map Grid.ofRows
private theorem box12266_7_gram5_left_eq : splitChild? row12266Orientation.signs box12266_7_gram5_run0 0 0 4 6 (-160344178163677) false = box12266_7_gram5_left := by decide +kernel

private def box12266_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram5_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12266_7_gram5_right : Option (Grid 12) := box12266_7_gram5_rightRows.map Grid.ofRows
private theorem box12266_7_gram5_right_eq : splitChild? row12266Orientation.signs box12266_7_gram5_run0 0 0 4 6 (-160344178163677) true = box12266_7_gram5_right := by decide +kernel

private def box12266_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964))).map Grid.toRows)
private def box12266_7_gram6_run0 : Option (Grid 12) := box12266_7_gram6_run0Rows.map Grid.ofRows
private theorem box12266_7_gram6_run0_eq : (box12266_7_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964)) = box12266_7_gram6_run0 := by decide +kernel

private theorem box12266_7_gram6_run : box12266_7_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964) = box12266_7_gram6_run0 :=
  box12266_7_gram6_run0_eq

private def box12266_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram6_run0 0 0 3 4 (44346197587929) false).map Grid.toRows)
private def box12266_7_gram6_left : Option (Grid 12) := box12266_7_gram6_leftRows.map Grid.ofRows
private theorem box12266_7_gram6_left_eq : splitChild? row12266Orientation.signs box12266_7_gram6_run0 0 0 3 4 (44346197587929) false = box12266_7_gram6_left := by decide +kernel

private def box12266_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram6_run0 0 0 3 4 (44346197587929) true).map Grid.toRows)
private def box12266_7_gram6_right : Option (Grid 12) := box12266_7_gram6_rightRows.map Grid.ofRows
private theorem box12266_7_gram6_right_eq : splitChild? row12266Orientation.signs box12266_7_gram6_run0 0 0 3 4 (44346197587929) true = box12266_7_gram6_right := by decide +kernel

private def box12266_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394))).map Grid.toRows)
private def box12266_7_gram7_run0 : Option (Grid 12) := box12266_7_gram7_run0Rows.map Grid.ofRows
private theorem box12266_7_gram7_run0_eq : (box12266_7_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394)) = box12266_7_gram7_run0 := by decide +kernel

private theorem box12266_7_gram7_run : box12266_7_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394) = box12266_7_gram7_run0 :=
  box12266_7_gram7_run0_eq

def box12266_7_gram7 : Tree 12 := .close 4 0x43a6a37663a4a394
private theorem box12266_7_gram7_checked : box12266_7_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram7_run (by decide +kernel)

private def box12266_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_7_gram8_run0 : Option (Grid 12) := box12266_7_gram8_run0Rows.map Grid.ofRows
private theorem box12266_7_gram8_run0_eq : (box12266_7_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031)) = box12266_7_gram8_run0 := by decide +kernel

private theorem box12266_7_gram8_run : box12266_7_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031) = box12266_7_gram8_run0 :=
  box12266_7_gram8_run0_eq

def box12266_7_gram8 : Tree 12 := .close 8 0x704374a6a796a9747430706360434031
private theorem box12266_7_gram8_checked : box12266_7_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram8_run (by decide +kernel)

def box12266_7_gram6 : Tree 12 := .split 3 0x74a6a796a964 3 4 (44346197587929) box12266_7_gram7 box12266_7_gram8
private theorem box12266_7_gram6_checked : box12266_7_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram6_run box12266_7_gram6_left_eq box12266_7_gram6_right_eq box12266_7_gram7_checked box12266_7_gram8_checked

private def box12266_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram5_right.bind (run row12266Orientation.signs 14 0x307470437430431074a6a794407374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_7_gram9_run0 : Option (Grid 12) := box12266_7_gram9_run0Rows.map Grid.ofRows
private theorem box12266_7_gram9_run0_eq : (box12266_7_gram5_right.bind (run row12266Orientation.signs 14 0x307470437430431074a6a794407374a6a794743074a6a96470636043)) = box12266_7_gram9_run0 := by decide +kernel

private theorem box12266_7_gram9_run : box12266_7_gram5_right.bind (run row12266Orientation.signs 14 0x307470437430431074a6a794407374a6a794743074a6a96470636043) = box12266_7_gram9_run0 :=
  box12266_7_gram9_run0_eq

def box12266_7_gram9 : Tree 12 := .close 14 0x307470437430431074a6a794407374a6a794743074a6a96470636043
private theorem box12266_7_gram9_checked : box12266_7_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram9_run (by decide +kernel)

def box12266_7_gram5 : Tree 12 := .split 1 0xa376 4 6 (-160344178163677) box12266_7_gram6 box12266_7_gram9
private theorem box12266_7_gram5_checked : box12266_7_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram5_run box12266_7_gram5_left_eq box12266_7_gram5_right_eq box12266_7_gram6_checked box12266_7_gram9_checked

private def box12266_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram4_right.bind (run row12266Orientation.signs 2 0xa3769376))).map Grid.toRows)
private def box12266_7_gram10_run0 : Option (Grid 12) := box12266_7_gram10_run0Rows.map Grid.ofRows
private theorem box12266_7_gram10_run0_eq : (box12266_7_gram4_right.bind (run row12266Orientation.signs 2 0xa3769376)) = box12266_7_gram10_run0 := by decide +kernel

private theorem box12266_7_gram10_run : box12266_7_gram4_right.bind (run row12266Orientation.signs 2 0xa3769376) = box12266_7_gram10_run0 :=
  box12266_7_gram10_run0_eq

private def box12266_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram10_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12266_7_gram10_left : Option (Grid 12) := box12266_7_gram10_leftRows.map Grid.ofRows
private theorem box12266_7_gram10_left_eq : splitChild? row12266Orientation.signs box12266_7_gram10_run0 0 0 4 6 (-160344178163677) false = box12266_7_gram10_left := by decide +kernel

private def box12266_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram10_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12266_7_gram10_right : Option (Grid 12) := box12266_7_gram10_rightRows.map Grid.ofRows
private theorem box12266_7_gram10_right_eq : splitChild? row12266Orientation.signs box12266_7_gram10_run0 0 0 4 6 (-160344178163677) true = box12266_7_gram10_right := by decide +kernel

private def box12266_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram10_left.bind (run row12266Orientation.signs 32 0xa3423240423043a64296a37663a432a464a34031a72143a6a376427663a47263a342a142a72121303210427632a47263a14221303210427672632130321021303210213032a4a39493a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_7_gram11_run0 : Option (Grid 12) := box12266_7_gram11_run0Rows.map Grid.ofRows
private theorem box12266_7_gram11_run0_eq : (box12266_7_gram10_left.bind (run row12266Orientation.signs 32 0xa3423240423043a64296a37663a432a464a34031a72143a6a376427663a47263a342a142a72121303210427632a47263a14221303210427672632130321021303210213032a4a39493a64296a37674a692a642a6a796a964)) = box12266_7_gram11_run0 := by decide +kernel

private def box12266_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram11_run0.bind (run row12266Orientation.signs 12 0xa3423240423043a64296a37663a432a464a34031a72143a6))).map Grid.toRows)
private def box12266_7_gram11_run32 : Option (Grid 12) := box12266_7_gram11_run32Rows.map Grid.ofRows
private theorem box12266_7_gram11_run32_eq : (box12266_7_gram11_run0.bind (run row12266Orientation.signs 12 0xa3423240423043a64296a37663a432a464a34031a72143a6)) = box12266_7_gram11_run32 := by decide +kernel

private theorem box12266_7_gram11_run : box12266_7_gram10_left.bind (run row12266Orientation.signs 44 0xa3423240423043a64296a37663a432a464a34031a72143a6a376427663a47263a342a142a72121303210427632a47263a14221303210427672632130321021303210213032a4a39493a64296a37674a692a642a6a796a964) = box12266_7_gram11_run32 :=
  run_from_eq row12266Orientation.signs 32 12 0xa3423240423043a64296a37663a432a464a34031a72143a6a376427663a47263a342a142a72121303210427632a47263a14221303210427672632130321021303210213032a4a39493a64296a37674a692a642a6a796a964 box12266_7_gram11_run0_eq (box12266_7_gram11_run32_eq)

def box12266_7_gram11 : Tree 12 := .close 44 0xa3423240423043a64296a37663a432a464a34031a72143a6a376427663a47263a342a142a72121303210427632a47263a14221303210427672632130321021303210213032a4a39493a64296a37674a692a642a6a796a964
private theorem box12266_7_gram11_checked : box12266_7_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram11_run (by decide +kernel)

private def box12266_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram10_right.bind (run row12266Orientation.signs 10 0x63a4a36443a6a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_7_gram12_run0 : Option (Grid 12) := box12266_7_gram12_run0Rows.map Grid.ofRows
private theorem box12266_7_gram12_run0_eq : (box12266_7_gram10_right.bind (run row12266Orientation.signs 10 0x63a4a36443a6a376a794a39474a693a6a394a964)) = box12266_7_gram12_run0 := by decide +kernel

private theorem box12266_7_gram12_run : box12266_7_gram10_right.bind (run row12266Orientation.signs 10 0x63a4a36443a6a376a794a39474a693a6a394a964) = box12266_7_gram12_run0 :=
  box12266_7_gram12_run0_eq

def box12266_7_gram12 : Tree 12 := .close 10 0x63a4a36443a6a376a794a39474a693a6a394a964
private theorem box12266_7_gram12_checked : box12266_7_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram12_run (by decide +kernel)

def box12266_7_gram10 : Tree 12 := .split 2 0xa3769376 4 6 (-160344178163677) box12266_7_gram11 box12266_7_gram12
private theorem box12266_7_gram10_checked : box12266_7_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram10_run box12266_7_gram10_left_eq box12266_7_gram10_right_eq box12266_7_gram11_checked box12266_7_gram12_checked

def box12266_7_gram4 : Tree 12 := .split 2 0x74314031 3 6 (67545793703079) box12266_7_gram5 box12266_7_gram10
private theorem box12266_7_gram4_checked : box12266_7_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram4_run box12266_7_gram4_left_eq box12266_7_gram4_right_eq box12266_7_gram5_checked box12266_7_gram10_checked

private def box12266_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_7_gram13_run0 : Option (Grid 12) := box12266_7_gram13_run0Rows.map Grid.ofRows
private theorem box12266_7_gram13_run0_eq : (box12266_7_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_7_gram13_run0 := by decide +kernel

private theorem box12266_7_gram13_run : box12266_7_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_7_gram13_run0 :=
  box12266_7_gram13_run0_eq

private def box12266_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram13_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram13_left : Option (Grid 12) := box12266_7_gram13_leftRows.map Grid.ofRows
private theorem box12266_7_gram13_left_eq : splitChild? row12266Orientation.signs box12266_7_gram13_run0 0 0 3 6 (67545793703079) false = box12266_7_gram13_left := by decide +kernel

private def box12266_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram13_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram13_right : Option (Grid 12) := box12266_7_gram13_rightRows.map Grid.ofRows
private theorem box12266_7_gram13_right_eq : splitChild? row12266Orientation.signs box12266_7_gram13_run0 0 0 3 6 (67545793703079) true = box12266_7_gram13_right := by decide +kernel

private theorem box12266_7_gram14_run : box12266_7_gram13_left.bind (run row12266Orientation.signs 0 0x0) = box12266_7_gram13_left :=
  run_from_zero row12266Orientation.signs 0 box12266_7_gram13_left

private def box12266_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram13_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12266_7_gram14_left : Option (Grid 12) := box12266_7_gram14_leftRows.map Grid.ofRows
private theorem box12266_7_gram14_left_eq : splitChild? row12266Orientation.signs box12266_7_gram13_left 0 0 4 6 (-160344178163677) false = box12266_7_gram14_left := by decide +kernel

private def box12266_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram13_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12266_7_gram14_right : Option (Grid 12) := box12266_7_gram14_rightRows.map Grid.ofRows
private theorem box12266_7_gram14_right_eq : splitChild? row12266Orientation.signs box12266_7_gram13_left 0 0 4 6 (-160344178163677) true = box12266_7_gram14_right := by decide +kernel

private def box12266_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram14_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_7_gram15_run0 : Option (Grid 12) := box12266_7_gram15_run0Rows.map Grid.ofRows
private theorem box12266_7_gram15_run0_eq : (box12266_7_gram14_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964)) = box12266_7_gram15_run0 := by decide +kernel

private theorem box12266_7_gram15_run : box12266_7_gram14_left.bind (run row12266Orientation.signs 8 0x21303240429674a692a642a6a796a964) = box12266_7_gram15_run0 :=
  box12266_7_gram15_run0_eq

private def box12266_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram15_run0 0 0 3 4 (90745389818228) false).map Grid.toRows)
private def box12266_7_gram15_left : Option (Grid 12) := box12266_7_gram15_leftRows.map Grid.ofRows
private theorem box12266_7_gram15_left_eq : splitChild? row12266Orientation.signs box12266_7_gram15_run0 0 0 3 4 (90745389818228) false = box12266_7_gram15_left := by decide +kernel

private def box12266_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram15_run0 0 0 3 4 (90745389818228) true).map Grid.toRows)
private def box12266_7_gram15_right : Option (Grid 12) := box12266_7_gram15_rightRows.map Grid.ofRows
private theorem box12266_7_gram15_right_eq : splitChild? row12266Orientation.signs box12266_7_gram15_run0 0 0 3 4 (90745389818228) true = box12266_7_gram15_right := by decide +kernel

private def box12266_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram15_left.bind (run row12266Orientation.signs 18 0x207372437043324074a6a742423121307263426332407430426370636043423140313240))).map Grid.toRows)
private def box12266_7_gram16_run0 : Option (Grid 12) := box12266_7_gram16_run0Rows.map Grid.ofRows
private theorem box12266_7_gram16_run0_eq : (box12266_7_gram15_left.bind (run row12266Orientation.signs 18 0x207372437043324074a6a742423121307263426332407430426370636043423140313240)) = box12266_7_gram16_run0 := by decide +kernel

private theorem box12266_7_gram16_run : box12266_7_gram15_left.bind (run row12266Orientation.signs 18 0x207372437043324074a6a742423121307263426332407430426370636043423140313240) = box12266_7_gram16_run0 :=
  box12266_7_gram16_run0_eq

def box12266_7_gram16 : Tree 12 := .close 18 0x207372437043324074a6a742423121307263426332407430426370636043423140313240
private theorem box12266_7_gram16_checked : box12266_7_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram16_run (by decide +kernel)

private def box12266_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram15_right.bind (run row12266Orientation.signs 32 0x907470439062431074a692747263603242314031a7213240a14074302130431074a672634263706321436043a042603242314031a72132402130431072634263423140313240a1404310a04242314031))).map Grid.toRows)
private def box12266_7_gram17_run0 : Option (Grid 12) := box12266_7_gram17_run0Rows.map Grid.ofRows
private theorem box12266_7_gram17_run0_eq : (box12266_7_gram15_right.bind (run row12266Orientation.signs 32 0x907470439062431074a692747263603242314031a7213240a14074302130431074a672634263706321436043a042603242314031a72132402130431072634263423140313240a1404310a04242314031)) = box12266_7_gram17_run0 := by decide +kernel

private def box12266_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram17_run0.bind (run row12266Orientation.signs 8 0x907470439062431074a6927472636032))).map Grid.toRows)
private def box12266_7_gram17_run32 : Option (Grid 12) := box12266_7_gram17_run32Rows.map Grid.ofRows
private theorem box12266_7_gram17_run32_eq : (box12266_7_gram17_run0.bind (run row12266Orientation.signs 8 0x907470439062431074a6927472636032)) = box12266_7_gram17_run32 := by decide +kernel

private theorem box12266_7_gram17_run : box12266_7_gram15_right.bind (run row12266Orientation.signs 40 0x907470439062431074a692747263603242314031a7213240a14074302130431074a672634263706321436043a042603242314031a72132402130431072634263423140313240a1404310a04242314031) = box12266_7_gram17_run32 :=
  run_from_eq row12266Orientation.signs 32 8 0x907470439062431074a692747263603242314031a7213240a14074302130431074a672634263706321436043a042603242314031a72132402130431072634263423140313240a1404310a04242314031 box12266_7_gram17_run0_eq (box12266_7_gram17_run32_eq)

def box12266_7_gram17 : Tree 12 := .close 40 0x907470439062431074a692747263603242314031a7213240a14074302130431074a672634263706321436043a042603242314031a72132402130431072634263423140313240a1404310a04242314031
private theorem box12266_7_gram17_checked : box12266_7_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram17_run (by decide +kernel)

def box12266_7_gram15 : Tree 12 := .split 8 0x21303240429674a692a642a6a796a964 3 4 (90745389818228) box12266_7_gram16 box12266_7_gram17
private theorem box12266_7_gram15_checked : box12266_7_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram15_run box12266_7_gram15_left_eq box12266_7_gram15_right_eq box12266_7_gram16_checked box12266_7_gram17_checked

private def box12266_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram14_right.bind (run row12266Orientation.signs 9 0x6073704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_7_gram18_run0 : Option (Grid 12) := box12266_7_gram18_run0Rows.map Grid.ofRows
private theorem box12266_7_gram18_run0_eq : (box12266_7_gram14_right.bind (run row12266Orientation.signs 9 0x6073704374a6a794743074a6a96470636043)) = box12266_7_gram18_run0 := by decide +kernel

private theorem box12266_7_gram18_run : box12266_7_gram14_right.bind (run row12266Orientation.signs 9 0x6073704374a6a794743074a6a96470636043) = box12266_7_gram18_run0 :=
  box12266_7_gram18_run0_eq

def box12266_7_gram18 : Tree 12 := .close 9 0x6073704374a6a794743074a6a96470636043
private theorem box12266_7_gram18_checked : box12266_7_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram18_run (by decide +kernel)

def box12266_7_gram14 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box12266_7_gram15 box12266_7_gram18
private theorem box12266_7_gram14_checked : box12266_7_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram14_run box12266_7_gram14_left_eq box12266_7_gram14_right_eq box12266_7_gram15_checked box12266_7_gram18_checked

private theorem box12266_7_gram19_run : box12266_7_gram13_right.bind (run row12266Orientation.signs 0 0x0) = box12266_7_gram13_right :=
  run_from_zero row12266Orientation.signs 0 box12266_7_gram13_right

private def box12266_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram13_right 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12266_7_gram19_left : Option (Grid 12) := box12266_7_gram19_leftRows.map Grid.ofRows
private theorem box12266_7_gram19_left_eq : splitChild? row12266Orientation.signs box12266_7_gram13_right 0 0 4 6 (-160344178163677) false = box12266_7_gram19_left := by decide +kernel

private def box12266_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram13_right 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12266_7_gram19_right : Option (Grid 12) := box12266_7_gram19_rightRows.map Grid.ofRows
private theorem box12266_7_gram19_right_eq : splitChild? row12266Orientation.signs box12266_7_gram13_right 0 0 4 6 (-160344178163677) true = box12266_7_gram19_right := by decide +kernel

private def box12266_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram19_left.bind (run row12266Orientation.signs 32 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a73242313240213074a693a6a3767263a732423132407263a3424231324021304231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_7_gram20_run0 : Option (Grid 12) := box12266_7_gram20_run0Rows.map Grid.ofRows
private theorem box12266_7_gram20_run0_eq : (box12266_7_gram19_left.bind (run row12266Orientation.signs 32 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a73242313240213074a693a6a3767263a732423132407263a3424231324021304231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964)) = box12266_7_gram20_run0 := by decide +kernel

private def box12266_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram20_run0.bind (run row12266Orientation.signs 19 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a7324231))).map Grid.toRows)
private def box12266_7_gram20_run32 : Option (Grid 12) := box12266_7_gram20_run32Rows.map Grid.ofRows
private theorem box12266_7_gram20_run32_eq : (box12266_7_gram20_run0.bind (run row12266Orientation.signs 19 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a7324231)) = box12266_7_gram20_run32 := by decide +kernel

private theorem box12266_7_gram20_run : box12266_7_gram19_left.bind (run row12266Orientation.signs 51 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a73242313240213074a693a6a3767263a732423132407263a3424231324021304231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964) = box12266_7_gram20_run32 :=
  run_from_eq row12266Orientation.signs 32 19 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a73242313240213074a693a6a3767263a732423132407263a3424231324021304231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964 box12266_7_gram20_run0_eq (box12266_7_gram20_run32_eq)

def box12266_7_gram20 : Tree 12 := .close 51 0x3210327621a472a3a14343a2a342a732a132324021404296a376927492a342a3a342a73242313240213074a693a6a3767263a732423132407263a3424231324021304231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964
private theorem box12266_7_gram20_checked : box12266_7_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram20_run (by decide +kernel)

private def box12266_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964))).map Grid.toRows)
private def box12266_7_gram21_run0 : Option (Grid 12) := box12266_7_gram21_run0Rows.map Grid.ofRows
private theorem box12266_7_gram21_run0_eq : (box12266_7_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964)) = box12266_7_gram21_run0 := by decide +kernel

private theorem box12266_7_gram21_run : box12266_7_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964) = box12266_7_gram21_run0 :=
  box12266_7_gram21_run0_eq

private def box12266_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram21_run0 0 0 3 4 (90745389818228) false).map Grid.toRows)
private def box12266_7_gram21_left : Option (Grid 12) := box12266_7_gram21_leftRows.map Grid.ofRows
private theorem box12266_7_gram21_left_eq : splitChild? row12266Orientation.signs box12266_7_gram21_run0 0 0 3 4 (90745389818228) false = box12266_7_gram21_left := by decide +kernel

private def box12266_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram21_run0 0 0 3 4 (90745389818228) true).map Grid.toRows)
private def box12266_7_gram21_right : Option (Grid 12) := box12266_7_gram21_rightRows.map Grid.ofRows
private theorem box12266_7_gram21_right_eq : splitChild? row12266Orientation.signs box12266_7_gram21_run0 0 0 3 4 (90745389818228) true = box12266_7_gram21_right := by decide +kernel

private def box12266_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram21_left.bind (run row12266Orientation.signs 19 0x74324271724074a6a79472633240743042637063604360323240429692767263324042104031))).map Grid.toRows)
private def box12266_7_gram22_run0 : Option (Grid 12) := box12266_7_gram22_run0Rows.map Grid.ofRows
private theorem box12266_7_gram22_run0_eq : (box12266_7_gram21_left.bind (run row12266Orientation.signs 19 0x74324271724074a6a79472633240743042637063604360323240429692767263324042104031)) = box12266_7_gram22_run0 := by decide +kernel

private theorem box12266_7_gram22_run : box12266_7_gram21_left.bind (run row12266Orientation.signs 19 0x74324271724074a6a79472633240743042637063604360323240429692767263324042104031) = box12266_7_gram22_run0 :=
  box12266_7_gram22_run0_eq

def box12266_7_gram22 : Tree 12 := .close 19 0x74324271724074a6a79472633240743042637063604360323240429692767263324042104031
private theorem box12266_7_gram22_checked : box12266_7_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram22_run (by decide +kernel)

private def box12266_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram21_right.bind (run row12266Orientation.signs 25 0xa2737263a742a34274324231324021307420429692a4426342313240213042969276a3647263324043104210403143104031))).map Grid.toRows)
private def box12266_7_gram23_run0 : Option (Grid 12) := box12266_7_gram23_run0Rows.map Grid.ofRows
private theorem box12266_7_gram23_run0_eq : (box12266_7_gram21_right.bind (run row12266Orientation.signs 25 0xa2737263a742a34274324231324021307420429692a4426342313240213042969276a3647263324043104210403143104031)) = box12266_7_gram23_run0 := by decide +kernel

private theorem box12266_7_gram23_run : box12266_7_gram21_right.bind (run row12266Orientation.signs 25 0xa2737263a742a34274324231324021307420429692a4426342313240213042969276a3647263324043104210403143104031) = box12266_7_gram23_run0 :=
  box12266_7_gram23_run0_eq

def box12266_7_gram23 : Tree 12 := .close 25 0xa2737263a742a34274324231324021307420429692a4426342313240213042969276a3647263324043104210403143104031
private theorem box12266_7_gram23_checked : box12266_7_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram23_run (by decide +kernel)

def box12266_7_gram21 : Tree 12 := .split 3 0x74a64296a964 3 4 (90745389818228) box12266_7_gram22 box12266_7_gram23
private theorem box12266_7_gram21_checked : box12266_7_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram21_run box12266_7_gram21_left_eq box12266_7_gram21_right_eq box12266_7_gram22_checked box12266_7_gram23_checked

def box12266_7_gram19 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box12266_7_gram20 box12266_7_gram21
private theorem box12266_7_gram19_checked : box12266_7_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram19_run box12266_7_gram19_left_eq box12266_7_gram19_right_eq box12266_7_gram20_checked box12266_7_gram21_checked

def box12266_7_gram13 : Tree 12 := .split 1 0x4031 3 6 (67545793703079) box12266_7_gram14 box12266_7_gram19
private theorem box12266_7_gram13_checked : box12266_7_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram13_run box12266_7_gram13_left_eq box12266_7_gram13_right_eq box12266_7_gram14_checked box12266_7_gram19_checked

def box12266_7_gram3 : Tree 12 := .split 0 0x0 3 4 (67545793703079) box12266_7_gram4 box12266_7_gram13
private theorem box12266_7_gram3_checked : box12266_7_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram3_run box12266_7_gram3_left_eq box12266_7_gram3_right_eq box12266_7_gram4_checked box12266_7_gram13_checked

private def box12266_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_7_gram24_run0 : Option (Grid 12) := box12266_7_gram24_run0Rows.map Grid.ofRows
private theorem box12266_7_gram24_run0_eq : (box12266_7_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_7_gram24_run0 := by decide +kernel

private theorem box12266_7_gram24_run : box12266_7_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_7_gram24_run0 :=
  box12266_7_gram24_run0_eq

private def box12266_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram24_run0 0 0 3 4 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram24_left : Option (Grid 12) := box12266_7_gram24_leftRows.map Grid.ofRows
private theorem box12266_7_gram24_left_eq : splitChild? row12266Orientation.signs box12266_7_gram24_run0 0 0 3 4 (67545793703079) false = box12266_7_gram24_left := by decide +kernel

private def box12266_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram24_run0 0 0 3 4 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram24_right : Option (Grid 12) := box12266_7_gram24_rightRows.map Grid.ofRows
private theorem box12266_7_gram24_right_eq : splitChild? row12266Orientation.signs box12266_7_gram24_run0 0 0 3 4 (67545793703079) true = box12266_7_gram24_right := by decide +kernel

private def box12266_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram24_left.bind (run row12266Orientation.signs 7 0xa34161a4a794a194914393417431))).map Grid.toRows)
private def box12266_7_gram25_run0 : Option (Grid 12) := box12266_7_gram25_run0Rows.map Grid.ofRows
private theorem box12266_7_gram25_run0_eq : (box12266_7_gram24_left.bind (run row12266Orientation.signs 7 0xa34161a4a794a194914393417431)) = box12266_7_gram25_run0 := by decide +kernel

private theorem box12266_7_gram25_run : box12266_7_gram24_left.bind (run row12266Orientation.signs 7 0xa34161a4a794a194914393417431) = box12266_7_gram25_run0 :=
  box12266_7_gram25_run0_eq

private def box12266_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram25_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram25_left : Option (Grid 12) := box12266_7_gram25_leftRows.map Grid.ofRows
private theorem box12266_7_gram25_left_eq : splitChild? row12266Orientation.signs box12266_7_gram25_run0 0 0 3 6 (67545793703079) false = box12266_7_gram25_left := by decide +kernel

private def box12266_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram25_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram25_right : Option (Grid 12) := box12266_7_gram25_rightRows.map Grid.ofRows
private theorem box12266_7_gram25_right_eq : splitChild? row12266Orientation.signs box12266_7_gram25_run0 0 0 3 6 (67545793703079) true = box12266_7_gram25_right := by decide +kernel

private def box12266_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram25_left.bind (run row12266Orientation.signs 8 0xa94191a6a19691a4a19491a6a1766173))).map Grid.toRows)
private def box12266_7_gram26_run0 : Option (Grid 12) := box12266_7_gram26_run0Rows.map Grid.ofRows
private theorem box12266_7_gram26_run0_eq : (box12266_7_gram25_left.bind (run row12266Orientation.signs 8 0xa94191a6a19691a4a19491a6a1766173)) = box12266_7_gram26_run0 := by decide +kernel

private theorem box12266_7_gram26_run : box12266_7_gram25_left.bind (run row12266Orientation.signs 8 0xa94191a6a19691a4a19491a6a1766173) = box12266_7_gram26_run0 :=
  box12266_7_gram26_run0_eq

def box12266_7_gram26 : Tree 12 := .close 8 0xa94191a6a19691a4a19491a6a1766173
private theorem box12266_7_gram26_checked : box12266_7_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram26_run (by decide +kernel)

private def box12266_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram25_right.bind (run row12266Orientation.signs 6 0x31949174749693a464a3a376))).map Grid.toRows)
private def box12266_7_gram27_run0 : Option (Grid 12) := box12266_7_gram27_run0Rows.map Grid.ofRows
private theorem box12266_7_gram27_run0_eq : (box12266_7_gram25_right.bind (run row12266Orientation.signs 6 0x31949174749693a464a3a376)) = box12266_7_gram27_run0 := by decide +kernel

private theorem box12266_7_gram27_run : box12266_7_gram25_right.bind (run row12266Orientation.signs 6 0x31949174749693a464a3a376) = box12266_7_gram27_run0 :=
  box12266_7_gram27_run0_eq

def box12266_7_gram27 : Tree 12 := .close 6 0x31949174749693a464a3a376
private theorem box12266_7_gram27_checked : box12266_7_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram27_run (by decide +kernel)

def box12266_7_gram25 : Tree 12 := .split 7 0xa34161a4a794a194914393417431 3 6 (67545793703079) box12266_7_gram26 box12266_7_gram27
private theorem box12266_7_gram25_checked : box12266_7_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram25_run box12266_7_gram25_left_eq box12266_7_gram25_right_eq box12266_7_gram26_checked box12266_7_gram27_checked

private def box12266_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram24_right.bind (run row12266Orientation.signs 4 0x3240421060434031))).map Grid.toRows)
private def box12266_7_gram28_run0 : Option (Grid 12) := box12266_7_gram28_run0Rows.map Grid.ofRows
private theorem box12266_7_gram28_run0_eq : (box12266_7_gram24_right.bind (run row12266Orientation.signs 4 0x3240421060434031)) = box12266_7_gram28_run0 := by decide +kernel

private theorem box12266_7_gram28_run : box12266_7_gram24_right.bind (run row12266Orientation.signs 4 0x3240421060434031) = box12266_7_gram28_run0 :=
  box12266_7_gram28_run0_eq

private def box12266_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram28_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram28_left : Option (Grid 12) := box12266_7_gram28_leftRows.map Grid.ofRows
private theorem box12266_7_gram28_left_eq : splitChild? row12266Orientation.signs box12266_7_gram28_run0 0 0 3 6 (67545793703079) false = box12266_7_gram28_left := by decide +kernel

private def box12266_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram28_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram28_right : Option (Grid 12) := box12266_7_gram28_rightRows.map Grid.ofRows
private theorem box12266_7_gram28_right_eq : splitChild? row12266Orientation.signs box12266_7_gram28_run0 0 0 3 6 (67545793703079) true = box12266_7_gram28_right := by decide +kernel

private def box12266_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram28_left.bind (run row12266Orientation.signs 7 0x6341643163406140617360436032))).map Grid.toRows)
private def box12266_7_gram29_run0 : Option (Grid 12) := box12266_7_gram29_run0Rows.map Grid.ofRows
private theorem box12266_7_gram29_run0_eq : (box12266_7_gram28_left.bind (run row12266Orientation.signs 7 0x6341643163406140617360436032)) = box12266_7_gram29_run0 := by decide +kernel

private theorem box12266_7_gram29_run : box12266_7_gram28_left.bind (run row12266Orientation.signs 7 0x6341643163406140617360436032) = box12266_7_gram29_run0 :=
  box12266_7_gram29_run0_eq

def box12266_7_gram29 : Tree 12 := .close 7 0x6341643163406140617360436032
private theorem box12266_7_gram29_checked : box12266_7_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram29_run (by decide +kernel)

private def box12266_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram28_right.bind (run row12266Orientation.signs 6 0x634064304320426360436430))).map Grid.toRows)
private def box12266_7_gram30_run0 : Option (Grid 12) := box12266_7_gram30_run0Rows.map Grid.ofRows
private theorem box12266_7_gram30_run0_eq : (box12266_7_gram28_right.bind (run row12266Orientation.signs 6 0x634064304320426360436430)) = box12266_7_gram30_run0 := by decide +kernel

private theorem box12266_7_gram30_run : box12266_7_gram28_right.bind (run row12266Orientation.signs 6 0x634064304320426360436430) = box12266_7_gram30_run0 :=
  box12266_7_gram30_run0_eq

def box12266_7_gram30 : Tree 12 := .close 6 0x634064304320426360436430
private theorem box12266_7_gram30_checked : box12266_7_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram30_run (by decide +kernel)

def box12266_7_gram28 : Tree 12 := .split 4 0x3240421060434031 3 6 (67545793703079) box12266_7_gram29 box12266_7_gram30
private theorem box12266_7_gram28_checked : box12266_7_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram28_run box12266_7_gram28_left_eq box12266_7_gram28_right_eq box12266_7_gram29_checked box12266_7_gram30_checked

def box12266_7_gram24 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (67545793703079) box12266_7_gram25 box12266_7_gram28
private theorem box12266_7_gram24_checked : box12266_7_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram24_run box12266_7_gram24_left_eq box12266_7_gram24_right_eq box12266_7_gram25_checked box12266_7_gram28_checked

def box12266_7_gram2 : Tree 12 := .split 0 0x0 4 6 (-113944985933378) box12266_7_gram3 box12266_7_gram24
private theorem box12266_7_gram2_checked : box12266_7_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram2_run box12266_7_gram2_left_eq box12266_7_gram2_right_eq box12266_7_gram3_checked box12266_7_gram24_checked

private def box12266_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram1_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_7_gram31_run0 : Option (Grid 12) := box12266_7_gram31_run0Rows.map Grid.ofRows
private theorem box12266_7_gram31_run0_eq : (box12266_7_gram1_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_7_gram31_run0 := by decide +kernel

private theorem box12266_7_gram31_run : box12266_7_gram1_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_7_gram31_run0 :=
  box12266_7_gram31_run0_eq

private def box12266_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram31_run0 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box12266_7_gram31_left : Option (Grid 12) := box12266_7_gram31_leftRows.map Grid.ofRows
private theorem box12266_7_gram31_left_eq : splitChild? row12266Orientation.signs box12266_7_gram31_run0 0 0 4 6 (-113944985933378) false = box12266_7_gram31_left := by decide +kernel

private def box12266_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram31_run0 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box12266_7_gram31_right : Option (Grid 12) := box12266_7_gram31_rightRows.map Grid.ofRows
private theorem box12266_7_gram31_right_eq : splitChild? row12266Orientation.signs box12266_7_gram31_run0 0 0 4 6 (-113944985933378) true = box12266_7_gram31_right := by decide +kernel

private theorem box12266_7_gram32_run : box12266_7_gram31_left.bind (run row12266Orientation.signs 0 0x0) = box12266_7_gram31_left :=
  run_from_zero row12266Orientation.signs 0 box12266_7_gram31_left

private def box12266_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram31_left 0 0 3 4 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram32_left : Option (Grid 12) := box12266_7_gram32_leftRows.map Grid.ofRows
private theorem box12266_7_gram32_left_eq : splitChild? row12266Orientation.signs box12266_7_gram31_left 0 0 3 4 (67545793703079) false = box12266_7_gram32_left := by decide +kernel

private def box12266_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram31_left 0 0 3 4 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram32_right : Option (Grid 12) := box12266_7_gram32_rightRows.map Grid.ofRows
private theorem box12266_7_gram32_right_eq : splitChild? row12266Orientation.signs box12266_7_gram31_left 0 0 3 4 (67545793703079) true = box12266_7_gram32_right := by decide +kernel

private def box12266_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram32_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_7_gram33_run0 : Option (Grid 12) := box12266_7_gram33_run0Rows.map Grid.ofRows
private theorem box12266_7_gram33_run0_eq : (box12266_7_gram32_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_7_gram33_run0 := by decide +kernel

private theorem box12266_7_gram33_run : box12266_7_gram32_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_7_gram33_run0 :=
  box12266_7_gram33_run0_eq

private def box12266_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram33_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box12266_7_gram33_left : Option (Grid 12) := box12266_7_gram33_leftRows.map Grid.ofRows
private theorem box12266_7_gram33_left_eq : splitChild? row12266Orientation.signs box12266_7_gram33_run0 0 0 3 6 (160344178163677) false = box12266_7_gram33_left := by decide +kernel

private def box12266_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram33_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box12266_7_gram33_right : Option (Grid 12) := box12266_7_gram33_rightRows.map Grid.ofRows
private theorem box12266_7_gram33_right_eq : splitChild? row12266Orientation.signs box12266_7_gram33_run0 0 0 3 6 (160344178163677) true = box12266_7_gram33_right := by decide +kernel

private def box12266_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram33_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_7_gram34_run0 : Option (Grid 12) := box12266_7_gram34_run0Rows.map Grid.ofRows
private theorem box12266_7_gram34_run0_eq : (box12266_7_gram33_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_7_gram34_run0 := by decide +kernel

private theorem box12266_7_gram34_run : box12266_7_gram33_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_7_gram34_run0 :=
  box12266_7_gram34_run0_eq

private def box12266_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram34_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12266_7_gram34_left : Option (Grid 12) := box12266_7_gram34_leftRows.map Grid.ofRows
private theorem box12266_7_gram34_left_eq : splitChild? row12266Orientation.signs box12266_7_gram34_run0 0 0 4 6 (-160344178163677) false = box12266_7_gram34_left := by decide +kernel

private def box12266_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram34_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12266_7_gram34_right : Option (Grid 12) := box12266_7_gram34_rightRows.map Grid.ofRows
private theorem box12266_7_gram34_right_eq : splitChild? row12266Orientation.signs box12266_7_gram34_run0 0 0 4 6 (-160344178163677) true = box12266_7_gram34_right := by decide +kernel

private def box12266_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram34_left.bind (run row12266Orientation.signs 25 0x4271724174214230213032a974a693a64296a37692a3a7937263a943a34293a6a396429692a3a94393a6a376a394a796a964))).map Grid.toRows)
private def box12266_7_gram35_run0 : Option (Grid 12) := box12266_7_gram35_run0Rows.map Grid.ofRows
private theorem box12266_7_gram35_run0_eq : (box12266_7_gram34_left.bind (run row12266Orientation.signs 25 0x4271724174214230213032a974a693a64296a37692a3a7937263a943a34293a6a396429692a3a94393a6a376a394a796a964)) = box12266_7_gram35_run0 := by decide +kernel

private theorem box12266_7_gram35_run : box12266_7_gram34_left.bind (run row12266Orientation.signs 25 0x4271724174214230213032a974a693a64296a37692a3a7937263a943a34293a6a396429692a3a94393a6a376a394a796a964) = box12266_7_gram35_run0 :=
  box12266_7_gram35_run0_eq

def box12266_7_gram35 : Tree 12 := .close 25 0x4271724174214230213032a974a693a64296a37692a3a7937263a943a34293a6a396429692a3a94393a6a376a394a796a964
private theorem box12266_7_gram35_checked : box12266_7_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram35_run (by decide +kernel)

private def box12266_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram34_right.bind (run row12266Orientation.signs 14 0xa37663a4a794a394a96464a343a6a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_7_gram36_run0 : Option (Grid 12) := box12266_7_gram36_run0Rows.map Grid.ofRows
private theorem box12266_7_gram36_run0_eq : (box12266_7_gram34_right.bind (run row12266Orientation.signs 14 0xa37663a4a794a394a96464a343a6a376a794a39474a693a6a394a964)) = box12266_7_gram36_run0 := by decide +kernel

private theorem box12266_7_gram36_run : box12266_7_gram34_right.bind (run row12266Orientation.signs 14 0xa37663a4a794a394a96464a343a6a376a794a39474a693a6a394a964) = box12266_7_gram36_run0 :=
  box12266_7_gram36_run0_eq

def box12266_7_gram36 : Tree 12 := .close 14 0xa37663a4a794a394a96464a343a6a376a794a39474a693a6a394a964
private theorem box12266_7_gram36_checked : box12266_7_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram36_run (by decide +kernel)

def box12266_7_gram34 : Tree 12 := .split 1 0xa376 4 6 (-160344178163677) box12266_7_gram35 box12266_7_gram36
private theorem box12266_7_gram34_checked : box12266_7_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram34_run box12266_7_gram34_left_eq box12266_7_gram34_right_eq box12266_7_gram35_checked box12266_7_gram36_checked

private def box12266_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram33_right.bind (run row12266Orientation.signs 21 0x932121303210219791a4a972a1729172a7329271726121303210a376a394726361302130937632766083))).map Grid.toRows)
private def box12266_7_gram37_run0 : Option (Grid 12) := box12266_7_gram37_run0Rows.map Grid.ofRows
private theorem box12266_7_gram37_run0_eq : (box12266_7_gram33_right.bind (run row12266Orientation.signs 21 0x932121303210219791a4a972a1729172a7329271726121303210a376a394726361302130937632766083)) = box12266_7_gram37_run0 := by decide +kernel

private theorem box12266_7_gram37_run : box12266_7_gram33_right.bind (run row12266Orientation.signs 21 0x932121303210219791a4a972a1729172a7329271726121303210a376a394726361302130937632766083) = box12266_7_gram37_run0 :=
  box12266_7_gram37_run0_eq

def box12266_7_gram37 : Tree 12 := .close 21 0x932121303210219791a4a972a1729172a7329271726121303210a376a394726361302130937632766083
private theorem box12266_7_gram37_checked : box12266_7_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram37_run (by decide +kernel)

def box12266_7_gram33 : Tree 12 := .split 2 0x74314031 3 6 (160344178163677) box12266_7_gram34 box12266_7_gram37
private theorem box12266_7_gram33_checked : box12266_7_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram33_run box12266_7_gram33_left_eq box12266_7_gram33_right_eq box12266_7_gram34_checked box12266_7_gram37_checked

private def box12266_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram32_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_7_gram38_run0 : Option (Grid 12) := box12266_7_gram38_run0Rows.map Grid.ofRows
private theorem box12266_7_gram38_run0_eq : (box12266_7_gram32_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_7_gram38_run0 := by decide +kernel

private theorem box12266_7_gram38_run : box12266_7_gram32_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_7_gram38_run0 :=
  box12266_7_gram38_run0_eq

private def box12266_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram38_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box12266_7_gram38_left : Option (Grid 12) := box12266_7_gram38_leftRows.map Grid.ofRows
private theorem box12266_7_gram38_left_eq : splitChild? row12266Orientation.signs box12266_7_gram38_run0 0 0 3 6 (160344178163677) false = box12266_7_gram38_left := by decide +kernel

private def box12266_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram38_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box12266_7_gram38_right : Option (Grid 12) := box12266_7_gram38_rightRows.map Grid.ofRows
private theorem box12266_7_gram38_right_eq : splitChild? row12266Orientation.signs box12266_7_gram38_run0 0 0 3 6 (160344178163677) true = box12266_7_gram38_right := by decide +kernel

private def box12266_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram38_left.bind (run row12266Orientation.signs 3 0xa37672637063))).map Grid.toRows)
private def box12266_7_gram39_run0 : Option (Grid 12) := box12266_7_gram39_run0Rows.map Grid.ofRows
private theorem box12266_7_gram39_run0_eq : (box12266_7_gram38_left.bind (run row12266Orientation.signs 3 0xa37672637063)) = box12266_7_gram39_run0 := by decide +kernel

private theorem box12266_7_gram39_run : box12266_7_gram38_left.bind (run row12266Orientation.signs 3 0xa37672637063) = box12266_7_gram39_run0 :=
  box12266_7_gram39_run0_eq

private def box12266_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram39_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box12266_7_gram39_left : Option (Grid 12) := box12266_7_gram39_leftRows.map Grid.ofRows
private theorem box12266_7_gram39_left_eq : splitChild? row12266Orientation.signs box12266_7_gram39_run0 0 0 4 6 (-160344178163677) false = box12266_7_gram39_left := by decide +kernel

private def box12266_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram39_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box12266_7_gram39_right : Option (Grid 12) := box12266_7_gram39_rightRows.map Grid.ofRows
private theorem box12266_7_gram39_right_eq : splitChild? row12266Orientation.signs box12266_7_gram39_run0 0 0 4 6 (-160344178163677) true = box12266_7_gram39_right := by decide +kernel

private def box12266_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram39_left.bind (run row12266Orientation.signs 32 0x972121303210219797a6327672949274917442a374a2a372a342a932a7327432427172403240213074a693a6a3767094726342639062a342a7327432603232404296427692a372639143324093a64296a37674a692a642a6a796a396a964))).map Grid.toRows)
private def box12266_7_gram40_run0 : Option (Grid 12) := box12266_7_gram40_run0Rows.map Grid.ofRows
private theorem box12266_7_gram40_run0_eq : (box12266_7_gram39_left.bind (run row12266Orientation.signs 32 0x972121303210219797a6327672949274917442a374a2a372a342a932a7327432427172403240213074a693a6a3767094726342639062a342a7327432603232404296427692a372639143324093a64296a37674a692a642a6a796a396a964)) = box12266_7_gram40_run0 := by decide +kernel

private def box12266_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram40_run0.bind (run row12266Orientation.signs 15 0x972121303210219797a6327672949274917442a374a2a372a342a932a732))).map Grid.toRows)
private def box12266_7_gram40_run32 : Option (Grid 12) := box12266_7_gram40_run32Rows.map Grid.ofRows
private theorem box12266_7_gram40_run32_eq : (box12266_7_gram40_run0.bind (run row12266Orientation.signs 15 0x972121303210219797a6327672949274917442a374a2a372a342a932a732)) = box12266_7_gram40_run32 := by decide +kernel

private theorem box12266_7_gram40_run : box12266_7_gram39_left.bind (run row12266Orientation.signs 47 0x972121303210219797a6327672949274917442a374a2a372a342a932a7327432427172403240213074a693a6a3767094726342639062a342a7327432603232404296427692a372639143324093a64296a37674a692a642a6a796a396a964) = box12266_7_gram40_run32 :=
  run_from_eq row12266Orientation.signs 32 15 0x972121303210219797a6327672949274917442a374a2a372a342a932a7327432427172403240213074a693a6a3767094726342639062a342a7327432603232404296427692a372639143324093a64296a37674a692a642a6a796a396a964 box12266_7_gram40_run0_eq (box12266_7_gram40_run32_eq)

def box12266_7_gram40 : Tree 12 := .close 47 0x972121303210219797a6327672949274917442a374a2a372a342a932a7327432427172403240213074a693a6a3767094726342639062a342a7327432603232404296427692a372639143324093a64296a37674a692a642a6a796a396a964
private theorem box12266_7_gram40_checked : box12266_7_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram40_run (by decide +kernel)

private def box12266_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram39_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964))).map Grid.toRows)
private def box12266_7_gram41_run0 : Option (Grid 12) := box12266_7_gram41_run0Rows.map Grid.ofRows
private theorem box12266_7_gram41_run0_eq : (box12266_7_gram39_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964)) = box12266_7_gram41_run0 := by decide +kernel

private theorem box12266_7_gram41_run : box12266_7_gram39_right.bind (run row12266Orientation.signs 4 0x93a64296a394a964) = box12266_7_gram41_run0 :=
  box12266_7_gram41_run0_eq

private def box12266_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram41_run0 0 0 3 4 (90745389818228) false).map Grid.toRows)
private def box12266_7_gram41_left : Option (Grid 12) := box12266_7_gram41_leftRows.map Grid.ofRows
private theorem box12266_7_gram41_left_eq : splitChild? row12266Orientation.signs box12266_7_gram41_run0 0 0 3 4 (90745389818228) false = box12266_7_gram41_left := by decide +kernel

private def box12266_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram41_run0 0 0 3 4 (90745389818228) true).map Grid.toRows)
private def box12266_7_gram41_right : Option (Grid 12) := box12266_7_gram41_rightRows.map Grid.ofRows
private theorem box12266_7_gram41_right_eq : splitChild? row12266Orientation.signs box12266_7_gram41_run0 0 0 3 4 (90745389818228) true = box12266_7_gram41_right := by decide +kernel

private def box12266_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram41_left.bind (run row12266Orientation.signs 20 0xa342427121307420421074a64296a37692767263a7323240213042969276a3947263324042104031))).map Grid.toRows)
private def box12266_7_gram42_run0 : Option (Grid 12) := box12266_7_gram42_run0Rows.map Grid.ofRows
private theorem box12266_7_gram42_run0_eq : (box12266_7_gram41_left.bind (run row12266Orientation.signs 20 0xa342427121307420421074a64296a37692767263a7323240213042969276a3947263324042104031)) = box12266_7_gram42_run0 := by decide +kernel

private theorem box12266_7_gram42_run : box12266_7_gram41_left.bind (run row12266Orientation.signs 20 0xa342427121307420421074a64296a37692767263a7323240213042969276a3947263324042104031) = box12266_7_gram42_run0 :=
  box12266_7_gram42_run0_eq

def box12266_7_gram42 : Tree 12 := .close 20 0xa342427121307420421074a64296a37692767263a7323240213042969276a3947263324042104031
private theorem box12266_7_gram42_checked : box12266_7_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram42_run (by decide +kernel)

private def box12266_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram41_right.bind (run row12266Orientation.signs 21 0xa2737263a372a342a7324231324021304296726392434231324043104210429692714031431091434031))).map Grid.toRows)
private def box12266_7_gram43_run0 : Option (Grid 12) := box12266_7_gram43_run0Rows.map Grid.ofRows
private theorem box12266_7_gram43_run0_eq : (box12266_7_gram41_right.bind (run row12266Orientation.signs 21 0xa2737263a372a342a7324231324021304296726392434231324043104210429692714031431091434031)) = box12266_7_gram43_run0 := by decide +kernel

private theorem box12266_7_gram43_run : box12266_7_gram41_right.bind (run row12266Orientation.signs 21 0xa2737263a372a342a7324231324021304296726392434231324043104210429692714031431091434031) = box12266_7_gram43_run0 :=
  box12266_7_gram43_run0_eq

def box12266_7_gram43 : Tree 12 := .close 21 0xa2737263a372a342a7324231324021304296726392434231324043104210429692714031431091434031
private theorem box12266_7_gram43_checked : box12266_7_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram43_run (by decide +kernel)

def box12266_7_gram41 : Tree 12 := .split 4 0x93a64296a394a964 3 4 (90745389818228) box12266_7_gram42 box12266_7_gram43
private theorem box12266_7_gram41_checked : box12266_7_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram41_run box12266_7_gram41_left_eq box12266_7_gram41_right_eq box12266_7_gram42_checked box12266_7_gram43_checked

def box12266_7_gram39 : Tree 12 := .split 3 0xa37672637063 4 6 (-160344178163677) box12266_7_gram40 box12266_7_gram41
private theorem box12266_7_gram39_checked : box12266_7_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram39_run box12266_7_gram39_left_eq box12266_7_gram39_right_eq box12266_7_gram40_checked box12266_7_gram41_checked

private def box12266_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram38_right.bind (run row12266Orientation.signs 15 0x934242313240423021304320421032104296927121309376327691439362))).map Grid.toRows)
private def box12266_7_gram44_run0 : Option (Grid 12) := box12266_7_gram44_run0Rows.map Grid.ofRows
private theorem box12266_7_gram44_run0_eq : (box12266_7_gram38_right.bind (run row12266Orientation.signs 15 0x934242313240423021304320421032104296927121309376327691439362)) = box12266_7_gram44_run0 := by decide +kernel

private theorem box12266_7_gram44_run : box12266_7_gram38_right.bind (run row12266Orientation.signs 15 0x934242313240423021304320421032104296927121309376327691439362) = box12266_7_gram44_run0 :=
  box12266_7_gram44_run0_eq

def box12266_7_gram44 : Tree 12 := .close 15 0x934242313240423021304320421032104296927121309376327691439362
private theorem box12266_7_gram44_checked : box12266_7_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram44_run (by decide +kernel)

def box12266_7_gram38 : Tree 12 := .split 1 0x4031 3 6 (160344178163677) box12266_7_gram39 box12266_7_gram44
private theorem box12266_7_gram38_checked : box12266_7_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram38_run box12266_7_gram38_left_eq box12266_7_gram38_right_eq box12266_7_gram39_checked box12266_7_gram44_checked

def box12266_7_gram32 : Tree 12 := .split 0 0x0 3 4 (67545793703079) box12266_7_gram33 box12266_7_gram38
private theorem box12266_7_gram32_checked : box12266_7_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram32_run box12266_7_gram32_left_eq box12266_7_gram32_right_eq box12266_7_gram33_checked box12266_7_gram38_checked

private def box12266_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram31_right.bind (run row12266Orientation.signs 3 0x42a67496a964))).map Grid.toRows)
private def box12266_7_gram45_run0 : Option (Grid 12) := box12266_7_gram45_run0Rows.map Grid.ofRows
private theorem box12266_7_gram45_run0_eq : (box12266_7_gram31_right.bind (run row12266Orientation.signs 3 0x42a67496a964)) = box12266_7_gram45_run0 := by decide +kernel

private theorem box12266_7_gram45_run : box12266_7_gram31_right.bind (run row12266Orientation.signs 3 0x42a67496a964) = box12266_7_gram45_run0 :=
  box12266_7_gram45_run0_eq

private def box12266_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram45_run0 0 0 3 4 (67545793703079) false).map Grid.toRows)
private def box12266_7_gram45_left : Option (Grid 12) := box12266_7_gram45_leftRows.map Grid.ofRows
private theorem box12266_7_gram45_left_eq : splitChild? row12266Orientation.signs box12266_7_gram45_run0 0 0 3 4 (67545793703079) false = box12266_7_gram45_left := by decide +kernel

private def box12266_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram45_run0 0 0 3 4 (67545793703079) true).map Grid.toRows)
private def box12266_7_gram45_right : Option (Grid 12) := box12266_7_gram45_rightRows.map Grid.ofRows
private theorem box12266_7_gram45_right_eq : splitChild? row12266Orientation.signs box12266_7_gram45_run0 0 0 3 4 (67545793703079) true = box12266_7_gram45_right := by decide +kernel

private def box12266_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram45_left.bind (run row12266Orientation.signs 8 0x439693a4a376639493a4a376a7947431))).map Grid.toRows)
private def box12266_7_gram46_run0 : Option (Grid 12) := box12266_7_gram46_run0Rows.map Grid.ofRows
private theorem box12266_7_gram46_run0_eq : (box12266_7_gram45_left.bind (run row12266Orientation.signs 8 0x439693a4a376639493a4a376a7947431)) = box12266_7_gram46_run0 := by decide +kernel

private theorem box12266_7_gram46_run : box12266_7_gram45_left.bind (run row12266Orientation.signs 8 0x439693a4a376639493a4a376a7947431) = box12266_7_gram46_run0 :=
  box12266_7_gram46_run0_eq

def box12266_7_gram46 : Tree 12 := .close 8 0x439693a4a376639493a4a376a7947431
private theorem box12266_7_gram46_checked : box12266_7_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram46_run (by decide +kernel)

private def box12266_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram45_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031))).map Grid.toRows)
private def box12266_7_gram47_run0 : Option (Grid 12) := box12266_7_gram47_run0Rows.map Grid.ofRows
private theorem box12266_7_gram47_run0_eq : (box12266_7_gram45_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031)) = box12266_7_gram47_run0 := by decide +kernel

private theorem box12266_7_gram47_run : box12266_7_gram45_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031) = box12266_7_gram47_run0 :=
  box12266_7_gram47_run0_eq

private def box12266_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram47_run0 0 0 3 6 (160344178163677) false).map Grid.toRows)
private def box12266_7_gram47_left : Option (Grid 12) := box12266_7_gram47_leftRows.map Grid.ofRows
private theorem box12266_7_gram47_left_eq : splitChild? row12266Orientation.signs box12266_7_gram47_run0 0 0 3 6 (160344178163677) false = box12266_7_gram47_left := by decide +kernel

private def box12266_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_7_gram47_run0 0 0 3 6 (160344178163677) true).map Grid.toRows)
private def box12266_7_gram47_right : Option (Grid 12) := box12266_7_gram47_rightRows.map Grid.ofRows
private theorem box12266_7_gram47_right_eq : splitChild? row12266Orientation.signs box12266_7_gram47_run0 0 0 3 6 (160344178163677) true = box12266_7_gram47_right := by decide +kernel

private def box12266_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram47_left.bind (run row12266Orientation.signs 32 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a394709472639062603292713240742093a691a4a39442a0a0419041a14093a6a394a09472639062a042a132603292713240421093a6a37691a4a732a1322130a376a73232404210a376726370632130))).map Grid.toRows)
private def box12266_7_gram48_run0 : Option (Grid 12) := box12266_7_gram48_run0Rows.map Grid.ofRows
private theorem box12266_7_gram48_run0_eq : (box12266_7_gram47_left.bind (run row12266Orientation.signs 32 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a394709472639062603292713240742093a691a4a39442a0a0419041a14093a6a394a09472639062a042a132603292713240421093a6a37691a4a732a1322130a376a73232404210a376726370632130)) = box12266_7_gram48_run0 := by decide +kernel

private def box12266_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram48_run0.bind (run row12266Orientation.signs 28 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a3947094726390626032927132407420))).map Grid.toRows)
private def box12266_7_gram48_run32 : Option (Grid 12) := box12266_7_gram48_run32Rows.map Grid.ofRows
private theorem box12266_7_gram48_run32_eq : (box12266_7_gram48_run0.bind (run row12266Orientation.signs 28 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a3947094726390626032927132407420)) = box12266_7_gram48_run32 := by decide +kernel

private theorem box12266_7_gram48_run : box12266_7_gram47_left.bind (run row12266Orientation.signs 60 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a394709472639062603292713240742093a691a4a39442a0a0419041a14093a6a394a09472639062a042a132603292713240421093a6a37691a4a732a1322130a376a73232404210a376726370632130) = box12266_7_gram48_run32 :=
  run_from_eq row12266Orientation.signs 32 28 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a394709472639062603292713240742093a691a4a39442a0a0419041a14093a6a394a09472639062a042a132603292713240421093a6a37691a4a732a1322130a376a73232404210a376726370632130 box12266_7_gram48_run0_eq (box12266_7_gram48_run32_eq)

def box12266_7_gram48 : Tree 12 := .close 60 0x60a3a063a043604343a2603232a1423132a0a1402130a320a043a394a094906260737094742093a6a394709472639062603292713240742093a691a4a39442a0a0419041a14093a6a394a09472639062a042a132603292713240421093a6a37691a4a732a1322130a376a73232404210a376726370632130
private theorem box12266_7_gram48_checked : box12266_7_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box12266_7_gram48_run (by decide +kernel)

private def box12266_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram47_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_7_gram49_run0 : Option (Grid 12) := box12266_7_gram49_run0Rows.map Grid.ofRows
private theorem box12266_7_gram49_run0_eq : (box12266_7_gram47_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_7_gram49_run0 := by decide +kernel

private theorem box12266_7_gram49_run : box12266_7_gram47_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_7_gram49_run0 :=
  box12266_7_gram49_run0_eq

def box12266_7_gram49 : Tree 12 := .close 2 0x43203276
private theorem box12266_7_gram49_checked : box12266_7_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram49_run (by decide +kernel)

def box12266_7_gram47 : Tree 12 := .split 10 0x32404210213032404210213032404210a3944031 3 6 (160344178163677) box12266_7_gram48 box12266_7_gram49
private theorem box12266_7_gram47_checked : box12266_7_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram47_run box12266_7_gram47_left_eq box12266_7_gram47_right_eq box12266_7_gram48_checked box12266_7_gram49_checked

def box12266_7_gram45 : Tree 12 := .split 3 0x42a67496a964 3 4 (67545793703079) box12266_7_gram46 box12266_7_gram47
private theorem box12266_7_gram45_checked : box12266_7_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram45_run box12266_7_gram45_left_eq box12266_7_gram45_right_eq box12266_7_gram46_checked box12266_7_gram47_checked

def box12266_7_gram31 : Tree 12 := .split 1 0x9376 4 6 (-113944985933378) box12266_7_gram32 box12266_7_gram45
private theorem box12266_7_gram31_checked : box12266_7_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_7_gram31_run box12266_7_gram31_left_eq box12266_7_gram31_right_eq box12266_7_gram32_checked box12266_7_gram45_checked

def box12266_7_gram1 : Tree 12 := .split 0 0x0 3 6 (113944985933378) box12266_7_gram2 box12266_7_gram31
private theorem box12266_7_gram1_checked : box12266_7_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_7_gram1_run box12266_7_gram1_left_eq box12266_7_gram1_right_eq box12266_7_gram2_checked box12266_7_gram31_checked

private def box12266_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_7_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_7_gram50_run0 : Option (Grid 12) := box12266_7_gram50_run0Rows.map Grid.ofRows
private theorem box12266_7_gram50_run0_eq : (box12266_7_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_7_gram50_run0 := by decide +kernel

private theorem box12266_7_gram50_run : box12266_7_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_7_gram50_run0 :=
  box12266_7_gram50_run0_eq

def box12266_7_gram50 : Tree 12 := .close 1 0x3041
private theorem box12266_7_gram50_checked : box12266_7_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_7_gram50_run (by decide +kernel)

def box12266_7_gram0 : Tree 12 := .split 8 0x213032102130321021303210a7b22130 3 4 (113944985933378) box12266_7_gram1 box12266_7_gram50
private theorem box12266_7_gram0_checked : box12266_7_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_7_start = true :=
  Tree.checkToFrom_split_eq box12266_7_gram0_run box12266_7_gram0_left_eq box12266_7_gram0_right_eq box12266_7_gram1_checked box12266_7_gram50_checked

def box12266_7 : CoherenceTree 12 := .box box12266_7_gram0

theorem box12266_7_checked : box12266_7.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12266_7_gram0)
    box12266_7_start_eq box12266_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
