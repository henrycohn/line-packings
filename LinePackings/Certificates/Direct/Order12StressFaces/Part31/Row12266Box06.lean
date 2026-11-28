module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12266_6_start : Option (Grid 12) := box12266_6_startRows.map Grid.ofRows
private theorem box12266_6_start_eq : (some (angleStart row12266Pattern row12266Cuts (206004498580110, 206373934487043))) = box12266_6_start := by decide +kernel

private def box12266_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_start.bind (run row12266Orientation.signs 6 0x32102130321021303210a7b2))).map Grid.toRows)
private def box12266_6_gram0_run0 : Option (Grid 12) := box12266_6_gram0_run0Rows.map Grid.ofRows
private theorem box12266_6_gram0_run0_eq : (box12266_6_start.bind (run row12266Orientation.signs 6 0x32102130321021303210a7b2)) = box12266_6_gram0_run0 := by decide +kernel

private theorem box12266_6_gram0_run : box12266_6_start.bind (run row12266Orientation.signs 6 0x32102130321021303210a7b2) = box12266_6_gram0_run0 :=
  box12266_6_gram0_run0_eq

private def box12266_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram0_run0 0 0 3 4 (113219021286510) false).map Grid.toRows)
private def box12266_6_gram0_left : Option (Grid 12) := box12266_6_gram0_leftRows.map Grid.ofRows
private theorem box12266_6_gram0_left_eq : splitChild? row12266Orientation.signs box12266_6_gram0_run0 0 0 3 4 (113219021286510) false = box12266_6_gram0_left := by decide +kernel

private def box12266_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram0_run0 0 0 3 4 (113219021286510) true).map Grid.toRows)
private def box12266_6_gram0_right : Option (Grid 12) := box12266_6_gram0_rightRows.map Grid.ofRows
private theorem box12266_6_gram0_right_eq : splitChild? row12266Orientation.signs box12266_6_gram0_run0 0 0 3 4 (113219021286510) true = box12266_6_gram0_right := by decide +kernel

private def box12266_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram0_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_6_gram1_run0 : Option (Grid 12) := box12266_6_gram1_run0Rows.map Grid.ofRows
private theorem box12266_6_gram1_run0_eq : (box12266_6_gram0_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_6_gram1_run0 := by decide +kernel

private theorem box12266_6_gram1_run : box12266_6_gram0_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_6_gram1_run0 :=
  box12266_6_gram1_run0_eq

private def box12266_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram1_run0 0 0 3 6 (113219021286510) false).map Grid.toRows)
private def box12266_6_gram1_left : Option (Grid 12) := box12266_6_gram1_leftRows.map Grid.ofRows
private theorem box12266_6_gram1_left_eq : splitChild? row12266Orientation.signs box12266_6_gram1_run0 0 0 3 6 (113219021286510) false = box12266_6_gram1_left := by decide +kernel

private def box12266_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram1_run0 0 0 3 6 (113219021286510) true).map Grid.toRows)
private def box12266_6_gram1_right : Option (Grid 12) := box12266_6_gram1_rightRows.map Grid.ofRows
private theorem box12266_6_gram1_right_eq : splitChild? row12266Orientation.signs box12266_6_gram1_run0 0 0 3 6 (113219021286510) true = box12266_6_gram1_right := by decide +kernel

private def box12266_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram1_left.bind (run row12266Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12266_6_gram2_run0 : Option (Grid 12) := box12266_6_gram2_run0Rows.map Grid.ofRows
private theorem box12266_6_gram2_run0_eq : (box12266_6_gram1_left.bind (run row12266Orientation.signs 1 0x6173)) = box12266_6_gram2_run0 := by decide +kernel

private theorem box12266_6_gram2_run : box12266_6_gram1_left.bind (run row12266Orientation.signs 1 0x6173) = box12266_6_gram2_run0 :=
  box12266_6_gram2_run0_eq

private def box12266_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram2_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box12266_6_gram2_left : Option (Grid 12) := box12266_6_gram2_leftRows.map Grid.ofRows
private theorem box12266_6_gram2_left_eq : splitChild? row12266Orientation.signs box12266_6_gram2_run0 0 0 4 6 (-113219021286511) false = box12266_6_gram2_left := by decide +kernel

private def box12266_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram2_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box12266_6_gram2_right : Option (Grid 12) := box12266_6_gram2_rightRows.map Grid.ofRows
private theorem box12266_6_gram2_right_eq : splitChild? row12266Orientation.signs box12266_6_gram2_run0 0 0 4 6 (-113219021286511) true = box12266_6_gram2_right := by decide +kernel

private theorem box12266_6_gram3_run : box12266_6_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_6_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_6_gram2_left

private def box12266_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram2_left 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box12266_6_gram3_left : Option (Grid 12) := box12266_6_gram3_leftRows.map Grid.ofRows
private theorem box12266_6_gram3_left_eq : splitChild? row12266Orientation.signs box12266_6_gram2_left 0 0 3 4 (66641564686244) false = box12266_6_gram3_left := by decide +kernel

private def box12266_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram2_left 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box12266_6_gram3_right : Option (Grid 12) := box12266_6_gram3_rightRows.map Grid.ofRows
private theorem box12266_6_gram3_right_eq : splitChild? row12266Orientation.signs box12266_6_gram2_left 0 0 3 4 (66641564686244) true = box12266_6_gram3_right := by decide +kernel

private def box12266_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_6_gram4_run0 : Option (Grid 12) := box12266_6_gram4_run0Rows.map Grid.ofRows
private theorem box12266_6_gram4_run0_eq : (box12266_6_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_6_gram4_run0 := by decide +kernel

private theorem box12266_6_gram4_run : box12266_6_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_6_gram4_run0 :=
  box12266_6_gram4_run0_eq

private def box12266_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram4_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box12266_6_gram4_left : Option (Grid 12) := box12266_6_gram4_leftRows.map Grid.ofRows
private theorem box12266_6_gram4_left_eq : splitChild? row12266Orientation.signs box12266_6_gram4_run0 0 0 3 6 (66641564686244) false = box12266_6_gram4_left := by decide +kernel

private def box12266_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram4_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box12266_6_gram4_right : Option (Grid 12) := box12266_6_gram4_rightRows.map Grid.ofRows
private theorem box12266_6_gram4_right_eq : splitChild? row12266Orientation.signs box12266_6_gram4_run0 0 0 3 6 (66641564686244) true = box12266_6_gram4_right := by decide +kernel

private def box12266_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram4_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_6_gram5_run0 : Option (Grid 12) := box12266_6_gram5_run0Rows.map Grid.ofRows
private theorem box12266_6_gram5_run0_eq : (box12266_6_gram4_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_6_gram5_run0 := by decide +kernel

private theorem box12266_6_gram5_run : box12266_6_gram4_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_6_gram5_run0 :=
  box12266_6_gram5_run0_eq

private def box12266_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram5_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12266_6_gram5_left : Option (Grid 12) := box12266_6_gram5_leftRows.map Grid.ofRows
private theorem box12266_6_gram5_left_eq : splitChild? row12266Orientation.signs box12266_6_gram5_run0 0 0 4 6 (-159796477886777) false = box12266_6_gram5_left := by decide +kernel

private def box12266_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram5_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12266_6_gram5_right : Option (Grid 12) := box12266_6_gram5_rightRows.map Grid.ofRows
private theorem box12266_6_gram5_right_eq : splitChild? row12266Orientation.signs box12266_6_gram5_run0 0 0 4 6 (-159796477886777) true = box12266_6_gram5_right := by decide +kernel

private def box12266_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964))).map Grid.toRows)
private def box12266_6_gram6_run0 : Option (Grid 12) := box12266_6_gram6_run0Rows.map Grid.ofRows
private theorem box12266_6_gram6_run0_eq : (box12266_6_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964)) = box12266_6_gram6_run0 := by decide +kernel

private theorem box12266_6_gram6_run : box12266_6_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964) = box12266_6_gram6_run0 :=
  box12266_6_gram6_run0_eq

private def box12266_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram6_run0 0 0 3 4 (43352836386111) false).map Grid.toRows)
private def box12266_6_gram6_left : Option (Grid 12) := box12266_6_gram6_leftRows.map Grid.ofRows
private theorem box12266_6_gram6_left_eq : splitChild? row12266Orientation.signs box12266_6_gram6_run0 0 0 3 4 (43352836386111) false = box12266_6_gram6_left := by decide +kernel

private def box12266_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram6_run0 0 0 3 4 (43352836386111) true).map Grid.toRows)
private def box12266_6_gram6_right : Option (Grid 12) := box12266_6_gram6_rightRows.map Grid.ofRows
private theorem box12266_6_gram6_right_eq : splitChild? row12266Orientation.signs box12266_6_gram6_run0 0 0 3 4 (43352836386111) true = box12266_6_gram6_right := by decide +kernel

private def box12266_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394))).map Grid.toRows)
private def box12266_6_gram7_run0 : Option (Grid 12) := box12266_6_gram7_run0Rows.map Grid.ofRows
private theorem box12266_6_gram7_run0_eq : (box12266_6_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394)) = box12266_6_gram7_run0 := by decide +kernel

private theorem box12266_6_gram7_run : box12266_6_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394) = box12266_6_gram7_run0 :=
  box12266_6_gram7_run0_eq

def box12266_6_gram7 : Tree 12 := .close 4 0x43a6a37663a4a394
private theorem box12266_6_gram7_checked : box12266_6_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram7_run (by decide +kernel)

private def box12266_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_6_gram8_run0 : Option (Grid 12) := box12266_6_gram8_run0Rows.map Grid.ofRows
private theorem box12266_6_gram8_run0_eq : (box12266_6_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031)) = box12266_6_gram8_run0 := by decide +kernel

private theorem box12266_6_gram8_run : box12266_6_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031) = box12266_6_gram8_run0 :=
  box12266_6_gram8_run0_eq

def box12266_6_gram8 : Tree 12 := .close 8 0x704374a6a796a9747430706360434031
private theorem box12266_6_gram8_checked : box12266_6_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram8_run (by decide +kernel)

def box12266_6_gram6 : Tree 12 := .split 3 0x74a6a796a964 3 4 (43352836386111) box12266_6_gram7 box12266_6_gram8
private theorem box12266_6_gram6_checked : box12266_6_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram6_run box12266_6_gram6_left_eq box12266_6_gram6_right_eq box12266_6_gram7_checked box12266_6_gram8_checked

private def box12266_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram5_right.bind (run row12266Orientation.signs 12 0x7043431074a6a794407374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_6_gram9_run0 : Option (Grid 12) := box12266_6_gram9_run0Rows.map Grid.ofRows
private theorem box12266_6_gram9_run0_eq : (box12266_6_gram5_right.bind (run row12266Orientation.signs 12 0x7043431074a6a794407374a6a794743074a6a96470636043)) = box12266_6_gram9_run0 := by decide +kernel

private theorem box12266_6_gram9_run : box12266_6_gram5_right.bind (run row12266Orientation.signs 12 0x7043431074a6a794407374a6a794743074a6a96470636043) = box12266_6_gram9_run0 :=
  box12266_6_gram9_run0_eq

def box12266_6_gram9 : Tree 12 := .close 12 0x7043431074a6a794407374a6a794743074a6a96470636043
private theorem box12266_6_gram9_checked : box12266_6_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram9_run (by decide +kernel)

def box12266_6_gram5 : Tree 12 := .split 1 0xa376 4 6 (-159796477886777) box12266_6_gram6 box12266_6_gram9
private theorem box12266_6_gram5_checked : box12266_6_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram5_run box12266_6_gram5_left_eq box12266_6_gram5_right_eq box12266_6_gram6_checked box12266_6_gram9_checked

private def box12266_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram4_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_6_gram10_run0 : Option (Grid 12) := box12266_6_gram10_run0Rows.map Grid.ofRows
private theorem box12266_6_gram10_run0_eq : (box12266_6_gram4_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_6_gram10_run0 := by decide +kernel

private theorem box12266_6_gram10_run : box12266_6_gram4_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_6_gram10_run0 :=
  box12266_6_gram10_run0_eq

private def box12266_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram10_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12266_6_gram10_left : Option (Grid 12) := box12266_6_gram10_leftRows.map Grid.ofRows
private theorem box12266_6_gram10_left_eq : splitChild? row12266Orientation.signs box12266_6_gram10_run0 0 0 4 6 (-159796477886777) false = box12266_6_gram10_left := by decide +kernel

private def box12266_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram10_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12266_6_gram10_right : Option (Grid 12) := box12266_6_gram10_rightRows.map Grid.ofRows
private theorem box12266_6_gram10_right_eq : splitChild? row12266Orientation.signs box12266_6_gram10_run0 0 0 4 6 (-159796477886777) true = box12266_6_gram10_right := by decide +kernel

private def box12266_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram10_left.bind (run row12266Orientation.signs 32 0xa043a342a0423241423140314230213043a64296a37663a432a464a3a342a721321042767263a14221303210213032a4a39493a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_6_gram11_run0 : Option (Grid 12) := box12266_6_gram11_run0Rows.map Grid.ofRows
private theorem box12266_6_gram11_run0_eq : (box12266_6_gram10_left.bind (run row12266Orientation.signs 32 0xa043a342a0423241423140314230213043a64296a37663a432a464a3a342a721321042767263a14221303210213032a4a39493a64296a37674a692a642a6a796a964)) = box12266_6_gram11_run0 := by decide +kernel

private def box12266_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram11_run0.bind (run row12266Orientation.signs 1 0xa043))).map Grid.toRows)
private def box12266_6_gram11_run32 : Option (Grid 12) := box12266_6_gram11_run32Rows.map Grid.ofRows
private theorem box12266_6_gram11_run32_eq : (box12266_6_gram11_run0.bind (run row12266Orientation.signs 1 0xa043)) = box12266_6_gram11_run32 := by decide +kernel

private theorem box12266_6_gram11_run : box12266_6_gram10_left.bind (run row12266Orientation.signs 33 0xa043a342a0423241423140314230213043a64296a37663a432a464a3a342a721321042767263a14221303210213032a4a39493a64296a37674a692a642a6a796a964) = box12266_6_gram11_run32 :=
  run_from_eq row12266Orientation.signs 32 1 0xa043a342a0423241423140314230213043a64296a37663a432a464a3a342a721321042767263a14221303210213032a4a39493a64296a37674a692a642a6a796a964 box12266_6_gram11_run0_eq (box12266_6_gram11_run32_eq)

def box12266_6_gram11 : Tree 12 := .close 33 0xa043a342a0423241423140314230213043a64296a37663a432a464a3a342a721321042767263a14221303210213032a4a39493a64296a37674a692a642a6a796a964
private theorem box12266_6_gram11_checked : box12266_6_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram11_run (by decide +kernel)

private def box12266_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram10_right.bind (run row12266Orientation.signs 10 0x63a4a36443a6a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_6_gram12_run0 : Option (Grid 12) := box12266_6_gram12_run0Rows.map Grid.ofRows
private theorem box12266_6_gram12_run0_eq : (box12266_6_gram10_right.bind (run row12266Orientation.signs 10 0x63a4a36443a6a376a794a39474a693a6a394a964)) = box12266_6_gram12_run0 := by decide +kernel

private theorem box12266_6_gram12_run : box12266_6_gram10_right.bind (run row12266Orientation.signs 10 0x63a4a36443a6a376a794a39474a693a6a394a964) = box12266_6_gram12_run0 :=
  box12266_6_gram12_run0_eq

def box12266_6_gram12 : Tree 12 := .close 10 0x63a4a36443a6a376a794a39474a693a6a394a964
private theorem box12266_6_gram12_checked : box12266_6_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram12_run (by decide +kernel)

def box12266_6_gram10 : Tree 12 := .split 1 0xa376 4 6 (-159796477886777) box12266_6_gram11 box12266_6_gram12
private theorem box12266_6_gram10_checked : box12266_6_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram10_run box12266_6_gram10_left_eq box12266_6_gram10_right_eq box12266_6_gram11_checked box12266_6_gram12_checked

def box12266_6_gram4 : Tree 12 := .split 2 0x74314031 3 6 (66641564686244) box12266_6_gram5 box12266_6_gram10
private theorem box12266_6_gram4_checked : box12266_6_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram4_run box12266_6_gram4_left_eq box12266_6_gram4_right_eq box12266_6_gram5_checked box12266_6_gram10_checked

private def box12266_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_6_gram13_run0 : Option (Grid 12) := box12266_6_gram13_run0Rows.map Grid.ofRows
private theorem box12266_6_gram13_run0_eq : (box12266_6_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_6_gram13_run0 := by decide +kernel

private theorem box12266_6_gram13_run : box12266_6_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_6_gram13_run0 :=
  box12266_6_gram13_run0_eq

private def box12266_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram13_run0 0 0 3 6 (66641564686244) false).map Grid.toRows)
private def box12266_6_gram13_left : Option (Grid 12) := box12266_6_gram13_leftRows.map Grid.ofRows
private theorem box12266_6_gram13_left_eq : splitChild? row12266Orientation.signs box12266_6_gram13_run0 0 0 3 6 (66641564686244) false = box12266_6_gram13_left := by decide +kernel

private def box12266_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram13_run0 0 0 3 6 (66641564686244) true).map Grid.toRows)
private def box12266_6_gram13_right : Option (Grid 12) := box12266_6_gram13_rightRows.map Grid.ofRows
private theorem box12266_6_gram13_right_eq : splitChild? row12266Orientation.signs box12266_6_gram13_run0 0 0 3 6 (66641564686244) true = box12266_6_gram13_right := by decide +kernel

private theorem box12266_6_gram14_run : box12266_6_gram13_left.bind (run row12266Orientation.signs 0 0x0) = box12266_6_gram13_left :=
  run_from_zero row12266Orientation.signs 0 box12266_6_gram13_left

private def box12266_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram13_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12266_6_gram14_left : Option (Grid 12) := box12266_6_gram14_leftRows.map Grid.ofRows
private theorem box12266_6_gram14_left_eq : splitChild? row12266Orientation.signs box12266_6_gram13_left 0 0 4 6 (-159796477886777) false = box12266_6_gram14_left := by decide +kernel

private def box12266_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram13_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12266_6_gram14_right : Option (Grid 12) := box12266_6_gram14_rightRows.map Grid.ofRows
private theorem box12266_6_gram14_right_eq : splitChild? row12266Orientation.signs box12266_6_gram13_left 0 0 4 6 (-159796477886777) true = box12266_6_gram14_right := by decide +kernel

private def box12266_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram14_left.bind (run row12266Orientation.signs 7 0x21303240429692a642a6a394a964))).map Grid.toRows)
private def box12266_6_gram15_run0 : Option (Grid 12) := box12266_6_gram15_run0Rows.map Grid.ofRows
private theorem box12266_6_gram15_run0_eq : (box12266_6_gram14_left.bind (run row12266Orientation.signs 7 0x21303240429692a642a6a394a964)) = box12266_6_gram15_run0 := by decide +kernel

private theorem box12266_6_gram15_run : box12266_6_gram14_left.bind (run row12266Orientation.signs 7 0x21303240429692a642a6a394a964) = box12266_6_gram15_run0 :=
  box12266_6_gram15_run0_eq

private def box12266_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram15_run0 0 0 3 4 (89930292986377) false).map Grid.toRows)
private def box12266_6_gram15_left : Option (Grid 12) := box12266_6_gram15_leftRows.map Grid.ofRows
private theorem box12266_6_gram15_left_eq : splitChild? row12266Orientation.signs box12266_6_gram15_run0 0 0 3 4 (89930292986377) false = box12266_6_gram15_left := by decide +kernel

private def box12266_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram15_run0 0 0 3 4 (89930292986377) true).map Grid.toRows)
private def box12266_6_gram15_right : Option (Grid 12) := box12266_6_gram15_rightRows.map Grid.ofRows
private theorem box12266_6_gram15_right_eq : splitChild? row12266Orientation.signs box12266_6_gram15_run0 0 0 3 4 (89930292986377) true = box12266_6_gram15_right := by decide +kernel

private def box12266_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram15_left.bind (run row12266Orientation.signs 20 0x704374a670a6a742a04260324231213074a6a7967263426332407430426370636043423140313240))).map Grid.toRows)
private def box12266_6_gram16_run0 : Option (Grid 12) := box12266_6_gram16_run0Rows.map Grid.ofRows
private theorem box12266_6_gram16_run0_eq : (box12266_6_gram15_left.bind (run row12266Orientation.signs 20 0x704374a670a6a742a04260324231213074a6a7967263426332407430426370636043423140313240)) = box12266_6_gram16_run0 := by decide +kernel

private theorem box12266_6_gram16_run : box12266_6_gram15_left.bind (run row12266Orientation.signs 20 0x704374a670a6a742a04260324231213074a6a7967263426332407430426370636043423140313240) = box12266_6_gram16_run0 :=
  box12266_6_gram16_run0_eq

def box12266_6_gram16 : Tree 12 := .close 20 0x704374a670a6a742a04260324231213074a6a7967263426332407430426370636043423140313240
private theorem box12266_6_gram16_checked : box12266_6_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram16_run (by decide +kernel)

private def box12266_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram15_right.bind (run row12266Orientation.signs 32 0xa372a3427240324074a642967094927472639062a742603242314031324074302130431074a67263426370639243604342314031a7213240a1402130431042632143423140313240431060a2a04242314031))).map Grid.toRows)
private def box12266_6_gram17_run0 : Option (Grid 12) := box12266_6_gram17_run0Rows.map Grid.ofRows
private theorem box12266_6_gram17_run0_eq : (box12266_6_gram15_right.bind (run row12266Orientation.signs 32 0xa372a3427240324074a642967094927472639062a742603242314031324074302130431074a67263426370639243604342314031a7213240a1402130431042632143423140313240431060a2a04242314031)) = box12266_6_gram17_run0 := by decide +kernel

private def box12266_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram17_run0.bind (run row12266Orientation.signs 9 0xa372a3427240324074a64296709492747263))).map Grid.toRows)
private def box12266_6_gram17_run32 : Option (Grid 12) := box12266_6_gram17_run32Rows.map Grid.ofRows
private theorem box12266_6_gram17_run32_eq : (box12266_6_gram17_run0.bind (run row12266Orientation.signs 9 0xa372a3427240324074a64296709492747263)) = box12266_6_gram17_run32 := by decide +kernel

private theorem box12266_6_gram17_run : box12266_6_gram15_right.bind (run row12266Orientation.signs 41 0xa372a3427240324074a642967094927472639062a742603242314031324074302130431074a67263426370639243604342314031a7213240a1402130431042632143423140313240431060a2a04242314031) = box12266_6_gram17_run32 :=
  run_from_eq row12266Orientation.signs 32 9 0xa372a3427240324074a642967094927472639062a742603242314031324074302130431074a67263426370639243604342314031a7213240a1402130431042632143423140313240431060a2a04242314031 box12266_6_gram17_run0_eq (box12266_6_gram17_run32_eq)

def box12266_6_gram17 : Tree 12 := .close 41 0xa372a3427240324074a642967094927472639062a742603242314031324074302130431074a67263426370639243604342314031a7213240a1402130431042632143423140313240431060a2a04242314031
private theorem box12266_6_gram17_checked : box12266_6_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram17_run (by decide +kernel)

def box12266_6_gram15 : Tree 12 := .split 7 0x21303240429692a642a6a394a964 3 4 (89930292986377) box12266_6_gram16 box12266_6_gram17
private theorem box12266_6_gram15_checked : box12266_6_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram15_run box12266_6_gram15_left_eq box12266_6_gram15_right_eq box12266_6_gram16_checked box12266_6_gram17_checked

private def box12266_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram14_right.bind (run row12266Orientation.signs 9 0x4073704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_6_gram18_run0 : Option (Grid 12) := box12266_6_gram18_run0Rows.map Grid.ofRows
private theorem box12266_6_gram18_run0_eq : (box12266_6_gram14_right.bind (run row12266Orientation.signs 9 0x4073704374a6a794743074a6a96470636043)) = box12266_6_gram18_run0 := by decide +kernel

private theorem box12266_6_gram18_run : box12266_6_gram14_right.bind (run row12266Orientation.signs 9 0x4073704374a6a794743074a6a96470636043) = box12266_6_gram18_run0 :=
  box12266_6_gram18_run0_eq

def box12266_6_gram18 : Tree 12 := .close 9 0x4073704374a6a794743074a6a96470636043
private theorem box12266_6_gram18_checked : box12266_6_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram18_run (by decide +kernel)

def box12266_6_gram14 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box12266_6_gram15 box12266_6_gram18
private theorem box12266_6_gram14_checked : box12266_6_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram14_run box12266_6_gram14_left_eq box12266_6_gram14_right_eq box12266_6_gram15_checked box12266_6_gram18_checked

private theorem box12266_6_gram19_run : box12266_6_gram13_right.bind (run row12266Orientation.signs 0 0x0) = box12266_6_gram13_right :=
  run_from_zero row12266Orientation.signs 0 box12266_6_gram13_right

private def box12266_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram13_right 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12266_6_gram19_left : Option (Grid 12) := box12266_6_gram19_leftRows.map Grid.ofRows
private theorem box12266_6_gram19_left_eq : splitChild? row12266Orientation.signs box12266_6_gram13_right 0 0 4 6 (-159796477886777) false = box12266_6_gram19_left := by decide +kernel

private def box12266_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram13_right 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12266_6_gram19_right : Option (Grid 12) := box12266_6_gram19_rightRows.map Grid.ofRows
private theorem box12266_6_gram19_right_eq : splitChild? row12266Orientation.signs box12266_6_gram13_right 0 0 4 6 (-159796477886777) true = box12266_6_gram19_right := by decide +kernel

private def box12266_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram19_left.bind (run row12266Orientation.signs 32 0x20a440a3a04343a2a342a042a04132404296a376927442a3a7327432a1323240213074a6a376a342a7324231324021307263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_6_gram20_run0 : Option (Grid 12) := box12266_6_gram20_run0Rows.map Grid.ofRows
private theorem box12266_6_gram20_run0_eq : (box12266_6_gram19_left.bind (run row12266Orientation.signs 32 0x20a440a3a04343a2a342a042a04132404296a376927442a3a7327432a1323240213074a6a376a342a7324231324021307263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964)) = box12266_6_gram20_run0 := by decide +kernel

private def box12266_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram20_run0.bind (run row12266Orientation.signs 12 0x20a440a3a04343a2a342a042a04132404296a376927442a3))).map Grid.toRows)
private def box12266_6_gram20_run32 : Option (Grid 12) := box12266_6_gram20_run32Rows.map Grid.ofRows
private theorem box12266_6_gram20_run32_eq : (box12266_6_gram20_run0.bind (run row12266Orientation.signs 12 0x20a440a3a04343a2a342a042a04132404296a376927442a3)) = box12266_6_gram20_run32 := by decide +kernel

private theorem box12266_6_gram20_run : box12266_6_gram19_left.bind (run row12266Orientation.signs 44 0x20a440a3a04343a2a342a042a04132404296a376927442a3a7327432a1323240213074a6a376a342a7324231324021307263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964) = box12266_6_gram20_run32 :=
  run_from_eq row12266Orientation.signs 32 12 0x20a440a3a04343a2a342a042a04132404296a376927442a3a7327432a1323240213074a6a376a342a7324231324021307263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964 box12266_6_gram20_run0_eq (box12266_6_gram20_run32_eq)

def box12266_6_gram20 : Tree 12 := .close 44 0x20a440a3a04343a2a342a042a04132404296a376927442a3a7327432a1323240213074a6a376a342a7324231324021307263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964
private theorem box12266_6_gram20_checked : box12266_6_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram20_run (by decide +kernel)

private def box12266_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964))).map Grid.toRows)
private def box12266_6_gram21_run0 : Option (Grid 12) := box12266_6_gram21_run0Rows.map Grid.ofRows
private theorem box12266_6_gram21_run0_eq : (box12266_6_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964)) = box12266_6_gram21_run0 := by decide +kernel

private theorem box12266_6_gram21_run : box12266_6_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964) = box12266_6_gram21_run0 :=
  box12266_6_gram21_run0_eq

private def box12266_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram21_run0 0 0 3 4 (89930292986377) false).map Grid.toRows)
private def box12266_6_gram21_left : Option (Grid 12) := box12266_6_gram21_leftRows.map Grid.ofRows
private theorem box12266_6_gram21_left_eq : splitChild? row12266Orientation.signs box12266_6_gram21_run0 0 0 3 4 (89930292986377) false = box12266_6_gram21_left := by decide +kernel

private def box12266_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram21_run0 0 0 3 4 (89930292986377) true).map Grid.toRows)
private def box12266_6_gram21_right : Option (Grid 12) := box12266_6_gram21_rightRows.map Grid.ofRows
private theorem box12266_6_gram21_right_eq : splitChild? row12266Orientation.signs box12266_6_gram21_run0 0 0 3 4 (89930292986377) true = box12266_6_gram21_right := by decide +kernel

private def box12266_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram21_left.bind (run row12266Orientation.signs 20 0xa376a794a342423132402140743021304263706360436032324042969276726332404210a3944031))).map Grid.toRows)
private def box12266_6_gram22_run0 : Option (Grid 12) := box12266_6_gram22_run0Rows.map Grid.ofRows
private theorem box12266_6_gram22_run0_eq : (box12266_6_gram21_left.bind (run row12266Orientation.signs 20 0xa376a794a342423132402140743021304263706360436032324042969276726332404210a3944031)) = box12266_6_gram22_run0 := by decide +kernel

private theorem box12266_6_gram22_run : box12266_6_gram21_left.bind (run row12266Orientation.signs 20 0xa376a794a342423132402140743021304263706360436032324042969276726332404210a3944031) = box12266_6_gram22_run0 :=
  box12266_6_gram22_run0_eq

def box12266_6_gram22 : Tree 12 := .close 20 0xa376a794a342423132402140743021304263706360436032324042969276726332404210a3944031
private theorem box12266_6_gram22_checked : box12266_6_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram22_run (by decide +kernel)

private def box12266_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram21_right.bind (run row12266Orientation.signs 24 0xa2737263a742a3427432423132402130429692a4426342313240213043104296927672634031324043104210a3944031))).map Grid.toRows)
private def box12266_6_gram23_run0 : Option (Grid 12) := box12266_6_gram23_run0Rows.map Grid.ofRows
private theorem box12266_6_gram23_run0_eq : (box12266_6_gram21_right.bind (run row12266Orientation.signs 24 0xa2737263a742a3427432423132402130429692a4426342313240213043104296927672634031324043104210a3944031)) = box12266_6_gram23_run0 := by decide +kernel

private theorem box12266_6_gram23_run : box12266_6_gram21_right.bind (run row12266Orientation.signs 24 0xa2737263a742a3427432423132402130429692a4426342313240213043104296927672634031324043104210a3944031) = box12266_6_gram23_run0 :=
  box12266_6_gram23_run0_eq

def box12266_6_gram23 : Tree 12 := .close 24 0xa2737263a742a3427432423132402130429692a4426342313240213043104296927672634031324043104210a3944031
private theorem box12266_6_gram23_checked : box12266_6_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram23_run (by decide +kernel)

def box12266_6_gram21 : Tree 12 := .split 3 0x74a64296a964 3 4 (89930292986377) box12266_6_gram22 box12266_6_gram23
private theorem box12266_6_gram21_checked : box12266_6_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram21_run box12266_6_gram21_left_eq box12266_6_gram21_right_eq box12266_6_gram22_checked box12266_6_gram23_checked

def box12266_6_gram19 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box12266_6_gram20 box12266_6_gram21
private theorem box12266_6_gram19_checked : box12266_6_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram19_run box12266_6_gram19_left_eq box12266_6_gram19_right_eq box12266_6_gram20_checked box12266_6_gram21_checked

def box12266_6_gram13 : Tree 12 := .split 1 0x4031 3 6 (66641564686244) box12266_6_gram14 box12266_6_gram19
private theorem box12266_6_gram13_checked : box12266_6_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram13_run box12266_6_gram13_left_eq box12266_6_gram13_right_eq box12266_6_gram14_checked box12266_6_gram19_checked

def box12266_6_gram3 : Tree 12 := .split 0 0x0 3 4 (66641564686244) box12266_6_gram4 box12266_6_gram13
private theorem box12266_6_gram3_checked : box12266_6_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram3_run box12266_6_gram3_left_eq box12266_6_gram3_right_eq box12266_6_gram4_checked box12266_6_gram13_checked

private def box12266_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram2_right.bind (run row12266Orientation.signs 2 0x42a67496))).map Grid.toRows)
private def box12266_6_gram24_run0 : Option (Grid 12) := box12266_6_gram24_run0Rows.map Grid.ofRows
private theorem box12266_6_gram24_run0_eq : (box12266_6_gram2_right.bind (run row12266Orientation.signs 2 0x42a67496)) = box12266_6_gram24_run0 := by decide +kernel

private theorem box12266_6_gram24_run : box12266_6_gram2_right.bind (run row12266Orientation.signs 2 0x42a67496) = box12266_6_gram24_run0 :=
  box12266_6_gram24_run0_eq

private def box12266_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram24_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box12266_6_gram24_left : Option (Grid 12) := box12266_6_gram24_leftRows.map Grid.ofRows
private theorem box12266_6_gram24_left_eq : splitChild? row12266Orientation.signs box12266_6_gram24_run0 0 0 4 6 (-66641564686245) false = box12266_6_gram24_left := by decide +kernel

private def box12266_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram24_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box12266_6_gram24_right : Option (Grid 12) := box12266_6_gram24_rightRows.map Grid.ofRows
private theorem box12266_6_gram24_right_eq : splitChild? row12266Orientation.signs box12266_6_gram24_run0 0 0 4 6 (-66641564686245) true = box12266_6_gram24_right := by decide +kernel

private def box12266_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram24_left.bind (run row12266Orientation.signs 2 0x91a4a964))).map Grid.toRows)
private def box12266_6_gram25_run0 : Option (Grid 12) := box12266_6_gram25_run0Rows.map Grid.ofRows
private theorem box12266_6_gram25_run0_eq : (box12266_6_gram24_left.bind (run row12266Orientation.signs 2 0x91a4a964)) = box12266_6_gram25_run0 := by decide +kernel

private theorem box12266_6_gram25_run : box12266_6_gram24_left.bind (run row12266Orientation.signs 2 0x91a4a964) = box12266_6_gram25_run0 :=
  box12266_6_gram25_run0_eq

private def box12266_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram25_run0 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box12266_6_gram25_left : Option (Grid 12) := box12266_6_gram25_leftRows.map Grid.ofRows
private theorem box12266_6_gram25_left_eq : splitChild? row12266Orientation.signs box12266_6_gram25_run0 0 0 3 4 (66641564686244) false = box12266_6_gram25_left := by decide +kernel

private def box12266_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram25_run0 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box12266_6_gram25_right : Option (Grid 12) := box12266_6_gram25_rightRows.map Grid.ofRows
private theorem box12266_6_gram25_right_eq : splitChild? row12266Orientation.signs box12266_6_gram25_run0 0 0 3 4 (66641564686244) true = box12266_6_gram25_right := by decide +kernel

private def box12266_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram25_left.bind (run row12266Orientation.signs 7 0x974343919341917474a6a7947431))).map Grid.toRows)
private def box12266_6_gram26_run0 : Option (Grid 12) := box12266_6_gram26_run0Rows.map Grid.ofRows
private theorem box12266_6_gram26_run0_eq : (box12266_6_gram25_left.bind (run row12266Orientation.signs 7 0x974343919341917474a6a7947431)) = box12266_6_gram26_run0 := by decide +kernel

private theorem box12266_6_gram26_run : box12266_6_gram25_left.bind (run row12266Orientation.signs 7 0x974343919341917474a6a7947431) = box12266_6_gram26_run0 :=
  box12266_6_gram26_run0_eq

def box12266_6_gram26 : Tree 12 := .close 7 0x974343919341917474a6a7947431
private theorem box12266_6_gram26_checked : box12266_6_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram26_run (by decide +kernel)

private def box12266_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram25_right.bind (run row12266Orientation.signs 19 0x643242a063403240a096a076907490736073704374a6a794a042743042107063604390414031))).map Grid.toRows)
private def box12266_6_gram27_run0 : Option (Grid 12) := box12266_6_gram27_run0Rows.map Grid.ofRows
private theorem box12266_6_gram27_run0_eq : (box12266_6_gram25_right.bind (run row12266Orientation.signs 19 0x643242a063403240a096a076907490736073704374a6a794a042743042107063604390414031)) = box12266_6_gram27_run0 := by decide +kernel

private theorem box12266_6_gram27_run : box12266_6_gram25_right.bind (run row12266Orientation.signs 19 0x643242a063403240a096a076907490736073704374a6a794a042743042107063604390414031) = box12266_6_gram27_run0 :=
  box12266_6_gram27_run0_eq

def box12266_6_gram27 : Tree 12 := .close 19 0x643242a063403240a096a076907490736073704374a6a794a042743042107063604390414031
private theorem box12266_6_gram27_checked : box12266_6_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram27_run (by decide +kernel)

def box12266_6_gram25 : Tree 12 := .split 2 0x91a4a964 3 4 (66641564686244) box12266_6_gram26 box12266_6_gram27
private theorem box12266_6_gram25_checked : box12266_6_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram25_run box12266_6_gram25_left_eq box12266_6_gram25_right_eq box12266_6_gram26_checked box12266_6_gram27_checked

private def box12266_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram24_right.bind (run row12266Orientation.signs 32 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341a17691a461a4a194a964a791a17691a461a4a194a79164a9a17691a461a4a964a79164a9a176a194a964a79164a9a19461949174a96464a9749691a4a194a964))).map Grid.toRows)
private def box12266_6_gram28_run0 : Option (Grid 12) := box12266_6_gram28_run0Rows.map Grid.ofRows
private theorem box12266_6_gram28_run0_eq : (box12266_6_gram24_right.bind (run row12266Orientation.signs 32 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341a17691a461a4a194a964a791a17691a461a4a194a79164a9a17691a461a4a964a79164a9a176a194a964a79164a9a19461949174a96464a9749691a4a194a964)) = box12266_6_gram28_run0 := by decide +kernel

private def box12266_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram28_run0.bind (run row12266Orientation.signs 18 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341))).map Grid.toRows)
private def box12266_6_gram28_run32 : Option (Grid 12) := box12266_6_gram28_run32Rows.map Grid.ofRows
private theorem box12266_6_gram28_run32_eq : (box12266_6_gram28_run0.bind (run row12266Orientation.signs 18 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341)) = box12266_6_gram28_run32 := by decide +kernel

private theorem box12266_6_gram28_run : box12266_6_gram24_right.bind (run row12266Orientation.signs 50 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341a17691a461a4a194a964a791a17691a461a4a194a79164a9a17691a461a4a964a79164a9a176a194a964a79164a9a19461949174a96464a9749691a4a194a964) = box12266_6_gram28_run32 :=
  run_from_eq row12266Orientation.signs 32 18 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341a17691a461a4a194a964a791a17691a461a4a194a79164a9a17691a461a4a964a79164a9a176a194a964a79164a9a19461949174a96464a9749691a4a194a964 box12266_6_gram28_run0_eq (box12266_6_gram28_run32_eq)

def box12266_6_gram28 : Tree 12 := .close 50 0x431043a6a376a36440737063439163714361603164a991a461a4a394a194916463719341a17691a461a4a194a964a791a17691a461a4a194a79164a9a17691a461a4a964a79164a9a176a194a964a79164a9a19461949174a96464a9749691a4a194a964
private theorem box12266_6_gram28_checked : box12266_6_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram28_run (by decide +kernel)

def box12266_6_gram24 : Tree 12 := .split 2 0x42a67496 4 6 (-66641564686245) box12266_6_gram25 box12266_6_gram28
private theorem box12266_6_gram24_checked : box12266_6_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram24_run box12266_6_gram24_left_eq box12266_6_gram24_right_eq box12266_6_gram25_checked box12266_6_gram28_checked

def box12266_6_gram2 : Tree 12 := .split 1 0x6173 4 6 (-113219021286511) box12266_6_gram3 box12266_6_gram24
private theorem box12266_6_gram2_checked : box12266_6_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram2_run box12266_6_gram2_left_eq box12266_6_gram2_right_eq box12266_6_gram3_checked box12266_6_gram24_checked

private def box12266_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram1_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_6_gram29_run0 : Option (Grid 12) := box12266_6_gram29_run0Rows.map Grid.ofRows
private theorem box12266_6_gram29_run0_eq : (box12266_6_gram1_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_6_gram29_run0 := by decide +kernel

private theorem box12266_6_gram29_run : box12266_6_gram1_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_6_gram29_run0 :=
  box12266_6_gram29_run0_eq

private def box12266_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram29_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box12266_6_gram29_left : Option (Grid 12) := box12266_6_gram29_leftRows.map Grid.ofRows
private theorem box12266_6_gram29_left_eq : splitChild? row12266Orientation.signs box12266_6_gram29_run0 0 0 4 6 (-113219021286511) false = box12266_6_gram29_left := by decide +kernel

private def box12266_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram29_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box12266_6_gram29_right : Option (Grid 12) := box12266_6_gram29_rightRows.map Grid.ofRows
private theorem box12266_6_gram29_right_eq : splitChild? row12266Orientation.signs box12266_6_gram29_run0 0 0 4 6 (-113219021286511) true = box12266_6_gram29_right := by decide +kernel

private theorem box12266_6_gram30_run : box12266_6_gram29_left.bind (run row12266Orientation.signs 0 0x0) = box12266_6_gram29_left :=
  run_from_zero row12266Orientation.signs 0 box12266_6_gram29_left

private def box12266_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram29_left 0 0 3 6 (159796477886776) false).map Grid.toRows)
private def box12266_6_gram30_left : Option (Grid 12) := box12266_6_gram30_leftRows.map Grid.ofRows
private theorem box12266_6_gram30_left_eq : splitChild? row12266Orientation.signs box12266_6_gram29_left 0 0 3 6 (159796477886776) false = box12266_6_gram30_left := by decide +kernel

private def box12266_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram29_left 0 0 3 6 (159796477886776) true).map Grid.toRows)
private def box12266_6_gram30_right : Option (Grid 12) := box12266_6_gram30_rightRows.map Grid.ofRows
private theorem box12266_6_gram30_right_eq : splitChild? row12266Orientation.signs box12266_6_gram29_left 0 0 3 6 (159796477886776) true = box12266_6_gram30_right := by decide +kernel

private def box12266_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram30_left.bind (run row12266Orientation.signs 2 0xa3767063))).map Grid.toRows)
private def box12266_6_gram31_run0 : Option (Grid 12) := box12266_6_gram31_run0Rows.map Grid.ofRows
private theorem box12266_6_gram31_run0_eq : (box12266_6_gram30_left.bind (run row12266Orientation.signs 2 0xa3767063)) = box12266_6_gram31_run0 := by decide +kernel

private theorem box12266_6_gram31_run : box12266_6_gram30_left.bind (run row12266Orientation.signs 2 0xa3767063) = box12266_6_gram31_run0 :=
  box12266_6_gram31_run0_eq

private def box12266_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram31_run0 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box12266_6_gram31_left : Option (Grid 12) := box12266_6_gram31_leftRows.map Grid.ofRows
private theorem box12266_6_gram31_left_eq : splitChild? row12266Orientation.signs box12266_6_gram31_run0 0 0 3 4 (66641564686244) false = box12266_6_gram31_left := by decide +kernel

private def box12266_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram31_run0 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box12266_6_gram31_right : Option (Grid 12) := box12266_6_gram31_rightRows.map Grid.ofRows
private theorem box12266_6_gram31_right_eq : splitChild? row12266Orientation.signs box12266_6_gram31_run0 0 0 3 4 (66641564686244) true = box12266_6_gram31_right := by decide +kernel

private def box12266_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram31_left.bind (run row12266Orientation.signs 1 0x7431))).map Grid.toRows)
private def box12266_6_gram32_run0 : Option (Grid 12) := box12266_6_gram32_run0Rows.map Grid.ofRows
private theorem box12266_6_gram32_run0_eq : (box12266_6_gram31_left.bind (run row12266Orientation.signs 1 0x7431)) = box12266_6_gram32_run0 := by decide +kernel

private theorem box12266_6_gram32_run : box12266_6_gram31_left.bind (run row12266Orientation.signs 1 0x7431) = box12266_6_gram32_run0 :=
  box12266_6_gram32_run0_eq

private def box12266_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram32_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12266_6_gram32_left : Option (Grid 12) := box12266_6_gram32_leftRows.map Grid.ofRows
private theorem box12266_6_gram32_left_eq : splitChild? row12266Orientation.signs box12266_6_gram32_run0 0 0 4 6 (-159796477886777) false = box12266_6_gram32_left := by decide +kernel

private def box12266_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram32_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12266_6_gram32_right : Option (Grid 12) := box12266_6_gram32_rightRows.map Grid.ofRows
private theorem box12266_6_gram32_right_eq : splitChild? row12266Orientation.signs box12266_6_gram32_run0 0 0 4 6 (-159796477886777) true = box12266_6_gram32_right := by decide +kernel

private def box12266_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram32_left.bind (run row12266Orientation.signs 26 0x423142302130321032a9439774a693a6a376a793a943a342213093a6429632a492a3a94393a64296a376a39492a642a6a796a964))).map Grid.toRows)
private def box12266_6_gram33_run0 : Option (Grid 12) := box12266_6_gram33_run0Rows.map Grid.ofRows
private theorem box12266_6_gram33_run0_eq : (box12266_6_gram32_left.bind (run row12266Orientation.signs 26 0x423142302130321032a9439774a693a6a376a793a943a342213093a6429632a492a3a94393a64296a376a39492a642a6a796a964)) = box12266_6_gram33_run0 := by decide +kernel

private theorem box12266_6_gram33_run : box12266_6_gram32_left.bind (run row12266Orientation.signs 26 0x423142302130321032a9439774a693a6a376a793a943a342213093a6429632a492a3a94393a64296a376a39492a642a6a796a964) = box12266_6_gram33_run0 :=
  box12266_6_gram33_run0_eq

def box12266_6_gram33 : Tree 12 := .close 26 0x423142302130321032a9439774a693a6a376a793a943a342213093a6429632a492a3a94393a64296a376a39492a642a6a796a964
private theorem box12266_6_gram33_checked : box12266_6_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram33_run (by decide +kernel)

private def box12266_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram32_right.bind (run row12266Orientation.signs 13 0xa37663a4a794a394a96464a3a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_6_gram34_run0 : Option (Grid 12) := box12266_6_gram34_run0Rows.map Grid.ofRows
private theorem box12266_6_gram34_run0_eq : (box12266_6_gram32_right.bind (run row12266Orientation.signs 13 0xa37663a4a794a394a96464a3a376a794a39474a693a6a394a964)) = box12266_6_gram34_run0 := by decide +kernel

private theorem box12266_6_gram34_run : box12266_6_gram32_right.bind (run row12266Orientation.signs 13 0xa37663a4a794a394a96464a3a376a794a39474a693a6a394a964) = box12266_6_gram34_run0 :=
  box12266_6_gram34_run0_eq

def box12266_6_gram34 : Tree 12 := .close 13 0xa37663a4a794a394a96464a3a376a794a39474a693a6a394a964
private theorem box12266_6_gram34_checked : box12266_6_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram34_run (by decide +kernel)

def box12266_6_gram32 : Tree 12 := .split 1 0x7431 4 6 (-159796477886777) box12266_6_gram33 box12266_6_gram34
private theorem box12266_6_gram32_checked : box12266_6_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram32_run box12266_6_gram32_left_eq box12266_6_gram32_right_eq box12266_6_gram33_checked box12266_6_gram34_checked

private def box12266_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram31_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_6_gram35_run0 : Option (Grid 12) := box12266_6_gram35_run0Rows.map Grid.ofRows
private theorem box12266_6_gram35_run0_eq : (box12266_6_gram31_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_6_gram35_run0 := by decide +kernel

private theorem box12266_6_gram35_run : box12266_6_gram31_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_6_gram35_run0 :=
  box12266_6_gram35_run0_eq

private def box12266_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram35_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box12266_6_gram35_left : Option (Grid 12) := box12266_6_gram35_leftRows.map Grid.ofRows
private theorem box12266_6_gram35_left_eq : splitChild? row12266Orientation.signs box12266_6_gram35_run0 0 0 4 6 (-159796477886777) false = box12266_6_gram35_left := by decide +kernel

private def box12266_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram35_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box12266_6_gram35_right : Option (Grid 12) := box12266_6_gram35_rightRows.map Grid.ofRows
private theorem box12266_6_gram35_right_eq : splitChild? row12266Orientation.signs box12266_6_gram35_run0 0 0 4 6 (-159796477886777) true = box12266_6_gram35_right := by decide +kernel

private def box12266_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram35_left.bind (run row12266Orientation.signs 32 0x3276729442a374a2a3727240324074a672634263a3427042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964))).map Grid.toRows)
private def box12266_6_gram36_run0 : Option (Grid 12) := box12266_6_gram36_run0Rows.map Grid.ofRows
private theorem box12266_6_gram36_run0_eq : (box12266_6_gram35_left.bind (run row12266Orientation.signs 32 0x3276729442a374a2a3727240324074a672634263a3427042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964)) = box12266_6_gram36_run0 := by decide +kernel

private theorem box12266_6_gram36_run : box12266_6_gram35_left.bind (run row12266Orientation.signs 32 0x3276729442a374a2a3727240324074a672634263a3427042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964) = box12266_6_gram36_run0 :=
  box12266_6_gram36_run0_eq

def box12266_6_gram36 : Tree 12 := .close 32 0x3276729442a374a2a3727240324074a672634263a3427042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964
private theorem box12266_6_gram36_checked : box12266_6_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram36_run (by decide +kernel)

private def box12266_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram35_right.bind (run row12266Orientation.signs 2 0x4296a964))).map Grid.toRows)
private def box12266_6_gram37_run0 : Option (Grid 12) := box12266_6_gram37_run0Rows.map Grid.ofRows
private theorem box12266_6_gram37_run0_eq : (box12266_6_gram35_right.bind (run row12266Orientation.signs 2 0x4296a964)) = box12266_6_gram37_run0 := by decide +kernel

private theorem box12266_6_gram37_run : box12266_6_gram35_right.bind (run row12266Orientation.signs 2 0x4296a964) = box12266_6_gram37_run0 :=
  box12266_6_gram37_run0_eq

private def box12266_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram37_run0 0 0 3 4 (89930292986377) false).map Grid.toRows)
private def box12266_6_gram37_left : Option (Grid 12) := box12266_6_gram37_leftRows.map Grid.ofRows
private theorem box12266_6_gram37_left_eq : splitChild? row12266Orientation.signs box12266_6_gram37_run0 0 0 3 4 (89930292986377) false = box12266_6_gram37_left := by decide +kernel

private def box12266_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram37_run0 0 0 3 4 (89930292986377) true).map Grid.toRows)
private def box12266_6_gram37_right : Option (Grid 12) := box12266_6_gram37_rightRows.map Grid.ofRows
private theorem box12266_6_gram37_right_eq : splitChild? row12266Orientation.signs box12266_6_gram37_run0 0 0 3 4 (89930292986377) true = box12266_6_gram37_right := by decide +kernel

private def box12266_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram37_left.bind (run row12266Orientation.signs 17 0xa3424231324021304296a37692767263a732324042969276a3947263324042104031))).map Grid.toRows)
private def box12266_6_gram38_run0 : Option (Grid 12) := box12266_6_gram38_run0Rows.map Grid.ofRows
private theorem box12266_6_gram38_run0_eq : (box12266_6_gram37_left.bind (run row12266Orientation.signs 17 0xa3424231324021304296a37692767263a732324042969276a3947263324042104031)) = box12266_6_gram38_run0 := by decide +kernel

private theorem box12266_6_gram38_run : box12266_6_gram37_left.bind (run row12266Orientation.signs 17 0xa3424231324021304296a37692767263a732324042969276a3947263324042104031) = box12266_6_gram38_run0 :=
  box12266_6_gram38_run0_eq

def box12266_6_gram38 : Tree 12 := .close 17 0xa3424231324021304296a37692767263a732324042969276a3947263324042104031
private theorem box12266_6_gram38_checked : box12266_6_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram38_run (by decide +kernel)

private def box12266_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram37_right.bind (run row12266Orientation.signs 20 0x7432724032407420431074a67263a732423140313240213042969276a39472633240431042104031))).map Grid.toRows)
private def box12266_6_gram39_run0 : Option (Grid 12) := box12266_6_gram39_run0Rows.map Grid.ofRows
private theorem box12266_6_gram39_run0_eq : (box12266_6_gram37_right.bind (run row12266Orientation.signs 20 0x7432724032407420431074a67263a732423140313240213042969276a39472633240431042104031)) = box12266_6_gram39_run0 := by decide +kernel

private theorem box12266_6_gram39_run : box12266_6_gram37_right.bind (run row12266Orientation.signs 20 0x7432724032407420431074a67263a732423140313240213042969276a39472633240431042104031) = box12266_6_gram39_run0 :=
  box12266_6_gram39_run0_eq

def box12266_6_gram39 : Tree 12 := .close 20 0x7432724032407420431074a67263a732423140313240213042969276a39472633240431042104031
private theorem box12266_6_gram39_checked : box12266_6_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram39_run (by decide +kernel)

def box12266_6_gram37 : Tree 12 := .split 2 0x4296a964 3 4 (89930292986377) box12266_6_gram38 box12266_6_gram39
private theorem box12266_6_gram37_checked : box12266_6_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram37_run box12266_6_gram37_left_eq box12266_6_gram37_right_eq box12266_6_gram38_checked box12266_6_gram39_checked

def box12266_6_gram35 : Tree 12 := .split 1 0x4031 4 6 (-159796477886777) box12266_6_gram36 box12266_6_gram37
private theorem box12266_6_gram35_checked : box12266_6_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram35_run box12266_6_gram35_left_eq box12266_6_gram35_right_eq box12266_6_gram36_checked box12266_6_gram37_checked

def box12266_6_gram31 : Tree 12 := .split 2 0xa3767063 3 4 (66641564686244) box12266_6_gram32 box12266_6_gram35
private theorem box12266_6_gram31_checked : box12266_6_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram31_run box12266_6_gram31_left_eq box12266_6_gram31_right_eq box12266_6_gram32_checked box12266_6_gram35_checked

private def box12266_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram30_right.bind (run row12266Orientation.signs 18 0x932121303210219791a4a972a17291729271726121303210726361302130937632766083))).map Grid.toRows)
private def box12266_6_gram40_run0 : Option (Grid 12) := box12266_6_gram40_run0Rows.map Grid.ofRows
private theorem box12266_6_gram40_run0_eq : (box12266_6_gram30_right.bind (run row12266Orientation.signs 18 0x932121303210219791a4a972a17291729271726121303210726361302130937632766083)) = box12266_6_gram40_run0 := by decide +kernel

private theorem box12266_6_gram40_run : box12266_6_gram30_right.bind (run row12266Orientation.signs 18 0x932121303210219791a4a972a17291729271726121303210726361302130937632766083) = box12266_6_gram40_run0 :=
  box12266_6_gram40_run0_eq

def box12266_6_gram40 : Tree 12 := .close 18 0x932121303210219791a4a972a17291729271726121303210726361302130937632766083
private theorem box12266_6_gram40_checked : box12266_6_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram40_run (by decide +kernel)

def box12266_6_gram30 : Tree 12 := .split 0 0x0 3 6 (159796477886776) box12266_6_gram31 box12266_6_gram40
private theorem box12266_6_gram30_checked : box12266_6_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram30_run box12266_6_gram30_left_eq box12266_6_gram30_right_eq box12266_6_gram31_checked box12266_6_gram40_checked

private def box12266_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram29_right.bind (run row12266Orientation.signs 3 0x42a67496a964))).map Grid.toRows)
private def box12266_6_gram41_run0 : Option (Grid 12) := box12266_6_gram41_run0Rows.map Grid.ofRows
private theorem box12266_6_gram41_run0_eq : (box12266_6_gram29_right.bind (run row12266Orientation.signs 3 0x42a67496a964)) = box12266_6_gram41_run0 := by decide +kernel

private theorem box12266_6_gram41_run : box12266_6_gram29_right.bind (run row12266Orientation.signs 3 0x42a67496a964) = box12266_6_gram41_run0 :=
  box12266_6_gram41_run0_eq

private def box12266_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram41_run0 0 0 3 6 (159796477886776) false).map Grid.toRows)
private def box12266_6_gram41_left : Option (Grid 12) := box12266_6_gram41_leftRows.map Grid.ofRows
private theorem box12266_6_gram41_left_eq : splitChild? row12266Orientation.signs box12266_6_gram41_run0 0 0 3 6 (159796477886776) false = box12266_6_gram41_left := by decide +kernel

private def box12266_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram41_run0 0 0 3 6 (159796477886776) true).map Grid.toRows)
private def box12266_6_gram41_right : Option (Grid 12) := box12266_6_gram41_rightRows.map Grid.ofRows
private theorem box12266_6_gram41_right_eq : splitChild? row12266Orientation.signs box12266_6_gram41_run0 0 0 3 6 (159796477886776) true = box12266_6_gram41_right := by decide +kernel

private def box12266_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram41_left.bind (run row12266Orientation.signs 2 0xa3767063))).map Grid.toRows)
private def box12266_6_gram42_run0 : Option (Grid 12) := box12266_6_gram42_run0Rows.map Grid.ofRows
private theorem box12266_6_gram42_run0_eq : (box12266_6_gram41_left.bind (run row12266Orientation.signs 2 0xa3767063)) = box12266_6_gram42_run0 := by decide +kernel

private theorem box12266_6_gram42_run : box12266_6_gram41_left.bind (run row12266Orientation.signs 2 0xa3767063) = box12266_6_gram42_run0 :=
  box12266_6_gram42_run0_eq

private def box12266_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram42_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box12266_6_gram42_left : Option (Grid 12) := box12266_6_gram42_leftRows.map Grid.ofRows
private theorem box12266_6_gram42_left_eq : splitChild? row12266Orientation.signs box12266_6_gram42_run0 0 0 4 6 (-66641564686245) false = box12266_6_gram42_left := by decide +kernel

private def box12266_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram42_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box12266_6_gram42_right : Option (Grid 12) := box12266_6_gram42_rightRows.map Grid.ofRows
private theorem box12266_6_gram42_right_eq : splitChild? row12266Orientation.signs box12266_6_gram42_run0 0 0 4 6 (-66641564686245) true = box12266_6_gram42_right := by decide +kernel

private def box12266_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram42_left.bind (run row12266Orientation.signs 1 0xa194))).map Grid.toRows)
private def box12266_6_gram43_run0 : Option (Grid 12) := box12266_6_gram43_run0Rows.map Grid.ofRows
private theorem box12266_6_gram43_run0_eq : (box12266_6_gram42_left.bind (run row12266Orientation.signs 1 0xa194)) = box12266_6_gram43_run0 := by decide +kernel

private theorem box12266_6_gram43_run : box12266_6_gram42_left.bind (run row12266Orientation.signs 1 0xa194) = box12266_6_gram43_run0 :=
  box12266_6_gram43_run0_eq

private def box12266_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram43_run0 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box12266_6_gram43_left : Option (Grid 12) := box12266_6_gram43_leftRows.map Grid.ofRows
private theorem box12266_6_gram43_left_eq : splitChild? row12266Orientation.signs box12266_6_gram43_run0 0 0 3 4 (66641564686244) false = box12266_6_gram43_left := by decide +kernel

private def box12266_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_6_gram43_run0 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box12266_6_gram43_right : Option (Grid 12) := box12266_6_gram43_rightRows.map Grid.ofRows
private theorem box12266_6_gram43_right_eq : splitChild? row12266Orientation.signs box12266_6_gram43_run0 0 0 3 4 (66641564686244) true = box12266_6_gram43_right := by decide +kernel

private def box12266_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram43_left.bind (run row12266Orientation.signs 8 0xa94393a643a6a376a794a39493647431))).map Grid.toRows)
private def box12266_6_gram44_run0 : Option (Grid 12) := box12266_6_gram44_run0Rows.map Grid.ofRows
private theorem box12266_6_gram44_run0_eq : (box12266_6_gram43_left.bind (run row12266Orientation.signs 8 0xa94393a643a6a376a794a39493647431)) = box12266_6_gram44_run0 := by decide +kernel

private theorem box12266_6_gram44_run : box12266_6_gram43_left.bind (run row12266Orientation.signs 8 0xa94393a643a6a376a794a39493647431) = box12266_6_gram44_run0 :=
  box12266_6_gram44_run0_eq

def box12266_6_gram44 : Tree 12 := .close 8 0xa94393a643a6a376a794a39493647431
private theorem box12266_6_gram44_checked : box12266_6_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box12266_6_gram44_run (by decide +kernel)

private def box12266_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram43_right.bind (run row12266Orientation.signs 25 0x7420421074a64296927672637043a73232402130421074a6a732a7213240213042969276a39472633240421093a6a3944031))).map Grid.toRows)
private def box12266_6_gram45_run0 : Option (Grid 12) := box12266_6_gram45_run0Rows.map Grid.ofRows
private theorem box12266_6_gram45_run0_eq : (box12266_6_gram43_right.bind (run row12266Orientation.signs 25 0x7420421074a64296927672637043a73232402130421074a6a732a7213240213042969276a39472633240421093a6a3944031)) = box12266_6_gram45_run0 := by decide +kernel

private theorem box12266_6_gram45_run : box12266_6_gram43_right.bind (run row12266Orientation.signs 25 0x7420421074a64296927672637043a73232402130421074a6a732a7213240213042969276a39472633240421093a6a3944031) = box12266_6_gram45_run0 :=
  box12266_6_gram45_run0_eq

def box12266_6_gram45 : Tree 12 := .close 25 0x7420421074a64296927672637043a73232402130421074a6a732a7213240213042969276a39472633240421093a6a3944031
private theorem box12266_6_gram45_checked : box12266_6_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram45_run (by decide +kernel)

def box12266_6_gram43 : Tree 12 := .split 1 0xa194 3 4 (66641564686244) box12266_6_gram44 box12266_6_gram45
private theorem box12266_6_gram43_checked : box12266_6_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram43_run box12266_6_gram43_left_eq box12266_6_gram43_right_eq box12266_6_gram44_checked box12266_6_gram45_checked

private def box12266_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram42_right.bind (run row12266Orientation.signs 11 0x643043206074607370434031437664a942a67496a964))).map Grid.toRows)
private def box12266_6_gram46_run0 : Option (Grid 12) := box12266_6_gram46_run0Rows.map Grid.ofRows
private theorem box12266_6_gram46_run0_eq : (box12266_6_gram42_right.bind (run row12266Orientation.signs 11 0x643043206074607370434031437664a942a67496a964)) = box12266_6_gram46_run0 := by decide +kernel

private theorem box12266_6_gram46_run : box12266_6_gram42_right.bind (run row12266Orientation.signs 11 0x643043206074607370434031437664a942a67496a964) = box12266_6_gram46_run0 :=
  box12266_6_gram46_run0_eq

def box12266_6_gram46 : Tree 12 := .close 11 0x643043206074607370434031437664a942a67496a964
private theorem box12266_6_gram46_checked : box12266_6_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram46_run (by decide +kernel)

def box12266_6_gram42 : Tree 12 := .split 2 0xa3767063 4 6 (-66641564686245) box12266_6_gram43 box12266_6_gram46
private theorem box12266_6_gram42_checked : box12266_6_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram42_run box12266_6_gram42_left_eq box12266_6_gram42_right_eq box12266_6_gram43_checked box12266_6_gram46_checked

private def box12266_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram41_right.bind (run row12266Orientation.signs 11 0xa194a172917272612130321072636130213032766083))).map Grid.toRows)
private def box12266_6_gram47_run0 : Option (Grid 12) := box12266_6_gram47_run0Rows.map Grid.ofRows
private theorem box12266_6_gram47_run0_eq : (box12266_6_gram41_right.bind (run row12266Orientation.signs 11 0xa194a172917272612130321072636130213032766083)) = box12266_6_gram47_run0 := by decide +kernel

private theorem box12266_6_gram47_run : box12266_6_gram41_right.bind (run row12266Orientation.signs 11 0xa194a172917272612130321072636130213032766083) = box12266_6_gram47_run0 :=
  box12266_6_gram47_run0_eq

def box12266_6_gram47 : Tree 12 := .close 11 0xa194a172917272612130321072636130213032766083
private theorem box12266_6_gram47_checked : box12266_6_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram47_run (by decide +kernel)

def box12266_6_gram41 : Tree 12 := .split 3 0x42a67496a964 3 6 (159796477886776) box12266_6_gram42 box12266_6_gram47
private theorem box12266_6_gram41_checked : box12266_6_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram41_run box12266_6_gram41_left_eq box12266_6_gram41_right_eq box12266_6_gram42_checked box12266_6_gram47_checked

def box12266_6_gram29 : Tree 12 := .split 1 0x9376 4 6 (-113219021286511) box12266_6_gram30 box12266_6_gram41
private theorem box12266_6_gram29_checked : box12266_6_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_6_gram29_run box12266_6_gram29_left_eq box12266_6_gram29_right_eq box12266_6_gram30_checked box12266_6_gram41_checked

def box12266_6_gram1 : Tree 12 := .split 2 0x74314031 3 6 (113219021286510) box12266_6_gram2 box12266_6_gram29
private theorem box12266_6_gram1_checked : box12266_6_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_6_gram1_run box12266_6_gram1_left_eq box12266_6_gram1_right_eq box12266_6_gram2_checked box12266_6_gram29_checked

private def box12266_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_6_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_6_gram48_run0 : Option (Grid 12) := box12266_6_gram48_run0Rows.map Grid.ofRows
private theorem box12266_6_gram48_run0_eq : (box12266_6_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_6_gram48_run0 := by decide +kernel

private theorem box12266_6_gram48_run : box12266_6_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_6_gram48_run0 :=
  box12266_6_gram48_run0_eq

def box12266_6_gram48 : Tree 12 := .close 1 0x3041
private theorem box12266_6_gram48_checked : box12266_6_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_6_gram48_run (by decide +kernel)

def box12266_6_gram0 : Tree 12 := .split 6 0x32102130321021303210a7b2 3 4 (113219021286510) box12266_6_gram1 box12266_6_gram48
private theorem box12266_6_gram0_checked : box12266_6_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_6_start = true :=
  Tree.checkToFrom_split_eq box12266_6_gram0_run box12266_6_gram0_left_eq box12266_6_gram0_right_eq box12266_6_gram1_checked box12266_6_gram48_checked

def box12266_6 : CoherenceTree 12 := .box box12266_6_gram0

theorem box12266_6_checked : box12266_6.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12266_6_gram0)
    box12266_6_start_eq box12266_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
