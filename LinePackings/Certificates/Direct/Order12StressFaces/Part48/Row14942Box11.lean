module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box14942_11_start : Option (Grid 12) := box14942_11_startRows.map Grid.ofRows
private theorem box14942_11_start_eq : (some (angleStart row14942Pattern row14942Cuts (207851678114774, 208221114021707))) = box14942_11_start := by decide +kernel

private def box14942_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_start.bind (run row14942Orientation.signs 8 0x21303210213032102130321072302130))).map Grid.toRows)
private def box14942_11_gram0_run0 : Option (Grid 12) := box14942_11_gram0_run0Rows.map Grid.ofRows
private theorem box14942_11_gram0_run0_eq : (box14942_11_start.bind (run row14942Orientation.signs 8 0x21303210213032102130321072302130)) = box14942_11_gram0_run0 := by decide +kernel

private theorem box14942_11_gram0_run : box14942_11_start.bind (run row14942Orientation.signs 8 0x21303210213032102130321072302130) = box14942_11_gram0_run0 :=
  box14942_11_gram0_run0_eq

private def box14942_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram0_run0 0 0 3 4 (113776093153319) false).map Grid.toRows)
private def box14942_11_gram0_left : Option (Grid 12) := box14942_11_gram0_leftRows.map Grid.ofRows
private theorem box14942_11_gram0_left_eq : splitChild? row14942Orientation.signs box14942_11_gram0_run0 0 0 3 4 (113776093153319) false = box14942_11_gram0_left := by decide +kernel

private def box14942_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram0_run0 0 0 3 4 (113776093153319) true).map Grid.toRows)
private def box14942_11_gram0_right : Option (Grid 12) := box14942_11_gram0_rightRows.map Grid.ofRows
private theorem box14942_11_gram0_right_eq : splitChild? row14942Orientation.signs box14942_11_gram0_run0 0 0 3 4 (113776093153319) true = box14942_11_gram0_right := by decide +kernel

private theorem box14942_11_gram1_run : box14942_11_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_11_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_11_gram0_left

private def box14942_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram0_left 0 0 3 4 (69636031779208) false).map Grid.toRows)
private def box14942_11_gram1_left : Option (Grid 12) := box14942_11_gram1_leftRows.map Grid.ofRows
private theorem box14942_11_gram1_left_eq : splitChild? row14942Orientation.signs box14942_11_gram0_left 0 0 3 4 (69636031779208) false = box14942_11_gram1_left := by decide +kernel

private def box14942_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram0_left 0 0 3 4 (69636031779208) true).map Grid.toRows)
private def box14942_11_gram1_right : Option (Grid 12) := box14942_11_gram1_rightRows.map Grid.ofRows
private theorem box14942_11_gram1_right_eq : splitChild? row14942Orientation.signs box14942_11_gram0_left 0 0 3 4 (69636031779208) true = box14942_11_gram1_right := by decide +kernel

private theorem box14942_11_gram2_run : box14942_11_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_11_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_11_gram1_left

private def box14942_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram1_left 0 0 3 4 (47566001092153) false).map Grid.toRows)
private def box14942_11_gram2_left : Option (Grid 12) := box14942_11_gram2_leftRows.map Grid.ofRows
private theorem box14942_11_gram2_left_eq : splitChild? row14942Orientation.signs box14942_11_gram1_left 0 0 3 4 (47566001092153) false = box14942_11_gram2_left := by decide +kernel

private def box14942_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram1_left 0 0 3 4 (47566001092153) true).map Grid.toRows)
private def box14942_11_gram2_right : Option (Grid 12) := box14942_11_gram2_rightRows.map Grid.ofRows
private theorem box14942_11_gram2_right_eq : splitChild? row14942Orientation.signs box14942_11_gram1_left 0 0 3 4 (47566001092153) true = box14942_11_gram2_right := by decide +kernel

private def box14942_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram2_left.bind (run row14942Orientation.signs 4 0xa041a143a0434031))).map Grid.toRows)
private def box14942_11_gram3_run0 : Option (Grid 12) := box14942_11_gram3_run0Rows.map Grid.ofRows
private theorem box14942_11_gram3_run0_eq : (box14942_11_gram2_left.bind (run row14942Orientation.signs 4 0xa041a143a0434031)) = box14942_11_gram3_run0 := by decide +kernel

private theorem box14942_11_gram3_run : box14942_11_gram2_left.bind (run row14942Orientation.signs 4 0xa041a143a0434031) = box14942_11_gram3_run0 :=
  box14942_11_gram3_run0_eq

private def box14942_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram3_run0 0 0 1 7 (51147778232861) false).map Grid.toRows)
private def box14942_11_gram3_left : Option (Grid 12) := box14942_11_gram3_leftRows.map Grid.ofRows
private theorem box14942_11_gram3_left_eq : splitChild? row14942Orientation.signs box14942_11_gram3_run0 0 0 1 7 (51147778232861) false = box14942_11_gram3_left := by decide +kernel

private def box14942_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram3_run0 0 0 1 7 (51147778232861) true).map Grid.toRows)
private def box14942_11_gram3_right : Option (Grid 12) := box14942_11_gram3_rightRows.map Grid.ofRows
private theorem box14942_11_gram3_right_eq : splitChild? row14942Orientation.signs box14942_11_gram3_run0 0 0 1 7 (51147778232861) true = box14942_11_gram3_right := by decide +kernel

private def box14942_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram3_left.bind (run row14942Orientation.signs 9 0xb971b871b987b387819391738073b8717031))).map Grid.toRows)
private def box14942_11_gram4_run0 : Option (Grid 12) := box14942_11_gram4_run0Rows.map Grid.ofRows
private theorem box14942_11_gram4_run0_eq : (box14942_11_gram3_left.bind (run row14942Orientation.signs 9 0xb971b871b987b387819391738073b8717031)) = box14942_11_gram4_run0 := by decide +kernel

private theorem box14942_11_gram4_run : box14942_11_gram3_left.bind (run row14942Orientation.signs 9 0xb971b871b987b387819391738073b8717031) = box14942_11_gram4_run0 :=
  box14942_11_gram4_run0_eq

private def box14942_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram4_run0 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box14942_11_gram4_left : Option (Grid 12) := box14942_11_gram4_leftRows.map Grid.ofRows
private theorem box14942_11_gram4_left_eq : splitChild? row14942Orientation.signs box14942_11_gram4_run0 0 0 3 4 (36530985748625) false = box14942_11_gram4_left := by decide +kernel

private def box14942_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram4_run0 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box14942_11_gram4_right : Option (Grid 12) := box14942_11_gram4_rightRows.map Grid.ofRows
private theorem box14942_11_gram4_right_eq : splitChild? row14942Orientation.signs box14942_11_gram4_run0 0 0 3 4 (36530985748625) true = box14942_11_gram4_right := by decide +kernel

private def box14942_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram4_left.bind (run row14942Orientation.signs 32 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6b2a64253ba81a781a081a8903240a197a7b44253ba81a781a081a8903240a798a8934253a143a043a0417430421075b8a3b4ba53b543a143b341a34174314031))).map Grid.toRows)
private def box14942_11_gram5_run0 : Option (Grid 12) := box14942_11_gram5_run0Rows.map Grid.ofRows
private theorem box14942_11_gram5_run0_eq : (box14942_11_gram4_left.bind (run row14942Orientation.signs 32 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6b2a64253ba81a781a081a8903240a197a7b44253ba81a781a081a8903240a798a8934253a143a043a0417430421075b8a3b4ba53b543a143b341a34174314031)) = box14942_11_gram5_run0 := by decide +kernel

private def box14942_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram5_run0.bind (run row14942Orientation.signs 32 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6))).map Grid.toRows)
private def box14942_11_gram5_run32 : Option (Grid 12) := box14942_11_gram5_run32Rows.map Grid.ofRows
private theorem box14942_11_gram5_run32_eq : (box14942_11_gram5_run0.bind (run row14942Orientation.signs 32 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6)) = box14942_11_gram5_run32 := by decide +kernel

private def box14942_11_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram5_run32.bind (run row14942Orientation.signs 2 0x91a7a197))).map Grid.toRows)
private def box14942_11_gram5_run64 : Option (Grid 12) := box14942_11_gram5_run64Rows.map Grid.ofRows
private theorem box14942_11_gram5_run64_eq : (box14942_11_gram5_run32.bind (run row14942Orientation.signs 2 0x91a7a197)) = box14942_11_gram5_run64 := by decide +kernel

private theorem box14942_11_gram5_run : box14942_11_gram4_left.bind (run row14942Orientation.signs 66 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6b2a64253ba81a781a081a8903240a197a7b44253ba81a781a081a8903240a798a8934253a143a043a0417430421075b8a3b4ba53b543a143b341a34174314031) = box14942_11_gram5_run64 :=
  run_from_eq row14942Orientation.signs 32 34 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6b2a64253ba81a781a081a8903240a197a7b44253ba81a781a081a8903240a798a8934253a143a043a0417430421075b8a3b4ba53b543a143b341a34174314031 box14942_11_gram5_run0_eq (run_from_eq row14942Orientation.signs 32 2 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6 box14942_11_gram5_run32_eq (box14942_11_gram5_run64_eq))

def box14942_11_gram5 : Tree 12 := .close 66 0x91a7a197a7b4749394a0a097a7b4743272b1b27172a032402130a2b6b2a64253ba81a081b271a89032402130a197a2b6b2a672534253ba81a781a081a8903240a197a2b6b2a64253ba81a781a081a8903240a197a7b44253ba81a781a081a8903240a798a8934253a143a043a0417430421075b8a3b4ba53b543a143b341a34174314031
private theorem box14942_11_gram5_checked : box14942_11_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box14942_11_gram5_run (by decide +kernel)

private def box14942_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram4_right.bind (run row14942Orientation.signs 27 0x43a994b7a3b4b9a4ba427432b271a2417231423132402130321021434231324021303210425332402140743042109483425394314031))).map Grid.toRows)
private def box14942_11_gram6_run0 : Option (Grid 12) := box14942_11_gram6_run0Rows.map Grid.ofRows
private theorem box14942_11_gram6_run0_eq : (box14942_11_gram4_right.bind (run row14942Orientation.signs 27 0x43a994b7a3b4b9a4ba427432b271a2417231423132402130321021434231324021303210425332402140743042109483425394314031)) = box14942_11_gram6_run0 := by decide +kernel

private theorem box14942_11_gram6_run : box14942_11_gram4_right.bind (run row14942Orientation.signs 27 0x43a994b7a3b4b9a4ba427432b271a2417231423132402130321021434231324021303210425332402140743042109483425394314031) = box14942_11_gram6_run0 :=
  box14942_11_gram6_run0_eq

def box14942_11_gram6 : Tree 12 := .close 27 0x43a994b7a3b4b9a4ba427432b271a2417231423132402130321021434231324021303210425332402140743042109483425394314031
private theorem box14942_11_gram6_checked : box14942_11_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box14942_11_gram6_run (by decide +kernel)

def box14942_11_gram4 : Tree 12 := .split 9 0xb971b871b987b387819391738073b8717031 3 4 (36530985748625) box14942_11_gram5 box14942_11_gram6
private theorem box14942_11_gram4_checked : box14942_11_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box14942_11_gram4_run box14942_11_gram4_left_eq box14942_11_gram4_right_eq box14942_11_gram5_checked box14942_11_gram6_checked

private def box14942_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram3_right.bind (run row14942Orientation.signs 25 0x95a8a081a197a7b4a3b4a791ba81a890a798a081a8907493b381b971a84194318431b9878193917390738073b87174317031))).map Grid.toRows)
private def box14942_11_gram7_run0 : Option (Grid 12) := box14942_11_gram7_run0Rows.map Grid.ofRows
private theorem box14942_11_gram7_run0_eq : (box14942_11_gram3_right.bind (run row14942Orientation.signs 25 0x95a8a081a197a7b4a3b4a791ba81a890a798a081a8907493b381b971a84194318431b9878193917390738073b87174317031)) = box14942_11_gram7_run0 := by decide +kernel

private theorem box14942_11_gram7_run : box14942_11_gram3_right.bind (run row14942Orientation.signs 25 0x95a8a081a197a7b4a3b4a791ba81a890a798a081a8907493b381b971a84194318431b9878193917390738073b87174317031) = box14942_11_gram7_run0 :=
  box14942_11_gram7_run0_eq

private def box14942_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram7_run0 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box14942_11_gram7_left : Option (Grid 12) := box14942_11_gram7_leftRows.map Grid.ofRows
private theorem box14942_11_gram7_left_eq : splitChild? row14942Orientation.signs box14942_11_gram7_run0 0 0 3 4 (36530985748625) false = box14942_11_gram7_left := by decide +kernel

private def box14942_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_11_gram7_run0 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box14942_11_gram7_right : Option (Grid 12) := box14942_11_gram7_rightRows.map Grid.ofRows
private theorem box14942_11_gram7_right_eq : splitChild? row14942Orientation.signs box14942_11_gram7_run0 0 0 3 4 (36530985748625) true = box14942_11_gram7_right := by decide +kernel

private def box14942_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram7_left.bind (run row14942Orientation.signs 27 0x83b7b8a5ba85b3a4b584b8548493a54394a0a890a3985398a897a097a7b4a3b47493b5439543a043ba81a081b341943174314031a890))).map Grid.toRows)
private def box14942_11_gram8_run0 : Option (Grid 12) := box14942_11_gram8_run0Rows.map Grid.ofRows
private theorem box14942_11_gram8_run0_eq : (box14942_11_gram7_left.bind (run row14942Orientation.signs 27 0x83b7b8a5ba85b3a4b584b8548493a54394a0a890a3985398a897a097a7b4a3b47493b5439543a043ba81a081b341943174314031a890)) = box14942_11_gram8_run0 := by decide +kernel

private theorem box14942_11_gram8_run : box14942_11_gram7_left.bind (run row14942Orientation.signs 27 0x83b7b8a5ba85b3a4b584b8548493a54394a0a890a3985398a897a097a7b4a3b47493b5439543a043ba81a081b341943174314031a890) = box14942_11_gram8_run0 :=
  box14942_11_gram8_run0_eq

def box14942_11_gram8 : Tree 12 := .close 27 0x83b7b8a5ba85b3a4b584b8548493a54394a0a890a3985398a897a097a7b4a3b47493b5439543a043ba81a081b341943174314031a890
private theorem box14942_11_gram8_checked : box14942_11_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box14942_11_gram8_run (by decide +kernel)

private def box14942_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram7_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431))).map Grid.toRows)
private def box14942_11_gram9_run0 : Option (Grid 12) := box14942_11_gram9_run0Rows.map Grid.ofRows
private theorem box14942_11_gram9_run0_eq : (box14942_11_gram7_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431)) = box14942_11_gram9_run0 := by decide +kernel

private theorem box14942_11_gram9_run : box14942_11_gram7_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431) = box14942_11_gram9_run0 :=
  box14942_11_gram9_run0_eq

def box14942_11_gram9 : Tree 12 := .close 4 0x91b7b197b9a49431
private theorem box14942_11_gram9_checked : box14942_11_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box14942_11_gram9_run (by decide +kernel)

def box14942_11_gram7 : Tree 12 := .split 25 0x95a8a081a197a7b4a3b4a791ba81a890a798a081a8907493b381b971a84194318431b9878193917390738073b87174317031 3 4 (36530985748625) box14942_11_gram8 box14942_11_gram9
private theorem box14942_11_gram7_checked : box14942_11_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box14942_11_gram7_run box14942_11_gram7_left_eq box14942_11_gram7_right_eq box14942_11_gram8_checked box14942_11_gram9_checked

def box14942_11_gram3 : Tree 12 := .split 4 0xa041a143a0434031 1 7 (51147778232861) box14942_11_gram4 box14942_11_gram7
private theorem box14942_11_gram3_checked : box14942_11_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_11_gram3_run box14942_11_gram3_left_eq box14942_11_gram3_right_eq box14942_11_gram4_checked box14942_11_gram7_checked

private def box14942_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram2_right.bind (run row14942Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box14942_11_gram10_run0 : Option (Grid 12) := box14942_11_gram10_run0Rows.map Grid.ofRows
private theorem box14942_11_gram10_run0_eq : (box14942_11_gram2_right.bind (run row14942Orientation.signs 3 0x432042534031)) = box14942_11_gram10_run0 := by decide +kernel

private theorem box14942_11_gram10_run : box14942_11_gram2_right.bind (run row14942Orientation.signs 3 0x432042534031) = box14942_11_gram10_run0 :=
  box14942_11_gram10_run0_eq

def box14942_11_gram10 : Tree 12 := .close 3 0x432042534031
private theorem box14942_11_gram10_checked : box14942_11_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box14942_11_gram10_run (by decide +kernel)

def box14942_11_gram2 : Tree 12 := .split 0 0x0 3 4 (47566001092153) box14942_11_gram3 box14942_11_gram10
private theorem box14942_11_gram2_checked : box14942_11_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_11_gram2_run box14942_11_gram2_left_eq box14942_11_gram2_right_eq box14942_11_gram3_checked box14942_11_gram10_checked

private def box14942_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_11_gram11_run0 : Option (Grid 12) := box14942_11_gram11_run0Rows.map Grid.ofRows
private theorem box14942_11_gram11_run0_eq : (box14942_11_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_11_gram11_run0 := by decide +kernel

private theorem box14942_11_gram11_run : box14942_11_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_11_gram11_run0 :=
  box14942_11_gram11_run0_eq

def box14942_11_gram11 : Tree 12 := .close 2 0x43204031
private theorem box14942_11_gram11_checked : box14942_11_gram11.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_11_gram11_run (by decide +kernel)

def box14942_11_gram1 : Tree 12 := .split 0 0x0 3 4 (69636031779208) box14942_11_gram2 box14942_11_gram11
private theorem box14942_11_gram1_checked : box14942_11_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_11_gram1_run box14942_11_gram1_left_eq box14942_11_gram1_right_eq box14942_11_gram2_checked box14942_11_gram11_checked

private def box14942_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_11_gram0_right.bind (run row14942Orientation.signs 1 0x3041))).map Grid.toRows)
private def box14942_11_gram12_run0 : Option (Grid 12) := box14942_11_gram12_run0Rows.map Grid.ofRows
private theorem box14942_11_gram12_run0_eq : (box14942_11_gram0_right.bind (run row14942Orientation.signs 1 0x3041)) = box14942_11_gram12_run0 := by decide +kernel

private theorem box14942_11_gram12_run : box14942_11_gram0_right.bind (run row14942Orientation.signs 1 0x3041) = box14942_11_gram12_run0 :=
  box14942_11_gram12_run0_eq

def box14942_11_gram12 : Tree 12 := .close 1 0x3041
private theorem box14942_11_gram12_checked : box14942_11_gram12.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_11_gram12_run (by decide +kernel)

def box14942_11_gram0 : Tree 12 := .split 8 0x21303210213032102130321072302130 3 4 (113776093153319) box14942_11_gram1 box14942_11_gram12
private theorem box14942_11_gram0_checked : box14942_11_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_11_start = true :=
  Tree.checkToFrom_split_eq box14942_11_gram0_run box14942_11_gram0_left_eq box14942_11_gram0_right_eq box14942_11_gram1_checked box14942_11_gram12_checked

def box14942_11 : CoherenceTree 12 := .box box14942_11_gram0

theorem box14942_11_checked : box14942_11.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box14942_11_gram0)
    box14942_11_start_eq box14942_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
