module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box14942_12_start : Option (Grid 12) := box14942_12_startRows.map Grid.ofRows
private theorem box14942_12_start_eq : (some (angleStart row14942Pattern row14942Cuts (208221114021707, 208590549928640))) = box14942_12_start := by decide +kernel

private def box14942_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_start.bind (run row14942Orientation.signs 5 0x32109280723021303210))).map Grid.toRows)
private def box14942_12_gram0_run0 : Option (Grid 12) := box14942_12_gram0_run0Rows.map Grid.ofRows
private theorem box14942_12_gram0_run0_eq : (box14942_12_start.bind (run row14942Orientation.signs 5 0x32109280723021303210)) = box14942_12_gram0_run0 := by decide +kernel

private theorem box14942_12_gram0_run : box14942_12_start.bind (run row14942Orientation.signs 5 0x32109280723021303210) = box14942_12_gram0_run0 :=
  box14942_12_gram0_run0_eq

private def box14942_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram0_run0 0 0 3 4 (113861550204089) false).map Grid.toRows)
private def box14942_12_gram0_left : Option (Grid 12) := box14942_12_gram0_leftRows.map Grid.ofRows
private theorem box14942_12_gram0_left_eq : splitChild? row14942Orientation.signs box14942_12_gram0_run0 0 0 3 4 (113861550204089) false = box14942_12_gram0_left := by decide +kernel

private def box14942_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram0_run0 0 0 3 4 (113861550204089) true).map Grid.toRows)
private def box14942_12_gram0_right : Option (Grid 12) := box14942_12_gram0_rightRows.map Grid.ofRows
private theorem box14942_12_gram0_right_eq : splitChild? row14942Orientation.signs box14942_12_gram0_run0 0 0 3 4 (113861550204089) true = box14942_12_gram0_right := by decide +kernel

private theorem box14942_12_gram1_run : box14942_12_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_12_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_12_gram0_left

private def box14942_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram0_left 0 0 3 4 (70224855844273) false).map Grid.toRows)
private def box14942_12_gram1_left : Option (Grid 12) := box14942_12_gram1_leftRows.map Grid.ofRows
private theorem box14942_12_gram1_left_eq : splitChild? row14942Orientation.signs box14942_12_gram0_left 0 0 3 4 (70224855844273) false = box14942_12_gram1_left := by decide +kernel

private def box14942_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram0_left 0 0 3 4 (70224855844273) true).map Grid.toRows)
private def box14942_12_gram1_right : Option (Grid 12) := box14942_12_gram1_rightRows.map Grid.ofRows
private theorem box14942_12_gram1_right_eq : splitChild? row14942Orientation.signs box14942_12_gram0_left 0 0 3 4 (70224855844273) true = box14942_12_gram1_right := by decide +kernel

private theorem box14942_12_gram2_run : box14942_12_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_12_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_12_gram1_left

private def box14942_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram1_left 0 0 3 4 (48406508664365) false).map Grid.toRows)
private def box14942_12_gram2_left : Option (Grid 12) := box14942_12_gram2_leftRows.map Grid.ofRows
private theorem box14942_12_gram2_left_eq : splitChild? row14942Orientation.signs box14942_12_gram1_left 0 0 3 4 (48406508664365) false = box14942_12_gram2_left := by decide +kernel

private def box14942_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram1_left 0 0 3 4 (48406508664365) true).map Grid.toRows)
private def box14942_12_gram2_right : Option (Grid 12) := box14942_12_gram2_rightRows.map Grid.ofRows
private theorem box14942_12_gram2_right_eq : splitChild? row14942Orientation.signs box14942_12_gram1_left 0 0 3 4 (48406508664365) true = box14942_12_gram2_right := by decide +kernel

private def box14942_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram2_left.bind (run row14942Orientation.signs 5 0xa143a043a341a0414031))).map Grid.toRows)
private def box14942_12_gram3_run0 : Option (Grid 12) := box14942_12_gram3_run0Rows.map Grid.ofRows
private theorem box14942_12_gram3_run0_eq : (box14942_12_gram2_left.bind (run row14942Orientation.signs 5 0xa143a043a341a0414031)) = box14942_12_gram3_run0 := by decide +kernel

private theorem box14942_12_gram3_run : box14942_12_gram2_left.bind (run row14942Orientation.signs 5 0xa143a043a341a0414031) = box14942_12_gram3_run0 :=
  box14942_12_gram3_run0_eq

private def box14942_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram3_run0 0 0 1 7 (52156982834565) false).map Grid.toRows)
private def box14942_12_gram3_left : Option (Grid 12) := box14942_12_gram3_leftRows.map Grid.ofRows
private theorem box14942_12_gram3_left_eq : splitChild? row14942Orientation.signs box14942_12_gram3_run0 0 0 1 7 (52156982834565) false = box14942_12_gram3_left := by decide +kernel

private def box14942_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram3_run0 0 0 1 7 (52156982834565) true).map Grid.toRows)
private def box14942_12_gram3_right : Option (Grid 12) := box14942_12_gram3_rightRows.map Grid.ofRows
private theorem box14942_12_gram3_right_eq : splitChild? row14942Orientation.signs box14942_12_gram3_run0 0 0 1 7 (52156982834565) true = box14942_12_gram3_right := by decide +kernel

private def box14942_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram3_left.bind (run row14942Orientation.signs 7 0xb971b987b38781939173b8717031))).map Grid.toRows)
private def box14942_12_gram4_run0 : Option (Grid 12) := box14942_12_gram4_run0Rows.map Grid.ofRows
private theorem box14942_12_gram4_run0_eq : (box14942_12_gram3_left.bind (run row14942Orientation.signs 7 0xb971b987b38781939173b8717031)) = box14942_12_gram4_run0 := by decide +kernel

private theorem box14942_12_gram4_run : box14942_12_gram3_left.bind (run row14942Orientation.signs 7 0xb971b987b38781939173b8717031) = box14942_12_gram4_run0 :=
  box14942_12_gram4_run0_eq

private def box14942_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram4_run0 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box14942_12_gram4_left : Option (Grid 12) := box14942_12_gram4_leftRows.map Grid.ofRows
private theorem box14942_12_gram4_left_eq : splitChild? row14942Orientation.signs box14942_12_gram4_run0 0 0 3 4 (37497335074411) false = box14942_12_gram4_left := by decide +kernel

private def box14942_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram4_run0 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box14942_12_gram4_right : Option (Grid 12) := box14942_12_gram4_rightRows.map Grid.ofRows
private theorem box14942_12_gram4_right_eq : splitChild? row14942Orientation.signs box14942_12_gram4_run0 0 0 3 4 (37497335074411) true = box14942_12_gram4_right := by decide +kernel

private def box14942_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram4_left.bind (run row14942Orientation.signs 18 0xa143a043a7b4a3b4ba81a890a043a0417430a3b4ba53a843b543a143b341a34184314031))).map Grid.toRows)
private def box14942_12_gram5_run0 : Option (Grid 12) := box14942_12_gram5_run0Rows.map Grid.ofRows
private theorem box14942_12_gram5_run0_eq : (box14942_12_gram4_left.bind (run row14942Orientation.signs 18 0xa143a043a7b4a3b4ba81a890a043a0417430a3b4ba53a843b543a143b341a34184314031)) = box14942_12_gram5_run0 := by decide +kernel

private theorem box14942_12_gram5_run : box14942_12_gram4_left.bind (run row14942Orientation.signs 18 0xa143a043a7b4a3b4ba81a890a043a0417430a3b4ba53a843b543a143b341a34184314031) = box14942_12_gram5_run0 :=
  box14942_12_gram5_run0_eq

private def box14942_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram5_run0 0 0 1 7 (41404800170166) false).map Grid.toRows)
private def box14942_12_gram5_left : Option (Grid 12) := box14942_12_gram5_leftRows.map Grid.ofRows
private theorem box14942_12_gram5_left_eq : splitChild? row14942Orientation.signs box14942_12_gram5_run0 0 0 1 7 (41404800170166) false = box14942_12_gram5_left := by decide +kernel

private def box14942_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram5_run0 0 0 1 7 (41404800170166) true).map Grid.toRows)
private def box14942_12_gram5_right : Option (Grid 12) := box14942_12_gram5_rightRows.map Grid.ofRows
private theorem box14942_12_gram5_right_eq : splitChild? row14942Orientation.signs box14942_12_gram5_run0 0 0 1 7 (41404800170166) true = box14942_12_gram5_right := by decide +kernel

private def box14942_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram5_left.bind (run row14942Orientation.signs 7 0x91a7a197a7b49173a7817431a890))).map Grid.toRows)
private def box14942_12_gram6_run0 : Option (Grid 12) := box14942_12_gram6_run0Rows.map Grid.ofRows
private theorem box14942_12_gram6_run0_eq : (box14942_12_gram5_left.bind (run row14942Orientation.signs 7 0x91a7a197a7b49173a7817431a890)) = box14942_12_gram6_run0 := by decide +kernel

private theorem box14942_12_gram6_run : box14942_12_gram5_left.bind (run row14942Orientation.signs 7 0x91a7a197a7b49173a7817431a890) = box14942_12_gram6_run0 :=
  box14942_12_gram6_run0_eq

def box14942_12_gram6 : Tree 12 := .close 7 0x91a7a197a7b49173a7817431a890
private theorem box14942_12_gram6_checked : box14942_12_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box14942_12_gram6_run (by decide +kernel)

private def box14942_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram5_right.bind (run row14942Orientation.signs 19 0xb8a4ba84849384b1ba81b87194a0a890a097a7b48193917390738073a781a08174317031a890))).map Grid.toRows)
private def box14942_12_gram7_run0 : Option (Grid 12) := box14942_12_gram7_run0Rows.map Grid.ofRows
private theorem box14942_12_gram7_run0_eq : (box14942_12_gram5_right.bind (run row14942Orientation.signs 19 0xb8a4ba84849384b1ba81b87194a0a890a097a7b48193917390738073a781a08174317031a890)) = box14942_12_gram7_run0 := by decide +kernel

private theorem box14942_12_gram7_run : box14942_12_gram5_right.bind (run row14942Orientation.signs 19 0xb8a4ba84849384b1ba81b87194a0a890a097a7b48193917390738073a781a08174317031a890) = box14942_12_gram7_run0 :=
  box14942_12_gram7_run0_eq

def box14942_12_gram7 : Tree 12 := .close 19 0xb8a4ba84849384b1ba81b87194a0a890a097a7b48193917390738073a781a08174317031a890
private theorem box14942_12_gram7_checked : box14942_12_gram7.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box14942_12_gram7_run (by decide +kernel)

def box14942_12_gram5 : Tree 12 := .split 18 0xa143a043a7b4a3b4ba81a890a043a0417430a3b4ba53a843b543a143b341a34184314031 1 7 (41404800170166) box14942_12_gram6 box14942_12_gram7
private theorem box14942_12_gram5_checked : box14942_12_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box14942_12_gram5_run box14942_12_gram5_left_eq box14942_12_gram5_right_eq box14942_12_gram6_checked box14942_12_gram7_checked

private def box14942_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram4_right.bind (run row14942Orientation.signs 32 0xba62ba42b271b241a241723142312130321072a9b197a2b6a7b4b9a492432143ba42b271a2419231723142313240213042103210213032102140743094834253a14394314031))).map Grid.toRows)
private def box14942_12_gram8_run0 : Option (Grid 12) := box14942_12_gram8_run0Rows.map Grid.ofRows
private theorem box14942_12_gram8_run0_eq : (box14942_12_gram4_right.bind (run row14942Orientation.signs 32 0xba62ba42b271b241a241723142312130321072a9b197a2b6a7b4b9a492432143ba42b271a2419231723142313240213042103210213032102140743094834253a14394314031)) = box14942_12_gram8_run0 := by decide +kernel

private def box14942_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram8_run0.bind (run row14942Orientation.signs 3 0xba62ba42b271))).map Grid.toRows)
private def box14942_12_gram8_run32 : Option (Grid 12) := box14942_12_gram8_run32Rows.map Grid.ofRows
private theorem box14942_12_gram8_run32_eq : (box14942_12_gram8_run0.bind (run row14942Orientation.signs 3 0xba62ba42b271)) = box14942_12_gram8_run32 := by decide +kernel

private theorem box14942_12_gram8_run : box14942_12_gram4_right.bind (run row14942Orientation.signs 35 0xba62ba42b271b241a241723142312130321072a9b197a2b6a7b4b9a492432143ba42b271a2419231723142313240213042103210213032102140743094834253a14394314031) = box14942_12_gram8_run32 :=
  run_from_eq row14942Orientation.signs 32 3 0xba62ba42b271b241a241723142312130321072a9b197a2b6a7b4b9a492432143ba42b271a2419231723142313240213042103210213032102140743094834253a14394314031 box14942_12_gram8_run0_eq (box14942_12_gram8_run32_eq)

def box14942_12_gram8 : Tree 12 := .close 35 0xba62ba42b271b241a241723142312130321072a9b197a2b6a7b4b9a492432143ba42b271a2419231723142313240213042103210213032102140743094834253a14394314031
private theorem box14942_12_gram8_checked : box14942_12_gram8.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box14942_12_gram8_run (by decide +kernel)

def box14942_12_gram4 : Tree 12 := .split 7 0xb971b987b38781939173b8717031 3 4 (37497335074411) box14942_12_gram5 box14942_12_gram8
private theorem box14942_12_gram4_checked : box14942_12_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box14942_12_gram4_run box14942_12_gram4_left_eq box14942_12_gram4_right_eq box14942_12_gram5_checked box14942_12_gram8_checked

private def box14942_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram3_right.bind (run row14942Orientation.signs 26 0xa791a7b4a3b4ba81a890a143a043a3b4ba81a890a081a8907493b381b971b871a84194318431b9878193917390738073b8717031))).map Grid.toRows)
private def box14942_12_gram9_run0 : Option (Grid 12) := box14942_12_gram9_run0Rows.map Grid.ofRows
private theorem box14942_12_gram9_run0_eq : (box14942_12_gram3_right.bind (run row14942Orientation.signs 26 0xa791a7b4a3b4ba81a890a143a043a3b4ba81a890a081a8907493b381b971b871a84194318431b9878193917390738073b8717031)) = box14942_12_gram9_run0 := by decide +kernel

private theorem box14942_12_gram9_run : box14942_12_gram3_right.bind (run row14942Orientation.signs 26 0xa791a7b4a3b4ba81a890a143a043a3b4ba81a890a081a8907493b381b971b871a84194318431b9878193917390738073b8717031) = box14942_12_gram9_run0 :=
  box14942_12_gram9_run0_eq

private def box14942_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram9_run0 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box14942_12_gram9_left : Option (Grid 12) := box14942_12_gram9_leftRows.map Grid.ofRows
private theorem box14942_12_gram9_left_eq : splitChild? row14942Orientation.signs box14942_12_gram9_run0 0 0 3 4 (37497335074411) false = box14942_12_gram9_left := by decide +kernel

private def box14942_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_12_gram9_run0 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box14942_12_gram9_right : Option (Grid 12) := box14942_12_gram9_rightRows.map Grid.ofRows
private theorem box14942_12_gram9_right_eq : splitChild? row14942Orientation.signs box14942_12_gram9_run0 0 0 3 4 (37497335074411) true = box14942_12_gram9_right := by decide +kernel

private def box14942_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram9_left.bind (run row14942Orientation.signs 12 0x83a9a397a387a781a890a097a7b47493a043a08194314031))).map Grid.toRows)
private def box14942_12_gram10_run0 : Option (Grid 12) := box14942_12_gram10_run0Rows.map Grid.ofRows
private theorem box14942_12_gram10_run0_eq : (box14942_12_gram9_left.bind (run row14942Orientation.signs 12 0x83a9a397a387a781a890a097a7b47493a043a08194314031)) = box14942_12_gram10_run0 := by decide +kernel

private theorem box14942_12_gram10_run : box14942_12_gram9_left.bind (run row14942Orientation.signs 12 0x83a9a397a387a781a890a097a7b47493a043a08194314031) = box14942_12_gram10_run0 :=
  box14942_12_gram10_run0_eq

def box14942_12_gram10 : Tree 12 := .close 12 0x83a9a397a387a781a890a097a7b47493a043a08194314031
private theorem box14942_12_gram10_checked : box14942_12_gram10.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box14942_12_gram10_run (by decide +kernel)

private def box14942_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram9_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431))).map Grid.toRows)
private def box14942_12_gram11_run0 : Option (Grid 12) := box14942_12_gram11_run0Rows.map Grid.ofRows
private theorem box14942_12_gram11_run0_eq : (box14942_12_gram9_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431)) = box14942_12_gram11_run0 := by decide +kernel

private theorem box14942_12_gram11_run : box14942_12_gram9_right.bind (run row14942Orientation.signs 4 0x91b7b197b9a49431) = box14942_12_gram11_run0 :=
  box14942_12_gram11_run0_eq

def box14942_12_gram11 : Tree 12 := .close 4 0x91b7b197b9a49431
private theorem box14942_12_gram11_checked : box14942_12_gram11.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box14942_12_gram11_run (by decide +kernel)

def box14942_12_gram9 : Tree 12 := .split 26 0xa791a7b4a3b4ba81a890a143a043a3b4ba81a890a081a8907493b381b971b871a84194318431b9878193917390738073b8717031 3 4 (37497335074411) box14942_12_gram10 box14942_12_gram11
private theorem box14942_12_gram9_checked : box14942_12_gram9.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box14942_12_gram9_run box14942_12_gram9_left_eq box14942_12_gram9_right_eq box14942_12_gram10_checked box14942_12_gram11_checked

def box14942_12_gram3 : Tree 12 := .split 5 0xa143a043a341a0414031 1 7 (52156982834565) box14942_12_gram4 box14942_12_gram9
private theorem box14942_12_gram3_checked : box14942_12_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box14942_12_gram3_run box14942_12_gram3_left_eq box14942_12_gram3_right_eq box14942_12_gram4_checked box14942_12_gram9_checked

private def box14942_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram2_right.bind (run row14942Orientation.signs 4 0x4320421042534031))).map Grid.toRows)
private def box14942_12_gram12_run0 : Option (Grid 12) := box14942_12_gram12_run0Rows.map Grid.ofRows
private theorem box14942_12_gram12_run0_eq : (box14942_12_gram2_right.bind (run row14942Orientation.signs 4 0x4320421042534031)) = box14942_12_gram12_run0 := by decide +kernel

private theorem box14942_12_gram12_run : box14942_12_gram2_right.bind (run row14942Orientation.signs 4 0x4320421042534031) = box14942_12_gram12_run0 :=
  box14942_12_gram12_run0_eq

def box14942_12_gram12 : Tree 12 := .close 4 0x4320421042534031
private theorem box14942_12_gram12_checked : box14942_12_gram12.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box14942_12_gram12_run (by decide +kernel)

def box14942_12_gram2 : Tree 12 := .split 0 0x0 3 4 (48406508664365) box14942_12_gram3 box14942_12_gram12
private theorem box14942_12_gram2_checked : box14942_12_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_12_gram2_run box14942_12_gram2_left_eq box14942_12_gram2_right_eq box14942_12_gram3_checked box14942_12_gram12_checked

private def box14942_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_12_gram13_run0 : Option (Grid 12) := box14942_12_gram13_run0Rows.map Grid.ofRows
private theorem box14942_12_gram13_run0_eq : (box14942_12_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_12_gram13_run0 := by decide +kernel

private theorem box14942_12_gram13_run : box14942_12_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_12_gram13_run0 :=
  box14942_12_gram13_run0_eq

def box14942_12_gram13 : Tree 12 := .close 2 0x43204031
private theorem box14942_12_gram13_checked : box14942_12_gram13.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_12_gram13_run (by decide +kernel)

def box14942_12_gram1 : Tree 12 := .split 0 0x0 3 4 (70224855844273) box14942_12_gram2 box14942_12_gram13
private theorem box14942_12_gram1_checked : box14942_12_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_12_gram1_run box14942_12_gram1_left_eq box14942_12_gram1_right_eq box14942_12_gram2_checked box14942_12_gram13_checked

private def box14942_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_12_gram0_right.bind (run row14942Orientation.signs 1 0x3041))).map Grid.toRows)
private def box14942_12_gram14_run0 : Option (Grid 12) := box14942_12_gram14_run0Rows.map Grid.ofRows
private theorem box14942_12_gram14_run0_eq : (box14942_12_gram0_right.bind (run row14942Orientation.signs 1 0x3041)) = box14942_12_gram14_run0 := by decide +kernel

private theorem box14942_12_gram14_run : box14942_12_gram0_right.bind (run row14942Orientation.signs 1 0x3041) = box14942_12_gram14_run0 :=
  box14942_12_gram14_run0_eq

def box14942_12_gram14 : Tree 12 := .close 1 0x3041
private theorem box14942_12_gram14_checked : box14942_12_gram14.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_12_gram14_run (by decide +kernel)

def box14942_12_gram0 : Tree 12 := .split 5 0x32109280723021303210 3 4 (113861550204089) box14942_12_gram1 box14942_12_gram14
private theorem box14942_12_gram0_checked : box14942_12_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_12_start = true :=
  Tree.checkToFrom_split_eq box14942_12_gram0_run box14942_12_gram0_left_eq box14942_12_gram0_right_eq box14942_12_gram1_checked box14942_12_gram14_checked

def box14942_12 : CoherenceTree 12 := .box box14942_12_gram0

theorem box14942_12_checked : box14942_12.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box14942_12_gram0)
    box14942_12_start_eq box14942_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
