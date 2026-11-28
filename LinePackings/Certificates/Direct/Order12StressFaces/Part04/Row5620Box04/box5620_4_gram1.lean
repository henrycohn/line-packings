module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box04.Bounds

/-! # Gram checks for row 5620 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram0_left.bind (run row5620Orientation.signs 8 0x213032102130321082633261213032103261213032106032326121303210))).map Grid.toRows)
private def box5620_4_gram1_run0 : Option (Grid 12) := box5620_4_gram1_run0Rows.map Grid.ofRows
private theorem box5620_4_gram1_run0_eq : (box5620_4_gram0_left.bind (run row5620Orientation.signs 8 0x213032102130321082633261213032103261213032106032326121303210)) = box5620_4_gram1_run0 := by decide +kernel

private def box5620_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram1_run0.bind (run row5620Orientation.signs 7 0x2130321021303210826332612130))).map Grid.toRows)
private def box5620_4_gram1_run8 : Option (Grid 12) := box5620_4_gram1_run8Rows.map Grid.ofRows
private theorem box5620_4_gram1_run8_eq : (box5620_4_gram1_run0.bind (run row5620Orientation.signs 7 0x2130321021303210826332612130)) = box5620_4_gram1_run8 := by decide +kernel

private theorem box5620_4_gram1_run : box5620_4_gram0_left.bind (run row5620Orientation.signs 15 0x213032102130321082633261213032103261213032106032326121303210) = box5620_4_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x213032102130321082633261213032103261213032106032326121303210 box5620_4_gram1_run0_eq (box5620_4_gram1_run8_eq)

private def box5620_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram1_run8 0 0 1 9 (105646123918880) false).map Grid.toRows)
private def box5620_4_gram1_left : Option (Grid 12) := box5620_4_gram1_leftRows.map Grid.ofRows
private theorem box5620_4_gram1_left_eq : splitChild? row5620Orientation.signs box5620_4_gram1_run8 0 0 1 9 (105646123918880) false = box5620_4_gram1_left := by decide +kernel

private def box5620_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram1_run8 0 0 1 9 (105646123918880) true).map Grid.toRows)
private def box5620_4_gram1_right : Option (Grid 12) := box5620_4_gram1_rightRows.map Grid.ofRows
private theorem box5620_4_gram1_right_eq : splitChild? row5620Orientation.signs box5620_4_gram1_run8 0 0 1 9 (105646123918880) true = box5620_4_gram1_right := by decide +kernel

private theorem box5620_4_gram2_run : box5620_4_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram1_left

private def box5620_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram1_left 0 0 3 9 (-129065248993155) false).map Grid.toRows)
private def box5620_4_gram2_left : Option (Grid 12) := box5620_4_gram2_leftRows.map Grid.ofRows
private theorem box5620_4_gram2_left_eq : splitChild? row5620Orientation.signs box5620_4_gram1_left 0 0 3 9 (-129065248993155) false = box5620_4_gram2_left := by decide +kernel

private def box5620_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram1_left 0 0 3 9 (-129065248993155) true).map Grid.toRows)
private def box5620_4_gram2_right : Option (Grid 12) := box5620_4_gram2_rightRows.map Grid.ofRows
private theorem box5620_4_gram2_right_eq : splitChild? row5620Orientation.signs box5620_4_gram1_left 0 0 3 9 (-129065248993155) true = box5620_4_gram2_right := by decide +kernel

private def box5620_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
private def box5620_4_gram3_run0 : Option (Grid 12) := box5620_4_gram3_run0Rows.map Grid.ofRows
private theorem box5620_4_gram3_run0_eq : (box5620_4_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_4_gram3_run0 := by decide +kernel

private theorem box5620_4_gram3_run : box5620_4_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_4_gram3_run0 :=
  box5620_4_gram3_run0_eq

private def box5620_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram3_run0 0 0 7 9 (-158702531986861) false).map Grid.toRows)
private def box5620_4_gram3_left : Option (Grid 12) := box5620_4_gram3_leftRows.map Grid.ofRows
private theorem box5620_4_gram3_left_eq : splitChild? row5620Orientation.signs box5620_4_gram3_run0 0 0 7 9 (-158702531986861) false = box5620_4_gram3_left := by decide +kernel

private def box5620_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram3_run0 0 0 7 9 (-158702531986861) true).map Grid.toRows)
private def box5620_4_gram3_right : Option (Grid 12) := box5620_4_gram3_rightRows.map Grid.ofRows
private theorem box5620_4_gram3_right_eq : splitChild? row5620Orientation.signs box5620_4_gram3_run0 0 0 7 9 (-158702531986861) true = box5620_4_gram3_right := by decide +kernel

private theorem box5620_4_gram4_run : box5620_4_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram3_left

private def box5620_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram3_left 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5620_4_gram4_left : Option (Grid 12) := box5620_4_gram4_leftRows.map Grid.ofRows
private theorem box5620_4_gram4_left_eq : splitChild? row5620Orientation.signs box5620_4_gram3_left 0 0 1 9 (61775531923395) false = box5620_4_gram4_left := by decide +kernel

private def box5620_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram3_left 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5620_4_gram4_right : Option (Grid 12) := box5620_4_gram4_rightRows.map Grid.ofRows
private theorem box5620_4_gram4_right_eq : splitChild? row5620Orientation.signs box5620_4_gram3_left 0 0 1 9 (61775531923395) true = box5620_4_gram4_right := by decide +kernel

private theorem box5620_4_gram5_run : box5620_4_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram4_left

private def box5620_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram4_left 0 0 3 9 (-167350155833166) false).map Grid.toRows)
private def box5620_4_gram5_left : Option (Grid 12) := box5620_4_gram5_leftRows.map Grid.ofRows
private theorem box5620_4_gram5_left_eq : splitChild? row5620Orientation.signs box5620_4_gram4_left 0 0 3 9 (-167350155833166) false = box5620_4_gram5_left := by decide +kernel

private def box5620_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram4_left 0 0 3 9 (-167350155833166) true).map Grid.toRows)
private def box5620_4_gram5_right : Option (Grid 12) := box5620_4_gram5_rightRows.map Grid.ofRows
private theorem box5620_4_gram5_right_eq : splitChild? row5620Orientation.signs box5620_4_gram4_left 0 0 3 9 (-167350155833166) true = box5620_4_gram5_right := by decide +kernel

private def box5620_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063))).map Grid.toRows)
private def box5620_4_gram6_run0 : Option (Grid 12) := box5620_4_gram6_run0Rows.map Grid.ofRows
private theorem box5620_4_gram6_run0_eq : (box5620_4_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063)) = box5620_4_gram6_run0 := by decide +kernel

private theorem box5620_4_gram6_run : box5620_4_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063) = box5620_4_gram6_run0 :=
  box5620_4_gram6_run0_eq

private def box5620_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram6_run0 0 0 7 9 (-182168797330019) false).map Grid.toRows)
private def box5620_4_gram6_left : Option (Grid 12) := box5620_4_gram6_leftRows.map Grid.ofRows
private theorem box5620_4_gram6_left_eq : splitChild? row5620Orientation.signs box5620_4_gram6_run0 0 0 7 9 (-182168797330019) false = box5620_4_gram6_left := by decide +kernel

private def box5620_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram6_run0 0 0 7 9 (-182168797330019) true).map Grid.toRows)
private def box5620_4_gram6_right : Option (Grid 12) := box5620_4_gram6_rightRows.map Grid.ofRows
private theorem box5620_4_gram6_right_eq : splitChild? row5620Orientation.signs box5620_4_gram6_run0 0 0 7 9 (-182168797330019) true = box5620_4_gram6_right := by decide +kernel

private theorem box5620_4_gram7_run : box5620_4_gram6_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram6_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram6_left

private def box5620_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram6_left 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram7_left : Option (Grid 12) := box5620_4_gram7_leftRows.map Grid.ofRows
private theorem box5620_4_gram7_left_eq : splitChild? row5620Orientation.signs box5620_4_gram6_left 0 0 1 9 (39840235925652) false = box5620_4_gram7_left := by decide +kernel

private def box5620_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram6_left 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram7_right : Option (Grid 12) := box5620_4_gram7_rightRows.map Grid.ofRows
private theorem box5620_4_gram7_right_eq : splitChild? row5620Orientation.signs box5620_4_gram6_left 0 0 1 9 (39840235925652) true = box5620_4_gram7_right := by decide +kernel

private def box5620_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram7_left.bind (run row5620Orientation.signs 7 0x9372729072a9a29595a292619031))).map Grid.toRows)
private def box5620_4_gram8_run0 : Option (Grid 12) := box5620_4_gram8_run0Rows.map Grid.ofRows
private theorem box5620_4_gram8_run0_eq : (box5620_4_gram7_left.bind (run row5620Orientation.signs 7 0x9372729072a9a29595a292619031)) = box5620_4_gram8_run0 := by decide +kernel

private theorem box5620_4_gram8_run : box5620_4_gram7_left.bind (run row5620Orientation.signs 7 0x9372729072a9a29595a292619031) = box5620_4_gram8_run0 :=
  box5620_4_gram8_run0_eq

def box5620_4_gram8 : Tree 12 := .close 7 0x9372729072a9a29595a292619031
private theorem box5620_4_gram8_checked : box5620_4_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram8_run (by decide +kernel)

private def box5620_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram7_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_4_gram9_run0 : Option (Grid 12) := box5620_4_gram9_run0Rows.map Grid.ofRows
private theorem box5620_4_gram9_run0_eq : (box5620_4_gram7_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_4_gram9_run0 := by decide +kernel

private theorem box5620_4_gram9_run : box5620_4_gram7_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_4_gram9_run0 :=
  box5620_4_gram9_run0_eq

def box5620_4_gram9 : Tree 12 := .close 1 0x9031
private theorem box5620_4_gram9_checked : box5620_4_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram9_run (by decide +kernel)

def box5620_4_gram7 : Tree 12 := .split 0 0x0 1 9 (39840235925652) box5620_4_gram8 box5620_4_gram9
private theorem box5620_4_gram7_checked : box5620_4_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram7_run box5620_4_gram7_left_eq box5620_4_gram7_right_eq box5620_4_gram8_checked box5620_4_gram9_checked

private theorem box5620_4_gram10_run : box5620_4_gram6_right.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram6_right :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram6_right

private def box5620_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram6_right 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram10_left : Option (Grid 12) := box5620_4_gram10_leftRows.map Grid.ofRows
private theorem box5620_4_gram10_left_eq : splitChild? row5620Orientation.signs box5620_4_gram6_right 0 0 1 9 (39840235925652) false = box5620_4_gram10_left := by decide +kernel

private def box5620_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram6_right 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram10_right : Option (Grid 12) := box5620_4_gram10_rightRows.map Grid.ofRows
private theorem box5620_4_gram10_right_eq : splitChild? row5620Orientation.signs box5620_4_gram6_right 0 0 1 9 (39840235925652) true = box5620_4_gram10_right := by decide +kernel

private def box5620_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram10_left.bind (run row5620Orientation.signs 8 0x9043937290724031729072a9a29595a2439192619031))).map Grid.toRows)
private def box5620_4_gram11_run0 : Option (Grid 12) := box5620_4_gram11_run0Rows.map Grid.ofRows
private theorem box5620_4_gram11_run0_eq : (box5620_4_gram10_left.bind (run row5620Orientation.signs 8 0x9043937290724031729072a9a29595a2439192619031)) = box5620_4_gram11_run0 := by decide +kernel

private def box5620_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram11_run0.bind (run row5620Orientation.signs 3 0x904393729072))).map Grid.toRows)
private def box5620_4_gram11_run8 : Option (Grid 12) := box5620_4_gram11_run8Rows.map Grid.ofRows
private theorem box5620_4_gram11_run8_eq : (box5620_4_gram11_run0.bind (run row5620Orientation.signs 3 0x904393729072)) = box5620_4_gram11_run8 := by decide +kernel

private theorem box5620_4_gram11_run : box5620_4_gram10_left.bind (run row5620Orientation.signs 11 0x9043937290724031729072a9a29595a2439192619031) = box5620_4_gram11_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x9043937290724031729072a9a29595a2439192619031 box5620_4_gram11_run0_eq (box5620_4_gram11_run8_eq)

def box5620_4_gram11 : Tree 12 := .close 11 0x9043937290724031729072a9a29595a2439192619031
private theorem box5620_4_gram11_checked : box5620_4_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram11_run (by decide +kernel)

private def box5620_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram10_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_4_gram12_run0 : Option (Grid 12) := box5620_4_gram12_run0Rows.map Grid.ofRows
private theorem box5620_4_gram12_run0_eq : (box5620_4_gram10_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_4_gram12_run0 := by decide +kernel

private theorem box5620_4_gram12_run : box5620_4_gram10_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_4_gram12_run0 :=
  box5620_4_gram12_run0_eq

def box5620_4_gram12 : Tree 12 := .close 1 0x9031
private theorem box5620_4_gram12_checked : box5620_4_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram12_run (by decide +kernel)

def box5620_4_gram10 : Tree 12 := .split 0 0x0 1 9 (39840235925652) box5620_4_gram11 box5620_4_gram12
private theorem box5620_4_gram10_checked : box5620_4_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram10_run box5620_4_gram10_left_eq box5620_4_gram10_right_eq box5620_4_gram11_checked box5620_4_gram12_checked

def box5620_4_gram6 : Tree 12 := .split 3 0x726376939063 7 9 (-182168797330019) box5620_4_gram7 box5620_4_gram10
private theorem box5620_4_gram6_checked : box5620_4_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram6_run box5620_4_gram6_left_eq box5620_4_gram6_right_eq box5620_4_gram7_checked box5620_4_gram10_checked

private def box5620_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram5_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_4_gram13_run0 : Option (Grid 12) := box5620_4_gram13_run0Rows.map Grid.ofRows
private theorem box5620_4_gram13_run0_eq : (box5620_4_gram5_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_4_gram13_run0 := by decide +kernel

private theorem box5620_4_gram13_run : box5620_4_gram5_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_4_gram13_run0 :=
  box5620_4_gram13_run0_eq

private def box5620_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram13_run0 0 0 7 9 (-182168797330019) false).map Grid.toRows)
private def box5620_4_gram13_left : Option (Grid 12) := box5620_4_gram13_leftRows.map Grid.ofRows
private theorem box5620_4_gram13_left_eq : splitChild? row5620Orientation.signs box5620_4_gram13_run0 0 0 7 9 (-182168797330019) false = box5620_4_gram13_left := by decide +kernel

private def box5620_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram13_run0 0 0 7 9 (-182168797330019) true).map Grid.toRows)
private def box5620_4_gram13_right : Option (Grid 12) := box5620_4_gram13_rightRows.map Grid.ofRows
private theorem box5620_4_gram13_right_eq : splitChild? row5620Orientation.signs box5620_4_gram13_run0 0 0 7 9 (-182168797330019) true = box5620_4_gram13_right := by decide +kernel

private def box5620_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram13_left.bind (run row5620Orientation.signs 2 0x72a9a397))).map Grid.toRows)
private def box5620_4_gram14_run0 : Option (Grid 12) := box5620_4_gram14_run0Rows.map Grid.ofRows
private theorem box5620_4_gram14_run0_eq : (box5620_4_gram13_left.bind (run row5620Orientation.signs 2 0x72a9a397)) = box5620_4_gram14_run0 := by decide +kernel

private theorem box5620_4_gram14_run : box5620_4_gram13_left.bind (run row5620Orientation.signs 2 0x72a9a397) = box5620_4_gram14_run0 :=
  box5620_4_gram14_run0_eq

private def box5620_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram14_run0 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram14_left : Option (Grid 12) := box5620_4_gram14_leftRows.map Grid.ofRows
private theorem box5620_4_gram14_left_eq : splitChild? row5620Orientation.signs box5620_4_gram14_run0 0 0 1 9 (39840235925652) false = box5620_4_gram14_left := by decide +kernel

private def box5620_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram14_run0 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram14_right : Option (Grid 12) := box5620_4_gram14_rightRows.map Grid.ofRows
private theorem box5620_4_gram14_right_eq : splitChild? row5620Orientation.signs box5620_4_gram14_run0 0 0 1 9 (39840235925652) true = box5620_4_gram14_right := by decide +kernel

private def box5620_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram14_left.bind (run row5620Orientation.signs 8 0x917271329261213072a932a9a295a2937293714395a27492439142919261))).map Grid.toRows)
private def box5620_4_gram15_run0 : Option (Grid 12) := box5620_4_gram15_run0Rows.map Grid.ofRows
private theorem box5620_4_gram15_run0_eq : (box5620_4_gram14_left.bind (run row5620Orientation.signs 8 0x917271329261213072a932a9a295a2937293714395a27492439142919261)) = box5620_4_gram15_run0 := by decide +kernel

private def box5620_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram15_run0.bind (run row5620Orientation.signs 7 0x917271329261213072a932a9a295))).map Grid.toRows)
private def box5620_4_gram15_run8 : Option (Grid 12) := box5620_4_gram15_run8Rows.map Grid.ofRows
private theorem box5620_4_gram15_run8_eq : (box5620_4_gram15_run0.bind (run row5620Orientation.signs 7 0x917271329261213072a932a9a295)) = box5620_4_gram15_run8 := by decide +kernel

private theorem box5620_4_gram15_run : box5620_4_gram14_left.bind (run row5620Orientation.signs 15 0x917271329261213072a932a9a295a2937293714395a27492439142919261) = box5620_4_gram15_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x917271329261213072a932a9a295a2937293714395a27492439142919261 box5620_4_gram15_run0_eq (box5620_4_gram15_run8_eq)

def box5620_4_gram15 : Tree 12 := .close 15 0x917271329261213072a932a9a295a2937293714395a27492439142919261
private theorem box5620_4_gram15_checked : box5620_4_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram15_run (by decide +kernel)

private def box5620_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram14_right.bind (run row5620Orientation.signs 8 0x81628291819498328291a295819495a298328291a295819498328291819495a2983282918194a2939261))).map Grid.toRows)
private def box5620_4_gram16_run0 : Option (Grid 12) := box5620_4_gram16_run0Rows.map Grid.ofRows
private theorem box5620_4_gram16_run0_eq : (box5620_4_gram14_right.bind (run row5620Orientation.signs 8 0x81628291819498328291a295819495a298328291a295819498328291819495a2983282918194a2939261)) = box5620_4_gram16_run0 := by decide +kernel

private def box5620_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram16_run0.bind (run row5620Orientation.signs 8 0x81628291819498328291a295819495a298328291a29581949832))).map Grid.toRows)
private def box5620_4_gram16_run8 : Option (Grid 12) := box5620_4_gram16_run8Rows.map Grid.ofRows
private theorem box5620_4_gram16_run8_eq : (box5620_4_gram16_run0.bind (run row5620Orientation.signs 8 0x81628291819498328291a295819495a298328291a29581949832)) = box5620_4_gram16_run8 := by decide +kernel

private def box5620_4_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram16_run8.bind (run row5620Orientation.signs 5 0x81628291819498328291))).map Grid.toRows)
private def box5620_4_gram16_run16 : Option (Grid 12) := box5620_4_gram16_run16Rows.map Grid.ofRows
private theorem box5620_4_gram16_run16_eq : (box5620_4_gram16_run8.bind (run row5620Orientation.signs 5 0x81628291819498328291)) = box5620_4_gram16_run16 := by decide +kernel

private theorem box5620_4_gram16_run : box5620_4_gram14_right.bind (run row5620Orientation.signs 21 0x81628291819498328291a295819495a298328291a295819498328291819495a2983282918194a2939261) = box5620_4_gram16_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x81628291819498328291a295819495a298328291a295819498328291819495a2983282918194a2939261 box5620_4_gram16_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x81628291819498328291a295819495a298328291a29581949832 box5620_4_gram16_run8_eq (box5620_4_gram16_run16_eq))

private def box5620_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram16_run16 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5620_4_gram16_left : Option (Grid 12) := box5620_4_gram16_leftRows.map Grid.ofRows
private theorem box5620_4_gram16_left_eq : splitChild? row5620Orientation.signs box5620_4_gram16_run16 0 0 3 9 (-148207702413161) false = box5620_4_gram16_left := by decide +kernel

private def box5620_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram16_run16 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5620_4_gram16_right : Option (Grid 12) := box5620_4_gram16_rightRows.map Grid.ofRows
private theorem box5620_4_gram16_right_eq : splitChild? row5620Orientation.signs box5620_4_gram16_run16 0 0 3 9 (-148207702413161) true = box5620_4_gram16_right := by decide +kernel

private def box5620_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram16_left.bind (run row5620Orientation.signs 8 0x312032a9a297928621947293428382919261984142908130321083968062829142914091984180312190839681949063984343919031))).map Grid.toRows)
private def box5620_4_gram17_run0 : Option (Grid 12) := box5620_4_gram17_run0Rows.map Grid.ofRows
private theorem box5620_4_gram17_run0_eq : (box5620_4_gram16_left.bind (run row5620Orientation.signs 8 0x312032a9a297928621947293428382919261984142908130321083968062829142914091984180312190839681949063984343919031)) = box5620_4_gram17_run0 := by decide +kernel

private def box5620_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram17_run0.bind (run row5620Orientation.signs 8 0x312032a9a2979286219472934283829192619841429081303210839680628291429140919841))).map Grid.toRows)
private def box5620_4_gram17_run8 : Option (Grid 12) := box5620_4_gram17_run8Rows.map Grid.ofRows
private theorem box5620_4_gram17_run8_eq : (box5620_4_gram17_run0.bind (run row5620Orientation.signs 8 0x312032a9a2979286219472934283829192619841429081303210839680628291429140919841)) = box5620_4_gram17_run8 := by decide +kernel

private def box5620_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram17_run8.bind (run row5620Orientation.signs 8 0x312032a9a29792862194729342838291926198414290))).map Grid.toRows)
private def box5620_4_gram17_run16 : Option (Grid 12) := box5620_4_gram17_run16Rows.map Grid.ofRows
private theorem box5620_4_gram17_run16_eq : (box5620_4_gram17_run8.bind (run row5620Orientation.signs 8 0x312032a9a29792862194729342838291926198414290)) = box5620_4_gram17_run16 := by decide +kernel

private def box5620_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram17_run16.bind (run row5620Orientation.signs 3 0x312032a9a297))).map Grid.toRows)
private def box5620_4_gram17_run24 : Option (Grid 12) := box5620_4_gram17_run24Rows.map Grid.ofRows
private theorem box5620_4_gram17_run24_eq : (box5620_4_gram17_run16.bind (run row5620Orientation.signs 3 0x312032a9a297)) = box5620_4_gram17_run24 := by decide +kernel

private theorem box5620_4_gram17_run : box5620_4_gram16_left.bind (run row5620Orientation.signs 27 0x312032a9a297928621947293428382919261984142908130321083968062829142914091984180312190839681949063984343919031) = box5620_4_gram17_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x312032a9a297928621947293428382919261984142908130321083968062829142914091984180312190839681949063984343919031 box5620_4_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x312032a9a2979286219472934283829192619841429081303210839680628291429140919841 box5620_4_gram17_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x312032a9a29792862194729342838291926198414290 box5620_4_gram17_run16_eq (box5620_4_gram17_run24_eq)))

def box5620_4_gram17 : Tree 12 := .close 27 0x312032a9a297928621947293428382919261984142908130321083968062829142914091984180312190839681949063984343919031
private theorem box5620_4_gram17_checked : box5620_4_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram17_run (by decide +kernel)

private def box5620_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram16_right.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a28062983282919261984180312130a397839632968194a2939832))).map Grid.toRows)
private def box5620_4_gram18_run0 : Option (Grid 12) := box5620_4_gram18_run0Rows.map Grid.ofRows
private theorem box5620_4_gram18_run0_eq : (box5620_4_gram16_right.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a28062983282919261984180312130a397839632968194a2939832)) = box5620_4_gram18_run0 := by decide +kernel

private def box5620_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram18_run0.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a280629832829192619841))).map Grid.toRows)
private def box5620_4_gram18_run8 : Option (Grid 12) := box5620_4_gram18_run8Rows.map Grid.ofRows
private theorem box5620_4_gram18_run8_eq : (box5620_4_gram18_run0.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a280629832829192619841)) = box5620_4_gram18_run8 := by decide +kernel

private def box5620_4_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram18_run8.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693))).map Grid.toRows)
private def box5620_4_gram18_run16 : Option (Grid 12) := box5620_4_gram18_run16Rows.map Grid.ofRows
private theorem box5620_4_gram18_run16_eq : (box5620_4_gram18_run8.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693)) = box5620_4_gram18_run16 := by decide +kernel

private def box5620_4_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram18_run16.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a83282919261984180318130))).map Grid.toRows)
private def box5620_4_gram18_run24 : Option (Grid 12) := box5620_4_gram18_run24Rows.map Grid.ofRows
private theorem box5620_4_gram18_run24_eq : (box5620_4_gram18_run16.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a83282919261984180318130)) = box5620_4_gram18_run24 := by decide +kernel

private def box5620_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram18_run24.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a893))).map Grid.toRows)
private def box5620_4_gram18_run32 : Option (Grid 12) := box5620_4_gram18_run32Rows.map Grid.ofRows
private theorem box5620_4_gram18_run32_eq : (box5620_4_gram18_run24.bind (run row5620Orientation.signs 8 0x98419821823081302130321032a98396a2869286a295819498a3a893)) = box5620_4_gram18_run32 := by decide +kernel

private def box5620_4_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram18_run32.bind (run row5620Orientation.signs 6 0x984198218230813021303210))).map Grid.toRows)
private def box5620_4_gram18_run40 : Option (Grid 12) := box5620_4_gram18_run40Rows.map Grid.ofRows
private theorem box5620_4_gram18_run40_eq : (box5620_4_gram18_run32.bind (run row5620Orientation.signs 6 0x984198218230813021303210)) = box5620_4_gram18_run40 := by decide +kernel

private theorem box5620_4_gram18_run : box5620_4_gram16_right.bind (run row5620Orientation.signs 46 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a28062983282919261984180312130a397839632968194a2939832) = box5620_4_gram18_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a28062983282919261984180312130a397839632968194a2939832 box5620_4_gram18_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a280629832829192619841 box5620_4_gram18_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693 box5620_4_gram18_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a83282919261984180318130 box5620_4_gram18_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x98419821823081302130321032a98396a2869286a295819498a3a893 box5620_4_gram18_run32_eq (box5620_4_gram18_run40_eq)))))

def box5620_4_gram18 : Tree 12 := .close 46 0x98419821823081302130321032a98396a2869286a295819498a3a89395a28062a832829192619841803181302130321083963296a2958194a893a693a293a87395a28062983282919261984180312130a397839632968194a2939832
private theorem box5620_4_gram18_checked : box5620_4_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram18_run (by decide +kernel)

def box5620_4_gram16 : Tree 12 := .split 21 0x81628291819498328291a295819495a298328291a295819498328291819495a2983282918194a2939261 3 9 (-148207702413161) box5620_4_gram17 box5620_4_gram18
private theorem box5620_4_gram16_checked : box5620_4_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram16_run box5620_4_gram16_left_eq box5620_4_gram16_right_eq box5620_4_gram17_checked box5620_4_gram18_checked

def box5620_4_gram14 : Tree 12 := .split 2 0x72a9a397 1 9 (39840235925652) box5620_4_gram15 box5620_4_gram16
private theorem box5620_4_gram14_checked : box5620_4_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram14_run box5620_4_gram14_left_eq box5620_4_gram14_right_eq box5620_4_gram15_checked box5620_4_gram16_checked

private theorem box5620_4_gram19_run : box5620_4_gram13_right.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram13_right :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram13_right

private def box5620_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram13_right 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram19_left : Option (Grid 12) := box5620_4_gram19_leftRows.map Grid.ofRows
private theorem box5620_4_gram19_left_eq : splitChild? row5620Orientation.signs box5620_4_gram13_right 0 0 1 9 (39840235925652) false = box5620_4_gram19_left := by decide +kernel

private def box5620_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram13_right 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram19_right : Option (Grid 12) := box5620_4_gram19_rightRows.map Grid.ofRows
private theorem box5620_4_gram19_right_eq : splitChild? row5620Orientation.signs box5620_4_gram13_right 0 0 1 9 (39840235925652) true = box5620_4_gram19_right := by decide +kernel

private def box5620_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram19_left.bind (run row5620Orientation.signs 7 0x2193937272a9a295729395a29261))).map Grid.toRows)
private def box5620_4_gram20_run0 : Option (Grid 12) := box5620_4_gram20_run0Rows.map Grid.ofRows
private theorem box5620_4_gram20_run0_eq : (box5620_4_gram19_left.bind (run row5620Orientation.signs 7 0x2193937272a9a295729395a29261)) = box5620_4_gram20_run0 := by decide +kernel

private theorem box5620_4_gram20_run : box5620_4_gram19_left.bind (run row5620Orientation.signs 7 0x2193937272a9a295729395a29261) = box5620_4_gram20_run0 :=
  box5620_4_gram20_run0_eq

def box5620_4_gram20 : Tree 12 := .close 7 0x2193937272a9a295729395a29261
private theorem box5620_4_gram20_checked : box5620_4_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram20_run (by decide +kernel)

private def box5620_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram19_right.bind (run row5620Orientation.signs 8 0x8162829181949832829172a98194983282918194))).map Grid.toRows)
private def box5620_4_gram21_run0 : Option (Grid 12) := box5620_4_gram21_run0Rows.map Grid.ofRows
private theorem box5620_4_gram21_run0_eq : (box5620_4_gram19_right.bind (run row5620Orientation.signs 8 0x8162829181949832829172a98194983282918194)) = box5620_4_gram21_run0 := by decide +kernel

private def box5620_4_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram21_run0.bind (run row5620Orientation.signs 2 0x81628291))).map Grid.toRows)
private def box5620_4_gram21_run8 : Option (Grid 12) := box5620_4_gram21_run8Rows.map Grid.ofRows
private theorem box5620_4_gram21_run8_eq : (box5620_4_gram21_run0.bind (run row5620Orientation.signs 2 0x81628291)) = box5620_4_gram21_run8 := by decide +kernel

private theorem box5620_4_gram21_run : box5620_4_gram19_right.bind (run row5620Orientation.signs 10 0x8162829181949832829172a98194983282918194) = box5620_4_gram21_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x8162829181949832829172a98194983282918194 box5620_4_gram21_run0_eq (box5620_4_gram21_run8_eq)

private def box5620_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram21_run8 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5620_4_gram21_left : Option (Grid 12) := box5620_4_gram21_leftRows.map Grid.ofRows
private theorem box5620_4_gram21_left_eq : splitChild? row5620Orientation.signs box5620_4_gram21_run8 0 0 3 9 (-148207702413161) false = box5620_4_gram21_left := by decide +kernel

private def box5620_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram21_run8 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5620_4_gram21_right : Option (Grid 12) := box5620_4_gram21_rightRows.map Grid.ofRows
private theorem box5620_4_gram21_right_eq : splitChild? row5620Orientation.signs box5620_4_gram21_run8 0 0 3 9 (-148207702413161) true = box5620_4_gram21_right := by decide +kernel

private def box5620_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram21_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a2978396819476937293a19371939063984343919031))).map Grid.toRows)
private def box5620_4_gram22_run0 : Option (Grid 12) := box5620_4_gram22_run0Rows.map Grid.ofRows
private theorem box5620_4_gram22_run0_eq : (box5620_4_gram21_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a2978396819476937293a19371939063984343919031)) = box5620_4_gram22_run0 := by decide +kernel

private def box5620_4_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram22_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a29783968194))).map Grid.toRows)
private def box5620_4_gram22_run8 : Option (Grid 12) := box5620_4_gram22_run8Rows.map Grid.ofRows
private theorem box5620_4_gram22_run8_eq : (box5620_4_gram22_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a29783968194)) = box5620_4_gram22_run8 := by decide +kernel

private def box5620_4_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram22_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261))).map Grid.toRows)
private def box5620_4_gram22_run16 : Option (Grid 12) := box5620_4_gram22_run16Rows.map Grid.ofRows
private theorem box5620_4_gram22_run16_eq : (box5620_4_gram22_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261)) = box5620_4_gram22_run16 := by decide +kernel

private def box5620_4_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram22_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a295))).map Grid.toRows)
private def box5620_4_gram22_run24 : Option (Grid 12) := box5620_4_gram22_run24Rows.map Grid.ofRows
private theorem box5620_4_gram22_run24_eq : (box5620_4_gram22_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a295)) = box5620_4_gram22_run24 := by decide +kernel

private def box5620_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram22_run24.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261))).map Grid.toRows)
private def box5620_4_gram22_run32 : Option (Grid 12) := box5620_4_gram22_run32Rows.map Grid.ofRows
private theorem box5620_4_gram22_run32_eq : (box5620_4_gram22_run24.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192613261)) = box5620_4_gram22_run32 := by decide +kernel

private def box5620_4_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram22_run32.bind (run row5620Orientation.signs 3 0x312032a99286))).map Grid.toRows)
private def box5620_4_gram22_run40 : Option (Grid 12) := box5620_4_gram22_run40Rows.map Grid.ofRows
private theorem box5620_4_gram22_run40_eq : (box5620_4_gram22_run32.bind (run row5620Orientation.signs 3 0x312032a99286)) = box5620_4_gram22_run40 := by decide +kernel

private theorem box5620_4_gram22_run : box5620_4_gram21_left.bind (run row5620Orientation.signs 43 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a2978396819476937293a19371939063984343919031) = box5620_4_gram22_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a2978396819476937293a19371939063984343919031 box5620_4_gram22_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a29783968194 box5620_4_gram22_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261 box5620_4_gram22_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a295 box5620_4_gram22_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x312032a99286a2952194428395a2a291829192613261 box5620_4_gram22_run32_eq (box5620_4_gram22_run40_eq)))))

def box5620_4_gram22 : Tree 12 := .close 43 0x312032a99286a2952194428395a2a291829192613261984142902190813032108396a176a2957163804395a280628291429140919261984180312190a697a397a2978396819476937293a19371939063984343919031
private theorem box5620_4_gram22_checked : box5620_4_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram22_run (by decide +kernel)

private def box5620_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram21_right.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261984180312130a3978396329681949832))).map Grid.toRows)
private def box5620_4_gram23_run0 : Option (Grid 12) := box5620_4_gram23_run0Rows.map Grid.ofRows
private theorem box5620_4_gram23_run0_eq : (box5620_4_gram21_right.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261984180312130a3978396329681949832)) = box5620_4_gram23_run0 := by decide +kernel

private def box5620_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram23_run0.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261))).map Grid.toRows)
private def box5620_4_gram23_run8 : Option (Grid 12) := box5620_4_gram23_run8Rows.map Grid.ofRows
private theorem box5620_4_gram23_run8_eq : (box5620_4_gram23_run0.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261)) = box5620_4_gram23_run8 := by decide +kernel

private def box5620_4_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram23_run8.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210))).map Grid.toRows)
private def box5620_4_gram23_run16 : Option (Grid 12) := box5620_4_gram23_run16Rows.map Grid.ofRows
private theorem box5620_4_gram23_run16_eq : (box5620_4_gram23_run8.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210)) = box5620_4_gram23_run16 := by decide +kernel

private def box5620_4_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram23_run16.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194))).map Grid.toRows)
private def box5620_4_gram23_run24 : Option (Grid 12) := box5620_4_gram23_run24Rows.map Grid.ofRows
private theorem box5620_4_gram23_run24_eq : (box5620_4_gram23_run16.bind (run row5620Orientation.signs 8 0x328182612130321032a983969286a2958194)) = box5620_4_gram23_run24 := by decide +kernel

private def box5620_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram23_run24.bind (run row5620Orientation.signs 1 0x3281))).map Grid.toRows)
private def box5620_4_gram23_run32 : Option (Grid 12) := box5620_4_gram23_run32Rows.map Grid.ofRows
private theorem box5620_4_gram23_run32_eq : (box5620_4_gram23_run24.bind (run row5620Orientation.signs 1 0x3281)) = box5620_4_gram23_run32 := by decide +kernel

private theorem box5620_4_gram23_run : box5620_4_gram21_right.bind (run row5620Orientation.signs 33 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261984180312130a3978396329681949832) = box5620_4_gram23_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261984180312130a3978396329681949832 box5620_4_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261 box5620_4_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210 box5620_4_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x328182612130321032a983969286a2958194 box5620_4_gram23_run24_eq (box5620_4_gram23_run32_eq))))

def box5620_4_gram23 : Tree 12 := .close 33 0x328182612130321032a983969286a2958194a29395a2983282919841813021303210839632968194a2938062983282919261984180312130a3978396329681949832
private theorem box5620_4_gram23_checked : box5620_4_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram23_run (by decide +kernel)

def box5620_4_gram21 : Tree 12 := .split 10 0x8162829181949832829172a98194983282918194 3 9 (-148207702413161) box5620_4_gram22 box5620_4_gram23
private theorem box5620_4_gram21_checked : box5620_4_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram21_run box5620_4_gram21_left_eq box5620_4_gram21_right_eq box5620_4_gram22_checked box5620_4_gram23_checked

def box5620_4_gram19 : Tree 12 := .split 0 0x0 1 9 (39840235925652) box5620_4_gram20 box5620_4_gram21
private theorem box5620_4_gram19_checked : box5620_4_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram19_run box5620_4_gram19_left_eq box5620_4_gram19_right_eq box5620_4_gram20_checked box5620_4_gram21_checked

def box5620_4_gram13 : Tree 12 := .split 2 0x72637693 7 9 (-182168797330019) box5620_4_gram14 box5620_4_gram19
private theorem box5620_4_gram13_checked : box5620_4_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram13_run box5620_4_gram13_left_eq box5620_4_gram13_right_eq box5620_4_gram14_checked box5620_4_gram19_checked

def box5620_4_gram5 : Tree 12 := .split 0 0x0 3 9 (-167350155833166) box5620_4_gram6 box5620_4_gram13
private theorem box5620_4_gram5_checked : box5620_4_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram5_run box5620_4_gram5_left_eq box5620_4_gram5_right_eq box5620_4_gram6_checked box5620_4_gram13_checked

private def box5620_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram4_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_4_gram24_run0 : Option (Grid 12) := box5620_4_gram24_run0Rows.map Grid.ofRows
private theorem box5620_4_gram24_run0_eq : (box5620_4_gram4_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_4_gram24_run0 := by decide +kernel

private theorem box5620_4_gram24_run : box5620_4_gram4_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_4_gram24_run0 :=
  box5620_4_gram24_run0_eq

def box5620_4_gram24 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_4_gram24_checked : box5620_4_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram24_run (by decide +kernel)

def box5620_4_gram4 : Tree 12 := .split 0 0x0 1 9 (61775531923395) box5620_4_gram5 box5620_4_gram24
private theorem box5620_4_gram4_checked : box5620_4_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram4_run box5620_4_gram4_left_eq box5620_4_gram4_right_eq box5620_4_gram5_checked box5620_4_gram24_checked

private def box5620_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram3_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_4_gram25_run0 : Option (Grid 12) := box5620_4_gram25_run0Rows.map Grid.ofRows
private theorem box5620_4_gram25_run0_eq : (box5620_4_gram3_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_4_gram25_run0 := by decide +kernel

private theorem box5620_4_gram25_run : box5620_4_gram3_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_4_gram25_run0 :=
  box5620_4_gram25_run0_eq

private def box5620_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram25_run0 0 0 1 9 (61775531923395) false).map Grid.toRows)
private def box5620_4_gram25_left : Option (Grid 12) := box5620_4_gram25_leftRows.map Grid.ofRows
private theorem box5620_4_gram25_left_eq : splitChild? row5620Orientation.signs box5620_4_gram25_run0 0 0 1 9 (61775531923395) false = box5620_4_gram25_left := by decide +kernel

private def box5620_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram25_run0 0 0 1 9 (61775531923395) true).map Grid.toRows)
private def box5620_4_gram25_right : Option (Grid 12) := box5620_4_gram25_rightRows.map Grid.ofRows
private theorem box5620_4_gram25_right_eq : splitChild? row5620Orientation.signs box5620_4_gram25_run0 0 0 1 9 (61775531923395) true = box5620_4_gram25_right := by decide +kernel

private theorem box5620_4_gram26_run : box5620_4_gram25_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram25_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram25_left

private def box5620_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram25_left 0 0 3 9 (-167350155833166) false).map Grid.toRows)
private def box5620_4_gram26_left : Option (Grid 12) := box5620_4_gram26_leftRows.map Grid.ofRows
private theorem box5620_4_gram26_left_eq : splitChild? row5620Orientation.signs box5620_4_gram25_left 0 0 3 9 (-167350155833166) false = box5620_4_gram26_left := by decide +kernel

private def box5620_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram25_left 0 0 3 9 (-167350155833166) true).map Grid.toRows)
private def box5620_4_gram26_right : Option (Grid 12) := box5620_4_gram26_rightRows.map Grid.ofRows
private theorem box5620_4_gram26_right_eq : splitChild? row5620Orientation.signs box5620_4_gram25_left 0 0 3 9 (-167350155833166) true = box5620_4_gram26_right := by decide +kernel

private def box5620_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram26_left.bind (run row5620Orientation.signs 8 0x7290904340314391926191737163a063a697a39776939063))).map Grid.toRows)
private def box5620_4_gram27_run0 : Option (Grid 12) := box5620_4_gram27_run0Rows.map Grid.ofRows
private theorem box5620_4_gram27_run0_eq : (box5620_4_gram26_left.bind (run row5620Orientation.signs 8 0x7290904340314391926191737163a063a697a39776939063)) = box5620_4_gram27_run0 := by decide +kernel

private def box5620_4_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram27_run0.bind (run row5620Orientation.signs 4 0x7290904340314391))).map Grid.toRows)
private def box5620_4_gram27_run8 : Option (Grid 12) := box5620_4_gram27_run8Rows.map Grid.ofRows
private theorem box5620_4_gram27_run8_eq : (box5620_4_gram27_run0.bind (run row5620Orientation.signs 4 0x7290904340314391)) = box5620_4_gram27_run8 := by decide +kernel

private theorem box5620_4_gram27_run : box5620_4_gram26_left.bind (run row5620Orientation.signs 12 0x7290904340314391926191737163a063a697a39776939063) = box5620_4_gram27_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x7290904340314391926191737163a063a697a39776939063 box5620_4_gram27_run0_eq (box5620_4_gram27_run8_eq)

private def box5620_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram27_run8 0 0 7 9 (-135236266643703) false).map Grid.toRows)
private def box5620_4_gram27_left : Option (Grid 12) := box5620_4_gram27_leftRows.map Grid.ofRows
private theorem box5620_4_gram27_left_eq : splitChild? row5620Orientation.signs box5620_4_gram27_run8 0 0 7 9 (-135236266643703) false = box5620_4_gram27_left := by decide +kernel

private def box5620_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram27_run8 0 0 7 9 (-135236266643703) true).map Grid.toRows)
private def box5620_4_gram27_right : Option (Grid 12) := box5620_4_gram27_rightRows.map Grid.ofRows
private theorem box5620_4_gram27_right_eq : splitChild? row5620Orientation.signs box5620_4_gram27_run8 0 0 7 9 (-135236266643703) true = box5620_4_gram27_right := by decide +kernel

private def box5620_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram27_left.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173716395a2a291a12072a9a097a1767693))).map Grid.toRows)
private def box5620_4_gram28_run0 : Option (Grid 12) := box5620_4_gram28_run0Rows.map Grid.ofRows
private theorem box5620_4_gram28_run0_eq : (box5620_4_gram27_left.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173716395a2a291a12072a9a097a1767693)) = box5620_4_gram28_run0 := by decide +kernel

private def box5620_4_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run0.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173))).map Grid.toRows)
private def box5620_4_gram28_run8 : Option (Grid 12) := box5620_4_gram28_run8Rows.map Grid.ofRows
private theorem box5620_4_gram28_run8_eq : (box5620_4_gram28_run0.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173)) = box5620_4_gram28_run8 := by decide +kernel

private def box5620_4_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run8.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9))).map Grid.toRows)
private def box5620_4_gram28_run16 : Option (Grid 12) := box5620_4_gram28_run16Rows.map Grid.ofRows
private theorem box5620_4_gram28_run16_eq : (box5620_4_gram28_run8.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9)) = box5620_4_gram28_run16 := by decide +kernel

private def box5620_4_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run16.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192))).map Grid.toRows)
private def box5620_4_gram28_run24 : Option (Grid 12) := box5620_4_gram28_run24Rows.map Grid.ofRows
private theorem box5620_4_gram28_run24_eq : (box5620_4_gram28_run16.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192)) = box5620_4_gram28_run24 := by decide +kernel

private def box5620_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run24.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a0929072))).map Grid.toRows)
private def box5620_4_gram28_run32 : Option (Grid 12) := box5620_4_gram28_run32Rows.map Grid.ofRows
private theorem box5620_4_gram28_run32_eq : (box5620_4_gram28_run24.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a0929072)) = box5620_4_gram28_run32 := by decide +kernel

private def box5620_4_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run32.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a120))).map Grid.toRows)
private def box5620_4_gram28_run40 : Option (Grid 12) := box5620_4_gram28_run40Rows.map Grid.ofRows
private theorem box5620_4_gram28_run40_eq : (box5620_4_gram28_run32.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a120)) = box5620_4_gram28_run40 := by decide +kernel

private def box5620_4_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run40.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a2))).map Grid.toRows)
private def box5620_4_gram28_run48 : Option (Grid 12) := box5620_4_gram28_run48Rows.map Grid.ofRows
private theorem box5620_4_gram28_run48_eq : (box5620_4_gram28_run40.bind (run row5620Orientation.signs 8 0x97a29732926193217290329021909270321072a9a295917395a2)) = box5620_4_gram28_run48 := by decide +kernel

private def box5620_4_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram28_run48.bind (run row5620Orientation.signs 5 0x97a29732926193217290))).map Grid.toRows)
private def box5620_4_gram28_run56 : Option (Grid 12) := box5620_4_gram28_run56Rows.map Grid.ofRows
private theorem box5620_4_gram28_run56_eq : (box5620_4_gram28_run48.bind (run row5620Orientation.signs 5 0x97a29732926193217290)) = box5620_4_gram28_run56 := by decide +kernel

private theorem box5620_4_gram28_run : box5620_4_gram27_left.bind (run row5620Orientation.signs 61 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173716395a2a291a12072a9a097a1767693) = box5620_4_gram28_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173716395a2a291a12072a9a097a1767693 box5620_4_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173 box5620_4_gram28_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9 box5620_4_gram28_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192 box5620_4_gram28_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a0929072 box5620_4_gram28_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a120 box5620_4_gram28_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x97a29732926193217290329021909270321072a9a295917395a2 box5620_4_gram28_run48_eq (box5620_4_gram28_run56_eq)))))))

def box5620_4_gram28 : Tree 12 := .close 61 0x97a29732926193217290329021909270321072a9a295917395a271929072a29192619031a1902190a12072a9a097a295917395a27192a09290729261903172a9a297a295917395a27192926172a9a297a295917395a2719272a9a297a29595a2926172a9a297a2959173716395a2a291a12072a9a097a1767693
private theorem box5620_4_gram28_checked : box5620_4_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram28_run (by decide +kernel)

private def box5620_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram27_right.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290))).map Grid.toRows)
private def box5620_4_gram29_run0 : Option (Grid 12) := box5620_4_gram29_run0Rows.map Grid.ofRows
private theorem box5620_4_gram29_run0_eq : (box5620_4_gram27_right.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290)) = box5620_4_gram29_run0 := by decide +kernel

private def box5620_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram29_run0.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290))).map Grid.toRows)
private def box5620_4_gram29_run8 : Option (Grid 12) := box5620_4_gram29_run8Rows.map Grid.ofRows
private theorem box5620_4_gram29_run8_eq : (box5620_4_gram29_run0.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290)) = box5620_4_gram29_run8 := by decide +kernel

private def box5620_4_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram29_run8.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2))).map Grid.toRows)
private def box5620_4_gram29_run16 : Option (Grid 12) := box5620_4_gram29_run16Rows.map Grid.ofRows
private theorem box5620_4_gram29_run16_eq : (box5620_4_gram29_run8.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2)) = box5620_4_gram29_run16 := by decide +kernel

private def box5620_4_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram29_run16.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a2))).map Grid.toRows)
private def box5620_4_gram29_run24 : Option (Grid 12) := box5620_4_gram29_run24Rows.map Grid.ofRows
private theorem box5620_4_gram29_run24_eq : (box5620_4_gram29_run16.bind (run row5620Orientation.signs 8 0x9732932192702130972032a772a5759095a2)) = box5620_4_gram29_run24 := by decide +kernel

private def box5620_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram29_run24.bind (run row5620Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5620_4_gram29_run32 : Option (Grid 12) := box5620_4_gram29_run32Rows.map Grid.ofRows
private theorem box5620_4_gram29_run32_eq : (box5620_4_gram29_run24.bind (run row5620Orientation.signs 1 0x9732)) = box5620_4_gram29_run32 := by decide +kernel

private theorem box5620_4_gram29_run : box5620_4_gram27_right.bind (run row5620Orientation.signs 33 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290) = box5620_4_gram29_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290 box5620_4_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290 box5620_4_gram29_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2 box5620_4_gram29_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x9732932192702130972032a772a5759095a2 box5620_4_gram29_run24_eq (box5620_4_gram29_run32_eq))))

def box5620_4_gram29 : Tree 12 := .close 33 0x9732932192702130972032a772a5759095a250a2a092a297a29595a272a9a29595a2a291a176a295a173a16395a292617290a697a397a297a0977693917390737290
private theorem box5620_4_gram29_checked : box5620_4_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram29_run (by decide +kernel)

def box5620_4_gram27 : Tree 12 := .split 12 0x7290904340314391926191737163a063a697a39776939063 7 9 (-135236266643703) box5620_4_gram28 box5620_4_gram29
private theorem box5620_4_gram27_checked : box5620_4_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram27_run box5620_4_gram27_left_eq box5620_4_gram27_right_eq box5620_4_gram28_checked box5620_4_gram29_checked

private def box5620_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram26_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_4_gram30_run0 : Option (Grid 12) := box5620_4_gram30_run0Rows.map Grid.ofRows
private theorem box5620_4_gram30_run0_eq : (box5620_4_gram26_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_4_gram30_run0 := by decide +kernel

private theorem box5620_4_gram30_run : box5620_4_gram26_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_4_gram30_run0 :=
  box5620_4_gram30_run0_eq

private def box5620_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram30_run0 0 0 7 9 (-135236266643703) false).map Grid.toRows)
private def box5620_4_gram30_left : Option (Grid 12) := box5620_4_gram30_leftRows.map Grid.ofRows
private theorem box5620_4_gram30_left_eq : splitChild? row5620Orientation.signs box5620_4_gram30_run0 0 0 7 9 (-135236266643703) false = box5620_4_gram30_left := by decide +kernel

private def box5620_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram30_run0 0 0 7 9 (-135236266643703) true).map Grid.toRows)
private def box5620_4_gram30_right : Option (Grid 12) := box5620_4_gram30_rightRows.map Grid.ofRows
private theorem box5620_4_gram30_right_eq : splitChild? row5620Orientation.signs box5620_4_gram30_run0 0 0 7 9 (-135236266643703) true = box5620_4_gram30_right := by decide +kernel

private theorem box5620_4_gram31_run : box5620_4_gram30_left.bind (run row5620Orientation.signs 0 0x0) = box5620_4_gram30_left :=
  run_from_zero row5620Orientation.signs 0 box5620_4_gram30_left

private def box5620_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram30_left 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram31_left : Option (Grid 12) := box5620_4_gram31_leftRows.map Grid.ofRows
private theorem box5620_4_gram31_left_eq : splitChild? row5620Orientation.signs box5620_4_gram30_left 0 0 1 9 (39840235925652) false = box5620_4_gram31_left := by decide +kernel

private def box5620_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram30_left 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram31_right : Option (Grid 12) := box5620_4_gram31_rightRows.map Grid.ofRows
private theorem box5620_4_gram31_right_eq : splitChild? row5620Orientation.signs box5620_4_gram30_left 0 0 1 9 (39840235925652) true = box5620_4_gram31_right := by decide +kernel

private def box5620_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram31_left.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a2719292612130321072a9a29732979261219072a9a295729395a29261))).map Grid.toRows)
private def box5620_4_gram32_run0 : Option (Grid 12) := box5620_4_gram32_run0Rows.map Grid.ofRows
private theorem box5620_4_gram32_run0_eq : (box5620_4_gram31_left.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a2719292612130321072a9a29732979261219072a9a295729395a29261)) = box5620_4_gram32_run0 := by decide +kernel

private def box5620_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram32_run0.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a2719292612130321072a9a297))).map Grid.toRows)
private def box5620_4_gram32_run8 : Option (Grid 12) := box5620_4_gram32_run8Rows.map Grid.ofRows
private theorem box5620_4_gram32_run8_eq : (box5620_4_gram32_run0.bind (run row5620Orientation.signs 8 0x713272312130321072a93297a29595a2719292612130321072a9a297)) = box5620_4_gram32_run8 := by decide +kernel

private def box5620_4_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram32_run8.bind (run row5620Orientation.signs 6 0x713272312130321072a93297))).map Grid.toRows)
private def box5620_4_gram32_run16 : Option (Grid 12) := box5620_4_gram32_run16Rows.map Grid.ofRows
private theorem box5620_4_gram32_run16_eq : (box5620_4_gram32_run8.bind (run row5620Orientation.signs 6 0x713272312130321072a93297)) = box5620_4_gram32_run16 := by decide +kernel

private theorem box5620_4_gram32_run : box5620_4_gram31_left.bind (run row5620Orientation.signs 22 0x713272312130321072a93297a29595a2719292612130321072a9a29732979261219072a9a295729395a29261) = box5620_4_gram32_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x713272312130321072a93297a29595a2719292612130321072a9a29732979261219072a9a295729395a29261 box5620_4_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x713272312130321072a93297a29595a2719292612130321072a9a297 box5620_4_gram32_run8_eq (box5620_4_gram32_run16_eq))

def box5620_4_gram32 : Tree 12 := .close 22 0x713272312130321072a93297a29595a2719292612130321072a9a29732979261219072a9a295729395a29261
private theorem box5620_4_gram32_checked : box5620_4_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram32_run (by decide +kernel)

private def box5620_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram31_right.bind (run row5620Orientation.signs 8 0x816282918194983282918194983282918194))).map Grid.toRows)
private def box5620_4_gram33_run0 : Option (Grid 12) := box5620_4_gram33_run0Rows.map Grid.ofRows
private theorem box5620_4_gram33_run0_eq : (box5620_4_gram31_right.bind (run row5620Orientation.signs 8 0x816282918194983282918194983282918194)) = box5620_4_gram33_run0 := by decide +kernel

private def box5620_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram33_run0.bind (run row5620Orientation.signs 1 0x8162))).map Grid.toRows)
private def box5620_4_gram33_run8 : Option (Grid 12) := box5620_4_gram33_run8Rows.map Grid.ofRows
private theorem box5620_4_gram33_run8_eq : (box5620_4_gram33_run0.bind (run row5620Orientation.signs 1 0x8162)) = box5620_4_gram33_run8 := by decide +kernel

private theorem box5620_4_gram33_run : box5620_4_gram31_right.bind (run row5620Orientation.signs 9 0x816282918194983282918194983282918194) = box5620_4_gram33_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x816282918194983282918194983282918194 box5620_4_gram33_run0_eq (box5620_4_gram33_run8_eq)

private def box5620_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram33_run8 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5620_4_gram33_left : Option (Grid 12) := box5620_4_gram33_leftRows.map Grid.ofRows
private theorem box5620_4_gram33_left_eq : splitChild? row5620Orientation.signs box5620_4_gram33_run8 0 0 3 9 (-148207702413161) false = box5620_4_gram33_left := by decide +kernel

private def box5620_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram33_run8 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5620_4_gram33_right : Option (Grid 12) := box5620_4_gram33_rightRows.map Grid.ofRows
private theorem box5620_4_gram33_right_eq : splitChild? row5620Orientation.signs box5620_4_gram33_run8 0 0 3 9 (-148207702413161) true = box5620_4_gram33_right := by decide +kernel

private def box5620_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram33_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a39783968194769390639843439140919031))).map Grid.toRows)
private def box5620_4_gram34_run0 : Option (Grid 12) := box5620_4_gram34_run0Rows.map Grid.ofRows
private theorem box5620_4_gram34_run0_eq : (box5620_4_gram33_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a39783968194769390639843439140919031)) = box5620_4_gram34_run0 := by decide +kernel

private def box5620_4_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram34_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a397))).map Grid.toRows)
private def box5620_4_gram34_run8 : Option (Grid 12) := box5620_4_gram34_run8Rows.map Grid.ofRows
private theorem box5620_4_gram34_run8_eq : (box5620_4_gram34_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a397)) = box5620_4_gram34_run8 := by decide +kernel

private def box5620_4_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram34_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083))).map Grid.toRows)
private def box5620_4_gram34_run16 : Option (Grid 12) := box5620_4_gram34_run16Rows.map Grid.ofRows
private theorem box5620_4_gram34_run16_eq : (box5620_4_gram34_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083)) = box5620_4_gram34_run16 := by decide +kernel

private def box5620_4_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram34_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192619841))).map Grid.toRows)
private def box5620_4_gram34_run24 : Option (Grid 12) := box5620_4_gram34_run24Rows.map Grid.ofRows
private theorem box5620_4_gram34_run24_eq : (box5620_4_gram34_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829192619841)) = box5620_4_gram34_run24 := by decide +kernel

private def box5620_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram34_run24.bind (run row5620Orientation.signs 3 0x312032a99286))).map Grid.toRows)
private def box5620_4_gram34_run32 : Option (Grid 12) := box5620_4_gram34_run32Rows.map Grid.ofRows
private theorem box5620_4_gram34_run32_eq : (box5620_4_gram34_run24.bind (run row5620Orientation.signs 3 0x312032a99286)) = box5620_4_gram34_run32 := by decide +kernel

private theorem box5620_4_gram34_run : box5620_4_gram33_left.bind (run row5620Orientation.signs 35 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a39783968194769390639843439140919031) = box5620_4_gram34_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a39783968194769390639843439140919031 box5620_4_gram34_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a397 box5620_4_gram34_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083 box5620_4_gram34_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x312032a99286a2952194428395a2a291829192619841 box5620_4_gram34_run24_eq (box5620_4_gram34_run32_eq))))

def box5620_4_gram34 : Tree 12 := .close 35 0x312032a99286a2952194428395a2a29182919261984142908130421032108396a176a6934083a173716380628291984180312190a39783968194769390639843439140919031
private theorem box5620_4_gram34_checked : box5620_4_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram34_run (by decide +kernel)

private def box5620_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram33_right.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261984180312130a3978396329681949832))).map Grid.toRows)
private def box5620_4_gram35_run0 : Option (Grid 12) := box5620_4_gram35_run0Rows.map Grid.ofRows
private theorem box5620_4_gram35_run0_eq : (box5620_4_gram33_right.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261984180312130a3978396329681949832)) = box5620_4_gram35_run0 := by decide +kernel

private def box5620_4_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram35_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261))).map Grid.toRows)
private def box5620_4_gram35_run8 : Option (Grid 12) := box5620_4_gram35_run8Rows.map Grid.ofRows
private theorem box5620_4_gram35_run8_eq : (box5620_4_gram35_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261)) = box5620_4_gram35_run8 := by decide +kernel

private def box5620_4_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram35_run8.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210))).map Grid.toRows)
private def box5620_4_gram35_run16 : Option (Grid 12) := box5620_4_gram35_run16Rows.map Grid.ofRows
private theorem box5620_4_gram35_run16_eq : (box5620_4_gram35_run8.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210)) = box5620_4_gram35_run16 := by decide +kernel

private def box5620_4_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram35_run16.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a2))).map Grid.toRows)
private def box5620_4_gram35_run24 : Option (Grid 12) := box5620_4_gram35_run24Rows.map Grid.ofRows
private theorem box5620_4_gram35_run24_eq : (box5620_4_gram35_run16.bind (run row5620Orientation.signs 8 0x9281984181302130321032a983969286a295819495a2)) = box5620_4_gram35_run24 := by decide +kernel

private def box5620_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram35_run24.bind (run row5620Orientation.signs 3 0x928198418130))).map Grid.toRows)
private def box5620_4_gram35_run32 : Option (Grid 12) := box5620_4_gram35_run32Rows.map Grid.ofRows
private theorem box5620_4_gram35_run32_eq : (box5620_4_gram35_run24.bind (run row5620Orientation.signs 3 0x928198418130)) = box5620_4_gram35_run32 := by decide +kernel

private theorem box5620_4_gram35_run : box5620_4_gram33_right.bind (run row5620Orientation.signs 35 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261984180312130a3978396329681949832) = box5620_4_gram35_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261984180312130a3978396329681949832 box5620_4_gram35_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261 box5620_4_gram35_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210 box5620_4_gram35_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x9281984181302130321032a983969286a295819495a2 box5620_4_gram35_run24_eq (box5620_4_gram35_run32_eq))))

def box5620_4_gram35 : Tree 12 := .close 35 0x9281984181302130321032a983969286a295819495a280629832829198418031813021303210839632968194a2938062983282919261984180312130a3978396329681949832
private theorem box5620_4_gram35_checked : box5620_4_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram35_run (by decide +kernel)

def box5620_4_gram33 : Tree 12 := .split 9 0x816282918194983282918194983282918194 3 9 (-148207702413161) box5620_4_gram34 box5620_4_gram35
private theorem box5620_4_gram33_checked : box5620_4_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram33_run box5620_4_gram33_left_eq box5620_4_gram33_right_eq box5620_4_gram34_checked box5620_4_gram35_checked

def box5620_4_gram31 : Tree 12 := .split 0 0x0 1 9 (39840235925652) box5620_4_gram32 box5620_4_gram33
private theorem box5620_4_gram31_checked : box5620_4_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram31_run box5620_4_gram31_left_eq box5620_4_gram31_right_eq box5620_4_gram32_checked box5620_4_gram33_checked

private def box5620_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram30_right.bind (run row5620Orientation.signs 6 0xa1737163a063a697a3977693))).map Grid.toRows)
private def box5620_4_gram36_run0 : Option (Grid 12) := box5620_4_gram36_run0Rows.map Grid.ofRows
private theorem box5620_4_gram36_run0_eq : (box5620_4_gram30_right.bind (run row5620Orientation.signs 6 0xa1737163a063a697a3977693)) = box5620_4_gram36_run0 := by decide +kernel

private theorem box5620_4_gram36_run : box5620_4_gram30_right.bind (run row5620Orientation.signs 6 0xa1737163a063a697a3977693) = box5620_4_gram36_run0 :=
  box5620_4_gram36_run0_eq

private def box5620_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram36_run0 0 0 1 9 (39840235925652) false).map Grid.toRows)
private def box5620_4_gram36_left : Option (Grid 12) := box5620_4_gram36_leftRows.map Grid.ofRows
private theorem box5620_4_gram36_left_eq : splitChild? row5620Orientation.signs box5620_4_gram36_run0 0 0 1 9 (39840235925652) false = box5620_4_gram36_left := by decide +kernel

private def box5620_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram36_run0 0 0 1 9 (39840235925652) true).map Grid.toRows)
private def box5620_4_gram36_right : Option (Grid 12) := box5620_4_gram36_rightRows.map Grid.ofRows
private theorem box5620_4_gram36_right_eq : splitChild? row5620Orientation.signs box5620_4_gram36_run0 0 0 1 9 (39840235925652) true = box5620_4_gram36_right := by decide +kernel

private def box5620_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram36_left.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a2919261219072a9a176a295a17395a2a29192617190))).map Grid.toRows)
private def box5620_4_gram37_run0 : Option (Grid 12) := box5620_4_gram37_run0Rows.map Grid.ofRows
private theorem box5620_4_gram37_run0_eq : (box5620_4_gram36_left.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a2919261219072a9a176a295a17395a2a29192617190)) = box5620_4_gram37_run0 := by decide +kernel

private def box5620_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram37_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a29192612190))).map Grid.toRows)
private def box5620_4_gram37_run8 : Option (Grid 12) := box5620_4_gram37_run8Rows.map Grid.ofRows
private theorem box5620_4_gram37_run8_eq : (box5620_4_gram37_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a29192612190)) = box5620_4_gram37_run8 := by decide +kernel

private def box5620_4_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram37_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176))).map Grid.toRows)
private def box5620_4_gram37_run16 : Option (Grid 12) := box5620_4_gram37_run16Rows.map Grid.ofRows
private theorem box5620_4_gram37_run16_eq : (box5620_4_gram37_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176)) = box5620_4_gram37_run16 := by decide +kernel

private def box5620_4_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram37_run16.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a0929072))).map Grid.toRows)
private def box5620_4_gram37_run24 : Option (Grid 12) := box5620_4_gram37_run24Rows.map Grid.ofRows
private theorem box5620_4_gram37_run24_eq : (box5620_4_gram37_run16.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a0929072)) = box5620_4_gram37_run24 := by decide +kernel

private def box5620_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram37_run24.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a295))).map Grid.toRows)
private def box5620_4_gram37_run32 : Option (Grid 12) := box5620_4_gram37_run32Rows.map Grid.ofRows
private theorem box5620_4_gram37_run32_eq : (box5620_4_gram37_run24.bind (run row5620Orientation.signs 8 0x3120329772a5a295729395a2a291926175902130a12032103297a097a295)) = box5620_4_gram37_run32 := by decide +kernel

private def box5620_4_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram37_run32.bind (run row5620Orientation.signs 7 0x3120329772a5a295729395a2a291))).map Grid.toRows)
private def box5620_4_gram37_run40 : Option (Grid 12) := box5620_4_gram37_run40Rows.map Grid.ofRows
private theorem box5620_4_gram37_run40_eq : (box5620_4_gram37_run32.bind (run row5620Orientation.signs 7 0x3120329772a5a295729395a2a291)) = box5620_4_gram37_run40 := by decide +kernel

private theorem box5620_4_gram37_run : box5620_4_gram36_left.bind (run row5620Orientation.signs 47 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a2919261219072a9a176a295a17395a2a29192617190) = box5620_4_gram37_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a2919261219072a9a176a295a17395a2a29192617190 box5620_4_gram37_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a29192612190 box5620_4_gram37_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176 box5620_4_gram37_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a0929072 box5620_4_gram37_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x3120329772a5a295729395a2a291926175902130a12032103297a097a295 box5620_4_gram37_run32_eq (box5620_4_gram37_run40_eq)))))

def box5620_4_gram37 : Tree 12 := .close 47 0x3120329772a5a295729395a2a291926175902130a12032103297a097a2957293a173906395a250a27192a09290726032a291926132612190321072a9a176a295906395a271926032a2919261219072a9a176a295a17395a2a29192617190
private theorem box5620_4_gram37_checked : box5620_4_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram37_run (by decide +kernel)

private def box5620_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram36_right.bind (run row5620Orientation.signs 8 0x81628291819498328291819498328291819498329261))).map Grid.toRows)
private def box5620_4_gram38_run0 : Option (Grid 12) := box5620_4_gram38_run0Rows.map Grid.ofRows
private theorem box5620_4_gram38_run0_eq : (box5620_4_gram36_right.bind (run row5620Orientation.signs 8 0x81628291819498328291819498328291819498329261)) = box5620_4_gram38_run0 := by decide +kernel

private def box5620_4_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram38_run0.bind (run row5620Orientation.signs 3 0x816282918194))).map Grid.toRows)
private def box5620_4_gram38_run8 : Option (Grid 12) := box5620_4_gram38_run8Rows.map Grid.ofRows
private theorem box5620_4_gram38_run8_eq : (box5620_4_gram38_run0.bind (run row5620Orientation.signs 3 0x816282918194)) = box5620_4_gram38_run8 := by decide +kernel

private theorem box5620_4_gram38_run : box5620_4_gram36_right.bind (run row5620Orientation.signs 11 0x81628291819498328291819498328291819498329261) = box5620_4_gram38_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x81628291819498328291819498328291819498329261 box5620_4_gram38_run0_eq (box5620_4_gram38_run8_eq)

private def box5620_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram38_run8 0 0 3 9 (-148207702413161) false).map Grid.toRows)
private def box5620_4_gram38_left : Option (Grid 12) := box5620_4_gram38_leftRows.map Grid.ofRows
private theorem box5620_4_gram38_left_eq : splitChild? row5620Orientation.signs box5620_4_gram38_run8 0 0 3 9 (-148207702413161) false = box5620_4_gram38_left := by decide +kernel

private def box5620_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_4_gram38_run8 0 0 3 9 (-148207702413161) true).map Grid.toRows)
private def box5620_4_gram38_right : Option (Grid 12) := box5620_4_gram38_rightRows.map Grid.ofRows
private theorem box5620_4_gram38_right_eq : splitChild? row5620Orientation.signs box5620_4_gram38_run8 0 0 3 9 (-148207702413161) true = box5620_4_gram38_right := by decide +kernel

private def box5620_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram38_left.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396a17681947693a1939063984343919031))).map Grid.toRows)
private def box5620_4_gram39_run0 : Option (Grid 12) := box5620_4_gram39_run0Rows.map Grid.ofRows
private theorem box5620_4_gram39_run0_eq : (box5620_4_gram38_left.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396a17681947693a1939063984343919031)) = box5620_4_gram39_run0 := by decide +kernel

private def box5620_4_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram39_run0.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396))).map Grid.toRows)
private def box5620_4_gram39_run8 : Option (Grid 12) := box5620_4_gram39_run8Rows.map Grid.ofRows
private theorem box5620_4_gram39_run8_eq : (box5620_4_gram39_run0.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396)) = box5620_4_gram39_run8 := by decide +kernel

private def box5620_4_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram39_run8.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291))).map Grid.toRows)
private def box5620_4_gram39_run16 : Option (Grid 12) := box5620_4_gram39_run16Rows.map Grid.ofRows
private theorem box5620_4_gram39_run16_eq : (box5620_4_gram39_run8.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291)) = box5620_4_gram39_run16 := by decide +kernel

private def box5620_4_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram39_run16.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176))).map Grid.toRows)
private def box5620_4_gram39_run24 : Option (Grid 12) := box5620_4_gram39_run24Rows.map Grid.ofRows
private theorem box5620_4_gram39_run24_eq : (box5620_4_gram39_run16.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176)) = box5620_4_gram39_run24 := by decide +kernel

private def box5620_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram39_run24.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a29182919261))).map Grid.toRows)
private def box5620_4_gram39_run32 : Option (Grid 12) := box5620_4_gram39_run32Rows.map Grid.ofRows
private theorem box5620_4_gram39_run32_eq : (box5620_4_gram39_run24.bind (run row5620Orientation.signs 8 0x713272312130321072a932a99286a2952194428395a2a29182919261)) = box5620_4_gram39_run32 := by decide +kernel

private def box5620_4_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram39_run32.bind (run row5620Orientation.signs 6 0x713272312130321072a932a9))).map Grid.toRows)
private def box5620_4_gram39_run40 : Option (Grid 12) := box5620_4_gram39_run40Rows.map Grid.ofRows
private theorem box5620_4_gram39_run40_eq : (box5620_4_gram39_run32.bind (run row5620Orientation.signs 6 0x713272312130321072a932a9)) = box5620_4_gram39_run40 := by decide +kernel

private theorem box5620_4_gram39_run : box5620_4_gram38_left.bind (run row5620Orientation.signs 46 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396a17681947693a1939063984343919031) = box5620_4_gram39_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396a17681947693a1939063984343919031 box5620_4_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396 box5620_4_gram39_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291 box5620_4_gram39_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176 box5620_4_gram39_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x713272312130321072a932a99286a2952194428395a2a29182919261 box5620_4_gram39_run32_eq (box5620_4_gram39_run40_eq)))))

def box5620_4_gram39 : Tree 12 := .close 46 0x713272312130321072a932a99286a2952194428395a2a291829192613261984142902190813032108396a176a29581947163804395a28062a2918291429140919261984180312190a3978396a17681947693a1939063984343919031
private theorem box5620_4_gram39_checked : box5620_4_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box5620_4_gram39_run (by decide +kernel)

private def box5620_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram38_right.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a39783963296a1768194a6937693a2939832))).map Grid.toRows)
private def box5620_4_gram40_run0 : Option (Grid 12) := box5620_4_gram40_run0Rows.map Grid.ofRows
private theorem box5620_4_gram40_run0_eq : (box5620_4_gram38_right.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a39783963296a1768194a6937693a2939832)) = box5620_4_gram40_run0 := by decide +kernel

private def box5620_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram40_run0.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a397))).map Grid.toRows)
private def box5620_4_gram40_run8 : Option (Grid 12) := box5620_4_gram40_run8Rows.map Grid.ofRows
private theorem box5620_4_gram40_run8_eq : (box5620_4_gram40_run0.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a397)) = box5620_4_gram40_run8 := by decide +kernel

private def box5620_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram40_run8.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a2918291984180318130213032108396329681948062))).map Grid.toRows)
private def box5620_4_gram40_run16 : Option (Grid 12) := box5620_4_gram40_run16Rows.map Grid.ofRows
private theorem box5620_4_gram40_run16_eq : (box5620_4_gram40_run8.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a2918291984180318130213032108396329681948062)) = box5620_4_gram40_run16 := by decide +kernel

private def box5620_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram40_run16.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841))).map Grid.toRows)
private def box5620_4_gram40_run24 : Option (Grid 12) := box5620_4_gram40_run24Rows.map Grid.ofRows
private theorem box5620_4_gram40_run24_eq : (box5620_4_gram40_run16.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841)) = box5620_4_gram40_run24 := by decide +kernel

private def box5620_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram40_run24.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a295))).map Grid.toRows)
private def box5620_4_gram40_run32 : Option (Grid 12) := box5620_4_gram40_run32Rows.map Grid.ofRows
private theorem box5620_4_gram40_run32_eq : (box5620_4_gram40_run24.bind (run row5620Orientation.signs 8 0x973292813281984181302130321072a9839632969286a295)) = box5620_4_gram40_run32 := by decide +kernel

private def box5620_4_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram40_run32.bind (run row5620Orientation.signs 4 0x9732928132819841))).map Grid.toRows)
private def box5620_4_gram40_run40 : Option (Grid 12) := box5620_4_gram40_run40Rows.map Grid.ofRows
private theorem box5620_4_gram40_run40_eq : (box5620_4_gram40_run32.bind (run row5620Orientation.signs 4 0x9732928132819841)) = box5620_4_gram40_run40 := by decide +kernel

private theorem box5620_4_gram40_run : box5620_4_gram38_right.bind (run row5620Orientation.signs 44 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a39783963296a1768194a6937693a2939832) = box5620_4_gram40_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a39783963296a1768194a6937693a2939832 box5620_4_gram40_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a397 box5620_4_gram40_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a2918291984180318130213032108396329681948062 box5620_4_gram40_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841 box5620_4_gram40_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x973292813281984181302130321072a9839632969286a295 box5620_4_gram40_run32_eq (box5620_4_gram40_run40_eq)))))

def box5620_4_gram40 : Tree 12 := .close 44 0x973292813281984181302130321072a9839632969286a2958194729395a280629832a29182919841803181302130321083963296819480629832a13282919261984180312130a39783963296a1768194a6937693a2939832
private theorem box5620_4_gram40_checked : box5620_4_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram40_run (by decide +kernel)

def box5620_4_gram38 : Tree 12 := .split 11 0x81628291819498328291819498328291819498329261 3 9 (-148207702413161) box5620_4_gram39 box5620_4_gram40
private theorem box5620_4_gram38_checked : box5620_4_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram38_run box5620_4_gram38_left_eq box5620_4_gram38_right_eq box5620_4_gram39_checked box5620_4_gram40_checked

def box5620_4_gram36 : Tree 12 := .split 6 0xa1737163a063a697a3977693 1 9 (39840235925652) box5620_4_gram37 box5620_4_gram38
private theorem box5620_4_gram36_checked : box5620_4_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram36_run box5620_4_gram36_left_eq box5620_4_gram36_right_eq box5620_4_gram37_checked box5620_4_gram38_checked

def box5620_4_gram30 : Tree 12 := .split 1 0x9063 7 9 (-135236266643703) box5620_4_gram31 box5620_4_gram36
private theorem box5620_4_gram30_checked : box5620_4_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram30_run box5620_4_gram30_left_eq box5620_4_gram30_right_eq box5620_4_gram31_checked box5620_4_gram36_checked

def box5620_4_gram26 : Tree 12 := .split 0 0x0 3 9 (-167350155833166) box5620_4_gram27 box5620_4_gram30
private theorem box5620_4_gram26_checked : box5620_4_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram26_run box5620_4_gram26_left_eq box5620_4_gram26_right_eq box5620_4_gram27_checked box5620_4_gram30_checked

private def box5620_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram25_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_4_gram41_run0 : Option (Grid 12) := box5620_4_gram41_run0Rows.map Grid.ofRows
private theorem box5620_4_gram41_run0_eq : (box5620_4_gram25_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_4_gram41_run0 := by decide +kernel

private theorem box5620_4_gram41_run : box5620_4_gram25_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_4_gram41_run0 :=
  box5620_4_gram41_run0_eq

def box5620_4_gram41 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_4_gram41_checked : box5620_4_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram41_run (by decide +kernel)

def box5620_4_gram25 : Tree 12 := .split 2 0x72637693 1 9 (61775531923395) box5620_4_gram26 box5620_4_gram41
private theorem box5620_4_gram25_checked : box5620_4_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_4_gram25_run box5620_4_gram25_left_eq box5620_4_gram25_right_eq box5620_4_gram26_checked box5620_4_gram41_checked

def box5620_4_gram3 : Tree 12 := .split 1 0x9843 7 9 (-158702531986861) box5620_4_gram4 box5620_4_gram25
private theorem box5620_4_gram3_checked : box5620_4_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram3_run box5620_4_gram3_left_eq box5620_4_gram3_right_eq box5620_4_gram4_checked box5620_4_gram25_checked

private def box5620_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram2_right.bind (run row5620Orientation.signs 8 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293))).map Grid.toRows)
private def box5620_4_gram42_run0 : Option (Grid 12) := box5620_4_gram42_run0Rows.map Grid.ofRows
private theorem box5620_4_gram42_run0_eq : (box5620_4_gram2_right.bind (run row5620Orientation.signs 8 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293)) = box5620_4_gram42_run0 := by decide +kernel

private def box5620_4_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram42_run0.bind (run row5620Orientation.signs 8 0x936292313210218681949184829381629832913293212130321081949184))).map Grid.toRows)
private def box5620_4_gram42_run8 : Option (Grid 12) := box5620_4_gram42_run8Rows.map Grid.ofRows
private theorem box5620_4_gram42_run8_eq : (box5620_4_gram42_run0.bind (run row5620Orientation.signs 8 0x936292313210218681949184829381629832913293212130321081949184)) = box5620_4_gram42_run8 := by decide +kernel

private def box5620_4_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram42_run8.bind (run row5620Orientation.signs 7 0x9362923132102186819491848293))).map Grid.toRows)
private def box5620_4_gram42_run16 : Option (Grid 12) := box5620_4_gram42_run16Rows.map Grid.ofRows
private theorem box5620_4_gram42_run16_eq : (box5620_4_gram42_run8.bind (run row5620Orientation.signs 7 0x9362923132102186819491848293)) = box5620_4_gram42_run16 := by decide +kernel

private theorem box5620_4_gram42_run : box5620_4_gram2_right.bind (run row5620Orientation.signs 23 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293) = box5620_4_gram42_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293 box5620_4_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x936292313210218681949184829381629832913293212130321081949184 box5620_4_gram42_run8_eq (box5620_4_gram42_run16_eq))

def box5620_4_gram42 : Tree 12 := .close 23 0x93629231321021868194918482938162983291329321213032108194918482938162983291329321213032968293
private theorem box5620_4_gram42_checked : box5620_4_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram42_run (by decide +kernel)

def box5620_4_gram2 : Tree 12 := .split 0 0x0 3 9 (-129065248993155) box5620_4_gram3 box5620_4_gram42
private theorem box5620_4_gram2_checked : box5620_4_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram2_run box5620_4_gram2_left_eq box5620_4_gram2_right_eq box5620_4_gram3_checked box5620_4_gram42_checked

private def box5620_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_4_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_4_gram43_run0 : Option (Grid 12) := box5620_4_gram43_run0Rows.map Grid.ofRows
private theorem box5620_4_gram43_run0_eq : (box5620_4_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_4_gram43_run0 := by decide +kernel

private theorem box5620_4_gram43_run : box5620_4_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_4_gram43_run0 :=
  box5620_4_gram43_run0_eq

def box5620_4_gram43 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_4_gram43_checked : box5620_4_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box5620_4_gram43_run (by decide +kernel)

def box5620_4_gram1 : Tree 12 := .split 15 0x213032102130321082633261213032103261213032106032326121303210 1 9 (105646123918880) box5620_4_gram2 box5620_4_gram43
theorem box5620_4_gram1_checked : box5620_4_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_4_gram1_run box5620_4_gram1_left_eq box5620_4_gram1_right_eq box5620_4_gram2_checked box5620_4_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
