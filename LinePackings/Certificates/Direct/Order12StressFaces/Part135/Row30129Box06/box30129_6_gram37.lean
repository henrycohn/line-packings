module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06.Bounds

/-! # Gram checks for row 30129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_6_gram37_run : box30129_6_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_6_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_6_gram3_right

private def box30129_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram3_right 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box30129_6_gram37_left : Option (Grid 12) := box30129_6_gram37_leftRows.map Grid.ofRows
private theorem box30129_6_gram37_left_eq : splitChild? row30129Orientation.signs box30129_6_gram3_right 0 0 4 5 (69984104083915) false = box30129_6_gram37_left := by decide +kernel

private def box30129_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram3_right 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box30129_6_gram37_right : Option (Grid 12) := box30129_6_gram37_rightRows.map Grid.ofRows
private theorem box30129_6_gram37_right_eq : splitChild? row30129Orientation.signs box30129_6_gram3_right 0 0 4 5 (69984104083915) true = box30129_6_gram37_right := by decide +kernel

private def box30129_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram37_left.bind (run row30129Orientation.signs 7 0xb487b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_6_gram38_run0 : Option (Grid 12) := box30129_6_gram38_run0Rows.map Grid.ofRows
private theorem box30129_6_gram38_run0_eq : (box30129_6_gram37_left.bind (run row30129Orientation.signs 7 0xb487b754875454b9b495b4857594)) = box30129_6_gram38_run0 := by decide +kernel

private theorem box30129_6_gram38_run : box30129_6_gram37_left.bind (run row30129Orientation.signs 7 0xb487b754875454b9b495b4857594) = box30129_6_gram38_run0 :=
  box30129_6_gram38_run0_eq

def box30129_6_gram38 : Tree 12 := .close 7 0xb487b754875454b9b495b4857594
private theorem box30129_6_gram38_checked : box30129_6_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram38_run (by decide +kernel)

private def box30129_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram37_right.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_6_gram39_run0 : Option (Grid 12) := box30129_6_gram39_run0Rows.map Grid.ofRows
private theorem box30129_6_gram39_run0_eq : (box30129_6_gram37_right.bind (run row30129Orientation.signs 1 0x9154)) = box30129_6_gram39_run0 := by decide +kernel

private theorem box30129_6_gram39_run : box30129_6_gram37_right.bind (run row30129Orientation.signs 1 0x9154) = box30129_6_gram39_run0 :=
  box30129_6_gram39_run0_eq

private def box30129_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram39_run0 0 0 2 8 (-169125404029473) false).map Grid.toRows)
private def box30129_6_gram39_left : Option (Grid 12) := box30129_6_gram39_leftRows.map Grid.ofRows
private theorem box30129_6_gram39_left_eq : splitChild? row30129Orientation.signs box30129_6_gram39_run0 0 0 2 8 (-169125404029473) false = box30129_6_gram39_left := by decide +kernel

private def box30129_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram39_run0 0 0 2 8 (-169125404029473) true).map Grid.toRows)
private def box30129_6_gram39_right : Option (Grid 12) := box30129_6_gram39_rightRows.map Grid.ofRows
private theorem box30129_6_gram39_right_eq : splitChild? row30129Orientation.signs box30129_6_gram39_run0 0 0 2 8 (-169125404029473) true = box30129_6_gram39_right := by decide +kernel

private def box30129_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram39_left.bind (run row30129Orientation.signs 8 0x865265b886b56582856265b885628652))).map Grid.toRows)
private def box30129_6_gram40_run0 : Option (Grid 12) := box30129_6_gram40_run0Rows.map Grid.ofRows
private theorem box30129_6_gram40_run0_eq : (box30129_6_gram39_left.bind (run row30129Orientation.signs 8 0x865265b886b56582856265b885628652)) = box30129_6_gram40_run0 := by decide +kernel

private theorem box30129_6_gram40_run : box30129_6_gram39_left.bind (run row30129Orientation.signs 8 0x865265b886b56582856265b885628652) = box30129_6_gram40_run0 :=
  box30129_6_gram40_run0_eq

def box30129_6_gram40 : Tree 12 := .close 8 0x865265b886b56582856265b885628652
private theorem box30129_6_gram40_checked : box30129_6_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram40_run (by decide +kernel)

private def box30129_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram39_right.bind (run row30129Orientation.signs 32 0x42b886b5b485b28521946582856242b8b28686b5b485b28565828562865286b56582856286b565828562865286b56582856286b5a6826582856286b565828562865286b56582856286b565828562865286b5658286b565828652))).map Grid.toRows)
private def box30129_6_gram41_run0 : Option (Grid 12) := box30129_6_gram41_run0Rows.map Grid.ofRows
private theorem box30129_6_gram41_run0_eq : (box30129_6_gram39_right.bind (run row30129Orientation.signs 32 0x42b886b5b485b28521946582856242b8b28686b5b485b28565828562865286b56582856286b565828562865286b56582856286b5a6826582856286b565828562865286b56582856286b565828562865286b5658286b565828652)) = box30129_6_gram41_run0 := by decide +kernel

private def box30129_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram41_run0.bind (run row30129Orientation.signs 13 0x42b886b5b485b28521946582856242b8b28686b5b485b2856582))).map Grid.toRows)
private def box30129_6_gram41_run32 : Option (Grid 12) := box30129_6_gram41_run32Rows.map Grid.ofRows
private theorem box30129_6_gram41_run32_eq : (box30129_6_gram41_run0.bind (run row30129Orientation.signs 13 0x42b886b5b485b28521946582856242b8b28686b5b485b2856582)) = box30129_6_gram41_run32 := by decide +kernel

private theorem box30129_6_gram41_run : box30129_6_gram39_right.bind (run row30129Orientation.signs 45 0x42b886b5b485b28521946582856242b8b28686b5b485b28565828562865286b56582856286b565828562865286b56582856286b5a6826582856286b565828562865286b56582856286b565828562865286b5658286b565828652) = box30129_6_gram41_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0x42b886b5b485b28521946582856242b8b28686b5b485b28565828562865286b56582856286b565828562865286b56582856286b5a6826582856286b565828562865286b56582856286b565828562865286b5658286b565828652 box30129_6_gram41_run0_eq (box30129_6_gram41_run32_eq)

private def box30129_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram41_run32 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box30129_6_gram41_left : Option (Grid 12) := box30129_6_gram41_leftRows.map Grid.ofRows
private theorem box30129_6_gram41_left_eq : splitChild? row30129Orientation.signs box30129_6_gram41_run32 0 0 4 5 (92715742484436) false = box30129_6_gram41_left := by decide +kernel

private def box30129_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_6_gram41_run32 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box30129_6_gram41_right : Option (Grid 12) := box30129_6_gram41_rightRows.map Grid.ofRows
private theorem box30129_6_gram41_right_eq : splitChild? row30129Orientation.signs box30129_6_gram41_run32 0 0 4 5 (92715742484436) true = box30129_6_gram41_right := by decide +kernel

private def box30129_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram41_left.bind (run row30129Orientation.signs 28 0xb16565b4b194b564b46261526451654161bab1a6b194a6526152614264b8b495ba85a685b4856485a2854285b18521949154658285624251))).map Grid.toRows)
private def box30129_6_gram42_run0 : Option (Grid 12) := box30129_6_gram42_run0Rows.map Grid.ofRows
private theorem box30129_6_gram42_run0_eq : (box30129_6_gram41_left.bind (run row30129Orientation.signs 28 0xb16565b4b194b564b46261526451654161bab1a6b194a6526152614264b8b495ba85a685b4856485a2854285b18521949154658285624251)) = box30129_6_gram42_run0 := by decide +kernel

private theorem box30129_6_gram42_run : box30129_6_gram41_left.bind (run row30129Orientation.signs 28 0xb16565b4b194b564b46261526451654161bab1a6b194a6526152614264b8b495ba85a685b4856485a2854285b18521949154658285624251) = box30129_6_gram42_run0 :=
  box30129_6_gram42_run0_eq

def box30129_6_gram42 : Tree 12 := .close 28 0xb16565b4b194b564b46261526451654161bab1a6b194a6526152614264b8b495ba85a685b4856485a2854285b18521949154658285624251
private theorem box30129_6_gram42_checked : box30129_6_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box30129_6_gram42_run (by decide +kernel)

private def box30129_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_6_gram41_right.bind (run row30129Orientation.signs 32 0xb18686b58165b194816491546154b462865261526451654161ba64b8b1a6ba85a685b4856152614264b86485b18581a4b194215465828562865242b8b4854251))).map Grid.toRows)
private def box30129_6_gram43_run0 : Option (Grid 12) := box30129_6_gram43_run0Rows.map Grid.ofRows
private theorem box30129_6_gram43_run0_eq : (box30129_6_gram41_right.bind (run row30129Orientation.signs 32 0xb18686b58165b194816491546154b462865261526451654161ba64b8b1a6ba85a685b4856152614264b86485b18581a4b194215465828562865242b8b4854251)) = box30129_6_gram43_run0 := by decide +kernel

private theorem box30129_6_gram43_run : box30129_6_gram41_right.bind (run row30129Orientation.signs 32 0xb18686b58165b194816491546154b462865261526451654161ba64b8b1a6ba85a685b4856152614264b86485b18581a4b194215465828562865242b8b4854251) = box30129_6_gram43_run0 :=
  box30129_6_gram43_run0_eq

def box30129_6_gram43 : Tree 12 := .close 32 0xb18686b58165b194816491546154b462865261526451654161ba64b8b1a6ba85a685b4856152614264b86485b18581a4b194215465828562865242b8b4854251
private theorem box30129_6_gram43_checked : box30129_6_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box30129_6_gram43_run (by decide +kernel)

def box30129_6_gram41 : Tree 12 := .split 45 0x42b886b5b485b28521946582856242b8b28686b5b485b28565828562865286b56582856286b565828562865286b56582856286b5a6826582856286b565828562865286b56582856286b565828562865286b5658286b565828652 4 5 (92715742484436) box30129_6_gram42 box30129_6_gram43
private theorem box30129_6_gram41_checked : box30129_6_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram41_run box30129_6_gram41_left_eq box30129_6_gram41_right_eq box30129_6_gram42_checked box30129_6_gram43_checked

def box30129_6_gram39 : Tree 12 := .split 1 0x9154 2 8 (-169125404029473) box30129_6_gram40 box30129_6_gram41
private theorem box30129_6_gram39_checked : box30129_6_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram39_run box30129_6_gram39_left_eq box30129_6_gram39_right_eq box30129_6_gram40_checked box30129_6_gram41_checked

def box30129_6_gram37 : Tree 12 := .split 0 0x0 4 5 (69984104083915) box30129_6_gram38 box30129_6_gram39
theorem box30129_6_gram37_checked : box30129_6_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_6_gram37_run box30129_6_gram37_left_eq box30129_6_gram37_right_eq box30129_6_gram38_checked box30129_6_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
