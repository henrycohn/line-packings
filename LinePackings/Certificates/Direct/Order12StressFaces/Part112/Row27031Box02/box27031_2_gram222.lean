module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_2_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram221_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram222_run0 : Option (Grid 12) := box27031_2_gram222_run0Rows.map Grid.ofRows
private theorem box27031_2_gram222_run0_eq : (box27031_2_gram221_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram222_run0 := by decide +kernel

private theorem box27031_2_gram222_run : box27031_2_gram221_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram222_run0 :=
  box27031_2_gram222_run0_eq

private def box27031_2_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram222_run0 0 0 0 10 (-61814350029590) false).map Grid.toRows)
private def box27031_2_gram222_left : Option (Grid 12) := box27031_2_gram222_leftRows.map Grid.ofRows
private theorem box27031_2_gram222_left_eq : splitChild? row27031Orientation.signs box27031_2_gram222_run0 0 0 0 10 (-61814350029590) false = box27031_2_gram222_left := by decide +kernel

private def box27031_2_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram222_run0 0 0 0 10 (-61814350029590) true).map Grid.toRows)
private def box27031_2_gram222_right : Option (Grid 12) := box27031_2_gram222_rightRows.map Grid.ofRows
private theorem box27031_2_gram222_right_eq : splitChild? row27031Orientation.signs box27031_2_gram222_run0 0 0 0 10 (-61814350029590) true = box27031_2_gram222_right := by decide +kernel

private theorem box27031_2_gram223_run : box27031_2_gram222_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram222_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram222_left

private def box27031_2_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram222_left 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram223_left : Option (Grid 12) := box27031_2_gram223_leftRows.map Grid.ofRows
private theorem box27031_2_gram223_left_eq : splitChild? row27031Orientation.signs box27031_2_gram222_left 0 0 0 7 (157610525625455) false = box27031_2_gram223_left := by decide +kernel

private def box27031_2_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram222_left 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram223_right : Option (Grid 12) := box27031_2_gram223_rightRows.map Grid.ofRows
private theorem box27031_2_gram223_right_eq : splitChild? row27031Orientation.signs box27031_2_gram222_left 0 0 0 7 (157610525625455) true = box27031_2_gram223_right := by decide +kernel

private theorem box27031_2_gram224_run : box27031_2_gram223_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram223_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram223_left

private def box27031_2_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram223_left 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram224_left : Option (Grid 12) := box27031_2_gram224_leftRows.map Grid.ofRows
private theorem box27031_2_gram224_left_eq : splitChild? row27031Orientation.signs box27031_2_gram223_left 0 0 4 7 (-157610525625456) false = box27031_2_gram224_left := by decide +kernel

private def box27031_2_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram223_left 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram224_right : Option (Grid 12) := box27031_2_gram224_rightRows.map Grid.ofRows
private theorem box27031_2_gram224_right_eq : splitChild? row27031Orientation.signs box27031_2_gram223_left 0 0 4 7 (-157610525625456) true = box27031_2_gram224_right := by decide +kernel

private def box27031_2_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram224_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram225_run0 : Option (Grid 12) := box27031_2_gram225_run0Rows.map Grid.ofRows
private theorem box27031_2_gram225_run0_eq : (box27031_2_gram224_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram225_run0 := by decide +kernel

private theorem box27031_2_gram225_run : box27031_2_gram224_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram225_run0 :=
  box27031_2_gram225_run0_eq

private def box27031_2_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram225_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram225_left : Option (Grid 12) := box27031_2_gram225_leftRows.map Grid.ofRows
private theorem box27031_2_gram225_left_eq : splitChild? row27031Orientation.signs box27031_2_gram225_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram225_left := by decide +kernel

private def box27031_2_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram225_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram225_right : Option (Grid 12) := box27031_2_gram225_rightRows.map Grid.ofRows
private theorem box27031_2_gram225_right_eq : splitChild? row27031Orientation.signs box27031_2_gram225_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram225_right := by decide +kernel

private def box27031_2_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram225_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_2_gram226_run0 : Option (Grid 12) := box27031_2_gram226_run0Rows.map Grid.ofRows
private theorem box27031_2_gram226_run0_eq : (box27031_2_gram225_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_2_gram226_run0 := by decide +kernel

private theorem box27031_2_gram226_run : box27031_2_gram225_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_2_gram226_run0 :=
  box27031_2_gram226_run0_eq

private def box27031_2_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram226_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram226_left : Option (Grid 12) := box27031_2_gram226_leftRows.map Grid.ofRows
private theorem box27031_2_gram226_left_eq : splitChild? row27031Orientation.signs box27031_2_gram226_run0 0 0 0 7 (133967693008527) false = box27031_2_gram226_left := by decide +kernel

private def box27031_2_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram226_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram226_right : Option (Grid 12) := box27031_2_gram226_rightRows.map Grid.ofRows
private theorem box27031_2_gram226_right_eq : splitChild? row27031Orientation.signs box27031_2_gram226_run0 0 0 0 7 (133967693008527) true = box27031_2_gram226_right := by decide +kernel

private def box27031_2_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram226_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_2_gram227_run0 : Option (Grid 12) := box27031_2_gram227_run0Rows.map Grid.ofRows
private theorem box27031_2_gram227_run0_eq : (box27031_2_gram226_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140)) = box27031_2_gram227_run0 := by decide +kernel

private theorem box27031_2_gram227_run : box27031_2_gram226_left.bind (run row27031Orientation.signs 7 0xa1302130a320917432a0a2707140) = box27031_2_gram227_run0 :=
  box27031_2_gram227_run0_eq

private def box27031_2_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram227_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram227_left : Option (Grid 12) := box27031_2_gram227_leftRows.map Grid.ofRows
private theorem box27031_2_gram227_left_eq : splitChild? row27031Orientation.signs box27031_2_gram227_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram227_left := by decide +kernel

private def box27031_2_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram227_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram227_right : Option (Grid 12) := box27031_2_gram227_rightRows.map Grid.ofRows
private theorem box27031_2_gram227_right_eq : splitChild? row27031Orientation.signs box27031_2_gram227_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram227_right := by decide +kernel

private def box27031_2_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram227_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a971423132a0a340a497429771949174))).map Grid.toRows)
private def box27031_2_gram228_run0 : Option (Grid 12) := box27031_2_gram228_run0Rows.map Grid.ofRows
private theorem box27031_2_gram228_run0_eq : (box27031_2_gram227_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a971423132a0a340a497429771949174)) = box27031_2_gram228_run0 := by decide +kernel

private theorem box27031_2_gram228_run : box27031_2_gram227_left.bind (run row27031Orientation.signs 13 0x432121402130429792a1a971423132a0a340a497429771949174) = box27031_2_gram228_run0 :=
  box27031_2_gram228_run0_eq

def box27031_2_gram228 : Tree 12 := .close 13 0x432121402130429792a1a971423132a0a340a497429771949174
private theorem box27031_2_gram228_checked : box27031_2_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram227_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram228_run (by decide +kernel)

private def box27031_2_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram227_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140))).map Grid.toRows)
private def box27031_2_gram229_run0 : Option (Grid 12) := box27031_2_gram229_run0Rows.map Grid.ofRows
private theorem box27031_2_gram229_run0_eq : (box27031_2_gram227_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140)) = box27031_2_gram229_run0 := by decide +kernel

private theorem box27031_2_gram229_run : box27031_2_gram227_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140) = box27031_2_gram229_run0 :=
  box27031_2_gram229_run0_eq

def box27031_2_gram229 : Tree 12 := .close 9 0x109790a491749074907292a1a971a4717140
private theorem box27031_2_gram229_checked : box27031_2_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram227_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram229_run (by decide +kernel)

def box27031_2_gram227 : Tree 12 := .split 7 0xa1302130a320917432a0a2707140 4 7 (-181253358242384) box27031_2_gram228 box27031_2_gram229
private theorem box27031_2_gram227_checked : box27031_2_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram226_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram227_run box27031_2_gram227_left_eq box27031_2_gram227_right_eq box27031_2_gram228_checked box27031_2_gram229_checked

private def box27031_2_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram226_right.bind (run row27031Orientation.signs 23 0x4210429792a42143a490324021304297907292a1a971423132a0a430a1302130a32090a74297917432a0a2707140))).map Grid.toRows)
private def box27031_2_gram230_run0 : Option (Grid 12) := box27031_2_gram230_run0Rows.map Grid.ofRows
private theorem box27031_2_gram230_run0_eq : (box27031_2_gram226_right.bind (run row27031Orientation.signs 23 0x4210429792a42143a490324021304297907292a1a971423132a0a430a1302130a32090a74297917432a0a2707140)) = box27031_2_gram230_run0 := by decide +kernel

private theorem box27031_2_gram230_run : box27031_2_gram226_right.bind (run row27031Orientation.signs 23 0x4210429792a42143a490324021304297907292a1a971423132a0a430a1302130a32090a74297917432a0a2707140) = box27031_2_gram230_run0 :=
  box27031_2_gram230_run0_eq

def box27031_2_gram230 : Tree 12 := .close 23 0x4210429792a42143a490324021304297907292a1a971423132a0a430a1302130a32090a74297917432a0a2707140
private theorem box27031_2_gram230_checked : box27031_2_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram226_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram230_run (by decide +kernel)

def box27031_2_gram226 : Tree 12 := .split 1 0xa340 0 7 (133967693008527) box27031_2_gram227 box27031_2_gram230
private theorem box27031_2_gram226_checked : box27031_2_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram225_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram226_run box27031_2_gram226_left_eq box27031_2_gram226_right_eq box27031_2_gram227_checked box27031_2_gram230_checked

private def box27031_2_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram225_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_2_gram231_run0 : Option (Grid 12) := box27031_2_gram231_run0Rows.map Grid.ofRows
private theorem box27031_2_gram231_run0_eq : (box27031_2_gram225_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_2_gram231_run0 := by decide +kernel

private theorem box27031_2_gram231_run : box27031_2_gram225_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_2_gram231_run0 :=
  box27031_2_gram231_run0_eq

private def box27031_2_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram231_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram231_left : Option (Grid 12) := box27031_2_gram231_leftRows.map Grid.ofRows
private theorem box27031_2_gram231_left_eq : splitChild? row27031Orientation.signs box27031_2_gram231_run0 0 0 0 7 (133967693008527) false = box27031_2_gram231_left := by decide +kernel

private def box27031_2_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram231_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram231_right : Option (Grid 12) := box27031_2_gram231_rightRows.map Grid.ofRows
private theorem box27031_2_gram231_right_eq : splitChild? row27031Orientation.signs box27031_2_gram231_run0 0 0 0 7 (133967693008527) true = box27031_2_gram231_right := by decide +kernel

private def box27031_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram231_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_2_gram232_run0 : Option (Grid 12) := box27031_2_gram232_run0Rows.map Grid.ofRows
private theorem box27031_2_gram232_run0_eq : (box27031_2_gram231_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_2_gram232_run0 := by decide +kernel

private theorem box27031_2_gram232_run : box27031_2_gram231_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_2_gram232_run0 :=
  box27031_2_gram232_run0_eq

private def box27031_2_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram232_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram232_left : Option (Grid 12) := box27031_2_gram232_leftRows.map Grid.ofRows
private theorem box27031_2_gram232_left_eq : splitChild? row27031Orientation.signs box27031_2_gram232_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram232_left := by decide +kernel

private def box27031_2_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram232_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram232_right : Option (Grid 12) := box27031_2_gram232_rightRows.map Grid.ofRows
private theorem box27031_2_gram232_right_eq : splitChild? row27031Orientation.signs box27031_2_gram232_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram232_right := by decide +kernel

private def box27031_2_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram232_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140))).map Grid.toRows)
private def box27031_2_gram233_run0 : Option (Grid 12) := box27031_2_gram233_run0Rows.map Grid.ofRows
private theorem box27031_2_gram233_run0_eq : (box27031_2_gram232_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140)) = box27031_2_gram233_run0 := by decide +kernel

private theorem box27031_2_gram233_run : box27031_2_gram232_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140) = box27031_2_gram233_run0 :=
  box27031_2_gram233_run0_eq

def box27031_2_gram233 : Tree 12 := .close 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140
private theorem box27031_2_gram233_checked : box27031_2_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram232_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram233_run (by decide +kernel)

private def box27031_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram232_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140))).map Grid.toRows)
private def box27031_2_gram234_run0 : Option (Grid 12) := box27031_2_gram234_run0Rows.map Grid.ofRows
private theorem box27031_2_gram234_run0_eq : (box27031_2_gram232_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140)) = box27031_2_gram234_run0 := by decide +kernel

private theorem box27031_2_gram234_run : box27031_2_gram232_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174a37073407140) = box27031_2_gram234_run0 :=
  box27031_2_gram234_run0_eq

def box27031_2_gram234 : Tree 12 := .close 12 0x90439372907292a1a97190719341a1309174a37073407140
private theorem box27031_2_gram234_checked : box27031_2_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram232_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram234_run (by decide +kernel)

def box27031_2_gram232 : Tree 12 := .split 3 0x213032a0a270 4 7 (-181253358242384) box27031_2_gram233 box27031_2_gram234
private theorem box27031_2_gram232_checked : box27031_2_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram231_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram232_run box27031_2_gram232_left_eq box27031_2_gram232_right_eq box27031_2_gram233_checked box27031_2_gram234_checked

private def box27031_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram231_right.bind (run row27031Orientation.signs 9 0x9341a1302130a320917432a0a27071407320))).map Grid.toRows)
private def box27031_2_gram235_run0 : Option (Grid 12) := box27031_2_gram235_run0Rows.map Grid.ofRows
private theorem box27031_2_gram235_run0_eq : (box27031_2_gram231_right.bind (run row27031Orientation.signs 9 0x9341a1302130a320917432a0a27071407320)) = box27031_2_gram235_run0 := by decide +kernel

private theorem box27031_2_gram235_run : box27031_2_gram231_right.bind (run row27031Orientation.signs 9 0x9341a1302130a320917432a0a27071407320) = box27031_2_gram235_run0 :=
  box27031_2_gram235_run0_eq

private def box27031_2_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram235_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram235_left : Option (Grid 12) := box27031_2_gram235_leftRows.map Grid.ofRows
private theorem box27031_2_gram235_left_eq : splitChild? row27031Orientation.signs box27031_2_gram235_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram235_left := by decide +kernel

private def box27031_2_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram235_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram235_right : Option (Grid 12) := box27031_2_gram235_rightRows.map Grid.ofRows
private theorem box27031_2_gram235_right_eq : splitChild? row27031Orientation.signs box27031_2_gram235_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram235_right := by decide +kernel

private def box27031_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram235_left.bind (run row27031Orientation.signs 18 0x4210429721979243937292a1a971423132a0a34042977194917492a1a971a47073407140))).map Grid.toRows)
private def box27031_2_gram236_run0 : Option (Grid 12) := box27031_2_gram236_run0Rows.map Grid.ofRows
private theorem box27031_2_gram236_run0_eq : (box27031_2_gram235_left.bind (run row27031Orientation.signs 18 0x4210429721979243937292a1a971423132a0a34042977194917492a1a971a47073407140)) = box27031_2_gram236_run0 := by decide +kernel

private theorem box27031_2_gram236_run : box27031_2_gram235_left.bind (run row27031Orientation.signs 18 0x4210429721979243937292a1a971423132a0a34042977194917492a1a971a47073407140) = box27031_2_gram236_run0 :=
  box27031_2_gram236_run0_eq

def box27031_2_gram236 : Tree 12 := .close 18 0x4210429721979243937292a1a971423132a0a34042977194917492a1a971a47073407140
private theorem box27031_2_gram236_checked : box27031_2_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram235_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram236_run (by decide +kernel)

private def box27031_2_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram235_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341903190a79174a97173407140))).map Grid.toRows)
private def box27031_2_gram237_run0 : Option (Grid 12) := box27031_2_gram237_run0Rows.map Grid.ofRows
private theorem box27031_2_gram237_run0_eq : (box27031_2_gram235_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341903190a79174a97173407140)) = box27031_2_gram237_run0 := by decide +kernel

private theorem box27031_2_gram237_run : box27031_2_gram235_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719341903190a79174a97173407140) = box27031_2_gram237_run0 :=
  box27031_2_gram237_run0_eq

def box27031_2_gram237 : Tree 12 := .close 12 0x90439372907292a1a9719341903190a79174a97173407140
private theorem box27031_2_gram237_checked : box27031_2_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram235_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram237_run (by decide +kernel)

def box27031_2_gram235 : Tree 12 := .split 9 0x9341a1302130a320917432a0a27071407320 4 7 (-181253358242384) box27031_2_gram236 box27031_2_gram237
private theorem box27031_2_gram235_checked : box27031_2_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram231_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram235_run box27031_2_gram235_left_eq box27031_2_gram235_right_eq box27031_2_gram236_checked box27031_2_gram237_checked

def box27031_2_gram231 : Tree 12 := .split 1 0xa340 0 7 (133967693008527) box27031_2_gram232 box27031_2_gram235
private theorem box27031_2_gram231_checked : box27031_2_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram225_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram231_run box27031_2_gram231_left_eq box27031_2_gram231_right_eq box27031_2_gram232_checked box27031_2_gram235_checked

def box27031_2_gram225 : Tree 12 := .split 2 0xa4977194 0 10 (-85661323501211) box27031_2_gram226 box27031_2_gram231
private theorem box27031_2_gram225_checked : box27031_2_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram224_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram225_run box27031_2_gram225_left_eq box27031_2_gram225_right_eq box27031_2_gram226_checked box27031_2_gram231_checked

private theorem box27031_2_gram238_run : box27031_2_gram224_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram224_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram224_right

private def box27031_2_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram224_right 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram238_left : Option (Grid 12) := box27031_2_gram238_leftRows.map Grid.ofRows
private theorem box27031_2_gram238_left_eq : splitChild? row27031Orientation.signs box27031_2_gram224_right 0 0 0 10 (-85661323501211) false = box27031_2_gram238_left := by decide +kernel

private def box27031_2_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram224_right 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram238_right : Option (Grid 12) := box27031_2_gram238_rightRows.map Grid.ofRows
private theorem box27031_2_gram238_right_eq : splitChild? row27031Orientation.signs box27031_2_gram224_right 0 0 0 10 (-85661323501211) true = box27031_2_gram238_right := by decide +kernel

private def box27031_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram238_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a130))).map Grid.toRows)
private def box27031_2_gram239_run0 : Option (Grid 12) := box27031_2_gram239_run0Rows.map Grid.ofRows
private theorem box27031_2_gram239_run0_eq : (box27031_2_gram238_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a130)) = box27031_2_gram239_run0 := by decide +kernel

private theorem box27031_2_gram239_run : box27031_2_gram238_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a130) = box27031_2_gram239_run0 :=
  box27031_2_gram239_run0_eq

private def box27031_2_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram239_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram239_left : Option (Grid 12) := box27031_2_gram239_leftRows.map Grid.ofRows
private theorem box27031_2_gram239_left_eq : splitChild? row27031Orientation.signs box27031_2_gram239_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram239_left := by decide +kernel

private def box27031_2_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram239_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram239_right : Option (Grid 12) := box27031_2_gram239_rightRows.map Grid.ofRows
private theorem box27031_2_gram239_right_eq : splitChild? row27031Orientation.signs box27031_2_gram239_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram239_right := by decide +kernel

private def box27031_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram239_left.bind (run row27031Orientation.signs 14 0x407270424270429792a1a97142312130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_2_gram240_run0 : Option (Grid 12) := box27031_2_gram240_run0Rows.map Grid.ofRows
private theorem box27031_2_gram240_run0_eq : (box27031_2_gram239_left.bind (run row27031Orientation.signs 14 0x407270424270429792a1a97142312130917432a0a340a49771947140)) = box27031_2_gram240_run0 := by decide +kernel

private theorem box27031_2_gram240_run : box27031_2_gram239_left.bind (run row27031Orientation.signs 14 0x407270424270429792a1a97142312130917432a0a340a49771947140) = box27031_2_gram240_run0 :=
  box27031_2_gram240_run0_eq

def box27031_2_gram240 : Tree 12 := .close 14 0x407270424270429792a1a97142312130917432a0a340a49771947140
private theorem box27031_2_gram240_checked : box27031_2_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram239_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram240_run (by decide +kernel)

private def box27031_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram239_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_2_gram241_run0 : Option (Grid 12) := box27031_2_gram241_run0Rows.map Grid.ofRows
private theorem box27031_2_gram241_run0_eq : (box27031_2_gram239_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_2_gram241_run0 := by decide +kernel

private theorem box27031_2_gram241_run : box27031_2_gram239_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_2_gram241_run0 :=
  box27031_2_gram241_run0_eq

private def box27031_2_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram241_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram241_left : Option (Grid 12) := box27031_2_gram241_leftRows.map Grid.ofRows
private theorem box27031_2_gram241_left_eq : splitChild? row27031Orientation.signs box27031_2_gram241_run0 0 0 0 7 (133967693008527) false = box27031_2_gram241_left := by decide +kernel

private def box27031_2_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram241_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram241_right : Option (Grid 12) := box27031_2_gram241_rightRows.map Grid.ofRows
private theorem box27031_2_gram241_right_eq : splitChild? row27031Orientation.signs box27031_2_gram241_run0 0 0 0 7 (133967693008527) true = box27031_2_gram241_right := by decide +kernel

private def box27031_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram241_left.bind (run row27031Orientation.signs 6 0x429792a1a971a27042707140))).map Grid.toRows)
private def box27031_2_gram242_run0 : Option (Grid 12) := box27031_2_gram242_run0Rows.map Grid.ofRows
private theorem box27031_2_gram242_run0_eq : (box27031_2_gram241_left.bind (run row27031Orientation.signs 6 0x429792a1a971a27042707140)) = box27031_2_gram242_run0 := by decide +kernel

private theorem box27031_2_gram242_run : box27031_2_gram241_left.bind (run row27031Orientation.signs 6 0x429792a1a971a27042707140) = box27031_2_gram242_run0 :=
  box27031_2_gram242_run0_eq

def box27031_2_gram242 : Tree 12 := .close 6 0x429792a1a971a27042707140
private theorem box27031_2_gram242_checked : box27031_2_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram241_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram242_run (by decide +kernel)

private def box27031_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram241_right.bind (run row27031Orientation.signs 6 0x429792a1a971a27042707140))).map Grid.toRows)
private def box27031_2_gram243_run0 : Option (Grid 12) := box27031_2_gram243_run0Rows.map Grid.ofRows
private theorem box27031_2_gram243_run0_eq : (box27031_2_gram241_right.bind (run row27031Orientation.signs 6 0x429792a1a971a27042707140)) = box27031_2_gram243_run0 := by decide +kernel

private theorem box27031_2_gram243_run : box27031_2_gram241_right.bind (run row27031Orientation.signs 6 0x429792a1a971a27042707140) = box27031_2_gram243_run0 :=
  box27031_2_gram243_run0_eq

def box27031_2_gram243 : Tree 12 := .close 6 0x429792a1a971a27042707140
private theorem box27031_2_gram243_checked : box27031_2_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram241_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram243_run (by decide +kernel)

def box27031_2_gram241 : Tree 12 := .split 2 0x91747140 0 7 (133967693008527) box27031_2_gram242 box27031_2_gram243
private theorem box27031_2_gram241_checked : box27031_2_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram239_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram241_run box27031_2_gram241_left_eq box27031_2_gram241_right_eq box27031_2_gram242_checked box27031_2_gram243_checked

def box27031_2_gram239 : Tree 12 := .split 6 0x42314230213032a0a270a130 4 7 (-133967693008528) box27031_2_gram240 box27031_2_gram241
private theorem box27031_2_gram239_checked : box27031_2_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram238_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram239_run box27031_2_gram239_left_eq box27031_2_gram239_right_eq box27031_2_gram240_checked box27031_2_gram241_checked

private def box27031_2_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram238_right.bind (run row27031Orientation.signs 8 0x42a04230213032a0a270a340a430a130))).map Grid.toRows)
private def box27031_2_gram244_run0 : Option (Grid 12) := box27031_2_gram244_run0Rows.map Grid.ofRows
private theorem box27031_2_gram244_run0_eq : (box27031_2_gram238_right.bind (run row27031Orientation.signs 8 0x42a04230213032a0a270a340a430a130)) = box27031_2_gram244_run0 := by decide +kernel

private theorem box27031_2_gram244_run : box27031_2_gram238_right.bind (run row27031Orientation.signs 8 0x42a04230213032a0a270a340a430a130) = box27031_2_gram244_run0 :=
  box27031_2_gram244_run0_eq

private def box27031_2_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram244_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram244_left : Option (Grid 12) := box27031_2_gram244_leftRows.map Grid.ofRows
private theorem box27031_2_gram244_left_eq : splitChild? row27031Orientation.signs box27031_2_gram244_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram244_left := by decide +kernel

private def box27031_2_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram244_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram244_right : Option (Grid 12) := box27031_2_gram244_rightRows.map Grid.ofRows
private theorem box27031_2_gram244_right_eq : splitChild? row27031Orientation.signs box27031_2_gram244_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram244_right := by decide +kernel

private def box27031_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram244_left.bind (run row27031Orientation.signs 13 0x407270424297923193412130917432a0a340a497719442707140))).map Grid.toRows)
private def box27031_2_gram245_run0 : Option (Grid 12) := box27031_2_gram245_run0Rows.map Grid.ofRows
private theorem box27031_2_gram245_run0_eq : (box27031_2_gram244_left.bind (run row27031Orientation.signs 13 0x407270424297923193412130917432a0a340a497719442707140)) = box27031_2_gram245_run0 := by decide +kernel

private theorem box27031_2_gram245_run : box27031_2_gram244_left.bind (run row27031Orientation.signs 13 0x407270424297923193412130917432a0a340a497719442707140) = box27031_2_gram245_run0 :=
  box27031_2_gram245_run0_eq

def box27031_2_gram245 : Tree 12 := .close 13 0x407270424297923193412130917432a0a340a497719442707140
private theorem box27031_2_gram245_checked : box27031_2_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram244_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram245_run (by decide +kernel)

private def box27031_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram244_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_2_gram246_run0 : Option (Grid 12) := box27031_2_gram246_run0Rows.map Grid.ofRows
private theorem box27031_2_gram246_run0_eq : (box27031_2_gram244_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_2_gram246_run0 := by decide +kernel

private theorem box27031_2_gram246_run : box27031_2_gram244_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_2_gram246_run0 :=
  box27031_2_gram246_run0_eq

private def box27031_2_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram246_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram246_left : Option (Grid 12) := box27031_2_gram246_leftRows.map Grid.ofRows
private theorem box27031_2_gram246_left_eq : splitChild? row27031Orientation.signs box27031_2_gram246_run0 0 0 0 7 (133967693008527) false = box27031_2_gram246_left := by decide +kernel

private def box27031_2_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram246_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram246_right : Option (Grid 12) := box27031_2_gram246_rightRows.map Grid.ofRows
private theorem box27031_2_gram246_right_eq : splitChild? row27031Orientation.signs box27031_2_gram246_run0 0 0 0 7 (133967693008527) true = box27031_2_gram246_right := by decide +kernel

private def box27031_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram246_left.bind (run row27031Orientation.signs 9 0xa094a974907292a1a9719071a470a2707140))).map Grid.toRows)
private def box27031_2_gram247_run0 : Option (Grid 12) := box27031_2_gram247_run0Rows.map Grid.ofRows
private theorem box27031_2_gram247_run0_eq : (box27031_2_gram246_left.bind (run row27031Orientation.signs 9 0xa094a974907292a1a9719071a470a2707140)) = box27031_2_gram247_run0 := by decide +kernel

private theorem box27031_2_gram247_run : box27031_2_gram246_left.bind (run row27031Orientation.signs 9 0xa094a974907292a1a9719071a470a2707140) = box27031_2_gram247_run0 :=
  box27031_2_gram247_run0_eq

def box27031_2_gram247 : Tree 12 := .close 9 0xa094a974907292a1a9719071a470a2707140
private theorem box27031_2_gram247_checked : box27031_2_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram246_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram247_run (by decide +kernel)

private def box27031_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram246_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971a27042707140))).map Grid.toRows)
private def box27031_2_gram248_run0 : Option (Grid 12) := box27031_2_gram248_run0Rows.map Grid.ofRows
private theorem box27031_2_gram248_run0_eq : (box27031_2_gram246_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971a27042707140)) = box27031_2_gram248_run0 := by decide +kernel

private theorem box27031_2_gram248_run : box27031_2_gram246_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971a27042707140) = box27031_2_gram248_run0 :=
  box27031_2_gram248_run0_eq

def box27031_2_gram248 : Tree 12 := .close 7 0x7420429792a1a971a27042707140
private theorem box27031_2_gram248_checked : box27031_2_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram246_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram248_run (by decide +kernel)

def box27031_2_gram246 : Tree 12 := .split 2 0x91747140 0 7 (133967693008527) box27031_2_gram247 box27031_2_gram248
private theorem box27031_2_gram246_checked : box27031_2_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram244_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram246_run box27031_2_gram246_left_eq box27031_2_gram246_right_eq box27031_2_gram247_checked box27031_2_gram248_checked

def box27031_2_gram244 : Tree 12 := .split 8 0x42a04230213032a0a270a340a430a130 4 7 (-133967693008528) box27031_2_gram245 box27031_2_gram246
private theorem box27031_2_gram244_checked : box27031_2_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram238_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram244_run box27031_2_gram244_left_eq box27031_2_gram244_right_eq box27031_2_gram245_checked box27031_2_gram246_checked

def box27031_2_gram238 : Tree 12 := .split 0 0x0 0 10 (-85661323501211) box27031_2_gram239 box27031_2_gram244
private theorem box27031_2_gram238_checked : box27031_2_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram224_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram238_run box27031_2_gram238_left_eq box27031_2_gram238_right_eq box27031_2_gram239_checked box27031_2_gram244_checked

def box27031_2_gram224 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box27031_2_gram225 box27031_2_gram238
private theorem box27031_2_gram224_checked : box27031_2_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram223_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram224_run box27031_2_gram224_left_eq box27031_2_gram224_right_eq box27031_2_gram225_checked box27031_2_gram238_checked

private def box27031_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram223_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_2_gram249_run0 : Option (Grid 12) := box27031_2_gram249_run0Rows.map Grid.ofRows
private theorem box27031_2_gram249_run0_eq : (box27031_2_gram223_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_2_gram249_run0 := by decide +kernel

private theorem box27031_2_gram249_run : box27031_2_gram223_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_2_gram249_run0 :=
  box27031_2_gram249_run0_eq

private def box27031_2_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram249_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram249_left : Option (Grid 12) := box27031_2_gram249_leftRows.map Grid.ofRows
private theorem box27031_2_gram249_left_eq : splitChild? row27031Orientation.signs box27031_2_gram249_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram249_left := by decide +kernel

private def box27031_2_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram249_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram249_right : Option (Grid 12) := box27031_2_gram249_rightRows.map Grid.ofRows
private theorem box27031_2_gram249_right_eq : splitChild? row27031Orientation.signs box27031_2_gram249_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram249_right := by decide +kernel

private def box27031_2_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram249_left.bind (run row27031Orientation.signs 17 0x703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194))).map Grid.toRows)
private def box27031_2_gram250_run0 : Option (Grid 12) := box27031_2_gram250_run0Rows.map Grid.ofRows
private theorem box27031_2_gram250_run0_eq : (box27031_2_gram249_left.bind (run row27031Orientation.signs 17 0x703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194)) = box27031_2_gram250_run0 := by decide +kernel

private theorem box27031_2_gram250_run : box27031_2_gram249_left.bind (run row27031Orientation.signs 17 0x703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194) = box27031_2_gram250_run0 :=
  box27031_2_gram250_run0_eq

private def box27031_2_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram250_run0 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram250_left : Option (Grid 12) := box27031_2_gram250_leftRows.map Grid.ofRows
private theorem box27031_2_gram250_left_eq : splitChild? row27031Orientation.signs box27031_2_gram250_run0 0 0 0 10 (-85661323501211) false = box27031_2_gram250_left := by decide +kernel

private def box27031_2_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram250_run0 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram250_right : Option (Grid 12) := box27031_2_gram250_rightRows.map Grid.ofRows
private theorem box27031_2_gram250_right_eq : splitChild? row27031Orientation.signs box27031_2_gram250_run0 0 0 0 10 (-85661323501211) true = box27031_2_gram250_right := by decide +kernel

private def box27031_2_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram250_left.bind (run row27031Orientation.signs 31 0x21402130421032104297214392a03240213042979072703292a1a9719071423132a0a2707340a13071302130a32042979174703232a0a270a34073407130))).map Grid.toRows)
private def box27031_2_gram251_run0 : Option (Grid 12) := box27031_2_gram251_run0Rows.map Grid.ofRows
private theorem box27031_2_gram251_run0_eq : (box27031_2_gram250_left.bind (run row27031Orientation.signs 31 0x21402130421032104297214392a03240213042979072703292a1a9719071423132a0a2707340a13071302130a32042979174703232a0a270a34073407130)) = box27031_2_gram251_run0 := by decide +kernel

private theorem box27031_2_gram251_run : box27031_2_gram250_left.bind (run row27031Orientation.signs 31 0x21402130421032104297214392a03240213042979072703292a1a9719071423132a0a2707340a13071302130a32042979174703232a0a270a34073407130) = box27031_2_gram251_run0 :=
  box27031_2_gram251_run0_eq

def box27031_2_gram251 : Tree 12 := .close 31 0x21402130421032104297214392a03240213042979072703292a1a9719071423132a0a2707340a13071302130a32042979174703232a0a270a34073407130
private theorem box27031_2_gram251_checked : box27031_2_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram250_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram251_run (by decide +kernel)

private def box27031_2_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram250_right.bind (run row27031Orientation.signs 32 0x4210429792432143937292a032a0a3402130a42042979072423192a0a27092a79072703232a0a270734092a742977032a9719071a2707340a130713021309174703232a0a270a3407130))).map Grid.toRows)
private def box27031_2_gram252_run0 : Option (Grid 12) := box27031_2_gram252_run0Rows.map Grid.ofRows
private theorem box27031_2_gram252_run0_eq : (box27031_2_gram250_right.bind (run row27031Orientation.signs 32 0x4210429792432143937292a032a0a3402130a42042979072423192a0a27092a79072703232a0a270734092a742977032a9719071a2707340a130713021309174703232a0a270a3407130)) = box27031_2_gram252_run0 := by decide +kernel

private def box27031_2_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram252_run0.bind (run row27031Orientation.signs 5 0x42104297924321439372))).map Grid.toRows)
private def box27031_2_gram252_run32 : Option (Grid 12) := box27031_2_gram252_run32Rows.map Grid.ofRows
private theorem box27031_2_gram252_run32_eq : (box27031_2_gram252_run0.bind (run row27031Orientation.signs 5 0x42104297924321439372)) = box27031_2_gram252_run32 := by decide +kernel

private theorem box27031_2_gram252_run : box27031_2_gram250_right.bind (run row27031Orientation.signs 37 0x4210429792432143937292a032a0a3402130a42042979072423192a0a27092a79072703232a0a270734092a742977032a9719071a2707340a130713021309174703232a0a270a3407130) = box27031_2_gram252_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x4210429792432143937292a032a0a3402130a42042979072423192a0a27092a79072703232a0a270734092a742977032a9719071a2707340a130713021309174703232a0a270a3407130 box27031_2_gram252_run0_eq (box27031_2_gram252_run32_eq)

def box27031_2_gram252 : Tree 12 := .close 37 0x4210429792432143937292a032a0a3402130a42042979072423192a0a27092a79072703232a0a270734092a742977032a9719071a2707340a130713021309174703232a0a270a3407130
private theorem box27031_2_gram252_checked : box27031_2_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram250_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram252_run (by decide +kernel)

def box27031_2_gram250 : Tree 12 := .split 17 0x703232a0a2707340703232a0a270734070327340703232a0a2707340a340a4977194 0 10 (-85661323501211) box27031_2_gram251 box27031_2_gram252
private theorem box27031_2_gram250_checked : box27031_2_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram249_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram250_run box27031_2_gram250_left_eq box27031_2_gram250_right_eq box27031_2_gram251_checked box27031_2_gram252_checked

private theorem box27031_2_gram253_run : box27031_2_gram249_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram249_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram249_right

private def box27031_2_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram249_right 0 0 0 10 (-85661323501211) false).map Grid.toRows)
private def box27031_2_gram253_left : Option (Grid 12) := box27031_2_gram253_leftRows.map Grid.ofRows
private theorem box27031_2_gram253_left_eq : splitChild? row27031Orientation.signs box27031_2_gram249_right 0 0 0 10 (-85661323501211) false = box27031_2_gram253_left := by decide +kernel

private def box27031_2_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram249_right 0 0 0 10 (-85661323501211) true).map Grid.toRows)
private def box27031_2_gram253_right : Option (Grid 12) := box27031_2_gram253_rightRows.map Grid.ofRows
private theorem box27031_2_gram253_right_eq : splitChild? row27031Orientation.signs box27031_2_gram249_right 0 0 0 10 (-85661323501211) true = box27031_2_gram253_right := by decide +kernel

private def box27031_2_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram253_left.bind (run row27031Orientation.signs 5 0x4230213032a0a270a340))).map Grid.toRows)
private def box27031_2_gram254_run0 : Option (Grid 12) := box27031_2_gram254_run0Rows.map Grid.ofRows
private theorem box27031_2_gram254_run0_eq : (box27031_2_gram253_left.bind (run row27031Orientation.signs 5 0x4230213032a0a270a340)) = box27031_2_gram254_run0 := by decide +kernel

private theorem box27031_2_gram254_run : box27031_2_gram253_left.bind (run row27031Orientation.signs 5 0x4230213032a0a270a340) = box27031_2_gram254_run0 :=
  box27031_2_gram254_run0_eq

private def box27031_2_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram254_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram254_left : Option (Grid 12) := box27031_2_gram254_leftRows.map Grid.ofRows
private theorem box27031_2_gram254_left_eq : splitChild? row27031Orientation.signs box27031_2_gram254_run0 0 0 0 7 (181253358242383) false = box27031_2_gram254_left := by decide +kernel

private def box27031_2_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram254_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram254_right : Option (Grid 12) := box27031_2_gram254_rightRows.map Grid.ofRows
private theorem box27031_2_gram254_right_eq : splitChild? row27031Orientation.signs box27031_2_gram254_run0 0 0 0 7 (181253358242383) true = box27031_2_gram254_right := by decide +kernel

private def box27031_2_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram254_left.bind (run row27031Orientation.signs 9 0x21309174a1307130423132a0a370a2707340))).map Grid.toRows)
private def box27031_2_gram255_run0 : Option (Grid 12) := box27031_2_gram255_run0Rows.map Grid.ofRows
private theorem box27031_2_gram255_run0_eq : (box27031_2_gram254_left.bind (run row27031Orientation.signs 9 0x21309174a1307130423132a0a370a2707340)) = box27031_2_gram255_run0 := by decide +kernel

private theorem box27031_2_gram255_run : box27031_2_gram254_left.bind (run row27031Orientation.signs 9 0x21309174a1307130423132a0a370a2707340) = box27031_2_gram255_run0 :=
  box27031_2_gram255_run0_eq

private def box27031_2_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram255_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram255_left : Option (Grid 12) := box27031_2_gram255_leftRows.map Grid.ofRows
private theorem box27031_2_gram255_left_eq : splitChild? row27031Orientation.signs box27031_2_gram255_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram255_left := by decide +kernel

private def box27031_2_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram255_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram255_right : Option (Grid 12) := box27031_2_gram255_rightRows.map Grid.ofRows
private theorem box27031_2_gram255_right_eq : splitChild? row27031Orientation.signs box27031_2_gram255_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram255_right := by decide +kernel

private def box27031_2_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram255_left.bind (run row27031Orientation.signs 8 0x429792a1a97171407194917442707140))).map Grid.toRows)
private def box27031_2_gram256_run0 : Option (Grid 12) := box27031_2_gram256_run0Rows.map Grid.ofRows
private theorem box27031_2_gram256_run0_eq : (box27031_2_gram255_left.bind (run row27031Orientation.signs 8 0x429792a1a97171407194917442707140)) = box27031_2_gram256_run0 := by decide +kernel

private theorem box27031_2_gram256_run : box27031_2_gram255_left.bind (run row27031Orientation.signs 8 0x429792a1a97171407194917442707140) = box27031_2_gram256_run0 :=
  box27031_2_gram256_run0_eq

def box27031_2_gram256 : Tree 12 := .close 8 0x429792a1a97171407194917442707140
private theorem box27031_2_gram256_checked : box27031_2_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram255_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram256_run (by decide +kernel)

private def box27031_2_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram255_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140))).map Grid.toRows)
private def box27031_2_gram257_run0 : Option (Grid 12) := box27031_2_gram257_run0Rows.map Grid.ofRows
private theorem box27031_2_gram257_run0_eq : (box27031_2_gram255_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140)) = box27031_2_gram257_run0 := by decide +kernel

private theorem box27031_2_gram257_run : box27031_2_gram255_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140) = box27031_2_gram257_run0 :=
  box27031_2_gram257_run0_eq

def box27031_2_gram257 : Tree 12 := .close 5 0x429792a1a97142707140
private theorem box27031_2_gram257_checked : box27031_2_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram255_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram257_run (by decide +kernel)

def box27031_2_gram255 : Tree 12 := .split 9 0x21309174a1307130423132a0a370a2707340 4 7 (-133967693008528) box27031_2_gram256 box27031_2_gram257
private theorem box27031_2_gram255_checked : box27031_2_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram254_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram255_run box27031_2_gram255_left_eq box27031_2_gram255_right_eq box27031_2_gram256_checked box27031_2_gram257_checked

private def box27031_2_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram254_right.bind (run row27031Orientation.signs 7 0x4231a130a320a270327073407320))).map Grid.toRows)
private def box27031_2_gram258_run0 : Option (Grid 12) := box27031_2_gram258_run0Rows.map Grid.ofRows
private theorem box27031_2_gram258_run0_eq : (box27031_2_gram254_right.bind (run row27031Orientation.signs 7 0x4231a130a320a270327073407320)) = box27031_2_gram258_run0 := by decide +kernel

private theorem box27031_2_gram258_run : box27031_2_gram254_right.bind (run row27031Orientation.signs 7 0x4231a130a320a270327073407320) = box27031_2_gram258_run0 :=
  box27031_2_gram258_run0_eq

private def box27031_2_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram258_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram258_left : Option (Grid 12) := box27031_2_gram258_leftRows.map Grid.ofRows
private theorem box27031_2_gram258_left_eq : splitChild? row27031Orientation.signs box27031_2_gram258_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram258_left := by decide +kernel

private def box27031_2_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram258_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram258_right : Option (Grid 12) := box27031_2_gram258_rightRows.map Grid.ofRows
private theorem box27031_2_gram258_right_eq : splitChild? row27031Orientation.signs box27031_2_gram258_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram258_right := by decide +kernel

private def box27031_2_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram258_left.bind (run row27031Orientation.signs 10 0x421042972197917492a1a9712130719491747140))).map Grid.toRows)
private def box27031_2_gram259_run0 : Option (Grid 12) := box27031_2_gram259_run0Rows.map Grid.ofRows
private theorem box27031_2_gram259_run0_eq : (box27031_2_gram258_left.bind (run row27031Orientation.signs 10 0x421042972197917492a1a9712130719491747140)) = box27031_2_gram259_run0 := by decide +kernel

private theorem box27031_2_gram259_run : box27031_2_gram258_left.bind (run row27031Orientation.signs 10 0x421042972197917492a1a9712130719491747140) = box27031_2_gram259_run0 :=
  box27031_2_gram259_run0_eq

def box27031_2_gram259 : Tree 12 := .close 10 0x421042972197917492a1a9712130719491747140
private theorem box27031_2_gram259_checked : box27031_2_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram258_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram259_run (by decide +kernel)

private def box27031_2_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram258_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_2_gram260_run0 : Option (Grid 12) := box27031_2_gram260_run0Rows.map Grid.ofRows
private theorem box27031_2_gram260_run0_eq : (box27031_2_gram258_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_2_gram260_run0 := by decide +kernel

private theorem box27031_2_gram260_run : box27031_2_gram258_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_2_gram260_run0 :=
  box27031_2_gram260_run0_eq

def box27031_2_gram260 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_2_gram260_checked : box27031_2_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram258_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram260_run (by decide +kernel)

def box27031_2_gram258 : Tree 12 := .split 7 0x4231a130a320a270327073407320 4 7 (-133967693008528) box27031_2_gram259 box27031_2_gram260
private theorem box27031_2_gram258_checked : box27031_2_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram254_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram258_run box27031_2_gram258_left_eq box27031_2_gram258_right_eq box27031_2_gram259_checked box27031_2_gram260_checked

def box27031_2_gram254 : Tree 12 := .split 5 0x4230213032a0a270a340 0 7 (181253358242383) box27031_2_gram255 box27031_2_gram258
private theorem box27031_2_gram254_checked : box27031_2_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram253_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram254_run box27031_2_gram254_left_eq box27031_2_gram254_right_eq box27031_2_gram255_checked box27031_2_gram258_checked

private def box27031_2_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram253_right.bind (run row27031Orientation.signs 4 0x423032a0a270a340))).map Grid.toRows)
private def box27031_2_gram261_run0 : Option (Grid 12) := box27031_2_gram261_run0Rows.map Grid.ofRows
private theorem box27031_2_gram261_run0_eq : (box27031_2_gram253_right.bind (run row27031Orientation.signs 4 0x423032a0a270a340)) = box27031_2_gram261_run0 := by decide +kernel

private theorem box27031_2_gram261_run : box27031_2_gram253_right.bind (run row27031Orientation.signs 4 0x423032a0a270a340) = box27031_2_gram261_run0 :=
  box27031_2_gram261_run0_eq

private def box27031_2_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram261_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram261_left : Option (Grid 12) := box27031_2_gram261_leftRows.map Grid.ofRows
private theorem box27031_2_gram261_left_eq : splitChild? row27031Orientation.signs box27031_2_gram261_run0 0 0 0 7 (181253358242383) false = box27031_2_gram261_left := by decide +kernel

private def box27031_2_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram261_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram261_right : Option (Grid 12) := box27031_2_gram261_rightRows.map Grid.ofRows
private theorem box27031_2_gram261_right_eq : splitChild? row27031Orientation.signs box27031_2_gram261_run0 0 0 0 7 (181253358242383) true = box27031_2_gram261_right := by decide +kernel

private def box27031_2_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram261_left.bind (run row27031Orientation.signs 11 0x917442a0a430a13071302130a32032a0a27073407140))).map Grid.toRows)
private def box27031_2_gram262_run0 : Option (Grid 12) := box27031_2_gram262_run0Rows.map Grid.ofRows
private theorem box27031_2_gram262_run0_eq : (box27031_2_gram261_left.bind (run row27031Orientation.signs 11 0x917442a0a430a13071302130a32032a0a27073407140)) = box27031_2_gram262_run0 := by decide +kernel

private theorem box27031_2_gram262_run : box27031_2_gram261_left.bind (run row27031Orientation.signs 11 0x917442a0a430a13071302130a32032a0a27073407140) = box27031_2_gram262_run0 :=
  box27031_2_gram262_run0_eq

private def box27031_2_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram262_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram262_left : Option (Grid 12) := box27031_2_gram262_leftRows.map Grid.ofRows
private theorem box27031_2_gram262_left_eq : splitChild? row27031Orientation.signs box27031_2_gram262_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram262_left := by decide +kernel

private def box27031_2_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram262_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram262_right : Option (Grid 12) := box27031_2_gram262_rightRows.map Grid.ofRows
private theorem box27031_2_gram262_right_eq : splitChild? row27031Orientation.signs box27031_2_gram262_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram262_right := by decide +kernel

private def box27031_2_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram262_left.bind (run row27031Orientation.signs 8 0x7240429792a1a9717194917442707140))).map Grid.toRows)
private def box27031_2_gram263_run0 : Option (Grid 12) := box27031_2_gram263_run0Rows.map Grid.ofRows
private theorem box27031_2_gram263_run0_eq : (box27031_2_gram262_left.bind (run row27031Orientation.signs 8 0x7240429792a1a9717194917442707140)) = box27031_2_gram263_run0 := by decide +kernel

private theorem box27031_2_gram263_run : box27031_2_gram262_left.bind (run row27031Orientation.signs 8 0x7240429792a1a9717194917442707140) = box27031_2_gram263_run0 :=
  box27031_2_gram263_run0_eq

def box27031_2_gram263 : Tree 12 := .close 8 0x7240429792a1a9717194917442707140
private theorem box27031_2_gram263_checked : box27031_2_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram262_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram263_run (by decide +kernel)

private def box27031_2_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram262_right.bind (run row27031Orientation.signs 14 0x927492a1a97142a0a470a430a1304297917492a1a971a37073407140))).map Grid.toRows)
private def box27031_2_gram264_run0 : Option (Grid 12) := box27031_2_gram264_run0Rows.map Grid.ofRows
private theorem box27031_2_gram264_run0_eq : (box27031_2_gram262_right.bind (run row27031Orientation.signs 14 0x927492a1a97142a0a470a430a1304297917492a1a971a37073407140)) = box27031_2_gram264_run0 := by decide +kernel

private theorem box27031_2_gram264_run : box27031_2_gram262_right.bind (run row27031Orientation.signs 14 0x927492a1a97142a0a470a430a1304297917492a1a971a37073407140) = box27031_2_gram264_run0 :=
  box27031_2_gram264_run0_eq

def box27031_2_gram264 : Tree 12 := .close 14 0x927492a1a97142a0a470a430a1304297917492a1a971a37073407140
private theorem box27031_2_gram264_checked : box27031_2_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram262_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram264_run (by decide +kernel)

def box27031_2_gram262 : Tree 12 := .split 11 0x917442a0a430a13071302130a32032a0a27073407140 4 7 (-133967693008528) box27031_2_gram263 box27031_2_gram264
private theorem box27031_2_gram262_checked : box27031_2_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram261_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram262_run box27031_2_gram262_left_eq box27031_2_gram262_right_eq box27031_2_gram263_checked box27031_2_gram264_checked

private def box27031_2_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram261_right.bind (run row27031Orientation.signs 9 0xa1302130a32070a242a0a270327073407320))).map Grid.toRows)
private def box27031_2_gram265_run0 : Option (Grid 12) := box27031_2_gram265_run0Rows.map Grid.ofRows
private theorem box27031_2_gram265_run0_eq : (box27031_2_gram261_right.bind (run row27031Orientation.signs 9 0xa1302130a32070a242a0a270327073407320)) = box27031_2_gram265_run0 := by decide +kernel

private theorem box27031_2_gram265_run : box27031_2_gram261_right.bind (run row27031Orientation.signs 9 0xa1302130a32070a242a0a270327073407320) = box27031_2_gram265_run0 :=
  box27031_2_gram265_run0_eq

private def box27031_2_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram265_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram265_left : Option (Grid 12) := box27031_2_gram265_leftRows.map Grid.ofRows
private theorem box27031_2_gram265_left_eq : splitChild? row27031Orientation.signs box27031_2_gram265_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram265_left := by decide +kernel

private def box27031_2_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram265_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram265_right : Option (Grid 12) := box27031_2_gram265_rightRows.map Grid.ofRows
private theorem box27031_2_gram265_right_eq : splitChild? row27031Orientation.signs box27031_2_gram265_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram265_right := by decide +kernel

private def box27031_2_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram265_left.bind (run row27031Orientation.signs 12 0x4210429721979174923132a0a340719493749174a4707140))).map Grid.toRows)
private def box27031_2_gram266_run0 : Option (Grid 12) := box27031_2_gram266_run0Rows.map Grid.ofRows
private theorem box27031_2_gram266_run0_eq : (box27031_2_gram265_left.bind (run row27031Orientation.signs 12 0x4210429721979174923132a0a340719493749174a4707140)) = box27031_2_gram266_run0 := by decide +kernel

private theorem box27031_2_gram266_run : box27031_2_gram265_left.bind (run row27031Orientation.signs 12 0x4210429721979174923132a0a340719493749174a4707140) = box27031_2_gram266_run0 :=
  box27031_2_gram266_run0_eq

def box27031_2_gram266 : Tree 12 := .close 12 0x4210429721979174923132a0a340719493749174a4707140
private theorem box27031_2_gram266_checked : box27031_2_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram265_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram266_run (by decide +kernel)

private def box27031_2_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram265_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140))).map Grid.toRows)
private def box27031_2_gram267_run0 : Option (Grid 12) := box27031_2_gram267_run0Rows.map Grid.ofRows
private theorem box27031_2_gram267_run0_eq : (box27031_2_gram265_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140)) = box27031_2_gram267_run0 := by decide +kernel

private theorem box27031_2_gram267_run : box27031_2_gram265_right.bind (run row27031Orientation.signs 7 0x42104297219792a1a97191747140) = box27031_2_gram267_run0 :=
  box27031_2_gram267_run0_eq

def box27031_2_gram267 : Tree 12 := .close 7 0x42104297219792a1a97191747140
private theorem box27031_2_gram267_checked : box27031_2_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram265_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram267_run (by decide +kernel)

def box27031_2_gram265 : Tree 12 := .split 9 0xa1302130a32070a242a0a270327073407320 4 7 (-133967693008528) box27031_2_gram266 box27031_2_gram267
private theorem box27031_2_gram265_checked : box27031_2_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram261_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram265_run box27031_2_gram265_left_eq box27031_2_gram265_right_eq box27031_2_gram266_checked box27031_2_gram267_checked

def box27031_2_gram261 : Tree 12 := .split 4 0x423032a0a270a340 0 7 (181253358242383) box27031_2_gram262 box27031_2_gram265
private theorem box27031_2_gram261_checked : box27031_2_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram253_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram261_run box27031_2_gram261_left_eq box27031_2_gram261_right_eq box27031_2_gram262_checked box27031_2_gram265_checked

def box27031_2_gram253 : Tree 12 := .split 0 0x0 0 10 (-85661323501211) box27031_2_gram254 box27031_2_gram261
private theorem box27031_2_gram253_checked : box27031_2_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram249_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram253_run box27031_2_gram253_left_eq box27031_2_gram253_right_eq box27031_2_gram254_checked box27031_2_gram261_checked

def box27031_2_gram249 : Tree 12 := .split 1 0x7320 4 7 (-157610525625456) box27031_2_gram250 box27031_2_gram253
private theorem box27031_2_gram249_checked : box27031_2_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram223_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram249_run box27031_2_gram249_left_eq box27031_2_gram249_right_eq box27031_2_gram250_checked box27031_2_gram253_checked

def box27031_2_gram223 : Tree 12 := .split 0 0x0 0 7 (157610525625455) box27031_2_gram224 box27031_2_gram249
private theorem box27031_2_gram223_checked : box27031_2_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram222_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram223_run box27031_2_gram223_left_eq box27031_2_gram223_right_eq box27031_2_gram224_checked box27031_2_gram249_checked

private theorem box27031_2_gram268_run : box27031_2_gram222_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram222_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram222_right

private def box27031_2_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram222_right 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram268_left : Option (Grid 12) := box27031_2_gram268_leftRows.map Grid.ofRows
private theorem box27031_2_gram268_left_eq : splitChild? row27031Orientation.signs box27031_2_gram222_right 0 0 0 7 (157610525625455) false = box27031_2_gram268_left := by decide +kernel

private def box27031_2_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram222_right 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram268_right : Option (Grid 12) := box27031_2_gram268_rightRows.map Grid.ofRows
private theorem box27031_2_gram268_right_eq : splitChild? row27031Orientation.signs box27031_2_gram222_right 0 0 0 7 (157610525625455) true = box27031_2_gram268_right := by decide +kernel

private theorem box27031_2_gram269_run : box27031_2_gram268_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram268_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram268_left

private def box27031_2_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram268_left 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram269_left : Option (Grid 12) := box27031_2_gram269_leftRows.map Grid.ofRows
private theorem box27031_2_gram269_left_eq : splitChild? row27031Orientation.signs box27031_2_gram268_left 0 0 4 7 (-157610525625456) false = box27031_2_gram269_left := by decide +kernel

private def box27031_2_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram268_left 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram269_right : Option (Grid 12) := box27031_2_gram269_rightRows.map Grid.ofRows
private theorem box27031_2_gram269_right_eq : splitChild? row27031Orientation.signs box27031_2_gram268_left 0 0 4 7 (-157610525625456) true = box27031_2_gram269_right := by decide +kernel

private def box27031_2_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram269_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_2_gram270_run0 : Option (Grid 12) := box27031_2_gram270_run0Rows.map Grid.ofRows
private theorem box27031_2_gram270_run0_eq : (box27031_2_gram269_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_2_gram270_run0 := by decide +kernel

private theorem box27031_2_gram270_run : box27031_2_gram269_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_2_gram270_run0 :=
  box27031_2_gram270_run0_eq

private def box27031_2_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram270_run0 0 0 0 10 (-37967376557970) false).map Grid.toRows)
private def box27031_2_gram270_left : Option (Grid 12) := box27031_2_gram270_leftRows.map Grid.ofRows
private theorem box27031_2_gram270_left_eq : splitChild? row27031Orientation.signs box27031_2_gram270_run0 0 0 0 10 (-37967376557970) false = box27031_2_gram270_left := by decide +kernel

private def box27031_2_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram270_run0 0 0 0 10 (-37967376557970) true).map Grid.toRows)
private def box27031_2_gram270_right : Option (Grid 12) := box27031_2_gram270_rightRows.map Grid.ofRows
private theorem box27031_2_gram270_right_eq : splitChild? row27031Orientation.signs box27031_2_gram270_run0 0 0 0 10 (-37967376557970) true = box27031_2_gram270_right := by decide +kernel

private def box27031_2_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram270_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_2_gram271_run0 : Option (Grid 12) := box27031_2_gram271_run0Rows.map Grid.ofRows
private theorem box27031_2_gram271_run0_eq : (box27031_2_gram270_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_2_gram271_run0 := by decide +kernel

private theorem box27031_2_gram271_run : box27031_2_gram270_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_2_gram271_run0 :=
  box27031_2_gram271_run0_eq

private def box27031_2_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram271_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram271_left : Option (Grid 12) := box27031_2_gram271_leftRows.map Grid.ofRows
private theorem box27031_2_gram271_left_eq : splitChild? row27031Orientation.signs box27031_2_gram271_run0 0 0 0 7 (133967693008527) false = box27031_2_gram271_left := by decide +kernel

private def box27031_2_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram271_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram271_right : Option (Grid 12) := box27031_2_gram271_rightRows.map Grid.ofRows
private theorem box27031_2_gram271_right_eq : splitChild? row27031Orientation.signs box27031_2_gram271_run0 0 0 0 7 (133967693008527) true = box27031_2_gram271_right := by decide +kernel

private def box27031_2_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram271_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_2_gram272_run0 : Option (Grid 12) := box27031_2_gram272_run0Rows.map Grid.ofRows
private theorem box27031_2_gram272_run0_eq : (box27031_2_gram271_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_2_gram272_run0 := by decide +kernel

private theorem box27031_2_gram272_run : box27031_2_gram271_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_2_gram272_run0 :=
  box27031_2_gram272_run0_eq

private def box27031_2_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram272_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram272_left : Option (Grid 12) := box27031_2_gram272_leftRows.map Grid.ofRows
private theorem box27031_2_gram272_left_eq : splitChild? row27031Orientation.signs box27031_2_gram272_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram272_left := by decide +kernel

private def box27031_2_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram272_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram272_right : Option (Grid 12) := box27031_2_gram272_rightRows.map Grid.ofRows
private theorem box27031_2_gram272_right_eq : splitChild? row27031Orientation.signs box27031_2_gram272_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram272_right := by decide +kernel

private def box27031_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram272_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140))).map Grid.toRows)
private def box27031_2_gram273_run0 : Option (Grid 12) := box27031_2_gram273_run0Rows.map Grid.ofRows
private theorem box27031_2_gram273_run0_eq : (box27031_2_gram272_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140)) = box27031_2_gram273_run0 := by decide +kernel

private theorem box27031_2_gram273_run : box27031_2_gram272_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140) = box27031_2_gram273_run0 :=
  box27031_2_gram273_run0_eq

def box27031_2_gram273 : Tree 12 := .close 15 0x904393729072934192a090a4a9749174907132a0a4977194917473407140
private theorem box27031_2_gram273_checked : box27031_2_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram272_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram273_run (by decide +kernel)

private def box27031_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram272_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_2_gram274_run0 : Option (Grid 12) := box27031_2_gram274_run0Rows.map Grid.ofRows
private theorem box27031_2_gram274_run0_eq : (box27031_2_gram272_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_2_gram274_run0 := by decide +kernel

private theorem box27031_2_gram274_run : box27031_2_gram272_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_2_gram274_run0 :=
  box27031_2_gram274_run0_eq

def box27031_2_gram274 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_2_gram274_checked : box27031_2_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram272_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram274_run (by decide +kernel)

def box27031_2_gram272 : Tree 12 := .split 3 0x90a79072a270 4 7 (-181253358242384) box27031_2_gram273 box27031_2_gram274
private theorem box27031_2_gram272_checked : box27031_2_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram271_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram272_run box27031_2_gram272_left_eq box27031_2_gram272_right_eq box27031_2_gram273_checked box27031_2_gram274_checked

private def box27031_2_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram271_right.bind (run row27031Orientation.signs 25 0x2140429792a421434231a420429792312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140))).map Grid.toRows)
private def box27031_2_gram275_run0 : Option (Grid 12) := box27031_2_gram275_run0Rows.map Grid.ofRows
private theorem box27031_2_gram275_run0_eq : (box27031_2_gram271_right.bind (run row27031Orientation.signs 25 0x2140429792a421434231a420429792312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140)) = box27031_2_gram275_run0 := by decide +kernel

private theorem box27031_2_gram275_run : box27031_2_gram271_right.bind (run row27031Orientation.signs 25 0x2140429792a421434231a420429792312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140) = box27031_2_gram275_run0 :=
  box27031_2_gram275_run0_eq

def box27031_2_gram275 : Tree 12 := .close 25 0x2140429792a421434231a420429792312130214332a0a340a420429792a0907292a0907292a790a7a97193419174a2707140
private theorem box27031_2_gram275_checked : box27031_2_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram271_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram275_run (by decide +kernel)

def box27031_2_gram271 : Tree 12 := .split 3 0xa130a340a430 0 7 (133967693008527) box27031_2_gram272 box27031_2_gram275
private theorem box27031_2_gram271_checked : box27031_2_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram270_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram271_run box27031_2_gram271_left_eq box27031_2_gram271_right_eq box27031_2_gram272_checked box27031_2_gram275_checked

private def box27031_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram270_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_2_gram276_run0 : Option (Grid 12) := box27031_2_gram276_run0Rows.map Grid.ofRows
private theorem box27031_2_gram276_run0_eq : (box27031_2_gram270_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_2_gram276_run0 := by decide +kernel

private theorem box27031_2_gram276_run : box27031_2_gram270_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_2_gram276_run0 :=
  box27031_2_gram276_run0_eq

private def box27031_2_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram276_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram276_left : Option (Grid 12) := box27031_2_gram276_leftRows.map Grid.ofRows
private theorem box27031_2_gram276_left_eq : splitChild? row27031Orientation.signs box27031_2_gram276_run0 0 0 0 7 (133967693008527) false = box27031_2_gram276_left := by decide +kernel

private def box27031_2_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram276_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram276_right : Option (Grid 12) := box27031_2_gram276_rightRows.map Grid.ofRows
private theorem box27031_2_gram276_right_eq : splitChild? row27031Orientation.signs box27031_2_gram276_run0 0 0 0 7 (133967693008527) true = box27031_2_gram276_right := by decide +kernel

private def box27031_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram276_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_2_gram277_run0 : Option (Grid 12) := box27031_2_gram277_run0Rows.map Grid.ofRows
private theorem box27031_2_gram277_run0_eq : (box27031_2_gram276_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_2_gram277_run0 := by decide +kernel

private theorem box27031_2_gram277_run : box27031_2_gram276_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_2_gram277_run0 :=
  box27031_2_gram277_run0_eq

private def box27031_2_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram277_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram277_left : Option (Grid 12) := box27031_2_gram277_leftRows.map Grid.ofRows
private theorem box27031_2_gram277_left_eq : splitChild? row27031Orientation.signs box27031_2_gram277_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram277_left := by decide +kernel

private def box27031_2_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram277_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram277_right : Option (Grid 12) := box27031_2_gram277_rightRows.map Grid.ofRows
private theorem box27031_2_gram277_right_eq : splitChild? row27031Orientation.signs box27031_2_gram277_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram277_right := by decide +kernel

private def box27031_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram277_left.bind (run row27031Orientation.signs 8 0x72407420429792a042a090a7a974a470))).map Grid.toRows)
private def box27031_2_gram278_run0 : Option (Grid 12) := box27031_2_gram278_run0Rows.map Grid.ofRows
private theorem box27031_2_gram278_run0_eq : (box27031_2_gram277_left.bind (run row27031Orientation.signs 8 0x72407420429792a042a090a7a974a470)) = box27031_2_gram278_run0 := by decide +kernel

private theorem box27031_2_gram278_run : box27031_2_gram277_left.bind (run row27031Orientation.signs 8 0x72407420429792a042a090a7a974a470) = box27031_2_gram278_run0 :=
  box27031_2_gram278_run0_eq

def box27031_2_gram278 : Tree 12 := .close 8 0x72407420429792a042a090a7a974a470
private theorem box27031_2_gram278_checked : box27031_2_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram277_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram278_run (by decide +kernel)

private def box27031_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram277_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_2_gram279_run0 : Option (Grid 12) := box27031_2_gram279_run0Rows.map Grid.ofRows
private theorem box27031_2_gram279_run0_eq : (box27031_2_gram277_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_2_gram279_run0 := by decide +kernel

private theorem box27031_2_gram279_run : box27031_2_gram277_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_2_gram279_run0 :=
  box27031_2_gram279_run0_eq

def box27031_2_gram279 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_2_gram279_checked : box27031_2_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram277_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram279_run (by decide +kernel)

def box27031_2_gram277 : Tree 12 := .split 3 0x90a79072a270 4 7 (-181253358242384) box27031_2_gram278 box27031_2_gram279
private theorem box27031_2_gram277_checked : box27031_2_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram276_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram277_run box27031_2_gram277_left_eq box27031_2_gram277_right_eq box27031_2_gram278_checked box27031_2_gram279_checked

private def box27031_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram276_right.bind (run row27031Orientation.signs 7 0x907232a0a34090a7a974a470a270))).map Grid.toRows)
private def box27031_2_gram280_run0 : Option (Grid 12) := box27031_2_gram280_run0Rows.map Grid.ofRows
private theorem box27031_2_gram280_run0_eq : (box27031_2_gram276_right.bind (run row27031Orientation.signs 7 0x907232a0a34090a7a974a470a270)) = box27031_2_gram280_run0 := by decide +kernel

private theorem box27031_2_gram280_run : box27031_2_gram276_right.bind (run row27031Orientation.signs 7 0x907232a0a34090a7a974a470a270) = box27031_2_gram280_run0 :=
  box27031_2_gram280_run0_eq

private def box27031_2_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram280_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram280_left : Option (Grid 12) := box27031_2_gram280_leftRows.map Grid.ofRows
private theorem box27031_2_gram280_left_eq : splitChild? row27031Orientation.signs box27031_2_gram280_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram280_left := by decide +kernel

private def box27031_2_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram280_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram280_right : Option (Grid 12) := box27031_2_gram280_rightRows.map Grid.ofRows
private theorem box27031_2_gram280_right_eq : splitChild? row27031Orientation.signs box27031_2_gram280_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram280_right := by decide +kernel

private def box27031_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram280_left.bind (run row27031Orientation.signs 6 0xa094907292a090a4a974a470))).map Grid.toRows)
private def box27031_2_gram281_run0 : Option (Grid 12) := box27031_2_gram281_run0Rows.map Grid.ofRows
private theorem box27031_2_gram281_run0_eq : (box27031_2_gram280_left.bind (run row27031Orientation.signs 6 0xa094907292a090a4a974a470)) = box27031_2_gram281_run0 := by decide +kernel

private theorem box27031_2_gram281_run : box27031_2_gram280_left.bind (run row27031Orientation.signs 6 0xa094907292a090a4a974a470) = box27031_2_gram281_run0 :=
  box27031_2_gram281_run0_eq

def box27031_2_gram281 : Tree 12 := .close 6 0xa094907292a090a4a974a470
private theorem box27031_2_gram281_checked : box27031_2_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram280_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram281_run (by decide +kernel)

private def box27031_2_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram280_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917473407140))).map Grid.toRows)
private def box27031_2_gram282_run0 : Option (Grid 12) := box27031_2_gram282_run0Rows.map Grid.ofRows
private theorem box27031_2_gram282_run0_eq : (box27031_2_gram280_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917473407140)) = box27031_2_gram282_run0 := by decide +kernel

private theorem box27031_2_gram282_run : box27031_2_gram280_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917473407140) = box27031_2_gram282_run0 :=
  box27031_2_gram282_run0_eq

def box27031_2_gram282 : Tree 12 := .close 11 0x904393729072934192a092a790a4a974917473407140
private theorem box27031_2_gram282_checked : box27031_2_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram280_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram282_run (by decide +kernel)

def box27031_2_gram280 : Tree 12 := .split 7 0x907232a0a34090a7a974a470a270 4 7 (-181253358242384) box27031_2_gram281 box27031_2_gram282
private theorem box27031_2_gram280_checked : box27031_2_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram276_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram280_run box27031_2_gram280_left_eq box27031_2_gram280_right_eq box27031_2_gram281_checked box27031_2_gram282_checked

def box27031_2_gram276 : Tree 12 := .split 1 0xa430 0 7 (133967693008527) box27031_2_gram277 box27031_2_gram280
private theorem box27031_2_gram276_checked : box27031_2_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram270_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram276_run box27031_2_gram276_left_eq box27031_2_gram276_right_eq box27031_2_gram277_checked box27031_2_gram280_checked

def box27031_2_gram270 : Tree 12 := .split 2 0xa4977194 0 10 (-37967376557970) box27031_2_gram271 box27031_2_gram276
private theorem box27031_2_gram270_checked : box27031_2_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram269_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram270_run box27031_2_gram270_left_eq box27031_2_gram270_right_eq box27031_2_gram271_checked box27031_2_gram276_checked

private def box27031_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram269_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram283_run0 : Option (Grid 12) := box27031_2_gram283_run0Rows.map Grid.ofRows
private theorem box27031_2_gram283_run0_eq : (box27031_2_gram269_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram283_run0 := by decide +kernel

private theorem box27031_2_gram283_run : box27031_2_gram269_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram283_run0 :=
  box27031_2_gram283_run0_eq

private def box27031_2_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram283_run0 0 0 0 10 (-37967376557970) false).map Grid.toRows)
private def box27031_2_gram283_left : Option (Grid 12) := box27031_2_gram283_leftRows.map Grid.ofRows
private theorem box27031_2_gram283_left_eq : splitChild? row27031Orientation.signs box27031_2_gram283_run0 0 0 0 10 (-37967376557970) false = box27031_2_gram283_left := by decide +kernel

private def box27031_2_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram283_run0 0 0 0 10 (-37967376557970) true).map Grid.toRows)
private def box27031_2_gram283_right : Option (Grid 12) := box27031_2_gram283_rightRows.map Grid.ofRows
private theorem box27031_2_gram283_right_eq : splitChild? row27031Orientation.signs box27031_2_gram283_run0 0 0 0 10 (-37967376557970) true = box27031_2_gram283_right := by decide +kernel

private def box27031_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram283_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_2_gram284_run0 : Option (Grid 12) := box27031_2_gram284_run0Rows.map Grid.ofRows
private theorem box27031_2_gram284_run0_eq : (box27031_2_gram283_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_2_gram284_run0 := by decide +kernel

private theorem box27031_2_gram284_run : box27031_2_gram283_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_2_gram284_run0 :=
  box27031_2_gram284_run0_eq

private def box27031_2_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram284_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram284_left : Option (Grid 12) := box27031_2_gram284_leftRows.map Grid.ofRows
private theorem box27031_2_gram284_left_eq : splitChild? row27031Orientation.signs box27031_2_gram284_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram284_left := by decide +kernel

private def box27031_2_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram284_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram284_right : Option (Grid 12) := box27031_2_gram284_rightRows.map Grid.ofRows
private theorem box27031_2_gram284_right_eq : splitChild? row27031Orientation.signs box27031_2_gram284_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram284_right := by decide +kernel

private def box27031_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram284_left.bind (run row27031Orientation.signs 10 0x9031934190412130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_2_gram285_run0 : Option (Grid 12) := box27031_2_gram285_run0Rows.map Grid.ofRows
private theorem box27031_2_gram285_run0_eq : (box27031_2_gram284_left.bind (run row27031Orientation.signs 10 0x9031934190412130917432a0a340a49771947140)) = box27031_2_gram285_run0 := by decide +kernel

private theorem box27031_2_gram285_run : box27031_2_gram284_left.bind (run row27031Orientation.signs 10 0x9031934190412130917432a0a340a49771947140) = box27031_2_gram285_run0 :=
  box27031_2_gram285_run0_eq

private def box27031_2_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram285_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram285_left : Option (Grid 12) := box27031_2_gram285_leftRows.map Grid.ofRows
private theorem box27031_2_gram285_left_eq : splitChild? row27031Orientation.signs box27031_2_gram285_run0 0 0 0 7 (133967693008527) false = box27031_2_gram285_left := by decide +kernel

private def box27031_2_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram285_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram285_right : Option (Grid 12) := box27031_2_gram285_rightRows.map Grid.ofRows
private theorem box27031_2_gram285_right_eq : splitChild? row27031Orientation.signs box27031_2_gram285_run0 0 0 0 7 (133967693008527) true = box27031_2_gram285_right := by decide +kernel

private def box27031_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram285_left.bind (run row27031Orientation.signs 5 0x90749072923132a0a270))).map Grid.toRows)
private def box27031_2_gram286_run0 : Option (Grid 12) := box27031_2_gram286_run0Rows.map Grid.ofRows
private theorem box27031_2_gram286_run0_eq : (box27031_2_gram285_left.bind (run row27031Orientation.signs 5 0x90749072923132a0a270)) = box27031_2_gram286_run0 := by decide +kernel

private theorem box27031_2_gram286_run : box27031_2_gram285_left.bind (run row27031Orientation.signs 5 0x90749072923132a0a270) = box27031_2_gram286_run0 :=
  box27031_2_gram286_run0_eq

def box27031_2_gram286 : Tree 12 := .close 5 0x90749072923132a0a270
private theorem box27031_2_gram286_checked : box27031_2_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram285_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram286_run (by decide +kernel)

private def box27031_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram285_right.bind (run row27031Orientation.signs 7 0xa094a9749072923132a0a470a270))).map Grid.toRows)
private def box27031_2_gram287_run0 : Option (Grid 12) := box27031_2_gram287_run0Rows.map Grid.ofRows
private theorem box27031_2_gram287_run0_eq : (box27031_2_gram285_right.bind (run row27031Orientation.signs 7 0xa094a9749072923132a0a470a270)) = box27031_2_gram287_run0 := by decide +kernel

private theorem box27031_2_gram287_run : box27031_2_gram285_right.bind (run row27031Orientation.signs 7 0xa094a9749072923132a0a470a270) = box27031_2_gram287_run0 :=
  box27031_2_gram287_run0_eq

def box27031_2_gram287 : Tree 12 := .close 7 0xa094a9749072923132a0a470a270
private theorem box27031_2_gram287_checked : box27031_2_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram285_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram287_run (by decide +kernel)

def box27031_2_gram285 : Tree 12 := .split 10 0x9031934190412130917432a0a340a49771947140 0 7 (133967693008527) box27031_2_gram286 box27031_2_gram287
private theorem box27031_2_gram285_checked : box27031_2_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram284_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram285_run box27031_2_gram285_left_eq box27031_2_gram285_right_eq box27031_2_gram286_checked box27031_2_gram287_checked

private theorem box27031_2_gram288_run : box27031_2_gram284_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram284_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram284_right

private def box27031_2_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram284_right 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram288_left : Option (Grid 12) := box27031_2_gram288_leftRows.map Grid.ofRows
private theorem box27031_2_gram288_left_eq : splitChild? row27031Orientation.signs box27031_2_gram284_right 0 0 0 7 (133967693008527) false = box27031_2_gram288_left := by decide +kernel

private def box27031_2_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram284_right 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram288_right : Option (Grid 12) := box27031_2_gram288_rightRows.map Grid.ofRows
private theorem box27031_2_gram288_right_eq : splitChild? row27031Orientation.signs box27031_2_gram284_right 0 0 0 7 (133967693008527) true = box27031_2_gram288_right := by decide +kernel

private def box27031_2_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram288_left.bind (run row27031Orientation.signs 6 0xa294a974927442a0a470a270))).map Grid.toRows)
private def box27031_2_gram289_run0 : Option (Grid 12) := box27031_2_gram289_run0Rows.map Grid.ofRows
private theorem box27031_2_gram289_run0_eq : (box27031_2_gram288_left.bind (run row27031Orientation.signs 6 0xa294a974927442a0a470a270)) = box27031_2_gram289_run0 := by decide +kernel

private theorem box27031_2_gram289_run : box27031_2_gram288_left.bind (run row27031Orientation.signs 6 0xa294a974927442a0a470a270) = box27031_2_gram289_run0 :=
  box27031_2_gram289_run0_eq

def box27031_2_gram289 : Tree 12 := .close 6 0xa294a974927442a0a470a270
private theorem box27031_2_gram289_checked : box27031_2_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram288_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram289_run (by decide +kernel)

private def box27031_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram288_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_2_gram290_run0 : Option (Grid 12) := box27031_2_gram290_run0Rows.map Grid.ofRows
private theorem box27031_2_gram290_run0_eq : (box27031_2_gram288_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_2_gram290_run0 := by decide +kernel

private theorem box27031_2_gram290_run : box27031_2_gram288_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_2_gram290_run0 :=
  box27031_2_gram290_run0_eq

def box27031_2_gram290 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_2_gram290_checked : box27031_2_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram288_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram290_run (by decide +kernel)

def box27031_2_gram288 : Tree 12 := .split 0 0x0 0 7 (133967693008527) box27031_2_gram289 box27031_2_gram290
private theorem box27031_2_gram288_checked : box27031_2_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram284_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram288_run box27031_2_gram288_left_eq box27031_2_gram288_right_eq box27031_2_gram289_checked box27031_2_gram290_checked

def box27031_2_gram284 : Tree 12 := .split 2 0xa270a430 4 7 (-133967693008528) box27031_2_gram285 box27031_2_gram288
private theorem box27031_2_gram284_checked : box27031_2_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram283_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram284_run box27031_2_gram284_left_eq box27031_2_gram284_right_eq box27031_2_gram285_checked box27031_2_gram288_checked

private def box27031_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram283_right.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_2_gram291_run0 : Option (Grid 12) := box27031_2_gram291_run0Rows.map Grid.ofRows
private theorem box27031_2_gram291_run0_eq : (box27031_2_gram283_right.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_2_gram291_run0 := by decide +kernel

private theorem box27031_2_gram291_run : box27031_2_gram283_right.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_2_gram291_run0 :=
  box27031_2_gram291_run0_eq

private def box27031_2_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram291_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram291_left : Option (Grid 12) := box27031_2_gram291_leftRows.map Grid.ofRows
private theorem box27031_2_gram291_left_eq : splitChild? row27031Orientation.signs box27031_2_gram291_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram291_left := by decide +kernel

private def box27031_2_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram291_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram291_right : Option (Grid 12) := box27031_2_gram291_rightRows.map Grid.ofRows
private theorem box27031_2_gram291_right_eq : splitChild? row27031Orientation.signs box27031_2_gram291_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram291_right := by decide +kernel

private def box27031_2_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram291_left.bind (run row27031Orientation.signs 7 0x7420429792a7a97442a0a497a470))).map Grid.toRows)
private def box27031_2_gram292_run0 : Option (Grid 12) := box27031_2_gram292_run0Rows.map Grid.ofRows
private theorem box27031_2_gram292_run0_eq : (box27031_2_gram291_left.bind (run row27031Orientation.signs 7 0x7420429792a7a97442a0a497a470)) = box27031_2_gram292_run0 := by decide +kernel

private theorem box27031_2_gram292_run : box27031_2_gram291_left.bind (run row27031Orientation.signs 7 0x7420429792a7a97442a0a497a470) = box27031_2_gram292_run0 :=
  box27031_2_gram292_run0_eq

def box27031_2_gram292 : Tree 12 := .close 7 0x7420429792a7a97442a0a497a470
private theorem box27031_2_gram292_checked : box27031_2_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram291_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram292_run (by decide +kernel)

private def box27031_2_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram291_right.bind (run row27031Orientation.signs 10 0xa09490749072704292a74297a974927442a0a470))).map Grid.toRows)
private def box27031_2_gram293_run0 : Option (Grid 12) := box27031_2_gram293_run0Rows.map Grid.ofRows
private theorem box27031_2_gram293_run0_eq : (box27031_2_gram291_right.bind (run row27031Orientation.signs 10 0xa09490749072704292a74297a974927442a0a470)) = box27031_2_gram293_run0 := by decide +kernel

private theorem box27031_2_gram293_run : box27031_2_gram291_right.bind (run row27031Orientation.signs 10 0xa09490749072704292a74297a974927442a0a470) = box27031_2_gram293_run0 :=
  box27031_2_gram293_run0_eq

def box27031_2_gram293 : Tree 12 := .close 10 0xa09490749072704292a74297a974927442a0a470
private theorem box27031_2_gram293_checked : box27031_2_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram291_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram293_run (by decide +kernel)

def box27031_2_gram291 : Tree 12 := .split 2 0xa270a430 4 7 (-133967693008528) box27031_2_gram292 box27031_2_gram293
private theorem box27031_2_gram291_checked : box27031_2_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram283_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram291_run box27031_2_gram291_left_eq box27031_2_gram291_right_eq box27031_2_gram292_checked box27031_2_gram293_checked

def box27031_2_gram283 : Tree 12 := .split 1 0x4297 0 10 (-37967376557970) box27031_2_gram284 box27031_2_gram291
private theorem box27031_2_gram283_checked : box27031_2_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram269_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram283_run box27031_2_gram283_left_eq box27031_2_gram283_right_eq box27031_2_gram284_checked box27031_2_gram291_checked

def box27031_2_gram269 : Tree 12 := .split 0 0x0 4 7 (-157610525625456) box27031_2_gram270 box27031_2_gram283
private theorem box27031_2_gram269_checked : box27031_2_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram268_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram269_run box27031_2_gram269_left_eq box27031_2_gram269_right_eq box27031_2_gram270_checked box27031_2_gram283_checked

private def box27031_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram268_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_2_gram294_run0 : Option (Grid 12) := box27031_2_gram294_run0Rows.map Grid.ofRows
private theorem box27031_2_gram294_run0_eq : (box27031_2_gram268_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_2_gram294_run0 := by decide +kernel

private theorem box27031_2_gram294_run : box27031_2_gram268_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_2_gram294_run0 :=
  box27031_2_gram294_run0_eq

private def box27031_2_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram294_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram294_left : Option (Grid 12) := box27031_2_gram294_leftRows.map Grid.ofRows
private theorem box27031_2_gram294_left_eq : splitChild? row27031Orientation.signs box27031_2_gram294_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram294_left := by decide +kernel

private def box27031_2_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram294_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram294_right : Option (Grid 12) := box27031_2_gram294_rightRows.map Grid.ofRows
private theorem box27031_2_gram294_right_eq : splitChild? row27031Orientation.signs box27031_2_gram294_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram294_right := by decide +kernel

private def box27031_2_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram294_left.bind (run row27031Orientation.signs 14 0xa273a072a4703270a340734070a2a273a072a3407194a47032707340))).map Grid.toRows)
private def box27031_2_gram295_run0 : Option (Grid 12) := box27031_2_gram295_run0Rows.map Grid.ofRows
private theorem box27031_2_gram295_run0_eq : (box27031_2_gram294_left.bind (run row27031Orientation.signs 14 0xa273a072a4703270a340734070a2a273a072a3407194a47032707340)) = box27031_2_gram295_run0 := by decide +kernel

private theorem box27031_2_gram295_run : box27031_2_gram294_left.bind (run row27031Orientation.signs 14 0xa273a072a4703270a340734070a2a273a072a3407194a47032707340) = box27031_2_gram295_run0 :=
  box27031_2_gram295_run0_eq

private def box27031_2_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram295_run0 0 0 4 7 (-181253358242384) false).map Grid.toRows)
private def box27031_2_gram295_left : Option (Grid 12) := box27031_2_gram295_leftRows.map Grid.ofRows
private theorem box27031_2_gram295_left_eq : splitChild? row27031Orientation.signs box27031_2_gram295_run0 0 0 4 7 (-181253358242384) false = box27031_2_gram295_left := by decide +kernel

private def box27031_2_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram295_run0 0 0 4 7 (-181253358242384) true).map Grid.toRows)
private def box27031_2_gram295_right : Option (Grid 12) := box27031_2_gram295_rightRows.map Grid.ofRows
private theorem box27031_2_gram295_right_eq : splitChild? row27031Orientation.signs box27031_2_gram295_run0 0 0 4 7 (-181253358242384) true = box27031_2_gram295_right := by decide +kernel

private def box27031_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram295_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_2_gram296_run0 : Option (Grid 12) := box27031_2_gram296_run0Rows.map Grid.ofRows
private theorem box27031_2_gram296_run0_eq : (box27031_2_gram295_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_2_gram296_run0 := by decide +kernel

private theorem box27031_2_gram296_run : box27031_2_gram295_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_2_gram296_run0 :=
  box27031_2_gram296_run0_eq

def box27031_2_gram296 : Tree 12 := .close 1 0x7043
private theorem box27031_2_gram296_checked : box27031_2_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram295_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram296_run (by decide +kernel)

private def box27031_2_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram295_right.bind (run row27031Orientation.signs 23 0x421042972197917492a3a273a971934142a0a34073407140a430a130213042979174a27370a2a07232a0a3407140))).map Grid.toRows)
private def box27031_2_gram297_run0 : Option (Grid 12) := box27031_2_gram297_run0Rows.map Grid.ofRows
private theorem box27031_2_gram297_run0_eq : (box27031_2_gram295_right.bind (run row27031Orientation.signs 23 0x421042972197917492a3a273a971934142a0a34073407140a430a130213042979174a27370a2a07232a0a3407140)) = box27031_2_gram297_run0 := by decide +kernel

private theorem box27031_2_gram297_run : box27031_2_gram295_right.bind (run row27031Orientation.signs 23 0x421042972197917492a3a273a971934142a0a34073407140a430a130213042979174a27370a2a07232a0a3407140) = box27031_2_gram297_run0 :=
  box27031_2_gram297_run0_eq

def box27031_2_gram297 : Tree 12 := .close 23 0x421042972197917492a3a273a971934142a0a34073407140a430a130213042979174a27370a2a07232a0a3407140
private theorem box27031_2_gram297_checked : box27031_2_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram295_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram297_run (by decide +kernel)

def box27031_2_gram295 : Tree 12 := .split 14 0xa273a072a4703270a340734070a2a273a072a3407194a47032707340 4 7 (-181253358242384) box27031_2_gram296 box27031_2_gram297
private theorem box27031_2_gram295_checked : box27031_2_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram294_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram295_run box27031_2_gram295_left_eq box27031_2_gram295_right_eq box27031_2_gram296_checked box27031_2_gram297_checked

private theorem box27031_2_gram298_run : box27031_2_gram294_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram294_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram294_right

private def box27031_2_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram294_right 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram298_left : Option (Grid 12) := box27031_2_gram298_leftRows.map Grid.ofRows
private theorem box27031_2_gram298_left_eq : splitChild? row27031Orientation.signs box27031_2_gram294_right 0 0 0 7 (181253358242383) false = box27031_2_gram298_left := by decide +kernel

private def box27031_2_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram294_right 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram298_right : Option (Grid 12) := box27031_2_gram298_rightRows.map Grid.ofRows
private theorem box27031_2_gram298_right_eq : splitChild? row27031Orientation.signs box27031_2_gram294_right 0 0 0 7 (181253358242383) true = box27031_2_gram298_right := by decide +kernel

private def box27031_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram298_left.bind (run row27031Orientation.signs 5 0x42a04230a27032707340))).map Grid.toRows)
private def box27031_2_gram299_run0 : Option (Grid 12) := box27031_2_gram299_run0Rows.map Grid.ofRows
private theorem box27031_2_gram299_run0_eq : (box27031_2_gram298_left.bind (run row27031Orientation.signs 5 0x42a04230a27032707340)) = box27031_2_gram299_run0 := by decide +kernel

private theorem box27031_2_gram299_run : box27031_2_gram298_left.bind (run row27031Orientation.signs 5 0x42a04230a27032707340) = box27031_2_gram299_run0 :=
  box27031_2_gram299_run0_eq

private def box27031_2_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram299_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram299_left : Option (Grid 12) := box27031_2_gram299_leftRows.map Grid.ofRows
private theorem box27031_2_gram299_left_eq : splitChild? row27031Orientation.signs box27031_2_gram299_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram299_left := by decide +kernel

private def box27031_2_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram299_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram299_right : Option (Grid 12) := box27031_2_gram299_rightRows.map Grid.ofRows
private theorem box27031_2_gram299_right_eq : splitChild? row27031Orientation.signs box27031_2_gram299_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram299_right := by decide +kernel

private def box27031_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram299_left.bind (run row27031Orientation.signs 10 0x4297923193419174213071944270327073407140))).map Grid.toRows)
private def box27031_2_gram300_run0 : Option (Grid 12) := box27031_2_gram300_run0Rows.map Grid.ofRows
private theorem box27031_2_gram300_run0_eq : (box27031_2_gram299_left.bind (run row27031Orientation.signs 10 0x4297923193419174213071944270327073407140)) = box27031_2_gram300_run0 := by decide +kernel

private theorem box27031_2_gram300_run : box27031_2_gram299_left.bind (run row27031Orientation.signs 10 0x4297923193419174213071944270327073407140) = box27031_2_gram300_run0 :=
  box27031_2_gram300_run0_eq

def box27031_2_gram300 : Tree 12 := .close 10 0x4297923193419174213071944270327073407140
private theorem box27031_2_gram300_checked : box27031_2_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram299_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram300_run (by decide +kernel)

private def box27031_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram299_right.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_2_gram301_run0 : Option (Grid 12) := box27031_2_gram301_run0Rows.map Grid.ofRows
private theorem box27031_2_gram301_run0_eq : (box27031_2_gram299_right.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140)) = box27031_2_gram301_run0 := by decide +kernel

private theorem box27031_2_gram301_run : box27031_2_gram299_right.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140) = box27031_2_gram301_run0 :=
  box27031_2_gram301_run0_eq

def box27031_2_gram301 : Tree 12 := .close 9 0x429792312130937491744270327073407140
private theorem box27031_2_gram301_checked : box27031_2_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram299_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram301_run (by decide +kernel)

def box27031_2_gram299 : Tree 12 := .split 5 0x42a04230a27032707340 4 7 (-133967693008528) box27031_2_gram300 box27031_2_gram301
private theorem box27031_2_gram299_checked : box27031_2_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram298_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram299_run box27031_2_gram299_left_eq box27031_2_gram299_right_eq box27031_2_gram300_checked box27031_2_gram301_checked

private def box27031_2_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram298_right.bind (run row27031Orientation.signs 26 0xa370a340a420429770a2a072923132a0a370a2702130917470a2a072a2703270a34073407130937470a2a072a470a27073407320))).map Grid.toRows)
private def box27031_2_gram302_run0 : Option (Grid 12) := box27031_2_gram302_run0Rows.map Grid.ofRows
private theorem box27031_2_gram302_run0_eq : (box27031_2_gram298_right.bind (run row27031Orientation.signs 26 0xa370a340a420429770a2a072923132a0a370a2702130917470a2a072a2703270a34073407130937470a2a072a470a27073407320)) = box27031_2_gram302_run0 := by decide +kernel

private theorem box27031_2_gram302_run : box27031_2_gram298_right.bind (run row27031Orientation.signs 26 0xa370a340a420429770a2a072923132a0a370a2702130917470a2a072a2703270a34073407130937470a2a072a470a27073407320) = box27031_2_gram302_run0 :=
  box27031_2_gram302_run0_eq

def box27031_2_gram302 : Tree 12 := .close 26 0xa370a340a420429770a2a072923132a0a370a2702130917470a2a072a2703270a34073407130937470a2a072a470a27073407320
private theorem box27031_2_gram302_checked : box27031_2_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram298_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram302_run (by decide +kernel)

def box27031_2_gram298 : Tree 12 := .split 0 0x0 0 7 (181253358242383) box27031_2_gram299 box27031_2_gram302
private theorem box27031_2_gram298_checked : box27031_2_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram294_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram298_run box27031_2_gram298_left_eq box27031_2_gram298_right_eq box27031_2_gram299_checked box27031_2_gram302_checked

def box27031_2_gram294 : Tree 12 := .split 1 0x7320 4 7 (-157610525625456) box27031_2_gram295 box27031_2_gram298
private theorem box27031_2_gram294_checked : box27031_2_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram268_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram294_run box27031_2_gram294_left_eq box27031_2_gram294_right_eq box27031_2_gram295_checked box27031_2_gram298_checked

def box27031_2_gram268 : Tree 12 := .split 0 0x0 0 7 (157610525625455) box27031_2_gram269 box27031_2_gram294
private theorem box27031_2_gram268_checked : box27031_2_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram222_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram268_run box27031_2_gram268_left_eq box27031_2_gram268_right_eq box27031_2_gram269_checked box27031_2_gram294_checked

def box27031_2_gram222 : Tree 12 := .split 2 0xa4977194 0 10 (-61814350029590) box27031_2_gram223 box27031_2_gram268
theorem box27031_2_gram222_checked : box27031_2_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram221_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram222_run box27031_2_gram222_left_eq box27031_2_gram222_right_eq box27031_2_gram223_checked box27031_2_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
