module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram223_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram224_run0 : Option (Grid 12) := box27031_1_gram224_run0Rows.map Grid.ofRows
private theorem box27031_1_gram224_run0_eq : (box27031_1_gram223_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram224_run0 := by decide +kernel

private theorem box27031_1_gram224_run : box27031_1_gram223_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram224_run0 :=
  box27031_1_gram224_run0_eq

private def box27031_1_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram224_run0 0 0 0 10 (-61158944150462) false).map Grid.toRows)
private def box27031_1_gram224_left : Option (Grid 12) := box27031_1_gram224_leftRows.map Grid.ofRows
private theorem box27031_1_gram224_left_eq : splitChild? row27031Orientation.signs box27031_1_gram224_run0 0 0 0 10 (-61158944150462) false = box27031_1_gram224_left := by decide +kernel

private def box27031_1_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram224_run0 0 0 0 10 (-61158944150462) true).map Grid.toRows)
private def box27031_1_gram224_right : Option (Grid 12) := box27031_1_gram224_rightRows.map Grid.ofRows
private theorem box27031_1_gram224_right_eq : splitChild? row27031Orientation.signs box27031_1_gram224_run0 0 0 0 10 (-61158944150462) true = box27031_1_gram224_right := by decide +kernel

private theorem box27031_1_gram225_run : box27031_1_gram224_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram224_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram224_left

private def box27031_1_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram224_left 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram225_left : Option (Grid 12) := box27031_1_gram225_leftRows.map Grid.ofRows
private theorem box27031_1_gram225_left_eq : splitChild? row27031Orientation.signs box27031_1_gram224_left 0 0 0 7 (157065249771694) false = box27031_1_gram225_left := by decide +kernel

private def box27031_1_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram224_left 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram225_right : Option (Grid 12) := box27031_1_gram225_rightRows.map Grid.ofRows
private theorem box27031_1_gram225_right_eq : splitChild? row27031Orientation.signs box27031_1_gram224_left 0 0 0 7 (157065249771694) true = box27031_1_gram225_right := by decide +kernel

private def box27031_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram225_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_1_gram226_run0 : Option (Grid 12) := box27031_1_gram226_run0Rows.map Grid.ofRows
private theorem box27031_1_gram226_run0_eq : (box27031_1_gram225_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_1_gram226_run0 := by decide +kernel

private theorem box27031_1_gram226_run : box27031_1_gram225_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_1_gram226_run0 :=
  box27031_1_gram226_run0_eq

private def box27031_1_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram226_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram226_left : Option (Grid 12) := box27031_1_gram226_leftRows.map Grid.ofRows
private theorem box27031_1_gram226_left_eq : splitChild? row27031Orientation.signs box27031_1_gram226_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram226_left := by decide +kernel

private def box27031_1_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram226_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram226_right : Option (Grid 12) := box27031_1_gram226_rightRows.map Grid.ofRows
private theorem box27031_1_gram226_right_eq : splitChild? row27031Orientation.signs box27031_1_gram226_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram226_right := by decide +kernel

private def box27031_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram226_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram227_run0 : Option (Grid 12) := box27031_1_gram227_run0Rows.map Grid.ofRows
private theorem box27031_1_gram227_run0_eq : (box27031_1_gram226_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram227_run0 := by decide +kernel

private theorem box27031_1_gram227_run : box27031_1_gram226_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram227_run0 :=
  box27031_1_gram227_run0_eq

private def box27031_1_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram227_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram227_left : Option (Grid 12) := box27031_1_gram227_leftRows.map Grid.ofRows
private theorem box27031_1_gram227_left_eq : splitChild? row27031Orientation.signs box27031_1_gram227_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram227_left := by decide +kernel

private def box27031_1_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram227_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram227_right : Option (Grid 12) := box27031_1_gram227_rightRows.map Grid.ofRows
private theorem box27031_1_gram227_right_eq : splitChild? row27031Orientation.signs box27031_1_gram227_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram227_right := by decide +kernel

private def box27031_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram227_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_1_gram228_run0 : Option (Grid 12) := box27031_1_gram228_run0Rows.map Grid.ofRows
private theorem box27031_1_gram228_run0_eq : (box27031_1_gram227_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_1_gram228_run0 := by decide +kernel

private theorem box27031_1_gram228_run : box27031_1_gram227_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_1_gram228_run0 :=
  box27031_1_gram228_run0_eq

private def box27031_1_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram228_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram228_left : Option (Grid 12) := box27031_1_gram228_leftRows.map Grid.ofRows
private theorem box27031_1_gram228_left_eq : splitChild? row27031Orientation.signs box27031_1_gram228_run0 0 0 0 7 (133334497181351) false = box27031_1_gram228_left := by decide +kernel

private def box27031_1_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram228_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram228_right : Option (Grid 12) := box27031_1_gram228_rightRows.map Grid.ofRows
private theorem box27031_1_gram228_right_eq : splitChild? row27031Orientation.signs box27031_1_gram228_run0 0 0 0 7 (133334497181351) true = box27031_1_gram228_right := by decide +kernel

private def box27031_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram228_left.bind (run row27031Orientation.signs 7 0x213032a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_1_gram229_run0 : Option (Grid 12) := box27031_1_gram229_run0Rows.map Grid.ofRows
private theorem box27031_1_gram229_run0_eq : (box27031_1_gram228_left.bind (run row27031Orientation.signs 7 0x213032a0a130a3209174a2707140)) = box27031_1_gram229_run0 := by decide +kernel

private theorem box27031_1_gram229_run : box27031_1_gram228_left.bind (run row27031Orientation.signs 7 0x213032a0a130a3209174a2707140) = box27031_1_gram229_run0 :=
  box27031_1_gram229_run0_eq

private def box27031_1_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram229_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram229_left : Option (Grid 12) := box27031_1_gram229_leftRows.map Grid.ofRows
private theorem box27031_1_gram229_left_eq : splitChild? row27031Orientation.signs box27031_1_gram229_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram229_left := by decide +kernel

private def box27031_1_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram229_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram229_right : Option (Grid 12) := box27031_1_gram229_rightRows.map Grid.ofRows
private theorem box27031_1_gram229_right_eq : splitChild? row27031Orientation.signs box27031_1_gram229_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram229_right := by decide +kernel

private def box27031_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram229_left.bind (run row27031Orientation.signs 11 0x934093109074907292a1a97190719341719491747140))).map Grid.toRows)
private def box27031_1_gram230_run0 : Option (Grid 12) := box27031_1_gram230_run0Rows.map Grid.ofRows
private theorem box27031_1_gram230_run0_eq : (box27031_1_gram229_left.bind (run row27031Orientation.signs 11 0x934093109074907292a1a97190719341719491747140)) = box27031_1_gram230_run0 := by decide +kernel

private theorem box27031_1_gram230_run : box27031_1_gram229_left.bind (run row27031Orientation.signs 11 0x934093109074907292a1a97190719341719491747140) = box27031_1_gram230_run0 :=
  box27031_1_gram230_run0_eq

def box27031_1_gram230 : Tree 12 := .close 11 0x934093109074907292a1a97190719341719491747140
private theorem box27031_1_gram230_checked : box27031_1_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram229_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram230_run (by decide +kernel)

private def box27031_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram229_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140))).map Grid.toRows)
private def box27031_1_gram231_run0 : Option (Grid 12) := box27031_1_gram231_run0Rows.map Grid.ofRows
private theorem box27031_1_gram231_run0_eq : (box27031_1_gram229_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140)) = box27031_1_gram231_run0 := by decide +kernel

private theorem box27031_1_gram231_run : box27031_1_gram229_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140) = box27031_1_gram231_run0 :=
  box27031_1_gram231_run0_eq

def box27031_1_gram231 : Tree 12 := .close 9 0x109790a491749074907292a1a971a4717140
private theorem box27031_1_gram231_checked : box27031_1_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram229_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram231_run (by decide +kernel)

def box27031_1_gram229 : Tree 12 := .split 7 0x213032a0a130a3209174a2707140 4 7 (-180796002362037) box27031_1_gram230 box27031_1_gram231
private theorem box27031_1_gram229_checked : box27031_1_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram228_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram229_run box27031_1_gram229_left_eq box27031_1_gram229_right_eq box27031_1_gram230_checked box27031_1_gram231_checked

private def box27031_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram228_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a370a27071407320))).map Grid.toRows)
private def box27031_1_gram232_run0 : Option (Grid 12) := box27031_1_gram232_run0Rows.map Grid.ofRows
private theorem box27031_1_gram232_run0_eq : (box27031_1_gram228_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a370a27071407320)) = box27031_1_gram232_run0 := by decide +kernel

private theorem box27031_1_gram232_run : box27031_1_gram228_right.bind (run row27031Orientation.signs 18 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a370a27071407320) = box27031_1_gram232_run0 :=
  box27031_1_gram232_run0_eq

def box27031_1_gram232 : Tree 12 := .close 18 0x432121402130429792a1a971423132a0a1302130a3204297917432a0a370a27071407320
private theorem box27031_1_gram232_checked : box27031_1_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram228_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram232_run (by decide +kernel)

def box27031_1_gram228 : Tree 12 := .split 1 0xa340 0 7 (133334497181351) box27031_1_gram229 box27031_1_gram232
private theorem box27031_1_gram228_checked : box27031_1_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram227_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram228_run box27031_1_gram228_left_eq box27031_1_gram228_right_eq box27031_1_gram229_checked box27031_1_gram232_checked

private def box27031_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram227_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_1_gram233_run0 : Option (Grid 12) := box27031_1_gram233_run0Rows.map Grid.ofRows
private theorem box27031_1_gram233_run0_eq : (box27031_1_gram227_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_1_gram233_run0 := by decide +kernel

private theorem box27031_1_gram233_run : box27031_1_gram227_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_1_gram233_run0 :=
  box27031_1_gram233_run0_eq

private def box27031_1_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram233_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram233_left : Option (Grid 12) := box27031_1_gram233_leftRows.map Grid.ofRows
private theorem box27031_1_gram233_left_eq : splitChild? row27031Orientation.signs box27031_1_gram233_run0 0 0 0 7 (133334497181351) false = box27031_1_gram233_left := by decide +kernel

private def box27031_1_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram233_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram233_right : Option (Grid 12) := box27031_1_gram233_rightRows.map Grid.ofRows
private theorem box27031_1_gram233_right_eq : splitChild? row27031Orientation.signs box27031_1_gram233_run0 0 0 0 7 (133334497181351) true = box27031_1_gram233_right := by decide +kernel

private def box27031_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram233_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_1_gram234_run0 : Option (Grid 12) := box27031_1_gram234_run0Rows.map Grid.ofRows
private theorem box27031_1_gram234_run0_eq : (box27031_1_gram233_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_1_gram234_run0 := by decide +kernel

private theorem box27031_1_gram234_run : box27031_1_gram233_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_1_gram234_run0 :=
  box27031_1_gram234_run0_eq

private def box27031_1_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram234_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram234_left : Option (Grid 12) := box27031_1_gram234_leftRows.map Grid.ofRows
private theorem box27031_1_gram234_left_eq : splitChild? row27031Orientation.signs box27031_1_gram234_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram234_left := by decide +kernel

private def box27031_1_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram234_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram234_right : Option (Grid 12) := box27031_1_gram234_rightRows.map Grid.ofRows
private theorem box27031_1_gram234_right_eq : splitChild? row27031Orientation.signs box27031_1_gram234_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram234_right := by decide +kernel

private def box27031_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram234_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140))).map Grid.toRows)
private def box27031_1_gram235_run0 : Option (Grid 12) := box27031_1_gram235_run0Rows.map Grid.ofRows
private theorem box27031_1_gram235_run0_eq : (box27031_1_gram234_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140)) = box27031_1_gram235_run0 := by decide +kernel

private theorem box27031_1_gram235_run : box27031_1_gram234_left.bind (run row27031Orientation.signs 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140) = box27031_1_gram235_run0 :=
  box27031_1_gram235_run0_eq

def box27031_1_gram235 : Tree 12 := .close 16 0x90439372907293419231903132a0a340917490719341a4977194917473407140
private theorem box27031_1_gram235_checked : box27031_1_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram234_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram235_run (by decide +kernel)

private def box27031_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram234_right.bind (run row27031Orientation.signs 11 0x90439372907292a1a97190719341a130917473407140))).map Grid.toRows)
private def box27031_1_gram236_run0 : Option (Grid 12) := box27031_1_gram236_run0Rows.map Grid.ofRows
private theorem box27031_1_gram236_run0_eq : (box27031_1_gram234_right.bind (run row27031Orientation.signs 11 0x90439372907292a1a97190719341a130917473407140)) = box27031_1_gram236_run0 := by decide +kernel

private theorem box27031_1_gram236_run : box27031_1_gram234_right.bind (run row27031Orientation.signs 11 0x90439372907292a1a97190719341a130917473407140) = box27031_1_gram236_run0 :=
  box27031_1_gram236_run0_eq

def box27031_1_gram236 : Tree 12 := .close 11 0x90439372907292a1a97190719341a130917473407140
private theorem box27031_1_gram236_checked : box27031_1_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram234_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram236_run (by decide +kernel)

def box27031_1_gram234 : Tree 12 := .split 3 0x213032a0a270 4 7 (-180796002362037) box27031_1_gram235 box27031_1_gram236
private theorem box27031_1_gram234_checked : box27031_1_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram233_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram234_run box27031_1_gram234_left_eq box27031_1_gram234_right_eq box27031_1_gram235_checked box27031_1_gram236_checked

private def box27031_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram233_right.bind (run row27031Orientation.signs 9 0x42314297a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_1_gram237_run0 : Option (Grid 12) := box27031_1_gram237_run0Rows.map Grid.ofRows
private theorem box27031_1_gram237_run0_eq : (box27031_1_gram233_right.bind (run row27031Orientation.signs 9 0x42314297a1302130a320917432a0a2707140)) = box27031_1_gram237_run0 := by decide +kernel

private theorem box27031_1_gram237_run : box27031_1_gram233_right.bind (run row27031Orientation.signs 9 0x42314297a1302130a320917432a0a2707140) = box27031_1_gram237_run0 :=
  box27031_1_gram237_run0_eq

private def box27031_1_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram237_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram237_left : Option (Grid 12) := box27031_1_gram237_leftRows.map Grid.ofRows
private theorem box27031_1_gram237_left_eq : splitChild? row27031Orientation.signs box27031_1_gram237_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram237_left := by decide +kernel

private def box27031_1_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram237_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram237_right : Option (Grid 12) := box27031_1_gram237_rightRows.map Grid.ofRows
private theorem box27031_1_gram237_right_eq : splitChild? row27031Orientation.signs box27031_1_gram237_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram237_right := by decide +kernel

private def box27031_1_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram237_left.bind (run row27031Orientation.signs 17 0x4210429792432143937292a1a97132a0a340a49742977194917492a1a97173407140))).map Grid.toRows)
private def box27031_1_gram238_run0 : Option (Grid 12) := box27031_1_gram238_run0Rows.map Grid.ofRows
private theorem box27031_1_gram238_run0_eq : (box27031_1_gram237_left.bind (run row27031Orientation.signs 17 0x4210429792432143937292a1a97132a0a340a49742977194917492a1a97173407140)) = box27031_1_gram238_run0 := by decide +kernel

private theorem box27031_1_gram238_run : box27031_1_gram237_left.bind (run row27031Orientation.signs 17 0x4210429792432143937292a1a97132a0a340a49742977194917492a1a97173407140) = box27031_1_gram238_run0 :=
  box27031_1_gram238_run0_eq

def box27031_1_gram238 : Tree 12 := .close 17 0x4210429792432143937292a1a97132a0a340a49742977194917492a1a97173407140
private theorem box27031_1_gram238_checked : box27031_1_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram237_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram238_run (by decide +kernel)

private def box27031_1_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram237_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140))).map Grid.toRows)
private def box27031_1_gram239_run0 : Option (Grid 12) := box27031_1_gram239_run0Rows.map Grid.ofRows
private theorem box27031_1_gram239_run0_eq : (box27031_1_gram237_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140)) = box27031_1_gram239_run0 := by decide +kernel

private theorem box27031_1_gram239_run : box27031_1_gram237_right.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140) = box27031_1_gram239_run0 :=
  box27031_1_gram239_run0_eq

def box27031_1_gram239 : Tree 12 := .close 6 0x7240429792a1a97142707140
private theorem box27031_1_gram239_checked : box27031_1_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram237_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram239_run (by decide +kernel)

def box27031_1_gram237 : Tree 12 := .split 9 0x42314297a1302130a320917432a0a2707140 4 7 (-180796002362037) box27031_1_gram238 box27031_1_gram239
private theorem box27031_1_gram237_checked : box27031_1_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram233_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram237_run box27031_1_gram237_left_eq box27031_1_gram237_right_eq box27031_1_gram238_checked box27031_1_gram239_checked

def box27031_1_gram233 : Tree 12 := .split 1 0xa340 0 7 (133334497181351) box27031_1_gram234 box27031_1_gram237
private theorem box27031_1_gram233_checked : box27031_1_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram227_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram233_run box27031_1_gram233_left_eq box27031_1_gram233_right_eq box27031_1_gram234_checked box27031_1_gram237_checked

def box27031_1_gram227 : Tree 12 := .split 2 0xa4977194 0 10 (-85053579284115) box27031_1_gram228 box27031_1_gram233
private theorem box27031_1_gram227_checked : box27031_1_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram226_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram227_run box27031_1_gram227_left_eq box27031_1_gram227_right_eq box27031_1_gram228_checked box27031_1_gram233_checked

private theorem box27031_1_gram240_run : box27031_1_gram226_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram226_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram226_right

private def box27031_1_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram226_right 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram240_left : Option (Grid 12) := box27031_1_gram240_leftRows.map Grid.ofRows
private theorem box27031_1_gram240_left_eq : splitChild? row27031Orientation.signs box27031_1_gram226_right 0 0 0 10 (-85053579284115) false = box27031_1_gram240_left := by decide +kernel

private def box27031_1_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram226_right 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram240_right : Option (Grid 12) := box27031_1_gram240_rightRows.map Grid.ofRows
private theorem box27031_1_gram240_right_eq : splitChild? row27031Orientation.signs box27031_1_gram226_right 0 0 0 10 (-85053579284115) true = box27031_1_gram240_right := by decide +kernel

private def box27031_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram240_left.bind (run row27031Orientation.signs 5 0x42314230213032a0a270))).map Grid.toRows)
private def box27031_1_gram241_run0 : Option (Grid 12) := box27031_1_gram241_run0Rows.map Grid.ofRows
private theorem box27031_1_gram241_run0_eq : (box27031_1_gram240_left.bind (run row27031Orientation.signs 5 0x42314230213032a0a270)) = box27031_1_gram241_run0 := by decide +kernel

private theorem box27031_1_gram241_run : box27031_1_gram240_left.bind (run row27031Orientation.signs 5 0x42314230213032a0a270) = box27031_1_gram241_run0 :=
  box27031_1_gram241_run0_eq

private def box27031_1_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram241_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram241_left : Option (Grid 12) := box27031_1_gram241_leftRows.map Grid.ofRows
private theorem box27031_1_gram241_left_eq : splitChild? row27031Orientation.signs box27031_1_gram241_run0 0 0 0 7 (133334497181351) false = box27031_1_gram241_left := by decide +kernel

private def box27031_1_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram241_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram241_right : Option (Grid 12) := box27031_1_gram241_rightRows.map Grid.ofRows
private theorem box27031_1_gram241_right_eq : splitChild? row27031Orientation.signs box27031_1_gram241_run0 0 0 0 7 (133334497181351) true = box27031_1_gram241_right := by decide +kernel

private def box27031_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram241_left.bind (run row27031Orientation.signs 18 0x704242a0a470429792a1a971a47171402140a1307130a3209174a2704270734071407130))).map Grid.toRows)
private def box27031_1_gram242_run0 : Option (Grid 12) := box27031_1_gram242_run0Rows.map Grid.ofRows
private theorem box27031_1_gram242_run0_eq : (box27031_1_gram241_left.bind (run row27031Orientation.signs 18 0x704242a0a470429792a1a971a47171402140a1307130a3209174a2704270734071407130)) = box27031_1_gram242_run0 := by decide +kernel

private theorem box27031_1_gram242_run : box27031_1_gram241_left.bind (run row27031Orientation.signs 18 0x704242a0a470429792a1a971a47171402140a1307130a3209174a2704270734071407130) = box27031_1_gram242_run0 :=
  box27031_1_gram242_run0_eq

def box27031_1_gram242 : Tree 12 := .close 18 0x704242a0a470429792a1a971a47171402140a1307130a3209174a2704270734071407130
private theorem box27031_1_gram242_checked : box27031_1_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram241_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram242_run (by decide +kernel)

private def box27031_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram241_right.bind (run row27031Orientation.signs 19 0x109790a491749074907292a1a971a4707140a430a13071309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_1_gram243_run0 : Option (Grid 12) := box27031_1_gram243_run0Rows.map Grid.ofRows
private theorem box27031_1_gram243_run0_eq : (box27031_1_gram241_right.bind (run row27031Orientation.signs 19 0x109790a491749074907292a1a971a4707140a430a13071309174a370a2707340714071307320)) = box27031_1_gram243_run0 := by decide +kernel

private theorem box27031_1_gram243_run : box27031_1_gram241_right.bind (run row27031Orientation.signs 19 0x109790a491749074907292a1a971a4707140a430a13071309174a370a2707340714071307320) = box27031_1_gram243_run0 :=
  box27031_1_gram243_run0_eq

def box27031_1_gram243 : Tree 12 := .close 19 0x109790a491749074907292a1a971a4707140a430a13071309174a370a2707340714071307320
private theorem box27031_1_gram243_checked : box27031_1_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram241_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram243_run (by decide +kernel)

def box27031_1_gram241 : Tree 12 := .split 5 0x42314230213032a0a270 0 7 (133334497181351) box27031_1_gram242 box27031_1_gram243
private theorem box27031_1_gram241_checked : box27031_1_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram240_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram241_run box27031_1_gram241_left_eq box27031_1_gram241_right_eq box27031_1_gram242_checked box27031_1_gram243_checked

private def box27031_1_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram240_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_1_gram244_run0 : Option (Grid 12) := box27031_1_gram244_run0Rows.map Grid.ofRows
private theorem box27031_1_gram244_run0_eq : (box27031_1_gram240_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_1_gram244_run0 := by decide +kernel

private theorem box27031_1_gram244_run : box27031_1_gram240_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_1_gram244_run0 :=
  box27031_1_gram244_run0_eq

private def box27031_1_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram244_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram244_left : Option (Grid 12) := box27031_1_gram244_leftRows.map Grid.ofRows
private theorem box27031_1_gram244_left_eq : splitChild? row27031Orientation.signs box27031_1_gram244_run0 0 0 0 7 (133334497181351) false = box27031_1_gram244_left := by decide +kernel

private def box27031_1_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram244_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram244_right : Option (Grid 12) := box27031_1_gram244_rightRows.map Grid.ofRows
private theorem box27031_1_gram244_right_eq : splitChild? row27031Orientation.signs box27031_1_gram244_run0 0 0 0 7 (133334497181351) true = box27031_1_gram244_right := by decide +kernel

private def box27031_1_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram244_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340))).map Grid.toRows)
private def box27031_1_gram245_run0 : Option (Grid 12) := box27031_1_gram245_run0Rows.map Grid.ofRows
private theorem box27031_1_gram245_run0_eq : (box27031_1_gram244_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340)) = box27031_1_gram245_run0 := by decide +kernel

private theorem box27031_1_gram245_run : box27031_1_gram244_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340) = box27031_1_gram245_run0 :=
  box27031_1_gram245_run0_eq

def box27031_1_gram245 : Tree 12 := .close 13 0x429792a1a97142a0a4709174a47171407130213032a0a2707340
private theorem box27031_1_gram245_checked : box27031_1_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram244_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram245_run (by decide +kernel)

private def box27031_1_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram244_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a470a430a130713021309174a370a27032707340714071307320))).map Grid.toRows)
private def box27031_1_gram246_run0 : Option (Grid 12) := box27031_1_gram246_run0Rows.map Grid.ofRows
private theorem box27031_1_gram246_run0_eq : (box27031_1_gram244_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a470a430a130713021309174a370a27032707340714071307320)) = box27031_1_gram246_run0 := by decide +kernel

private theorem box27031_1_gram246_run : box27031_1_gram244_right.bind (run row27031Orientation.signs 17 0x429792a1a97142a0a470a430a130713021309174a370a27032707340714071307320) = box27031_1_gram246_run0 :=
  box27031_1_gram246_run0_eq

def box27031_1_gram246 : Tree 12 := .close 17 0x429792a1a97142a0a470a430a130713021309174a370a27032707340714071307320
private theorem box27031_1_gram246_checked : box27031_1_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram244_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram246_run (by decide +kernel)

def box27031_1_gram244 : Tree 12 := .split 2 0xa340a130 0 7 (133334497181351) box27031_1_gram245 box27031_1_gram246
private theorem box27031_1_gram244_checked : box27031_1_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram240_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram244_run box27031_1_gram244_left_eq box27031_1_gram244_right_eq box27031_1_gram245_checked box27031_1_gram246_checked

def box27031_1_gram240 : Tree 12 := .split 0 0x0 0 10 (-85053579284115) box27031_1_gram241 box27031_1_gram244
private theorem box27031_1_gram240_checked : box27031_1_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram226_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram240_run box27031_1_gram240_left_eq box27031_1_gram240_right_eq box27031_1_gram241_checked box27031_1_gram244_checked

def box27031_1_gram226 : Tree 12 := .split 1 0x7340 4 7 (-157065249771695) box27031_1_gram227 box27031_1_gram240
private theorem box27031_1_gram226_checked : box27031_1_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram225_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram226_run box27031_1_gram226_left_eq box27031_1_gram226_right_eq box27031_1_gram227_checked box27031_1_gram240_checked

private def box27031_1_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram225_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_1_gram247_run0 : Option (Grid 12) := box27031_1_gram247_run0Rows.map Grid.ofRows
private theorem box27031_1_gram247_run0_eq : (box27031_1_gram225_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_1_gram247_run0 := by decide +kernel

private theorem box27031_1_gram247_run : box27031_1_gram225_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_1_gram247_run0 :=
  box27031_1_gram247_run0_eq

private def box27031_1_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram247_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram247_left : Option (Grid 12) := box27031_1_gram247_leftRows.map Grid.ofRows
private theorem box27031_1_gram247_left_eq : splitChild? row27031Orientation.signs box27031_1_gram247_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram247_left := by decide +kernel

private def box27031_1_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram247_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram247_right : Option (Grid 12) := box27031_1_gram247_rightRows.map Grid.ofRows
private theorem box27031_1_gram247_right_eq : splitChild? row27031Orientation.signs box27031_1_gram247_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram247_right := by decide +kernel

private def box27031_1_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram247_left.bind (run row27031Orientation.signs 5 0x9174a497719473407140))).map Grid.toRows)
private def box27031_1_gram248_run0 : Option (Grid 12) := box27031_1_gram248_run0Rows.map Grid.ofRows
private theorem box27031_1_gram248_run0_eq : (box27031_1_gram247_left.bind (run row27031Orientation.signs 5 0x9174a497719473407140)) = box27031_1_gram248_run0 := by decide +kernel

private theorem box27031_1_gram248_run : box27031_1_gram247_left.bind (run row27031Orientation.signs 5 0x9174a497719473407140) = box27031_1_gram248_run0 :=
  box27031_1_gram248_run0_eq

private def box27031_1_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram248_run0 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram248_left : Option (Grid 12) := box27031_1_gram248_leftRows.map Grid.ofRows
private theorem box27031_1_gram248_left_eq : splitChild? row27031Orientation.signs box27031_1_gram248_run0 0 0 0 10 (-85053579284115) false = box27031_1_gram248_left := by decide +kernel

private def box27031_1_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram248_run0 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram248_right : Option (Grid 12) := box27031_1_gram248_rightRows.map Grid.ofRows
private theorem box27031_1_gram248_right_eq : splitChild? row27031Orientation.signs box27031_1_gram248_run0 0 0 0 10 (-85053579284115) true = box27031_1_gram248_right := by decide +kernel

private def box27031_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram248_left.bind (run row27031Orientation.signs 32 0x4297924393724231732192a032402140213042104297214390727032a971907192a073403240a1307130a32042979072703292a1a9719071423132a0a2707340a1302130a3204297703232a0a270a340))).map Grid.toRows)
private def box27031_1_gram249_run0 : Option (Grid 12) := box27031_1_gram249_run0Rows.map Grid.ofRows
private theorem box27031_1_gram249_run0_eq : (box27031_1_gram248_left.bind (run row27031Orientation.signs 32 0x4297924393724231732192a032402140213042104297214390727032a971907192a073403240a1307130a32042979072703292a1a9719071423132a0a2707340a1302130a3204297703232a0a270a340)) = box27031_1_gram249_run0 := by decide +kernel

private def box27031_1_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram249_run0.bind (run row27031Orientation.signs 8 0x4297924393724231732192a032402140))).map Grid.toRows)
private def box27031_1_gram249_run32 : Option (Grid 12) := box27031_1_gram249_run32Rows.map Grid.ofRows
private theorem box27031_1_gram249_run32_eq : (box27031_1_gram249_run0.bind (run row27031Orientation.signs 8 0x4297924393724231732192a032402140)) = box27031_1_gram249_run32 := by decide +kernel

private theorem box27031_1_gram249_run : box27031_1_gram248_left.bind (run row27031Orientation.signs 40 0x4297924393724231732192a032402140213042104297214390727032a971907192a073403240a1307130a32042979072703292a1a9719071423132a0a2707340a1302130a3204297703232a0a270a340) = box27031_1_gram249_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x4297924393724231732192a032402140213042104297214390727032a971907192a073403240a1307130a32042979072703292a1a9719071423132a0a2707340a1302130a3204297703232a0a270a340 box27031_1_gram249_run0_eq (box27031_1_gram249_run32_eq)

def box27031_1_gram249 : Tree 12 := .close 40 0x4297924393724231732192a032402140213042104297214390727032a971907192a073403240a1307130a32042979072703292a1a9719071423132a0a2707340a1302130a3204297703232a0a270a340
private theorem box27031_1_gram249_checked : box27031_1_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram248_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram249_run (by decide +kernel)

private def box27031_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram248_right.bind (run row27031Orientation.signs 32 0x4210429792432143937292a032a0a340a4204297907292a0a27090727032a97190719231423132a0a270a3407340a13021307032934132a0a470a2707340429791747130703232a0a2707340703232a0a2707340703232a0a270a340))).map Grid.toRows)
private def box27031_1_gram250_run0 : Option (Grid 12) := box27031_1_gram250_run0Rows.map Grid.ofRows
private theorem box27031_1_gram250_run0_eq : (box27031_1_gram248_right.bind (run row27031Orientation.signs 32 0x4210429792432143937292a032a0a340a4204297907292a0a27090727032a97190719231423132a0a270a3407340a13021307032934132a0a470a2707340429791747130703232a0a2707340703232a0a2707340703232a0a270a340)) = box27031_1_gram250_run0 := by decide +kernel

private def box27031_1_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram250_run0.bind (run row27031Orientation.signs 14 0x4210429792432143937292a032a0a340a4204297907292a0a2709072))).map Grid.toRows)
private def box27031_1_gram250_run32 : Option (Grid 12) := box27031_1_gram250_run32Rows.map Grid.ofRows
private theorem box27031_1_gram250_run32_eq : (box27031_1_gram250_run0.bind (run row27031Orientation.signs 14 0x4210429792432143937292a032a0a340a4204297907292a0a2709072)) = box27031_1_gram250_run32 := by decide +kernel

private theorem box27031_1_gram250_run : box27031_1_gram248_right.bind (run row27031Orientation.signs 46 0x4210429792432143937292a032a0a340a4204297907292a0a27090727032a97190719231423132a0a270a3407340a13021307032934132a0a470a2707340429791747130703232a0a2707340703232a0a2707340703232a0a270a340) = box27031_1_gram250_run32 :=
  run_from_eq row27031Orientation.signs 32 14 0x4210429792432143937292a032a0a340a4204297907292a0a27090727032a97190719231423132a0a270a3407340a13021307032934132a0a470a2707340429791747130703232a0a2707340703232a0a2707340703232a0a270a340 box27031_1_gram250_run0_eq (box27031_1_gram250_run32_eq)

def box27031_1_gram250 : Tree 12 := .close 46 0x4210429792432143937292a032a0a340a4204297907292a0a27090727032a97190719231423132a0a270a3407340a13021307032934132a0a470a2707340429791747130703232a0a2707340703232a0a2707340703232a0a270a340
private theorem box27031_1_gram250_checked : box27031_1_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram248_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram250_run (by decide +kernel)

def box27031_1_gram248 : Tree 12 := .split 5 0x9174a497719473407140 0 10 (-85053579284115) box27031_1_gram249 box27031_1_gram250
private theorem box27031_1_gram248_checked : box27031_1_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram248_run box27031_1_gram248_left_eq box27031_1_gram248_right_eq box27031_1_gram249_checked box27031_1_gram250_checked

private theorem box27031_1_gram251_run : box27031_1_gram247_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram247_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram247_right

private def box27031_1_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram247_right 0 0 0 10 (-85053579284115) false).map Grid.toRows)
private def box27031_1_gram251_left : Option (Grid 12) := box27031_1_gram251_leftRows.map Grid.ofRows
private theorem box27031_1_gram251_left_eq : splitChild? row27031Orientation.signs box27031_1_gram247_right 0 0 0 10 (-85053579284115) false = box27031_1_gram251_left := by decide +kernel

private def box27031_1_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram247_right 0 0 0 10 (-85053579284115) true).map Grid.toRows)
private def box27031_1_gram251_right : Option (Grid 12) := box27031_1_gram251_rightRows.map Grid.ofRows
private theorem box27031_1_gram251_right_eq : splitChild? row27031Orientation.signs box27031_1_gram247_right 0 0 0 10 (-85053579284115) true = box27031_1_gram251_right := by decide +kernel

private def box27031_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram251_left.bind (run row27031Orientation.signs 5 0x4230213032a0a270a340))).map Grid.toRows)
private def box27031_1_gram252_run0 : Option (Grid 12) := box27031_1_gram252_run0Rows.map Grid.ofRows
private theorem box27031_1_gram252_run0_eq : (box27031_1_gram251_left.bind (run row27031Orientation.signs 5 0x4230213032a0a270a340)) = box27031_1_gram252_run0 := by decide +kernel

private theorem box27031_1_gram252_run : box27031_1_gram251_left.bind (run row27031Orientation.signs 5 0x4230213032a0a270a340) = box27031_1_gram252_run0 :=
  box27031_1_gram252_run0_eq

private def box27031_1_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram252_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram252_left : Option (Grid 12) := box27031_1_gram252_leftRows.map Grid.ofRows
private theorem box27031_1_gram252_left_eq : splitChild? row27031Orientation.signs box27031_1_gram252_run0 0 0 0 7 (180796002362036) false = box27031_1_gram252_left := by decide +kernel

private def box27031_1_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram252_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram252_right : Option (Grid 12) := box27031_1_gram252_rightRows.map Grid.ofRows
private theorem box27031_1_gram252_right_eq : splitChild? row27031Orientation.signs box27031_1_gram252_run0 0 0 0 7 (180796002362036) true = box27031_1_gram252_right := by decide +kernel

private def box27031_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram252_left.bind (run row27031Orientation.signs 24 0x2140429792a12130a97421433240a420429792a1a9712130917432a04270a430a1307130a3204231a270327073407140))).map Grid.toRows)
private def box27031_1_gram253_run0 : Option (Grid 12) := box27031_1_gram253_run0Rows.map Grid.ofRows
private theorem box27031_1_gram253_run0_eq : (box27031_1_gram252_left.bind (run row27031Orientation.signs 24 0x2140429792a12130a97421433240a420429792a1a9712130917432a04270a430a1307130a3204231a270327073407140)) = box27031_1_gram253_run0 := by decide +kernel

private theorem box27031_1_gram253_run : box27031_1_gram252_left.bind (run row27031Orientation.signs 24 0x2140429792a12130a97421433240a420429792a1a9712130917432a04270a430a1307130a3204231a270327073407140) = box27031_1_gram253_run0 :=
  box27031_1_gram253_run0_eq

def box27031_1_gram253 : Tree 12 := .close 24 0x2140429792a12130a97421433240a420429792a1a9712130917432a04270a430a1307130a3204231a270327073407140
private theorem box27031_1_gram253_checked : box27031_1_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram252_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram253_run (by decide +kernel)

private def box27031_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram252_right.bind (run row27031Orientation.signs 4 0xa1204231a2707320))).map Grid.toRows)
private def box27031_1_gram254_run0 : Option (Grid 12) := box27031_1_gram254_run0Rows.map Grid.ofRows
private theorem box27031_1_gram254_run0_eq : (box27031_1_gram252_right.bind (run row27031Orientation.signs 4 0xa1204231a2707320)) = box27031_1_gram254_run0 := by decide +kernel

private theorem box27031_1_gram254_run : box27031_1_gram252_right.bind (run row27031Orientation.signs 4 0xa1204231a2707320) = box27031_1_gram254_run0 :=
  box27031_1_gram254_run0_eq

private def box27031_1_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram254_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram254_left : Option (Grid 12) := box27031_1_gram254_leftRows.map Grid.ofRows
private theorem box27031_1_gram254_left_eq : splitChild? row27031Orientation.signs box27031_1_gram254_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram254_left := by decide +kernel

private def box27031_1_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram254_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram254_right : Option (Grid 12) := box27031_1_gram254_rightRows.map Grid.ofRows
private theorem box27031_1_gram254_right_eq : splitChild? row27031Orientation.signs box27031_1_gram254_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram254_right := by decide +kernel

private def box27031_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram254_left.bind (run row27031Orientation.signs 13 0x4210429721979174923121307194937491742173327073407140))).map Grid.toRows)
private def box27031_1_gram255_run0 : Option (Grid 12) := box27031_1_gram255_run0Rows.map Grid.ofRows
private theorem box27031_1_gram255_run0_eq : (box27031_1_gram254_left.bind (run row27031Orientation.signs 13 0x4210429721979174923121307194937491742173327073407140)) = box27031_1_gram255_run0 := by decide +kernel

private theorem box27031_1_gram255_run : box27031_1_gram254_left.bind (run row27031Orientation.signs 13 0x4210429721979174923121307194937491742173327073407140) = box27031_1_gram255_run0 :=
  box27031_1_gram255_run0_eq

def box27031_1_gram255 : Tree 12 := .close 13 0x4210429721979174923121307194937491742173327073407140
private theorem box27031_1_gram255_checked : box27031_1_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram254_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram255_run (by decide +kernel)

private def box27031_1_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram254_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_1_gram256_run0 : Option (Grid 12) := box27031_1_gram256_run0Rows.map Grid.ofRows
private theorem box27031_1_gram256_run0_eq : (box27031_1_gram254_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_1_gram256_run0 := by decide +kernel

private theorem box27031_1_gram256_run : box27031_1_gram254_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_1_gram256_run0 :=
  box27031_1_gram256_run0_eq

def box27031_1_gram256 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_1_gram256_checked : box27031_1_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram254_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram256_run (by decide +kernel)

def box27031_1_gram254 : Tree 12 := .split 4 0xa1204231a2707320 4 7 (-133334497181353) box27031_1_gram255 box27031_1_gram256
private theorem box27031_1_gram254_checked : box27031_1_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram252_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram254_run box27031_1_gram254_left_eq box27031_1_gram254_right_eq box27031_1_gram255_checked box27031_1_gram256_checked

def box27031_1_gram252 : Tree 12 := .split 5 0x4230213032a0a270a340 0 7 (180796002362036) box27031_1_gram253 box27031_1_gram254
private theorem box27031_1_gram252_checked : box27031_1_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram251_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram252_run box27031_1_gram252_left_eq box27031_1_gram252_right_eq box27031_1_gram253_checked box27031_1_gram254_checked

private def box27031_1_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram251_right.bind (run row27031Orientation.signs 4 0x423032a0a270a340))).map Grid.toRows)
private def box27031_1_gram257_run0 : Option (Grid 12) := box27031_1_gram257_run0Rows.map Grid.ofRows
private theorem box27031_1_gram257_run0_eq : (box27031_1_gram251_right.bind (run row27031Orientation.signs 4 0x423032a0a270a340)) = box27031_1_gram257_run0 := by decide +kernel

private theorem box27031_1_gram257_run : box27031_1_gram251_right.bind (run row27031Orientation.signs 4 0x423032a0a270a340) = box27031_1_gram257_run0 :=
  box27031_1_gram257_run0_eq

private def box27031_1_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram257_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram257_left : Option (Grid 12) := box27031_1_gram257_leftRows.map Grid.ofRows
private theorem box27031_1_gram257_left_eq : splitChild? row27031Orientation.signs box27031_1_gram257_run0 0 0 0 7 (180796002362036) false = box27031_1_gram257_left := by decide +kernel

private def box27031_1_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram257_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram257_right : Option (Grid 12) := box27031_1_gram257_rightRows.map Grid.ofRows
private theorem box27031_1_gram257_right_eq : splitChild? row27031Orientation.signs box27031_1_gram257_run0 0 0 0 7 (180796002362036) true = box27031_1_gram257_right := by decide +kernel

private def box27031_1_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram257_left.bind (run row27031Orientation.signs 11 0x917442a0a430a13071302130a32032a0a27073407140))).map Grid.toRows)
private def box27031_1_gram258_run0 : Option (Grid 12) := box27031_1_gram258_run0Rows.map Grid.ofRows
private theorem box27031_1_gram258_run0_eq : (box27031_1_gram257_left.bind (run row27031Orientation.signs 11 0x917442a0a430a13071302130a32032a0a27073407140)) = box27031_1_gram258_run0 := by decide +kernel

private theorem box27031_1_gram258_run : box27031_1_gram257_left.bind (run row27031Orientation.signs 11 0x917442a0a430a13071302130a32032a0a27073407140) = box27031_1_gram258_run0 :=
  box27031_1_gram258_run0_eq

private def box27031_1_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram258_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram258_left : Option (Grid 12) := box27031_1_gram258_leftRows.map Grid.ofRows
private theorem box27031_1_gram258_left_eq : splitChild? row27031Orientation.signs box27031_1_gram258_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram258_left := by decide +kernel

private def box27031_1_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram258_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram258_right : Option (Grid 12) := box27031_1_gram258_rightRows.map Grid.ofRows
private theorem box27031_1_gram258_right_eq : splitChild? row27031Orientation.signs box27031_1_gram258_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram258_right := by decide +kernel

private def box27031_1_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram258_left.bind (run row27031Orientation.signs 7 0x7240429792a1a971719491744270))).map Grid.toRows)
private def box27031_1_gram259_run0 : Option (Grid 12) := box27031_1_gram259_run0Rows.map Grid.ofRows
private theorem box27031_1_gram259_run0_eq : (box27031_1_gram258_left.bind (run row27031Orientation.signs 7 0x7240429792a1a971719491744270)) = box27031_1_gram259_run0 := by decide +kernel

private theorem box27031_1_gram259_run : box27031_1_gram258_left.bind (run row27031Orientation.signs 7 0x7240429792a1a971719491744270) = box27031_1_gram259_run0 :=
  box27031_1_gram259_run0_eq

def box27031_1_gram259 : Tree 12 := .close 7 0x7240429792a1a971719491744270
private theorem box27031_1_gram259_checked : box27031_1_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram258_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram259_run (by decide +kernel)

private def box27031_1_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram258_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140))).map Grid.toRows)
private def box27031_1_gram260_run0 : Option (Grid 12) := box27031_1_gram260_run0Rows.map Grid.ofRows
private theorem box27031_1_gram260_run0_eq : (box27031_1_gram258_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140)) = box27031_1_gram260_run0 := by decide +kernel

private theorem box27031_1_gram260_run : box27031_1_gram258_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140) = box27031_1_gram260_run0 :=
  box27031_1_gram260_run0_eq

def box27031_1_gram260 : Tree 12 := .close 6 0x7420429792a1a97142707140
private theorem box27031_1_gram260_checked : box27031_1_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram258_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram260_run (by decide +kernel)

def box27031_1_gram258 : Tree 12 := .split 11 0x917442a0a430a13071302130a32032a0a27073407140 4 7 (-133334497181353) box27031_1_gram259 box27031_1_gram260
private theorem box27031_1_gram258_checked : box27031_1_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram257_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram258_run box27031_1_gram258_left_eq box27031_1_gram258_right_eq box27031_1_gram259_checked box27031_1_gram260_checked

private def box27031_1_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram257_right.bind (run row27031Orientation.signs 9 0xa130213070a242a032a0a270a340a4707320))).map Grid.toRows)
private def box27031_1_gram261_run0 : Option (Grid 12) := box27031_1_gram261_run0Rows.map Grid.ofRows
private theorem box27031_1_gram261_run0_eq : (box27031_1_gram257_right.bind (run row27031Orientation.signs 9 0xa130213070a242a032a0a270a340a4707320)) = box27031_1_gram261_run0 := by decide +kernel

private theorem box27031_1_gram261_run : box27031_1_gram257_right.bind (run row27031Orientation.signs 9 0xa130213070a242a032a0a270a340a4707320) = box27031_1_gram261_run0 :=
  box27031_1_gram261_run0_eq

private def box27031_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram261_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram261_left : Option (Grid 12) := box27031_1_gram261_leftRows.map Grid.ofRows
private theorem box27031_1_gram261_left_eq : splitChild? row27031Orientation.signs box27031_1_gram261_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram261_left := by decide +kernel

private def box27031_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram261_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram261_right : Option (Grid 12) := box27031_1_gram261_rightRows.map Grid.ofRows
private theorem box27031_1_gram261_right_eq : splitChild? row27031Orientation.signs box27031_1_gram261_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram261_right := by decide +kernel

private def box27031_1_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram261_left.bind (run row27031Orientation.signs 11 0x42104297219791749231719493749174217373407140))).map Grid.toRows)
private def box27031_1_gram262_run0 : Option (Grid 12) := box27031_1_gram262_run0Rows.map Grid.ofRows
private theorem box27031_1_gram262_run0_eq : (box27031_1_gram261_left.bind (run row27031Orientation.signs 11 0x42104297219791749231719493749174217373407140)) = box27031_1_gram262_run0 := by decide +kernel

private theorem box27031_1_gram262_run : box27031_1_gram261_left.bind (run row27031Orientation.signs 11 0x42104297219791749231719493749174217373407140) = box27031_1_gram262_run0 :=
  box27031_1_gram262_run0_eq

def box27031_1_gram262 : Tree 12 := .close 11 0x42104297219791749231719493749174217373407140
private theorem box27031_1_gram262_checked : box27031_1_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram261_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram262_run (by decide +kernel)

private def box27031_1_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram261_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_1_gram263_run0 : Option (Grid 12) := box27031_1_gram263_run0Rows.map Grid.ofRows
private theorem box27031_1_gram263_run0_eq : (box27031_1_gram261_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_1_gram263_run0 := by decide +kernel

private theorem box27031_1_gram263_run : box27031_1_gram261_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_1_gram263_run0 :=
  box27031_1_gram263_run0_eq

def box27031_1_gram263 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_1_gram263_checked : box27031_1_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram261_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram263_run (by decide +kernel)

def box27031_1_gram261 : Tree 12 := .split 9 0xa130213070a242a032a0a270a340a4707320 4 7 (-133334497181353) box27031_1_gram262 box27031_1_gram263
private theorem box27031_1_gram261_checked : box27031_1_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram257_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram261_run box27031_1_gram261_left_eq box27031_1_gram261_right_eq box27031_1_gram262_checked box27031_1_gram263_checked

def box27031_1_gram257 : Tree 12 := .split 4 0x423032a0a270a340 0 7 (180796002362036) box27031_1_gram258 box27031_1_gram261
private theorem box27031_1_gram257_checked : box27031_1_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram251_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram257_run box27031_1_gram257_left_eq box27031_1_gram257_right_eq box27031_1_gram258_checked box27031_1_gram261_checked

def box27031_1_gram251 : Tree 12 := .split 0 0x0 0 10 (-85053579284115) box27031_1_gram252 box27031_1_gram257
private theorem box27031_1_gram251_checked : box27031_1_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram247_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram251_run box27031_1_gram251_left_eq box27031_1_gram251_right_eq box27031_1_gram252_checked box27031_1_gram257_checked

def box27031_1_gram247 : Tree 12 := .split 1 0x7320 4 7 (-157065249771695) box27031_1_gram248 box27031_1_gram251
private theorem box27031_1_gram247_checked : box27031_1_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram225_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram247_run box27031_1_gram247_left_eq box27031_1_gram247_right_eq box27031_1_gram248_checked box27031_1_gram251_checked

def box27031_1_gram225 : Tree 12 := .split 0 0x0 0 7 (157065249771694) box27031_1_gram226 box27031_1_gram247
private theorem box27031_1_gram225_checked : box27031_1_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram224_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram225_run box27031_1_gram225_left_eq box27031_1_gram225_right_eq box27031_1_gram226_checked box27031_1_gram247_checked

private theorem box27031_1_gram264_run : box27031_1_gram224_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram224_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram224_right

private def box27031_1_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram224_right 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram264_left : Option (Grid 12) := box27031_1_gram264_leftRows.map Grid.ofRows
private theorem box27031_1_gram264_left_eq : splitChild? row27031Orientation.signs box27031_1_gram224_right 0 0 0 7 (157065249771694) false = box27031_1_gram264_left := by decide +kernel

private def box27031_1_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram224_right 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram264_right : Option (Grid 12) := box27031_1_gram264_rightRows.map Grid.ofRows
private theorem box27031_1_gram264_right_eq : splitChild? row27031Orientation.signs box27031_1_gram224_right 0 0 0 7 (157065249771694) true = box27031_1_gram264_right := by decide +kernel

private def box27031_1_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram264_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_1_gram265_run0 : Option (Grid 12) := box27031_1_gram265_run0Rows.map Grid.ofRows
private theorem box27031_1_gram265_run0_eq : (box27031_1_gram264_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_1_gram265_run0 := by decide +kernel

private theorem box27031_1_gram265_run : box27031_1_gram264_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_1_gram265_run0 :=
  box27031_1_gram265_run0_eq

private def box27031_1_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram265_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram265_left : Option (Grid 12) := box27031_1_gram265_leftRows.map Grid.ofRows
private theorem box27031_1_gram265_left_eq : splitChild? row27031Orientation.signs box27031_1_gram265_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram265_left := by decide +kernel

private def box27031_1_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram265_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram265_right : Option (Grid 12) := box27031_1_gram265_rightRows.map Grid.ofRows
private theorem box27031_1_gram265_right_eq : splitChild? row27031Orientation.signs box27031_1_gram265_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram265_right := by decide +kernel

private def box27031_1_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram265_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram266_run0 : Option (Grid 12) := box27031_1_gram266_run0Rows.map Grid.ofRows
private theorem box27031_1_gram266_run0_eq : (box27031_1_gram265_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram266_run0 := by decide +kernel

private theorem box27031_1_gram266_run : box27031_1_gram265_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram266_run0 :=
  box27031_1_gram266_run0_eq

private def box27031_1_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram266_run0 0 0 0 10 (-37264309016809) false).map Grid.toRows)
private def box27031_1_gram266_left : Option (Grid 12) := box27031_1_gram266_leftRows.map Grid.ofRows
private theorem box27031_1_gram266_left_eq : splitChild? row27031Orientation.signs box27031_1_gram266_run0 0 0 0 10 (-37264309016809) false = box27031_1_gram266_left := by decide +kernel

private def box27031_1_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram266_run0 0 0 0 10 (-37264309016809) true).map Grid.toRows)
private def box27031_1_gram266_right : Option (Grid 12) := box27031_1_gram266_rightRows.map Grid.ofRows
private theorem box27031_1_gram266_right_eq : splitChild? row27031Orientation.signs box27031_1_gram266_run0 0 0 0 10 (-37264309016809) true = box27031_1_gram266_right := by decide +kernel

private def box27031_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram266_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_1_gram267_run0 : Option (Grid 12) := box27031_1_gram267_run0Rows.map Grid.ofRows
private theorem box27031_1_gram267_run0_eq : (box27031_1_gram266_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_1_gram267_run0 := by decide +kernel

private theorem box27031_1_gram267_run : box27031_1_gram266_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_1_gram267_run0 :=
  box27031_1_gram267_run0_eq

private def box27031_1_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram267_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram267_left : Option (Grid 12) := box27031_1_gram267_leftRows.map Grid.ofRows
private theorem box27031_1_gram267_left_eq : splitChild? row27031Orientation.signs box27031_1_gram267_run0 0 0 0 7 (133334497181351) false = box27031_1_gram267_left := by decide +kernel

private def box27031_1_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram267_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram267_right : Option (Grid 12) := box27031_1_gram267_rightRows.map Grid.ofRows
private theorem box27031_1_gram267_right_eq : splitChild? row27031Orientation.signs box27031_1_gram267_run0 0 0 0 7 (133334497181351) true = box27031_1_gram267_right := by decide +kernel

private def box27031_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram267_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_1_gram268_run0 : Option (Grid 12) := box27031_1_gram268_run0Rows.map Grid.ofRows
private theorem box27031_1_gram268_run0_eq : (box27031_1_gram267_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_1_gram268_run0 := by decide +kernel

private theorem box27031_1_gram268_run : box27031_1_gram267_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_1_gram268_run0 :=
  box27031_1_gram268_run0_eq

private def box27031_1_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram268_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram268_left : Option (Grid 12) := box27031_1_gram268_leftRows.map Grid.ofRows
private theorem box27031_1_gram268_left_eq : splitChild? row27031Orientation.signs box27031_1_gram268_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram268_left := by decide +kernel

private def box27031_1_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram268_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram268_right : Option (Grid 12) := box27031_1_gram268_rightRows.map Grid.ofRows
private theorem box27031_1_gram268_right_eq : splitChild? row27031Orientation.signs box27031_1_gram268_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram268_right := by decide +kernel

private def box27031_1_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram268_left.bind (run row27031Orientation.signs 16 0x904393729072934192a032a090a4a974917490a7a4977194a974a47073407140))).map Grid.toRows)
private def box27031_1_gram269_run0 : Option (Grid 12) := box27031_1_gram269_run0Rows.map Grid.ofRows
private theorem box27031_1_gram269_run0_eq : (box27031_1_gram268_left.bind (run row27031Orientation.signs 16 0x904393729072934192a032a090a4a974917490a7a4977194a974a47073407140)) = box27031_1_gram269_run0 := by decide +kernel

private theorem box27031_1_gram269_run : box27031_1_gram268_left.bind (run row27031Orientation.signs 16 0x904393729072934192a032a090a4a974917490a7a4977194a974a47073407140) = box27031_1_gram269_run0 :=
  box27031_1_gram269_run0_eq

def box27031_1_gram269 : Tree 12 := .close 16 0x904393729072934192a032a090a4a974917490a7a4977194a974a47073407140
private theorem box27031_1_gram269_checked : box27031_1_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram268_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram269_run (by decide +kernel)

private def box27031_1_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram268_right.bind (run row27031Orientation.signs 5 0x20a7a294a97442a0a470))).map Grid.toRows)
private def box27031_1_gram270_run0 : Option (Grid 12) := box27031_1_gram270_run0Rows.map Grid.ofRows
private theorem box27031_1_gram270_run0_eq : (box27031_1_gram268_right.bind (run row27031Orientation.signs 5 0x20a7a294a97442a0a470)) = box27031_1_gram270_run0 := by decide +kernel

private theorem box27031_1_gram270_run : box27031_1_gram268_right.bind (run row27031Orientation.signs 5 0x20a7a294a97442a0a470) = box27031_1_gram270_run0 :=
  box27031_1_gram270_run0_eq

def box27031_1_gram270 : Tree 12 := .close 5 0x20a7a294a97442a0a470
private theorem box27031_1_gram270_checked : box27031_1_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram268_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram270_run (by decide +kernel)

def box27031_1_gram268 : Tree 12 := .split 1 0xa270 4 7 (-180796002362037) box27031_1_gram269 box27031_1_gram270
private theorem box27031_1_gram268_checked : box27031_1_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram267_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram268_run box27031_1_gram268_left_eq box27031_1_gram268_right_eq box27031_1_gram269_checked box27031_1_gram270_checked

private def box27031_1_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram267_right.bind (run row27031Orientation.signs 32 0x429792a4423192a02140421090a74297a97421439231423132a0a340a420429792312130214332a0a340a420429792a090a7a971a130a340a420429792a09072923190a7a97193412130917432a0a2707140))).map Grid.toRows)
private def box27031_1_gram271_run0 : Option (Grid 12) := box27031_1_gram271_run0Rows.map Grid.ofRows
private theorem box27031_1_gram271_run0_eq : (box27031_1_gram267_right.bind (run row27031Orientation.signs 32 0x429792a4423192a02140421090a74297a97421439231423132a0a340a420429792312130214332a0a340a420429792a090a7a971a130a340a420429792a09072923190a7a97193412130917432a0a2707140)) = box27031_1_gram271_run0 := by decide +kernel

private def box27031_1_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram271_run0.bind (run row27031Orientation.signs 9 0x429792a4423192a02140421090a74297a974))).map Grid.toRows)
private def box27031_1_gram271_run32 : Option (Grid 12) := box27031_1_gram271_run32Rows.map Grid.ofRows
private theorem box27031_1_gram271_run32_eq : (box27031_1_gram271_run0.bind (run row27031Orientation.signs 9 0x429792a4423192a02140421090a74297a974)) = box27031_1_gram271_run32 := by decide +kernel

private theorem box27031_1_gram271_run : box27031_1_gram267_right.bind (run row27031Orientation.signs 41 0x429792a4423192a02140421090a74297a97421439231423132a0a340a420429792312130214332a0a340a420429792a090a7a971a130a340a420429792a09072923190a7a97193412130917432a0a2707140) = box27031_1_gram271_run32 :=
  run_from_eq row27031Orientation.signs 32 9 0x429792a4423192a02140421090a74297a97421439231423132a0a340a420429792312130214332a0a340a420429792a090a7a971a130a340a420429792a09072923190a7a97193412130917432a0a2707140 box27031_1_gram271_run0_eq (box27031_1_gram271_run32_eq)

def box27031_1_gram271 : Tree 12 := .close 41 0x429792a4423192a02140421090a74297a97421439231423132a0a340a420429792312130214332a0a340a420429792a090a7a971a130a340a420429792a09072923190a7a97193412130917432a0a2707140
private theorem box27031_1_gram271_checked : box27031_1_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram267_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram271_run (by decide +kernel)

def box27031_1_gram267 : Tree 12 := .split 3 0xa130a340a430 0 7 (133334497181351) box27031_1_gram268 box27031_1_gram271
private theorem box27031_1_gram267_checked : box27031_1_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram266_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram267_run box27031_1_gram267_left_eq box27031_1_gram267_right_eq box27031_1_gram268_checked box27031_1_gram271_checked

private def box27031_1_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram266_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram272_run0 : Option (Grid 12) := box27031_1_gram272_run0Rows.map Grid.ofRows
private theorem box27031_1_gram272_run0_eq : (box27031_1_gram266_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram272_run0 := by decide +kernel

private theorem box27031_1_gram272_run : box27031_1_gram266_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram272_run0 :=
  box27031_1_gram272_run0_eq

private def box27031_1_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram272_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram272_left : Option (Grid 12) := box27031_1_gram272_leftRows.map Grid.ofRows
private theorem box27031_1_gram272_left_eq : splitChild? row27031Orientation.signs box27031_1_gram272_run0 0 0 0 7 (133334497181351) false = box27031_1_gram272_left := by decide +kernel

private def box27031_1_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram272_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram272_right : Option (Grid 12) := box27031_1_gram272_rightRows.map Grid.ofRows
private theorem box27031_1_gram272_right_eq : splitChild? row27031Orientation.signs box27031_1_gram272_run0 0 0 0 7 (133334497181351) true = box27031_1_gram272_right := by decide +kernel

private def box27031_1_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram272_left.bind (run row27031Orientation.signs 3 0x90a79072a270))).map Grid.toRows)
private def box27031_1_gram273_run0 : Option (Grid 12) := box27031_1_gram273_run0Rows.map Grid.ofRows
private theorem box27031_1_gram273_run0_eq : (box27031_1_gram272_left.bind (run row27031Orientation.signs 3 0x90a79072a270)) = box27031_1_gram273_run0 := by decide +kernel

private theorem box27031_1_gram273_run : box27031_1_gram272_left.bind (run row27031Orientation.signs 3 0x90a79072a270) = box27031_1_gram273_run0 :=
  box27031_1_gram273_run0_eq

private def box27031_1_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram273_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram273_left : Option (Grid 12) := box27031_1_gram273_leftRows.map Grid.ofRows
private theorem box27031_1_gram273_left_eq : splitChild? row27031Orientation.signs box27031_1_gram273_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram273_left := by decide +kernel

private def box27031_1_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram273_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram273_right : Option (Grid 12) := box27031_1_gram273_rightRows.map Grid.ofRows
private theorem box27031_1_gram273_right_eq : splitChild? row27031Orientation.signs box27031_1_gram273_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram273_right := by decide +kernel

private def box27031_1_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram273_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470))).map Grid.toRows)
private def box27031_1_gram274_run0 : Option (Grid 12) := box27031_1_gram274_run0Rows.map Grid.ofRows
private theorem box27031_1_gram274_run0_eq : (box27031_1_gram273_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470)) = box27031_1_gram274_run0 := by decide +kernel

private theorem box27031_1_gram274_run : box27031_1_gram273_left.bind (run row27031Orientation.signs 6 0x7240429792a7a97442a0a470) = box27031_1_gram274_run0 :=
  box27031_1_gram274_run0_eq

def box27031_1_gram274 : Tree 12 := .close 6 0x7240429792a7a97442a0a470
private theorem box27031_1_gram274_checked : box27031_1_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram273_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram274_run (by decide +kernel)

private def box27031_1_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram273_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_1_gram275_run0 : Option (Grid 12) := box27031_1_gram275_run0Rows.map Grid.ofRows
private theorem box27031_1_gram275_run0_eq : (box27031_1_gram273_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_1_gram275_run0 := by decide +kernel

private theorem box27031_1_gram275_run : box27031_1_gram273_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_1_gram275_run0 :=
  box27031_1_gram275_run0_eq

def box27031_1_gram275 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_1_gram275_checked : box27031_1_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram273_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram275_run (by decide +kernel)

def box27031_1_gram273 : Tree 12 := .split 3 0x90a79072a270 4 7 (-180796002362037) box27031_1_gram274 box27031_1_gram275
private theorem box27031_1_gram273_checked : box27031_1_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram272_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram273_run box27031_1_gram273_left_eq box27031_1_gram273_right_eq box27031_1_gram274_checked box27031_1_gram275_checked

private def box27031_1_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram272_right.bind (run row27031Orientation.signs 8 0x907232a0a3409174a470a27071407320))).map Grid.toRows)
private def box27031_1_gram276_run0 : Option (Grid 12) := box27031_1_gram276_run0Rows.map Grid.ofRows
private theorem box27031_1_gram276_run0_eq : (box27031_1_gram272_right.bind (run row27031Orientation.signs 8 0x907232a0a3409174a470a27071407320)) = box27031_1_gram276_run0 := by decide +kernel

private theorem box27031_1_gram276_run : box27031_1_gram272_right.bind (run row27031Orientation.signs 8 0x907232a0a3409174a470a27071407320) = box27031_1_gram276_run0 :=
  box27031_1_gram276_run0_eq

private def box27031_1_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram276_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram276_left : Option (Grid 12) := box27031_1_gram276_leftRows.map Grid.ofRows
private theorem box27031_1_gram276_left_eq : splitChild? row27031Orientation.signs box27031_1_gram276_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram276_left := by decide +kernel

private def box27031_1_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram276_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram276_right : Option (Grid 12) := box27031_1_gram276_rightRows.map Grid.ofRows
private theorem box27031_1_gram276_right_eq : splitChild? row27031Orientation.signs box27031_1_gram276_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram276_right := by decide +kernel

private def box27031_1_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram276_left.bind (run row27031Orientation.signs 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140))).map Grid.toRows)
private def box27031_1_gram277_run0 : Option (Grid 12) := box27031_1_gram277_run0Rows.map Grid.ofRows
private theorem box27031_1_gram277_run0_eq : (box27031_1_gram276_left.bind (run row27031Orientation.signs 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140)) = box27031_1_gram277_run0 := by decide +kernel

private theorem box27031_1_gram277_run : box27031_1_gram276_left.bind (run row27031Orientation.signs 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140) = box27031_1_gram277_run0 :=
  box27031_1_gram277_run0_eq

def box27031_1_gram277 : Tree 12 := .close 14 0x904393729072934192a032a0a34090a4a97491749071a47073407140
private theorem box27031_1_gram277_checked : box27031_1_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram276_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram277_run (by decide +kernel)

private def box27031_1_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram276_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917490717340))).map Grid.toRows)
private def box27031_1_gram278_run0 : Option (Grid 12) := box27031_1_gram278_run0Rows.map Grid.ofRows
private theorem box27031_1_gram278_run0_eq : (box27031_1_gram276_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917490717340)) = box27031_1_gram278_run0 := by decide +kernel

private theorem box27031_1_gram278_run : box27031_1_gram276_right.bind (run row27031Orientation.signs 11 0x904393729072934192a092a790a4a974917490717340) = box27031_1_gram278_run0 :=
  box27031_1_gram278_run0_eq

def box27031_1_gram278 : Tree 12 := .close 11 0x904393729072934192a092a790a4a974917490717340
private theorem box27031_1_gram278_checked : box27031_1_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram276_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram278_run (by decide +kernel)

def box27031_1_gram276 : Tree 12 := .split 8 0x907232a0a3409174a470a27071407320 4 7 (-180796002362037) box27031_1_gram277 box27031_1_gram278
private theorem box27031_1_gram276_checked : box27031_1_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram272_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram276_run box27031_1_gram276_left_eq box27031_1_gram276_right_eq box27031_1_gram277_checked box27031_1_gram278_checked

def box27031_1_gram272 : Tree 12 := .split 1 0xa430 0 7 (133334497181351) box27031_1_gram273 box27031_1_gram276
private theorem box27031_1_gram272_checked : box27031_1_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram266_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram272_run box27031_1_gram272_left_eq box27031_1_gram272_right_eq box27031_1_gram273_checked box27031_1_gram276_checked

def box27031_1_gram266 : Tree 12 := .split 2 0xa4977194 0 10 (-37264309016809) box27031_1_gram267 box27031_1_gram272
private theorem box27031_1_gram266_checked : box27031_1_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram265_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram266_run box27031_1_gram266_left_eq box27031_1_gram266_right_eq box27031_1_gram267_checked box27031_1_gram272_checked

private theorem box27031_1_gram279_run : box27031_1_gram265_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram265_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram265_right

private def box27031_1_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram265_right 0 0 0 10 (-37264309016809) false).map Grid.toRows)
private def box27031_1_gram279_left : Option (Grid 12) := box27031_1_gram279_leftRows.map Grid.ofRows
private theorem box27031_1_gram279_left_eq : splitChild? row27031Orientation.signs box27031_1_gram265_right 0 0 0 10 (-37264309016809) false = box27031_1_gram279_left := by decide +kernel

private def box27031_1_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram265_right 0 0 0 10 (-37264309016809) true).map Grid.toRows)
private def box27031_1_gram279_right : Option (Grid 12) := box27031_1_gram279_rightRows.map Grid.ofRows
private theorem box27031_1_gram279_right_eq : splitChild? row27031Orientation.signs box27031_1_gram265_right 0 0 0 10 (-37264309016809) true = box27031_1_gram279_right := by decide +kernel

private def box27031_1_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram279_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram280_run0 : Option (Grid 12) := box27031_1_gram280_run0Rows.map Grid.ofRows
private theorem box27031_1_gram280_run0_eq : (box27031_1_gram279_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram280_run0 := by decide +kernel

private theorem box27031_1_gram280_run : box27031_1_gram279_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram280_run0 :=
  box27031_1_gram280_run0_eq

private def box27031_1_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram280_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram280_left : Option (Grid 12) := box27031_1_gram280_leftRows.map Grid.ofRows
private theorem box27031_1_gram280_left_eq : splitChild? row27031Orientation.signs box27031_1_gram280_run0 0 0 0 7 (133334497181351) false = box27031_1_gram280_left := by decide +kernel

private def box27031_1_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram280_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram280_right : Option (Grid 12) := box27031_1_gram280_rightRows.map Grid.ofRows
private theorem box27031_1_gram280_right_eq : splitChild? row27031Orientation.signs box27031_1_gram280_run0 0 0 0 7 (133334497181351) true = box27031_1_gram280_right := by decide +kernel

private def box27031_1_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram280_left.bind (run row27031Orientation.signs 18 0x927492a1a97174a0a940a14071402140713090a7a4979174a94242a0a470a27073407130))).map Grid.toRows)
private def box27031_1_gram281_run0 : Option (Grid 12) := box27031_1_gram281_run0Rows.map Grid.ofRows
private theorem box27031_1_gram281_run0_eq : (box27031_1_gram280_left.bind (run row27031Orientation.signs 18 0x927492a1a97174a0a940a14071402140713090a7a4979174a94242a0a470a27073407130)) = box27031_1_gram281_run0 := by decide +kernel

private theorem box27031_1_gram281_run : box27031_1_gram280_left.bind (run row27031Orientation.signs 18 0x927492a1a97174a0a940a14071402140713090a7a4979174a94242a0a470a27073407130) = box27031_1_gram281_run0 :=
  box27031_1_gram281_run0_eq

def box27031_1_gram281 : Tree 12 := .close 18 0x927492a1a97174a0a940a14071402140713090a7a4979174a94242a0a470a27073407130
private theorem box27031_1_gram281_checked : box27031_1_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram280_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram281_run (by decide +kernel)

private def box27031_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram280_right.bind (run row27031Orientation.signs 15 0x429792a1a971917442a0a470a430a13071302130a370a270327073407320))).map Grid.toRows)
private def box27031_1_gram282_run0 : Option (Grid 12) := box27031_1_gram282_run0Rows.map Grid.ofRows
private theorem box27031_1_gram282_run0_eq : (box27031_1_gram280_right.bind (run row27031Orientation.signs 15 0x429792a1a971917442a0a470a430a13071302130a370a270327073407320)) = box27031_1_gram282_run0 := by decide +kernel

private theorem box27031_1_gram282_run : box27031_1_gram280_right.bind (run row27031Orientation.signs 15 0x429792a1a971917442a0a470a430a13071302130a370a270327073407320) = box27031_1_gram282_run0 :=
  box27031_1_gram282_run0_eq

def box27031_1_gram282 : Tree 12 := .close 15 0x429792a1a971917442a0a470a430a13071302130a370a270327073407320
private theorem box27031_1_gram282_checked : box27031_1_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram280_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram282_run (by decide +kernel)

def box27031_1_gram280 : Tree 12 := .split 1 0xa430 0 7 (133334497181351) box27031_1_gram281 box27031_1_gram282
private theorem box27031_1_gram280_checked : box27031_1_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram279_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram280_run box27031_1_gram280_left_eq box27031_1_gram280_right_eq box27031_1_gram281_checked box27031_1_gram282_checked

private def box27031_1_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram279_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram283_run0 : Option (Grid 12) := box27031_1_gram283_run0Rows.map Grid.ofRows
private theorem box27031_1_gram283_run0_eq : (box27031_1_gram279_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram283_run0 := by decide +kernel

private theorem box27031_1_gram283_run : box27031_1_gram279_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram283_run0 :=
  box27031_1_gram283_run0_eq

private def box27031_1_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram283_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram283_left : Option (Grid 12) := box27031_1_gram283_leftRows.map Grid.ofRows
private theorem box27031_1_gram283_left_eq : splitChild? row27031Orientation.signs box27031_1_gram283_run0 0 0 0 7 (133334497181351) false = box27031_1_gram283_left := by decide +kernel

private def box27031_1_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram283_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram283_right : Option (Grid 12) := box27031_1_gram283_rightRows.map Grid.ofRows
private theorem box27031_1_gram283_right_eq : splitChild? row27031Orientation.signs box27031_1_gram283_run0 0 0 0 7 (133334497181351) true = box27031_1_gram283_right := by decide +kernel

private def box27031_1_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram283_left.bind (run row27031Orientation.signs 9 0xa094a97490a7a497a974a94242a0a470a270))).map Grid.toRows)
private def box27031_1_gram284_run0 : Option (Grid 12) := box27031_1_gram284_run0Rows.map Grid.ofRows
private theorem box27031_1_gram284_run0_eq : (box27031_1_gram283_left.bind (run row27031Orientation.signs 9 0xa094a97490a7a497a974a94242a0a470a270)) = box27031_1_gram284_run0 := by decide +kernel

private theorem box27031_1_gram284_run : box27031_1_gram283_left.bind (run row27031Orientation.signs 9 0xa094a97490a7a497a974a94242a0a470a270) = box27031_1_gram284_run0 :=
  box27031_1_gram284_run0_eq

def box27031_1_gram284 : Tree 12 := .close 9 0xa094a97490a7a497a974a94242a0a470a270
private theorem box27031_1_gram284_checked : box27031_1_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram283_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram284_run (by decide +kernel)

private def box27031_1_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram283_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1309174a34071402140713042a0a470a27073407320))).map Grid.toRows)
private def box27031_1_gram285_run0 : Option (Grid 12) := box27031_1_gram285_run0Rows.map Grid.ofRows
private theorem box27031_1_gram285_run0_eq : (box27031_1_gram283_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1309174a34071402140713042a0a470a27073407320)) = box27031_1_gram285_run0 := by decide +kernel

private theorem box27031_1_gram285_run : box27031_1_gram283_right.bind (run row27031Orientation.signs 14 0x429792a1a971a1309174a34071402140713042a0a470a27073407320) = box27031_1_gram285_run0 :=
  box27031_1_gram285_run0_eq

def box27031_1_gram285 : Tree 12 := .close 14 0x429792a1a971a1309174a34071402140713042a0a470a27073407320
private theorem box27031_1_gram285_checked : box27031_1_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram283_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram285_run (by decide +kernel)

def box27031_1_gram283 : Tree 12 := .split 1 0xa430 0 7 (133334497181351) box27031_1_gram284 box27031_1_gram285
private theorem box27031_1_gram283_checked : box27031_1_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram279_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram283_run box27031_1_gram283_left_eq box27031_1_gram283_right_eq box27031_1_gram284_checked box27031_1_gram285_checked

def box27031_1_gram279 : Tree 12 := .split 0 0x0 0 10 (-37264309016809) box27031_1_gram280 box27031_1_gram283
private theorem box27031_1_gram279_checked : box27031_1_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram265_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram279_run box27031_1_gram279_left_eq box27031_1_gram279_right_eq box27031_1_gram280_checked box27031_1_gram283_checked

def box27031_1_gram265 : Tree 12 := .split 1 0x7340 4 7 (-157065249771695) box27031_1_gram266 box27031_1_gram279
private theorem box27031_1_gram265_checked : box27031_1_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram264_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram265_run box27031_1_gram265_left_eq box27031_1_gram265_right_eq box27031_1_gram266_checked box27031_1_gram279_checked

private def box27031_1_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram264_right.bind (run row27031Orientation.signs 2 0xa0727320))).map Grid.toRows)
private def box27031_1_gram286_run0 : Option (Grid 12) := box27031_1_gram286_run0Rows.map Grid.ofRows
private theorem box27031_1_gram286_run0_eq : (box27031_1_gram264_right.bind (run row27031Orientation.signs 2 0xa0727320)) = box27031_1_gram286_run0 := by decide +kernel

private theorem box27031_1_gram286_run : box27031_1_gram264_right.bind (run row27031Orientation.signs 2 0xa0727320) = box27031_1_gram286_run0 :=
  box27031_1_gram286_run0_eq

private def box27031_1_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram286_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram286_left : Option (Grid 12) := box27031_1_gram286_leftRows.map Grid.ofRows
private theorem box27031_1_gram286_left_eq : splitChild? row27031Orientation.signs box27031_1_gram286_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram286_left := by decide +kernel

private def box27031_1_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram286_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram286_right : Option (Grid 12) := box27031_1_gram286_rightRows.map Grid.ofRows
private theorem box27031_1_gram286_right_eq : splitChild? row27031Orientation.signs box27031_1_gram286_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram286_right := by decide +kernel

private def box27031_1_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram286_left.bind (run row27031Orientation.signs 16 0xa27370a232a0a340a273a072a4703270734070a2a273a3407194a47032707340))).map Grid.toRows)
private def box27031_1_gram287_run0 : Option (Grid 12) := box27031_1_gram287_run0Rows.map Grid.ofRows
private theorem box27031_1_gram287_run0_eq : (box27031_1_gram286_left.bind (run row27031Orientation.signs 16 0xa27370a232a0a340a273a072a4703270734070a2a273a3407194a47032707340)) = box27031_1_gram287_run0 := by decide +kernel

private theorem box27031_1_gram287_run : box27031_1_gram286_left.bind (run row27031Orientation.signs 16 0xa27370a232a0a340a273a072a4703270734070a2a273a3407194a47032707340) = box27031_1_gram287_run0 :=
  box27031_1_gram287_run0_eq

private def box27031_1_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram287_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram287_left : Option (Grid 12) := box27031_1_gram287_leftRows.map Grid.ofRows
private theorem box27031_1_gram287_left_eq : splitChild? row27031Orientation.signs box27031_1_gram287_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram287_left := by decide +kernel

private def box27031_1_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram287_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram287_right : Option (Grid 12) := box27031_1_gram287_rightRows.map Grid.ofRows
private theorem box27031_1_gram287_right_eq : splitChild? row27031Orientation.signs box27031_1_gram287_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram287_right := by decide +kernel

private def box27031_1_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram287_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_1_gram288_run0 : Option (Grid 12) := box27031_1_gram288_run0Rows.map Grid.ofRows
private theorem box27031_1_gram288_run0_eq : (box27031_1_gram287_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_1_gram288_run0 := by decide +kernel

private theorem box27031_1_gram288_run : box27031_1_gram287_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_1_gram288_run0 :=
  box27031_1_gram288_run0_eq

def box27031_1_gram288 : Tree 12 := .close 1 0x7043
private theorem box27031_1_gram288_checked : box27031_1_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram287_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram288_run (by decide +kernel)

private def box27031_1_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram287_right.bind (run row27031Orientation.signs 18 0x42104297219792a3a273a971934142a0a340a430a130213042979174a07232a0a4707140))).map Grid.toRows)
private def box27031_1_gram289_run0 : Option (Grid 12) := box27031_1_gram289_run0Rows.map Grid.ofRows
private theorem box27031_1_gram289_run0_eq : (box27031_1_gram287_right.bind (run row27031Orientation.signs 18 0x42104297219792a3a273a971934142a0a340a430a130213042979174a07232a0a4707140)) = box27031_1_gram289_run0 := by decide +kernel

private theorem box27031_1_gram289_run : box27031_1_gram287_right.bind (run row27031Orientation.signs 18 0x42104297219792a3a273a971934142a0a340a430a130213042979174a07232a0a4707140) = box27031_1_gram289_run0 :=
  box27031_1_gram289_run0_eq

def box27031_1_gram289 : Tree 12 := .close 18 0x42104297219792a3a273a971934142a0a340a430a130213042979174a07232a0a4707140
private theorem box27031_1_gram289_checked : box27031_1_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram287_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram289_run (by decide +kernel)

def box27031_1_gram287 : Tree 12 := .split 16 0xa27370a232a0a340a273a072a4703270734070a2a273a3407194a47032707340 4 7 (-180796002362037) box27031_1_gram288 box27031_1_gram289
private theorem box27031_1_gram287_checked : box27031_1_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram286_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram287_run box27031_1_gram287_left_eq box27031_1_gram287_right_eq box27031_1_gram288_checked box27031_1_gram289_checked

private theorem box27031_1_gram290_run : box27031_1_gram286_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram286_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram286_right

private def box27031_1_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram286_right 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram290_left : Option (Grid 12) := box27031_1_gram290_leftRows.map Grid.ofRows
private theorem box27031_1_gram290_left_eq : splitChild? row27031Orientation.signs box27031_1_gram286_right 0 0 0 7 (180796002362036) false = box27031_1_gram290_left := by decide +kernel

private def box27031_1_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram286_right 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram290_right : Option (Grid 12) := box27031_1_gram290_rightRows.map Grid.ofRows
private theorem box27031_1_gram290_right_eq : splitChild? row27031Orientation.signs box27031_1_gram286_right 0 0 0 7 (180796002362036) true = box27031_1_gram290_right := by decide +kernel

private def box27031_1_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram290_left.bind (run row27031Orientation.signs 6 0x42a0a2704230713032707340))).map Grid.toRows)
private def box27031_1_gram291_run0 : Option (Grid 12) := box27031_1_gram291_run0Rows.map Grid.ofRows
private theorem box27031_1_gram291_run0_eq : (box27031_1_gram290_left.bind (run row27031Orientation.signs 6 0x42a0a2704230713032707340)) = box27031_1_gram291_run0 := by decide +kernel

private theorem box27031_1_gram291_run : box27031_1_gram290_left.bind (run row27031Orientation.signs 6 0x42a0a2704230713032707340) = box27031_1_gram291_run0 :=
  box27031_1_gram291_run0_eq

private def box27031_1_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram291_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram291_left : Option (Grid 12) := box27031_1_gram291_leftRows.map Grid.ofRows
private theorem box27031_1_gram291_left_eq : splitChild? row27031Orientation.signs box27031_1_gram291_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram291_left := by decide +kernel

private def box27031_1_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram291_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram291_right : Option (Grid 12) := box27031_1_gram291_rightRows.map Grid.ofRows
private theorem box27031_1_gram291_right_eq : splitChild? row27031Orientation.signs box27031_1_gram291_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram291_right := by decide +kernel

private def box27031_1_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram291_left.bind (run row27031Orientation.signs 13 0x7240429792319174934171402130719491744270327073407140))).map Grid.toRows)
private def box27031_1_gram292_run0 : Option (Grid 12) := box27031_1_gram292_run0Rows.map Grid.ofRows
private theorem box27031_1_gram292_run0_eq : (box27031_1_gram291_left.bind (run row27031Orientation.signs 13 0x7240429792319174934171402130719491744270327073407140)) = box27031_1_gram292_run0 := by decide +kernel

private theorem box27031_1_gram292_run : box27031_1_gram291_left.bind (run row27031Orientation.signs 13 0x7240429792319174934171402130719491744270327073407140) = box27031_1_gram292_run0 :=
  box27031_1_gram292_run0_eq

def box27031_1_gram292 : Tree 12 := .close 13 0x7240429792319174934171402130719491744270327073407140
private theorem box27031_1_gram292_checked : box27031_1_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram291_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram292_run (by decide +kernel)

private def box27031_1_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram291_right.bind (run row27031Orientation.signs 8 0x42979231213093749174427032707340))).map Grid.toRows)
private def box27031_1_gram293_run0 : Option (Grid 12) := box27031_1_gram293_run0Rows.map Grid.ofRows
private theorem box27031_1_gram293_run0_eq : (box27031_1_gram291_right.bind (run row27031Orientation.signs 8 0x42979231213093749174427032707340)) = box27031_1_gram293_run0 := by decide +kernel

private theorem box27031_1_gram293_run : box27031_1_gram291_right.bind (run row27031Orientation.signs 8 0x42979231213093749174427032707340) = box27031_1_gram293_run0 :=
  box27031_1_gram293_run0_eq

def box27031_1_gram293 : Tree 12 := .close 8 0x42979231213093749174427032707340
private theorem box27031_1_gram293_checked : box27031_1_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram291_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram293_run (by decide +kernel)

def box27031_1_gram291 : Tree 12 := .split 6 0x42a0a2704230713032707340 4 7 (-133334497181353) box27031_1_gram292 box27031_1_gram293
private theorem box27031_1_gram291_checked : box27031_1_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram290_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram291_run box27031_1_gram291_left_eq box27031_1_gram291_right_eq box27031_1_gram292_checked box27031_1_gram293_checked

private def box27031_1_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram290_right.bind (run row27031Orientation.signs 26 0xa370a340a420429770a2a07292a1a971a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320))).map Grid.toRows)
private def box27031_1_gram294_run0 : Option (Grid 12) := box27031_1_gram294_run0Rows.map Grid.ofRows
private theorem box27031_1_gram294_run0_eq : (box27031_1_gram290_right.bind (run row27031Orientation.signs 26 0xa370a340a420429770a2a07292a1a971a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320)) = box27031_1_gram294_run0 := by decide +kernel

private theorem box27031_1_gram294_run : box27031_1_gram290_right.bind (run row27031Orientation.signs 26 0xa370a340a420429770a2a07292a1a971a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320) = box27031_1_gram294_run0 :=
  box27031_1_gram294_run0_eq

def box27031_1_gram294 : Tree 12 := .close 26 0xa370a340a420429770a2a07292a1a971a270a13071302130917470a2a072a2703270a3407340713070a2a072a470a27073407320
private theorem box27031_1_gram294_checked : box27031_1_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram290_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram294_run (by decide +kernel)

def box27031_1_gram290 : Tree 12 := .split 0 0x0 0 7 (180796002362036) box27031_1_gram291 box27031_1_gram294
private theorem box27031_1_gram290_checked : box27031_1_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram286_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram290_run box27031_1_gram290_left_eq box27031_1_gram290_right_eq box27031_1_gram291_checked box27031_1_gram294_checked

def box27031_1_gram286 : Tree 12 := .split 2 0xa0727320 4 7 (-157065249771695) box27031_1_gram287 box27031_1_gram290
private theorem box27031_1_gram286_checked : box27031_1_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram264_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram286_run box27031_1_gram286_left_eq box27031_1_gram286_right_eq box27031_1_gram287_checked box27031_1_gram290_checked

def box27031_1_gram264 : Tree 12 := .split 0 0x0 0 7 (157065249771694) box27031_1_gram265 box27031_1_gram286
private theorem box27031_1_gram264_checked : box27031_1_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram224_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram264_run box27031_1_gram264_left_eq box27031_1_gram264_right_eq box27031_1_gram265_checked box27031_1_gram286_checked

def box27031_1_gram224 : Tree 12 := .split 2 0xa4977194 0 10 (-61158944150462) box27031_1_gram225 box27031_1_gram264
theorem box27031_1_gram224_checked : box27031_1_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram223_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram224_run box27031_1_gram224_left_eq box27031_1_gram224_right_eq box27031_1_gram225_checked box27031_1_gram264_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
