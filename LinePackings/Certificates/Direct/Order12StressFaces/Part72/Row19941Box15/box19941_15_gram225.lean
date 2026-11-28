module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_15_gram225_run : box19941_15_gram224_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram224_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram224_left

private def box19941_15_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram224_left 0 0 3 11 (-80776313327735) false).map Grid.toRows)
private def box19941_15_gram225_left : Option (Grid 12) := box19941_15_gram225_leftRows.map Grid.ofRows
private theorem box19941_15_gram225_left_eq : splitChild? row19941Orientation.signs box19941_15_gram224_left 0 0 3 11 (-80776313327735) false = box19941_15_gram225_left := by decide +kernel

private def box19941_15_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram224_left 0 0 3 11 (-80776313327735) true).map Grid.toRows)
private def box19941_15_gram225_right : Option (Grid 12) := box19941_15_gram225_rightRows.map Grid.ofRows
private theorem box19941_15_gram225_right_eq : splitChild? row19941Orientation.signs box19941_15_gram224_left 0 0 3 11 (-80776313327735) true = box19941_15_gram225_right := by decide +kernel

private theorem box19941_15_gram226_run : box19941_15_gram225_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram225_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram225_left

private def box19941_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram225_left 0 0 4 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram226_left : Option (Grid 12) := box19941_15_gram226_leftRows.map Grid.ofRows
private theorem box19941_15_gram226_left_eq : splitChild? row19941Orientation.signs box19941_15_gram225_left 0 0 4 11 (67952274218334) false = box19941_15_gram226_left := by decide +kernel

private def box19941_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram225_left 0 0 4 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram226_right : Option (Grid 12) := box19941_15_gram226_rightRows.map Grid.ofRows
private theorem box19941_15_gram226_right_eq : splitChild? row19941Orientation.signs box19941_15_gram225_left 0 0 4 11 (67952274218334) true = box19941_15_gram226_right := by decide +kernel

private def box19941_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram226_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_15_gram227_run0 : Option (Grid 12) := box19941_15_gram227_run0Rows.map Grid.ofRows
private theorem box19941_15_gram227_run0_eq : (box19941_15_gram226_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_15_gram227_run0 := by decide +kernel

private theorem box19941_15_gram227_run : box19941_15_gram226_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_15_gram227_run0 :=
  box19941_15_gram227_run0_eq

private def box19941_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram227_run0 0 0 1 11 (148133067338860) false).map Grid.toRows)
private def box19941_15_gram227_left : Option (Grid 12) := box19941_15_gram227_leftRows.map Grid.ofRows
private theorem box19941_15_gram227_left_eq : splitChild? row19941Orientation.signs box19941_15_gram227_run0 0 0 1 11 (148133067338860) false = box19941_15_gram227_left := by decide +kernel

private def box19941_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram227_run0 0 0 1 11 (148133067338860) true).map Grid.toRows)
private def box19941_15_gram227_right : Option (Grid 12) := box19941_15_gram227_rightRows.map Grid.ofRows
private theorem box19941_15_gram227_right_eq : splitChild? row19941Orientation.signs box19941_15_gram227_run0 0 0 1 11 (148133067338860) true = box19941_15_gram227_right := by decide +kernel

private def box19941_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram227_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b143b1b251b051b731))).map Grid.toRows)
private def box19941_15_gram228_run0 : Option (Grid 12) := box19941_15_gram228_run0Rows.map Grid.ofRows
private theorem box19941_15_gram228_run0_eq : (box19941_15_gram227_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b143b1b251b051b731)) = box19941_15_gram228_run0 := by decide +kernel

private theorem box19941_15_gram228_run : box19941_15_gram227_left.bind (run row19941Orientation.signs 7 0xa341a2b5a5b143b1b251b051b731) = box19941_15_gram228_run0 :=
  box19941_15_gram228_run0_eq

private def box19941_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram228_run0 0 0 3 11 (-104218202493630) false).map Grid.toRows)
private def box19941_15_gram228_left : Option (Grid 12) := box19941_15_gram228_leftRows.map Grid.ofRows
private theorem box19941_15_gram228_left_eq : splitChild? row19941Orientation.signs box19941_15_gram228_run0 0 0 3 11 (-104218202493630) false = box19941_15_gram228_left := by decide +kernel

private def box19941_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram228_run0 0 0 3 11 (-104218202493630) true).map Grid.toRows)
private def box19941_15_gram228_right : Option (Grid 12) := box19941_15_gram228_rightRows.map Grid.ofRows
private theorem box19941_15_gram228_right_eq : splitChild? row19941Orientation.signs box19941_15_gram228_run0 0 0 3 11 (-104218202493630) true = box19941_15_gram228_right := by decide +kernel

private def box19941_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram228_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram229_run0 : Option (Grid 12) := box19941_15_gram229_run0Rows.map Grid.ofRows
private theorem box19941_15_gram229_run0_eq : (box19941_15_gram228_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram229_run0 := by decide +kernel

private theorem box19941_15_gram229_run : box19941_15_gram228_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram229_run0 :=
  box19941_15_gram229_run0_eq

def box19941_15_gram229 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram229_checked : box19941_15_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram228_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram229_run (by decide +kernel)

private def box19941_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram228_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253))).map Grid.toRows)
private def box19941_15_gram230_run0 : Option (Grid 12) := box19941_15_gram230_run0Rows.map Grid.ofRows
private theorem box19941_15_gram230_run0_eq : (box19941_15_gram228_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253)) = box19941_15_gram230_run0 := by decide +kernel

private theorem box19941_15_gram230_run : box19941_15_gram228_right.bind (run row19941Orientation.signs 4 0xa5b3a532a2b3b253) = box19941_15_gram230_run0 :=
  box19941_15_gram230_run0_eq

private def box19941_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram230_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram230_left : Option (Grid 12) := box19941_15_gram230_leftRows.map Grid.ofRows
private theorem box19941_15_gram230_left_eq : splitChild? row19941Orientation.signs box19941_15_gram230_run0 0 0 4 11 (44820424855727) false = box19941_15_gram230_left := by decide +kernel

private def box19941_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram230_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram230_right : Option (Grid 12) := box19941_15_gram230_rightRows.map Grid.ofRows
private theorem box19941_15_gram230_right_eq : splitChild? row19941Orientation.signs box19941_15_gram230_run0 0 0 4 11 (44820424855727) true = box19941_15_gram230_right := by decide +kernel

private def box19941_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram230_left.bind (run row19941Orientation.signs 2 0xa531a1b4))).map Grid.toRows)
private def box19941_15_gram231_run0 : Option (Grid 12) := box19941_15_gram231_run0Rows.map Grid.ofRows
private theorem box19941_15_gram231_run0_eq : (box19941_15_gram230_left.bind (run row19941Orientation.signs 2 0xa531a1b4)) = box19941_15_gram231_run0 := by decide +kernel

private theorem box19941_15_gram231_run : box19941_15_gram230_left.bind (run row19941Orientation.signs 2 0xa531a1b4) = box19941_15_gram231_run0 :=
  box19941_15_gram231_run0_eq

def box19941_15_gram231 : Tree 12 := .close 2 0xa531a1b4
private theorem box19941_15_gram231_checked : box19941_15_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram231_run (by decide +kernel)

private def box19941_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram230_right.bind (run row19941Orientation.signs 9 0x65326320605250b4b041403174ba43ba54b1))).map Grid.toRows)
private def box19941_15_gram232_run0 : Option (Grid 12) := box19941_15_gram232_run0Rows.map Grid.ofRows
private theorem box19941_15_gram232_run0_eq : (box19941_15_gram230_right.bind (run row19941Orientation.signs 9 0x65326320605250b4b041403174ba43ba54b1)) = box19941_15_gram232_run0 := by decide +kernel

private theorem box19941_15_gram232_run : box19941_15_gram230_right.bind (run row19941Orientation.signs 9 0x65326320605250b4b041403174ba43ba54b1) = box19941_15_gram232_run0 :=
  box19941_15_gram232_run0_eq

private def box19941_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram232_run0 0 0 1 11 (131174520141204) false).map Grid.toRows)
private def box19941_15_gram232_left : Option (Grid 12) := box19941_15_gram232_leftRows.map Grid.ofRows
private theorem box19941_15_gram232_left_eq : splitChild? row19941Orientation.signs box19941_15_gram232_run0 0 0 1 11 (131174520141204) false = box19941_15_gram232_left := by decide +kernel

private def box19941_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram232_run0 0 0 1 11 (131174520141204) true).map Grid.toRows)
private def box19941_15_gram232_right : Option (Grid 12) := box19941_15_gram232_rightRows.map Grid.ofRows
private theorem box19941_15_gram232_right_eq : splitChild? row19941Orientation.signs box19941_15_gram232_run0 0 0 1 11 (131174520141204) true = box19941_15_gram232_right := by decide +kernel

private def box19941_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram232_left.bind (run row19941Orientation.signs 32 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4b62060b4b62060b4b62060b46532b620632060b46052b6a750b4b754a6537453a2536532a3414031632075b474536052435175b4a1b450b454b140b1b051b731))).map Grid.toRows)
private def box19941_15_gram233_run0 : Option (Grid 12) := box19941_15_gram233_run0Rows.map Grid.ofRows
private theorem box19941_15_gram233_run0_eq : (box19941_15_gram232_left.bind (run row19941Orientation.signs 32 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4b62060b4b62060b4b62060b46532b620632060b46052b6a750b4b754a6537453a2536532a3414031632075b474536052435175b4a1b450b454b140b1b051b731)) = box19941_15_gram233_run0 := by decide +kernel

private def box19941_15_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram233_run0.bind (run row19941Orientation.signs 13 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4))).map Grid.toRows)
private def box19941_15_gram233_run32 : Option (Grid 12) := box19941_15_gram233_run32Rows.map Grid.ofRows
private theorem box19941_15_gram233_run32_eq : (box19941_15_gram233_run0.bind (run row19941Orientation.signs 13 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4)) = box19941_15_gram233_run32 := by decide +kernel

private theorem box19941_15_gram233_run : box19941_15_gram232_left.bind (run row19941Orientation.signs 45 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4b62060b4b62060b4b62060b46532b620632060b46052b6a750b4b754a6537453a2536532a3414031632075b474536052435175b4a1b450b454b140b1b051b731) = box19941_15_gram233_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4b62060b4b62060b4b62060b46532b620632060b46052b6a750b4b754a6537453a2536532a3414031632075b474536052435175b4a1b450b454b140b1b051b731 box19941_15_gram233_run0_eq (box19941_15_gram233_run32_eq)

def box19941_15_gram233 : Tree 12 := .close 45 0xa362a63263b0b63060b4b65464b0b62060b4b62060b4b62060b4b62060b4b62060b4b62060b46532b620632060b46052b6a750b4b754a6537453a2536532a3414031632075b474536052435175b4a1b450b454b140b1b051b731
private theorem box19941_15_gram233_checked : box19941_15_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram232_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram233_run (by decide +kernel)

private def box19941_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram232_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram234_run0 : Option (Grid 12) := box19941_15_gram234_run0Rows.map Grid.ofRows
private theorem box19941_15_gram234_run0_eq : (box19941_15_gram232_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram234_run0 := by decide +kernel

private theorem box19941_15_gram234_run : box19941_15_gram232_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram234_run0 :=
  box19941_15_gram234_run0_eq

def box19941_15_gram234 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram234_checked : box19941_15_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram232_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram234_run (by decide +kernel)

def box19941_15_gram232 : Tree 12 := .split 9 0x65326320605250b4b041403174ba43ba54b1 1 11 (131174520141204) box19941_15_gram233 box19941_15_gram234
private theorem box19941_15_gram232_checked : box19941_15_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram230_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram232_run box19941_15_gram232_left_eq box19941_15_gram232_right_eq box19941_15_gram233_checked box19941_15_gram234_checked

def box19941_15_gram230 : Tree 12 := .split 4 0xa5b3a532a2b3b253 4 11 (44820424855727) box19941_15_gram231 box19941_15_gram232
private theorem box19941_15_gram230_checked : box19941_15_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram228_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram230_run box19941_15_gram230_left_eq box19941_15_gram230_right_eq box19941_15_gram231_checked box19941_15_gram232_checked

def box19941_15_gram228 : Tree 12 := .split 7 0xa341a2b5a5b143b1b251b051b731 3 11 (-104218202493630) box19941_15_gram229 box19941_15_gram230
private theorem box19941_15_gram228_checked : box19941_15_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram227_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram228_run box19941_15_gram228_left_eq box19941_15_gram228_right_eq box19941_15_gram229_checked box19941_15_gram230_checked

private def box19941_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram227_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram235_run0 : Option (Grid 12) := box19941_15_gram235_run0Rows.map Grid.ofRows
private theorem box19941_15_gram235_run0_eq : (box19941_15_gram227_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram235_run0 := by decide +kernel

private theorem box19941_15_gram235_run : box19941_15_gram227_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram235_run0 :=
  box19941_15_gram235_run0_eq

def box19941_15_gram235 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram235_checked : box19941_15_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram227_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram235_run (by decide +kernel)

def box19941_15_gram227 : Tree 12 := .split 1 0xa1b4 1 11 (148133067338860) box19941_15_gram228 box19941_15_gram235
private theorem box19941_15_gram227_checked : box19941_15_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram226_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram227_run box19941_15_gram227_left_eq box19941_15_gram227_right_eq box19941_15_gram228_checked box19941_15_gram235_checked

private def box19941_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram226_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_15_gram236_run0 : Option (Grid 12) := box19941_15_gram236_run0Rows.map Grid.ofRows
private theorem box19941_15_gram236_run0_eq : (box19941_15_gram226_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_15_gram236_run0 := by decide +kernel

private theorem box19941_15_gram236_run : box19941_15_gram226_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_15_gram236_run0 :=
  box19941_15_gram236_run0_eq

private def box19941_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram236_run0 0 0 1 11 (146366938216047) false).map Grid.toRows)
private def box19941_15_gram236_left : Option (Grid 12) := box19941_15_gram236_leftRows.map Grid.ofRows
private theorem box19941_15_gram236_left_eq : splitChild? row19941Orientation.signs box19941_15_gram236_run0 0 0 1 11 (146366938216047) false = box19941_15_gram236_left := by decide +kernel

private def box19941_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram236_run0 0 0 1 11 (146366938216047) true).map Grid.toRows)
private def box19941_15_gram236_right : Option (Grid 12) := box19941_15_gram236_rightRows.map Grid.ofRows
private theorem box19941_15_gram236_right_eq : splitChild? row19941Orientation.signs box19941_15_gram236_run0 0 0 1 11 (146366938216047) true = box19941_15_gram236_right := by decide +kernel

private def box19941_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram236_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_15_gram237_run0 : Option (Grid 12) := box19941_15_gram237_run0Rows.map Grid.ofRows
private theorem box19941_15_gram237_run0_eq : (box19941_15_gram236_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731)) = box19941_15_gram237_run0 := by decide +kernel

private theorem box19941_15_gram237_run : box19941_15_gram236_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731) = box19941_15_gram237_run0 :=
  box19941_15_gram237_run0_eq

private def box19941_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram237_run0 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram237_left : Option (Grid 12) := box19941_15_gram237_leftRows.map Grid.ofRows
private theorem box19941_15_gram237_left_eq : splitChild? row19941Orientation.signs box19941_15_gram237_run0 0 0 4 11 (91084123580941) false = box19941_15_gram237_left := by decide +kernel

private def box19941_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram237_run0 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram237_right : Option (Grid 12) := box19941_15_gram237_rightRows.map Grid.ofRows
private theorem box19941_15_gram237_right_eq : splitChild? row19941Orientation.signs box19941_15_gram237_run0 0 0 4 11 (91084123580941) true = box19941_15_gram237_right := by decide +kernel

private def box19941_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram237_left.bind (run row19941Orientation.signs 1 0x70b4))).map Grid.toRows)
private def box19941_15_gram238_run0 : Option (Grid 12) := box19941_15_gram238_run0Rows.map Grid.ofRows
private theorem box19941_15_gram238_run0_eq : (box19941_15_gram237_left.bind (run row19941Orientation.signs 1 0x70b4)) = box19941_15_gram238_run0 := by decide +kernel

private theorem box19941_15_gram238_run : box19941_15_gram237_left.bind (run row19941Orientation.signs 1 0x70b4) = box19941_15_gram238_run0 :=
  box19941_15_gram238_run0_eq

private def box19941_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram238_run0 0 0 1 11 (130291455579797) false).map Grid.toRows)
private def box19941_15_gram238_left : Option (Grid 12) := box19941_15_gram238_leftRows.map Grid.ofRows
private theorem box19941_15_gram238_left_eq : splitChild? row19941Orientation.signs box19941_15_gram238_run0 0 0 1 11 (130291455579797) false = box19941_15_gram238_left := by decide +kernel

private def box19941_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram238_run0 0 0 1 11 (130291455579797) true).map Grid.toRows)
private def box19941_15_gram238_right : Option (Grid 12) := box19941_15_gram238_rightRows.map Grid.ofRows
private theorem box19941_15_gram238_right_eq : splitChild? row19941Orientation.signs box19941_15_gram238_run0 0 0 1 11 (130291455579797) true = box19941_15_gram238_right := by decide +kernel

private def box19941_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram238_left.bind (run row19941Orientation.signs 32 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073a653b2537253653274ba63756532637575b4b75465326571b341a3416320612074ba43ba75b4b754605250b1435174baa5b475b4a1b4b07354b1b051b341b731))).map Grid.toRows)
private def box19941_15_gram239_run0 : Option (Grid 12) := box19941_15_gram239_run0Rows.map Grid.ofRows
private theorem box19941_15_gram239_run0_eq : (box19941_15_gram238_left.bind (run row19941Orientation.signs 32 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073a653b2537253653274ba63756532637575b4b75465326571b341a3416320612074ba43ba75b4b754605250b1435174baa5b475b4a1b4b07354b1b051b341b731)) = box19941_15_gram239_run0 := by decide +kernel

private def box19941_15_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram239_run0.bind (run row19941Orientation.signs 32 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073))).map Grid.toRows)
private def box19941_15_gram239_run32 : Option (Grid 12) := box19941_15_gram239_run32Rows.map Grid.ofRows
private theorem box19941_15_gram239_run32_eq : (box19941_15_gram239_run0.bind (run row19941Orientation.signs 32 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073)) = box19941_15_gram239_run32 := by decide +kernel

private theorem box19941_15_gram239_run : box19941_15_gram238_left.bind (run row19941Orientation.signs 64 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073a653b2537253653274ba63756532637575b4b75465326571b341a3416320612074ba43ba75b4b754605250b1435174baa5b475b4a1b4b07354b1b051b341b731) = box19941_15_gram239_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073a653b2537253653274ba63756532637575b4b75465326571b341a3416320612074ba43ba75b4b754605250b1435174baa5b475b4a1b4b07354b1b051b341b731 box19941_15_gram239_run0_eq (box19941_15_gram239_run32_eq)

def box19941_15_gram239 : Tree 12 := .close 64 0xb1a6a1b561b5a67561a4a6b3a563b632a632653264b163b060b46052b632b6a76375a632653250b1a276637575b4a632653274baa276637575b4b754a2b3b073a653b2537253653274ba63756532637575b4b75465326571b341a3416320612074ba43ba75b4b754605250b1435174baa5b475b4a1b4b07354b1b051b341b731
private theorem box19941_15_gram239_checked : box19941_15_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram239_run (by decide +kernel)

private def box19941_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram238_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram240_run0 : Option (Grid 12) := box19941_15_gram240_run0Rows.map Grid.ofRows
private theorem box19941_15_gram240_run0_eq : (box19941_15_gram238_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram240_run0 := by decide +kernel

private theorem box19941_15_gram240_run : box19941_15_gram238_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram240_run0 :=
  box19941_15_gram240_run0_eq

def box19941_15_gram240 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram240_checked : box19941_15_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram240_run (by decide +kernel)

def box19941_15_gram238 : Tree 12 := .split 1 0x70b4 1 11 (130291455579797) box19941_15_gram239 box19941_15_gram240
private theorem box19941_15_gram238_checked : box19941_15_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram237_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram238_run box19941_15_gram238_left_eq box19941_15_gram238_right_eq box19941_15_gram239_checked box19941_15_gram240_checked

private def box19941_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram237_right.bind (run row19941Orientation.signs 32 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671b74164b074bab6a7a674b671b74164b074bab6a7a674b74164b074bab6a7a674b671b74174bab741403174ba43bab073b741b34174ba4351b74174ba70b454b1))).map Grid.toRows)
private def box19941_15_gram241_run0 : Option (Grid 12) := box19941_15_gram241_run0Rows.map Grid.ofRows
private theorem box19941_15_gram241_run0_eq : (box19941_15_gram237_right.bind (run row19941Orientation.signs 32 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671b74164b074bab6a7a674b671b74164b074bab6a7a674b74164b074bab6a7a674b671b74174bab741403174ba43bab073b741b34174ba4351b74174ba70b454b1)) = box19941_15_gram241_run0 := by decide +kernel

private def box19941_15_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram241_run0.bind (run row19941Orientation.signs 12 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671))).map Grid.toRows)
private def box19941_15_gram241_run32 : Option (Grid 12) := box19941_15_gram241_run32Rows.map Grid.ofRows
private theorem box19941_15_gram241_run32_eq : (box19941_15_gram241_run0.bind (run row19941Orientation.signs 12 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671)) = box19941_15_gram241_run32 := by decide +kernel

private theorem box19941_15_gram241_run : box19941_15_gram237_right.bind (run row19941Orientation.signs 44 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671b74164b074bab6a7a674b671b74164b074bab6a7a674b74164b074bab6a7a674b671b74174bab741403174ba43bab073b741b34174ba4351b74174ba70b454b1) = box19941_15_gram241_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671b74164b074bab6a7a674b671b74164b074bab6a7a674b74164b074bab6a7a674b671b74174bab741403174ba43bab073b741b34174ba4351b74174ba70b454b1 box19941_15_gram241_run0_eq (box19941_15_gram241_run32_eq)

private def box19941_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram241_run32 0 0 1 11 (130291455579797) false).map Grid.toRows)
private def box19941_15_gram241_left : Option (Grid 12) := box19941_15_gram241_leftRows.map Grid.ofRows
private theorem box19941_15_gram241_left_eq : splitChild? row19941Orientation.signs box19941_15_gram241_run32 0 0 1 11 (130291455579797) false = box19941_15_gram241_left := by decide +kernel

private def box19941_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram241_run32 0 0 1 11 (130291455579797) true).map Grid.toRows)
private def box19941_15_gram241_right : Option (Grid 12) := box19941_15_gram241_rightRows.map Grid.ofRows
private theorem box19941_15_gram241_right_eq : splitChild? row19941Orientation.signs box19941_15_gram241_run32 0 0 1 11 (130291455579797) true = box19941_15_gram241_right := by decide +kernel

private def box19941_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram241_left.bind (run row19941Orientation.signs 27 0x32b6637575b3b653b253536263526532b671b741612074ba71ba63b8b6a765a7a5b475b4a1b4a67465b2605264b154b150b1b671b741))).map Grid.toRows)
private def box19941_15_gram242_run0 : Option (Grid 12) := box19941_15_gram242_run0Rows.map Grid.ofRows
private theorem box19941_15_gram242_run0_eq : (box19941_15_gram241_left.bind (run row19941Orientation.signs 27 0x32b6637575b3b653b253536263526532b671b741612074ba71ba63b8b6a765a7a5b475b4a1b4a67465b2605264b154b150b1b671b741)) = box19941_15_gram242_run0 := by decide +kernel

private theorem box19941_15_gram242_run : box19941_15_gram241_left.bind (run row19941Orientation.signs 27 0x32b6637575b3b653b253536263526532b671b741612074ba71ba63b8b6a765a7a5b475b4a1b4a67465b2605264b154b150b1b671b741) = box19941_15_gram242_run0 :=
  box19941_15_gram242_run0_eq

def box19941_15_gram242 : Tree 12 := .close 27 0x32b6637575b3b653b253536263526532b671b741612074ba71ba63b8b6a765a7a5b475b4a1b4a67465b2605264b154b150b1b671b741
private theorem box19941_15_gram242_checked : box19941_15_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram242_run (by decide +kernel)

private def box19941_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram241_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram243_run0 : Option (Grid 12) := box19941_15_gram243_run0Rows.map Grid.ofRows
private theorem box19941_15_gram243_run0_eq : (box19941_15_gram241_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram243_run0 := by decide +kernel

private theorem box19941_15_gram243_run : box19941_15_gram241_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram243_run0 :=
  box19941_15_gram243_run0_eq

def box19941_15_gram243 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram243_checked : box19941_15_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram243_run (by decide +kernel)

def box19941_15_gram241 : Tree 12 := .split 44 0xb6a7a67464b074bab6a7a674b74164b074bab6a7a674b671b74164b074bab6a7a674b671b74164b074bab6a7a674b74164b074bab6a7a674b671b74174bab741403174ba43bab073b741b34174ba4351b74174ba70b454b1 1 11 (130291455579797) box19941_15_gram242 box19941_15_gram243
private theorem box19941_15_gram241_checked : box19941_15_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram237_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram241_run box19941_15_gram241_left_eq box19941_15_gram241_right_eq box19941_15_gram242_checked box19941_15_gram243_checked

def box19941_15_gram237 : Tree 12 := .split 6 0x74baa2b5a5b454b1b051b731 4 11 (91084123580941) box19941_15_gram238 box19941_15_gram241
private theorem box19941_15_gram237_checked : box19941_15_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram236_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram237_run box19941_15_gram237_left_eq box19941_15_gram237_right_eq box19941_15_gram238_checked box19941_15_gram241_checked

private def box19941_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram236_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram244_run0 : Option (Grid 12) := box19941_15_gram244_run0Rows.map Grid.ofRows
private theorem box19941_15_gram244_run0_eq : (box19941_15_gram236_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram244_run0 := by decide +kernel

private theorem box19941_15_gram244_run : box19941_15_gram236_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram244_run0 :=
  box19941_15_gram244_run0_eq

def box19941_15_gram244 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram244_checked : box19941_15_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram236_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram244_run (by decide +kernel)

def box19941_15_gram236 : Tree 12 := .split 2 0xb251b153 1 11 (146366938216047) box19941_15_gram237 box19941_15_gram244
private theorem box19941_15_gram236_checked : box19941_15_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram226_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram236_run box19941_15_gram236_left_eq box19941_15_gram236_right_eq box19941_15_gram237_checked box19941_15_gram244_checked

def box19941_15_gram226 : Tree 12 := .split 0 0x0 4 11 (67952274218334) box19941_15_gram227 box19941_15_gram236
private theorem box19941_15_gram226_checked : box19941_15_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram226_run box19941_15_gram226_left_eq box19941_15_gram226_right_eq box19941_15_gram227_checked box19941_15_gram236_checked

private def box19941_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram225_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_15_gram245_run0 : Option (Grid 12) := box19941_15_gram245_run0Rows.map Grid.ofRows
private theorem box19941_15_gram245_run0_eq : (box19941_15_gram225_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_15_gram245_run0 := by decide +kernel

private theorem box19941_15_gram245_run : box19941_15_gram225_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_15_gram245_run0 :=
  box19941_15_gram245_run0_eq

private def box19941_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram245_run0 0 0 1 11 (160479671668762) false).map Grid.toRows)
private def box19941_15_gram245_left : Option (Grid 12) := box19941_15_gram245_leftRows.map Grid.ofRows
private theorem box19941_15_gram245_left_eq : splitChild? row19941Orientation.signs box19941_15_gram245_run0 0 0 1 11 (160479671668762) false = box19941_15_gram245_left := by decide +kernel

private def box19941_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram245_run0 0 0 1 11 (160479671668762) true).map Grid.toRows)
private def box19941_15_gram245_right : Option (Grid 12) := box19941_15_gram245_rightRows.map Grid.ofRows
private theorem box19941_15_gram245_right_eq : splitChild? row19941Orientation.signs box19941_15_gram245_run0 0 0 1 11 (160479671668762) true = box19941_15_gram245_right := by decide +kernel

private def box19941_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram245_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_15_gram246_run0 : Option (Grid 12) := box19941_15_gram246_run0Rows.map Grid.ofRows
private theorem box19941_15_gram246_run0_eq : (box19941_15_gram245_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_15_gram246_run0 := by decide +kernel

private theorem box19941_15_gram246_run : box19941_15_gram245_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_15_gram246_run0 :=
  box19941_15_gram246_run0_eq

private def box19941_15_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram246_run0 0 0 4 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram246_left : Option (Grid 12) := box19941_15_gram246_leftRows.map Grid.ofRows
private theorem box19941_15_gram246_left_eq : splitChild? row19941Orientation.signs box19941_15_gram246_run0 0 0 4 11 (67952274218334) false = box19941_15_gram246_left := by decide +kernel

private def box19941_15_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram246_run0 0 0 4 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram246_right : Option (Grid 12) := box19941_15_gram246_rightRows.map Grid.ofRows
private theorem box19941_15_gram246_right_eq : splitChild? row19941Orientation.signs box19941_15_gram246_run0 0 0 4 11 (67952274218334) true = box19941_15_gram246_right := by decide +kernel

private def box19941_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram246_left.bind (run row19941Orientation.signs 26 0x306263526052504154ba65a7a6536532632075baa5b36052a341a5b450b4b754b35454b3a5b1b0417431403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_15_gram247_run0 : Option (Grid 12) := box19941_15_gram247_run0Rows.map Grid.ofRows
private theorem box19941_15_gram247_run0_eq : (box19941_15_gram246_left.bind (run row19941Orientation.signs 26 0x306263526052504154ba65a7a6536532632075baa5b36052a341a5b450b4b754b35454b3a5b1b0417431403143ba43b5a1b454b1)) = box19941_15_gram247_run0 := by decide +kernel

private theorem box19941_15_gram247_run : box19941_15_gram246_left.bind (run row19941Orientation.signs 26 0x306263526052504154ba65a7a6536532632075baa5b36052a341a5b450b4b754b35454b3a5b1b0417431403143ba43b5a1b454b1) = box19941_15_gram247_run0 :=
  box19941_15_gram247_run0_eq

def box19941_15_gram247 : Tree 12 := .close 26 0x306263526052504154ba65a7a6536532632075baa5b36052a341a5b450b4b754b35454b3a5b1b0417431403143ba43b5a1b454b1
private theorem box19941_15_gram247_checked : box19941_15_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram246_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram247_run (by decide +kernel)

private def box19941_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram246_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1))).map Grid.toRows)
private def box19941_15_gram248_run0 : Option (Grid 12) := box19941_15_gram248_run0Rows.map Grid.ofRows
private theorem box19941_15_gram248_run0_eq : (box19941_15_gram246_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1)) = box19941_15_gram248_run0 := by decide +kernel

private theorem box19941_15_gram248_run : box19941_15_gram246_right.bind (run row19941Orientation.signs 3 0xa5b4a1b454b1) = box19941_15_gram248_run0 :=
  box19941_15_gram248_run0_eq

private def box19941_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram248_run0 0 0 3 11 (-51232444410428) false).map Grid.toRows)
private def box19941_15_gram248_left : Option (Grid 12) := box19941_15_gram248_leftRows.map Grid.ofRows
private theorem box19941_15_gram248_left_eq : splitChild? row19941Orientation.signs box19941_15_gram248_run0 0 0 3 11 (-51232444410428) false = box19941_15_gram248_left := by decide +kernel

private def box19941_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram248_run0 0 0 3 11 (-51232444410428) true).map Grid.toRows)
private def box19941_15_gram248_right : Option (Grid 12) := box19941_15_gram248_rightRows.map Grid.ofRows
private theorem box19941_15_gram248_right_eq : splitChild? row19941Orientation.signs box19941_15_gram248_run0 0 0 3 11 (-51232444410428) true = box19941_15_gram248_right := by decide +kernel

private def box19941_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram248_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_15_gram249_run0 : Option (Grid 12) := box19941_15_gram249_run0Rows.map Grid.ofRows
private theorem box19941_15_gram249_run0_eq : (box19941_15_gram248_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_15_gram249_run0 := by decide +kernel

private theorem box19941_15_gram249_run : box19941_15_gram248_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_15_gram249_run0 :=
  box19941_15_gram249_run0_eq

private def box19941_15_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram249_run0 0 0 1 11 (137347822306155) false).map Grid.toRows)
private def box19941_15_gram249_left : Option (Grid 12) := box19941_15_gram249_leftRows.map Grid.ofRows
private theorem box19941_15_gram249_left_eq : splitChild? row19941Orientation.signs box19941_15_gram249_run0 0 0 1 11 (137347822306155) false = box19941_15_gram249_left := by decide +kernel

private def box19941_15_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram249_run0 0 0 1 11 (137347822306155) true).map Grid.toRows)
private def box19941_15_gram249_right : Option (Grid 12) := box19941_15_gram249_rightRows.map Grid.ofRows
private theorem box19941_15_gram249_right_eq : splitChild? row19941Orientation.signs box19941_15_gram249_run0 0 0 1 11 (137347822306155) true = box19941_15_gram249_right := by decide +kernel

private def box19941_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram249_left.bind (run row19941Orientation.signs 32 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a37570b4a5b3b253b7302130321021b5a37575b470b4a5b3b2532130321074ba21b5b253b7302130321070b4a35474ba21b5b7307081435181b087b354b1b051b721))).map Grid.toRows)
private def box19941_15_gram250_run0 : Option (Grid 12) := box19941_15_gram250_run0Rows.map Grid.ofRows
private theorem box19941_15_gram250_run0_eq : (box19941_15_gram249_left.bind (run row19941Orientation.signs 32 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a37570b4a5b3b253b7302130321021b5a37575b470b4a5b3b2532130321074ba21b5b253b7302130321070b4a35474ba21b5b7307081435181b087b354b1b051b721)) = box19941_15_gram250_run0 := by decide +kernel

private def box19941_15_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram250_run0.bind (run row19941Orientation.signs 14 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a375))).map Grid.toRows)
private def box19941_15_gram250_run32 : Option (Grid 12) := box19941_15_gram250_run32Rows.map Grid.ofRows
private theorem box19941_15_gram250_run32_eq : (box19941_15_gram250_run0.bind (run row19941Orientation.signs 14 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a375)) = box19941_15_gram250_run32 := by decide +kernel

private theorem box19941_15_gram250_run : box19941_15_gram249_left.bind (run row19941Orientation.signs 46 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a37570b4a5b3b253b7302130321021b5a37575b470b4a5b3b2532130321074ba21b5b253b7302130321070b4a35474ba21b5b7307081435181b087b354b1b051b721) = box19941_15_gram250_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a37570b4a5b3b253b7302130321021b5a37575b470b4a5b3b2532130321074ba21b5b253b7302130321070b4a35474ba21b5b7307081435181b087b354b1b051b721 box19941_15_gram250_run0_eq (box19941_15_gram250_run32_eq)

private def box19941_15_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram250_run32 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram250_left : Option (Grid 12) := box19941_15_gram250_leftRows.map Grid.ofRows
private theorem box19941_15_gram250_left_eq : splitChild? row19941Orientation.signs box19941_15_gram250_run32 0 0 4 11 (91084123580941) false = box19941_15_gram250_left := by decide +kernel

private def box19941_15_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram250_run32 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram250_right : Option (Grid 12) := box19941_15_gram250_rightRows.map Grid.ofRows
private theorem box19941_15_gram250_right_eq : splitChild? row19941Orientation.signs box19941_15_gram250_run32 0 0 4 11 (91084123580941) true = box19941_15_gram250_right := by decide +kernel

private def box19941_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram250_left.bind (run row19941Orientation.signs 10 0x21535362635265a775b4b754a653653254b16320))).map Grid.toRows)
private def box19941_15_gram251_run0 : Option (Grid 12) := box19941_15_gram251_run0Rows.map Grid.ofRows
private theorem box19941_15_gram251_run0_eq : (box19941_15_gram250_left.bind (run row19941Orientation.signs 10 0x21535362635265a775b4b754a653653254b16320)) = box19941_15_gram251_run0 := by decide +kernel

private theorem box19941_15_gram251_run : box19941_15_gram250_left.bind (run row19941Orientation.signs 10 0x21535362635265a775b4b754a653653254b16320) = box19941_15_gram251_run0 :=
  box19941_15_gram251_run0_eq

def box19941_15_gram251 : Tree 12 := .close 10 0x21535362635265a775b4b754a653653254b16320
private theorem box19941_15_gram251_checked : box19941_15_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram250_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram251_run (by decide +kernel)

private def box19941_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram250_right.bind (run row19941Orientation.signs 14 0x21535362635265a775b4a5b3a65374baa37575b4a5b3653254b16320))).map Grid.toRows)
private def box19941_15_gram252_run0 : Option (Grid 12) := box19941_15_gram252_run0Rows.map Grid.ofRows
private theorem box19941_15_gram252_run0_eq : (box19941_15_gram250_right.bind (run row19941Orientation.signs 14 0x21535362635265a775b4a5b3a65374baa37575b4a5b3653254b16320)) = box19941_15_gram252_run0 := by decide +kernel

private theorem box19941_15_gram252_run : box19941_15_gram250_right.bind (run row19941Orientation.signs 14 0x21535362635265a775b4a5b3a65374baa37575b4a5b3653254b16320) = box19941_15_gram252_run0 :=
  box19941_15_gram252_run0_eq

def box19941_15_gram252 : Tree 12 := .close 14 0x21535362635265a775b4a5b3a65374baa37575b4a5b3653254b16320
private theorem box19941_15_gram252_checked : box19941_15_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram250_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram252_run (by decide +kernel)

def box19941_15_gram250 : Tree 12 := .split 46 0xa375a5b374baa37575b4a5b360525021b7302130321074ba21b5a37570b4a5b3b253b7302130321021b5a37575b470b4a5b3b2532130321074ba21b5b253b7302130321070b4a35474ba21b5b7307081435181b087b354b1b051b721 4 11 (91084123580941) box19941_15_gram251 box19941_15_gram252
private theorem box19941_15_gram250_checked : box19941_15_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram249_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram250_run box19941_15_gram250_left_eq box19941_15_gram250_right_eq box19941_15_gram251_checked box19941_15_gram252_checked

private def box19941_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram249_right.bind (run row19941Orientation.signs 8 0x74bab0817081435154b1b051b73181b0))).map Grid.toRows)
private def box19941_15_gram253_run0 : Option (Grid 12) := box19941_15_gram253_run0Rows.map Grid.ofRows
private theorem box19941_15_gram253_run0_eq : (box19941_15_gram249_right.bind (run row19941Orientation.signs 8 0x74bab0817081435154b1b051b73181b0)) = box19941_15_gram253_run0 := by decide +kernel

private theorem box19941_15_gram253_run : box19941_15_gram249_right.bind (run row19941Orientation.signs 8 0x74bab0817081435154b1b051b73181b0) = box19941_15_gram253_run0 :=
  box19941_15_gram253_run0_eq

private def box19941_15_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram253_run0 0 0 4 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram253_left : Option (Grid 12) := box19941_15_gram253_leftRows.map Grid.ofRows
private theorem box19941_15_gram253_left_eq : splitChild? row19941Orientation.signs box19941_15_gram253_run0 0 0 4 11 (91084123580941) false = box19941_15_gram253_left := by decide +kernel

private def box19941_15_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram253_run0 0 0 4 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram253_right : Option (Grid 12) := box19941_15_gram253_rightRows.map Grid.ofRows
private theorem box19941_15_gram253_right_eq : splitChild? row19941Orientation.signs box19941_15_gram253_run0 0 0 4 11 (91084123580941) true = box19941_15_gram253_right := by decide +kernel

private def box19941_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram253_left.bind (run row19941Orientation.signs 18 0x30626352605265a775b4a6536532a351652074a575b450b4a5b3a341b041403143baa1b4))).map Grid.toRows)
private def box19941_15_gram254_run0 : Option (Grid 12) := box19941_15_gram254_run0Rows.map Grid.ofRows
private theorem box19941_15_gram254_run0_eq : (box19941_15_gram253_left.bind (run row19941Orientation.signs 18 0x30626352605265a775b4a6536532a351652074a575b450b4a5b3a341b041403143baa1b4)) = box19941_15_gram254_run0 := by decide +kernel

private theorem box19941_15_gram254_run : box19941_15_gram253_left.bind (run row19941Orientation.signs 18 0x30626352605265a775b4a6536532a351652074a575b450b4a5b3a341b041403143baa1b4) = box19941_15_gram254_run0 :=
  box19941_15_gram254_run0_eq

def box19941_15_gram254 : Tree 12 := .close 18 0x30626352605265a775b4a6536532a351652074a575b450b4a5b3a341b041403143baa1b4
private theorem box19941_15_gram254_checked : box19941_15_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram253_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram254_run (by decide +kernel)

private def box19941_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram253_right.bind (run row19941Orientation.signs 29 0x3062635260525041403165a775b4a5b3a6536532b341632074ba43baa37575b4a5b36052b34150414031b73074ba43ba70b4a35454b1b341b730))).map Grid.toRows)
private def box19941_15_gram255_run0 : Option (Grid 12) := box19941_15_gram255_run0Rows.map Grid.ofRows
private theorem box19941_15_gram255_run0_eq : (box19941_15_gram253_right.bind (run row19941Orientation.signs 29 0x3062635260525041403165a775b4a5b3a6536532b341632074ba43baa37575b4a5b36052b34150414031b73074ba43ba70b4a35454b1b341b730)) = box19941_15_gram255_run0 := by decide +kernel

private theorem box19941_15_gram255_run : box19941_15_gram253_right.bind (run row19941Orientation.signs 29 0x3062635260525041403165a775b4a5b3a6536532b341632074ba43baa37575b4a5b36052b34150414031b73074ba43ba70b4a35454b1b341b730) = box19941_15_gram255_run0 :=
  box19941_15_gram255_run0_eq

def box19941_15_gram255 : Tree 12 := .close 29 0x3062635260525041403165a775b4a5b3a6536532b341632074ba43baa37575b4a5b36052b34150414031b73074ba43ba70b4a35454b1b341b730
private theorem box19941_15_gram255_checked : box19941_15_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram253_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram255_run (by decide +kernel)

def box19941_15_gram253 : Tree 12 := .split 8 0x74bab0817081435154b1b051b73181b0 4 11 (91084123580941) box19941_15_gram254 box19941_15_gram255
private theorem box19941_15_gram253_checked : box19941_15_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram249_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram253_run box19941_15_gram253_left_eq box19941_15_gram253_right_eq box19941_15_gram254_checked box19941_15_gram255_checked

def box19941_15_gram249 : Tree 12 := .split 1 0xb253 1 11 (137347822306155) box19941_15_gram250 box19941_15_gram253
private theorem box19941_15_gram249_checked : box19941_15_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram249_run box19941_15_gram249_left_eq box19941_15_gram249_right_eq box19941_15_gram250_checked box19941_15_gram253_checked

private def box19941_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram248_right.bind (run row19941Orientation.signs 20 0x60a7a054a0737063a65363b260b2b652653260327081a05132b0a5b381b3b683b083b253a34143b0))).map Grid.toRows)
private def box19941_15_gram256_run0 : Option (Grid 12) := box19941_15_gram256_run0Rows.map Grid.ofRows
private theorem box19941_15_gram256_run0_eq : (box19941_15_gram248_right.bind (run row19941Orientation.signs 20 0x60a7a054a0737063a65363b260b2b652653260327081a05132b0a5b381b3b683b083b253a34143b0)) = box19941_15_gram256_run0 := by decide +kernel

private theorem box19941_15_gram256_run : box19941_15_gram248_right.bind (run row19941Orientation.signs 20 0x60a7a054a0737063a65363b260b2b652653260327081a05132b0a5b381b3b683b083b253a34143b0) = box19941_15_gram256_run0 :=
  box19941_15_gram256_run0_eq

def box19941_15_gram256 : Tree 12 := .close 20 0x60a7a054a0737063a65363b260b2b652653260327081a05132b0a5b381b3b683b083b253a34143b0
private theorem box19941_15_gram256_checked : box19941_15_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram256_run (by decide +kernel)

def box19941_15_gram248 : Tree 12 := .split 3 0xa5b4a1b454b1 3 11 (-51232444410428) box19941_15_gram249 box19941_15_gram256
private theorem box19941_15_gram248_checked : box19941_15_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram246_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram248_run box19941_15_gram248_left_eq box19941_15_gram248_right_eq box19941_15_gram249_checked box19941_15_gram256_checked

def box19941_15_gram246 : Tree 12 := .split 1 0xb051 4 11 (67952274218334) box19941_15_gram247 box19941_15_gram248
private theorem box19941_15_gram246_checked : box19941_15_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram246_run box19941_15_gram246_left_eq box19941_15_gram246_right_eq box19941_15_gram247_checked box19941_15_gram248_checked

private def box19941_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram245_right.bind (run row19941Orientation.signs 11 0x65326320605250b4b081708181b354b1b451b351b051))).map Grid.toRows)
private def box19941_15_gram257_run0 : Option (Grid 12) := box19941_15_gram257_run0Rows.map Grid.ofRows
private theorem box19941_15_gram257_run0_eq : (box19941_15_gram245_right.bind (run row19941Orientation.signs 11 0x65326320605250b4b081708181b354b1b451b351b051)) = box19941_15_gram257_run0 := by decide +kernel

private theorem box19941_15_gram257_run : box19941_15_gram245_right.bind (run row19941Orientation.signs 11 0x65326320605250b4b081708181b354b1b451b351b051) = box19941_15_gram257_run0 :=
  box19941_15_gram257_run0_eq

private def box19941_15_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram257_run0 0 0 4 11 (86934542415690) false).map Grid.toRows)
private def box19941_15_gram257_left : Option (Grid 12) := box19941_15_gram257_leftRows.map Grid.ofRows
private theorem box19941_15_gram257_left_eq : splitChild? row19941Orientation.signs box19941_15_gram257_run0 0 0 4 11 (86934542415690) false = box19941_15_gram257_left := by decide +kernel

private def box19941_15_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram257_run0 0 0 4 11 (86934542415690) true).map Grid.toRows)
private def box19941_15_gram257_right : Option (Grid 12) := box19941_15_gram257_rightRows.map Grid.ofRows
private theorem box19941_15_gram257_right_eq : splitChild? row19941Orientation.signs box19941_15_gram257_run0 0 0 4 11 (86934542415690) true = box19941_15_gram257_right := by decide +kernel

private def box19941_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram257_left.bind (run row19941Orientation.signs 7 0xa5b3b341a341a53143ba43b5a1b4))).map Grid.toRows)
private def box19941_15_gram258_run0 : Option (Grid 12) := box19941_15_gram258_run0Rows.map Grid.ofRows
private theorem box19941_15_gram258_run0_eq : (box19941_15_gram257_left.bind (run row19941Orientation.signs 7 0xa5b3b341a341a53143ba43b5a1b4)) = box19941_15_gram258_run0 := by decide +kernel

private theorem box19941_15_gram258_run : box19941_15_gram257_left.bind (run row19941Orientation.signs 7 0xa5b3b341a341a53143ba43b5a1b4) = box19941_15_gram258_run0 :=
  box19941_15_gram258_run0_eq

def box19941_15_gram258 : Tree 12 := .close 7 0xa5b3b341a341a53143ba43b5a1b4
private theorem box19941_15_gram258_checked : box19941_15_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram257_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram258_run (by decide +kernel)

private def box19941_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram257_right.bind (run row19941Orientation.signs 32 0xb630b620b6a563a5a67575b475a4b054a5b3b7a3b6a365a3b683a653b25360526532a351b3414031632074ba43ba43b550b4a5b36052b081b341a3414031b73043ba43b5a5b4a1b450b481b354b1b341))).map Grid.toRows)
private def box19941_15_gram259_run0 : Option (Grid 12) := box19941_15_gram259_run0Rows.map Grid.ofRows
private theorem box19941_15_gram259_run0_eq : (box19941_15_gram257_right.bind (run row19941Orientation.signs 32 0xb630b620b6a563a5a67575b475a4b054a5b3b7a3b6a365a3b683a653b25360526532a351b3414031632074ba43ba43b550b4a5b36052b081b341a3414031b73043ba43b5a5b4a1b450b481b354b1b341)) = box19941_15_gram259_run0 := by decide +kernel

private def box19941_15_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram259_run0.bind (run row19941Orientation.signs 8 0xb630b620b6a563a5a67575b475a4b054))).map Grid.toRows)
private def box19941_15_gram259_run32 : Option (Grid 12) := box19941_15_gram259_run32Rows.map Grid.ofRows
private theorem box19941_15_gram259_run32_eq : (box19941_15_gram259_run0.bind (run row19941Orientation.signs 8 0xb630b620b6a563a5a67575b475a4b054)) = box19941_15_gram259_run32 := by decide +kernel

private theorem box19941_15_gram259_run : box19941_15_gram257_right.bind (run row19941Orientation.signs 40 0xb630b620b6a563a5a67575b475a4b054a5b3b7a3b6a365a3b683a653b25360526532a351b3414031632074ba43ba43b550b4a5b36052b081b341a3414031b73043ba43b5a5b4a1b450b481b354b1b341) = box19941_15_gram259_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xb630b620b6a563a5a67575b475a4b054a5b3b7a3b6a365a3b683a653b25360526532a351b3414031632074ba43ba43b550b4a5b36052b081b341a3414031b73043ba43b5a5b4a1b450b481b354b1b341 box19941_15_gram259_run0_eq (box19941_15_gram259_run32_eq)

def box19941_15_gram259 : Tree 12 := .close 40 0xb630b620b6a563a5a67575b475a4b054a5b3b7a3b6a365a3b683a653b25360526532a351b3414031632074ba43ba43b550b4a5b36052b081b341a3414031b73043ba43b5a5b4a1b450b481b354b1b341
private theorem box19941_15_gram259_checked : box19941_15_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram259_run (by decide +kernel)

def box19941_15_gram257 : Tree 12 := .split 11 0x65326320605250b4b081708181b354b1b451b351b051 4 11 (86934542415690) box19941_15_gram258 box19941_15_gram259
private theorem box19941_15_gram257_checked : box19941_15_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram245_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram257_run box19941_15_gram257_left_eq box19941_15_gram257_right_eq box19941_15_gram258_checked box19941_15_gram259_checked

def box19941_15_gram245 : Tree 12 := .split 1 0xb083 1 11 (160479671668762) box19941_15_gram246 box19941_15_gram257
private theorem box19941_15_gram245_checked : box19941_15_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram225_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram245_run box19941_15_gram245_left_eq box19941_15_gram245_right_eq box19941_15_gram246_checked box19941_15_gram257_checked

def box19941_15_gram225 : Tree 12 := .split 0 0x0 3 11 (-80776313327735) box19941_15_gram226 box19941_15_gram245
theorem box19941_15_gram225_checked : box19941_15_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram225_run box19941_15_gram225_left_eq box19941_15_gram225_right_eq box19941_15_gram226_checked box19941_15_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
