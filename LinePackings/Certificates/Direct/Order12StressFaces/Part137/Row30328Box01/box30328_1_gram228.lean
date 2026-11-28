module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram196_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_1_gram228_run0 : Option (Grid 12) := box30328_1_gram228_run0Rows.map Grid.ofRows
private theorem box30328_1_gram228_run0_eq : (box30328_1_gram196_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_1_gram228_run0 := by decide +kernel

private theorem box30328_1_gram228_run : box30328_1_gram196_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_1_gram228_run0 :=
  box30328_1_gram228_run0_eq

private def box30328_1_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram228_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram228_left : Option (Grid 12) := box30328_1_gram228_leftRows.map Grid.ofRows
private theorem box30328_1_gram228_left_eq : splitChild? row30328Orientation.signs box30328_1_gram228_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram228_left := by decide +kernel

private def box30328_1_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram228_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram228_right : Option (Grid 12) := box30328_1_gram228_rightRows.map Grid.ofRows
private theorem box30328_1_gram228_right_eq : splitChild? row30328Orientation.signs box30328_1_gram228_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram228_right := by decide +kernel

private def box30328_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram228_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram229_run0 : Option (Grid 12) := box30328_1_gram229_run0Rows.map Grid.ofRows
private theorem box30328_1_gram229_run0_eq : (box30328_1_gram228_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram229_run0 := by decide +kernel

private theorem box30328_1_gram229_run : box30328_1_gram228_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram229_run0 :=
  box30328_1_gram229_run0_eq

def box30328_1_gram229 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram229_checked : box30328_1_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram229_run (by decide +kernel)

private def box30328_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram228_right.bind (run row30328Orientation.signs 3 0xb0a7ba75a073))).map Grid.toRows)
private def box30328_1_gram230_run0 : Option (Grid 12) := box30328_1_gram230_run0Rows.map Grid.ofRows
private theorem box30328_1_gram230_run0_eq : (box30328_1_gram228_right.bind (run row30328Orientation.signs 3 0xb0a7ba75a073)) = box30328_1_gram230_run0 := by decide +kernel

private theorem box30328_1_gram230_run : box30328_1_gram228_right.bind (run row30328Orientation.signs 3 0xb0a7ba75a073) = box30328_1_gram230_run0 :=
  box30328_1_gram230_run0_eq

private def box30328_1_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram230_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram230_left : Option (Grid 12) := box30328_1_gram230_leftRows.map Grid.ofRows
private theorem box30328_1_gram230_left_eq : splitChild? row30328Orientation.signs box30328_1_gram230_run0 0 0 0 5 (132902723294452) false = box30328_1_gram230_left := by decide +kernel

private def box30328_1_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram230_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram230_right : Option (Grid 12) := box30328_1_gram230_rightRows.map Grid.ofRows
private theorem box30328_1_gram230_right_eq : splitChild? row30328Orientation.signs box30328_1_gram230_run0 0 0 0 5 (132902723294452) true = box30328_1_gram230_right := by decide +kernel

private def box30328_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram230_left.bind (run row30328Orientation.signs 1 0xa0b5))).map Grid.toRows)
private def box30328_1_gram231_run0 : Option (Grid 12) := box30328_1_gram231_run0Rows.map Grid.ofRows
private theorem box30328_1_gram231_run0_eq : (box30328_1_gram230_left.bind (run row30328Orientation.signs 1 0xa0b5)) = box30328_1_gram231_run0 := by decide +kernel

private theorem box30328_1_gram231_run : box30328_1_gram230_left.bind (run row30328Orientation.signs 1 0xa0b5) = box30328_1_gram231_run0 :=
  box30328_1_gram231_run0_eq

private def box30328_1_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram231_run0 0 0 0 7 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram231_left : Option (Grid 12) := box30328_1_gram231_leftRows.map Grid.ofRows
private theorem box30328_1_gram231_left_eq : splitChild? row30328Orientation.signs box30328_1_gram231_run0 0 0 0 7 (180405787128448) false = box30328_1_gram231_left := by decide +kernel

private def box30328_1_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram231_run0 0 0 0 7 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram231_right : Option (Grid 12) := box30328_1_gram231_rightRows.map Grid.ofRows
private theorem box30328_1_gram231_right_eq : splitChild? row30328Orientation.signs box30328_1_gram231_run0 0 0 0 7 (180405787128448) true = box30328_1_gram231_right := by decide +kernel

private def box30328_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram231_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a032707250))).map Grid.toRows)
private def box30328_1_gram232_run0 : Option (Grid 12) := box30328_1_gram232_run0Rows.map Grid.ofRows
private theorem box30328_1_gram232_run0_eq : (box30328_1_gram231_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a032707250)) = box30328_1_gram232_run0 := by decide +kernel

private theorem box30328_1_gram232_run : box30328_1_gram231_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a032707250) = box30328_1_gram232_run0 :=
  box30328_1_gram232_run0_eq

def box30328_1_gram232 : Tree 12 := .close 8 0xa270723032a7a073a37272a032707250
private theorem box30328_1_gram232_checked : box30328_1_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram231_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram232_run (by decide +kernel)

private def box30328_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram231_right.bind (run row30328Orientation.signs 4 0xa273327072507230))).map Grid.toRows)
private def box30328_1_gram233_run0 : Option (Grid 12) := box30328_1_gram233_run0Rows.map Grid.ofRows
private theorem box30328_1_gram233_run0_eq : (box30328_1_gram231_right.bind (run row30328Orientation.signs 4 0xa273327072507230)) = box30328_1_gram233_run0 := by decide +kernel

private theorem box30328_1_gram233_run : box30328_1_gram231_right.bind (run row30328Orientation.signs 4 0xa273327072507230) = box30328_1_gram233_run0 :=
  box30328_1_gram233_run0_eq

def box30328_1_gram233 : Tree 12 := .close 4 0xa273327072507230
private theorem box30328_1_gram233_checked : box30328_1_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram231_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram233_run (by decide +kernel)

def box30328_1_gram231 : Tree 12 := .split 1 0xa0b5 0 7 (180405787128448) box30328_1_gram232 box30328_1_gram233
private theorem box30328_1_gram231_checked : box30328_1_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram230_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram231_run box30328_1_gram231_left_eq box30328_1_gram231_right_eq box30328_1_gram232_checked box30328_1_gram233_checked

private def box30328_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram230_right.bind (run row30328Orientation.signs 2 0xa0b5b0a5))).map Grid.toRows)
private def box30328_1_gram234_run0 : Option (Grid 12) := box30328_1_gram234_run0Rows.map Grid.ofRows
private theorem box30328_1_gram234_run0_eq : (box30328_1_gram230_right.bind (run row30328Orientation.signs 2 0xa0b5b0a5)) = box30328_1_gram234_run0 := by decide +kernel

private theorem box30328_1_gram234_run : box30328_1_gram230_right.bind (run row30328Orientation.signs 2 0xa0b5b0a5) = box30328_1_gram234_run0 :=
  box30328_1_gram234_run0_eq

private def box30328_1_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram234_run0 0 0 0 7 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram234_left : Option (Grid 12) := box30328_1_gram234_leftRows.map Grid.ofRows
private theorem box30328_1_gram234_left_eq : splitChild? row30328Orientation.signs box30328_1_gram234_run0 0 0 0 7 (180405787128448) false = box30328_1_gram234_left := by decide +kernel

private def box30328_1_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram234_run0 0 0 0 7 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram234_right : Option (Grid 12) := box30328_1_gram234_rightRows.map Grid.ofRows
private theorem box30328_1_gram234_right_eq : splitChild? row30328Orientation.signs box30328_1_gram234_run0 0 0 0 7 (180405787128448) true = box30328_1_gram234_right := by decide +kernel

private def box30328_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram234_left.bind (run row30328Orientation.signs 7 0xa230a32032a7a37272a032707250))).map Grid.toRows)
private def box30328_1_gram235_run0 : Option (Grid 12) := box30328_1_gram235_run0Rows.map Grid.ofRows
private theorem box30328_1_gram235_run0_eq : (box30328_1_gram234_left.bind (run row30328Orientation.signs 7 0xa230a32032a7a37272a032707250)) = box30328_1_gram235_run0 := by decide +kernel

private theorem box30328_1_gram235_run : box30328_1_gram234_left.bind (run row30328Orientation.signs 7 0xa230a32032a7a37272a032707250) = box30328_1_gram235_run0 :=
  box30328_1_gram235_run0_eq

def box30328_1_gram235 : Tree 12 := .close 7 0xa230a32032a7a37272a032707250
private theorem box30328_1_gram235_checked : box30328_1_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram234_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram235_run (by decide +kernel)

private def box30328_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram234_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram236_run0 : Option (Grid 12) := box30328_1_gram236_run0Rows.map Grid.ofRows
private theorem box30328_1_gram236_run0_eq : (box30328_1_gram234_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram236_run0 := by decide +kernel

private theorem box30328_1_gram236_run : box30328_1_gram234_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram236_run0 :=
  box30328_1_gram236_run0_eq

def box30328_1_gram236 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram236_checked : box30328_1_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram234_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram236_run (by decide +kernel)

def box30328_1_gram234 : Tree 12 := .split 2 0xa0b5b0a5 0 7 (180405787128448) box30328_1_gram235 box30328_1_gram236
private theorem box30328_1_gram234_checked : box30328_1_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram234_run box30328_1_gram234_left_eq box30328_1_gram234_right_eq box30328_1_gram235_checked box30328_1_gram236_checked

def box30328_1_gram230 : Tree 12 := .split 3 0xb0a7ba75a073 0 5 (132902723294452) box30328_1_gram231 box30328_1_gram234
private theorem box30328_1_gram230_checked : box30328_1_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram228_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram230_run box30328_1_gram230_left_eq box30328_1_gram230_right_eq box30328_1_gram231_checked box30328_1_gram234_checked

def box30328_1_gram228 : Tree 12 := .split 1 0x7230 5 7 (-157934932433951) box30328_1_gram229 box30328_1_gram230
theorem box30328_1_gram228_checked : box30328_1_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram228_run box30328_1_gram228_left_eq box30328_1_gram228_right_eq box30328_1_gram229_checked box30328_1_gram230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
