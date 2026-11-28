module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram765_left.bind (run row17503Orientation.signs 7 0x9031938191a882a5a28591a484a1))).map Grid.toRows)
private def box17503_7_gram766_run0 : Option (Grid 11) := box17503_7_gram766_run0Rows.map Grid.ofRows
private theorem box17503_7_gram766_run0_eq : (box17503_7_gram765_left.bind (run row17503Orientation.signs 7 0x9031938191a882a5a28591a484a1)) = box17503_7_gram766_run0 := by decide +kernel

private theorem box17503_7_gram766_run : box17503_7_gram765_left.bind (run row17503Orientation.signs 7 0x9031938191a882a5a28591a484a1) = box17503_7_gram766_run0 :=
  box17503_7_gram766_run0_eq

private def box17503_7_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram766_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram766_left : Option (Grid 11) := box17503_7_gram766_leftRows.map Grid.ofRows
private theorem box17503_7_gram766_left_eq : splitChild? row17503Orientation.signs box17503_7_gram766_run0 0 0 1 8 (123978338667382) false = box17503_7_gram766_left := by decide +kernel

private def box17503_7_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram766_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram766_right : Option (Grid 11) := box17503_7_gram766_rightRows.map Grid.ofRows
private theorem box17503_7_gram766_right_eq : splitChild? row17503Orientation.signs box17503_7_gram766_run0 0 0 1 8 (123978338667382) true = box17503_7_gram766_right := by decide +kernel

private def box17503_7_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram766_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_7_gram767_run0 : Option (Grid 11) := box17503_7_gram767_run0Rows.map Grid.ofRows
private theorem box17503_7_gram767_run0_eq : (box17503_7_gram766_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_7_gram767_run0 := by decide +kernel

private theorem box17503_7_gram767_run : box17503_7_gram766_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_7_gram767_run0 :=
  box17503_7_gram767_run0_eq

private def box17503_7_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram767_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram767_left : Option (Grid 11) := box17503_7_gram767_leftRows.map Grid.ofRows
private theorem box17503_7_gram767_left_eq : splitChild? row17503Orientation.signs box17503_7_gram767_run0 0 0 1 10 (159642561373885) false = box17503_7_gram767_left := by decide +kernel

private def box17503_7_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram767_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram767_right : Option (Grid 11) := box17503_7_gram767_rightRows.map Grid.ofRows
private theorem box17503_7_gram767_right_eq : splitChild? row17503Orientation.signs box17503_7_gram767_run0 0 0 1 10 (159642561373885) true = box17503_7_gram767_right := by decide +kernel

private def box17503_7_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram767_left.bind (run row17503Orientation.signs 8 0x91a46194504354a1a981438153a851a891a451a4a981a381))).map Grid.toRows)
private def box17503_7_gram768_run0 : Option (Grid 11) := box17503_7_gram768_run0Rows.map Grid.ofRows
private theorem box17503_7_gram768_run0_eq : (box17503_7_gram767_left.bind (run row17503Orientation.signs 8 0x91a46194504354a1a981438153a851a891a451a4a981a381)) = box17503_7_gram768_run0 := by decide +kernel

private def box17503_7_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram768_run0.bind (run row17503Orientation.signs 4 0x91a46194504354a1))).map Grid.toRows)
private def box17503_7_gram768_run8 : Option (Grid 11) := box17503_7_gram768_run8Rows.map Grid.ofRows
private theorem box17503_7_gram768_run8_eq : (box17503_7_gram768_run0.bind (run row17503Orientation.signs 4 0x91a46194504354a1)) = box17503_7_gram768_run8 := by decide +kernel

private theorem box17503_7_gram768_run : box17503_7_gram767_left.bind (run row17503Orientation.signs 12 0x91a46194504354a1a981438153a851a891a451a4a981a381) = box17503_7_gram768_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a46194504354a1a981438153a851a891a451a4a981a381 box17503_7_gram768_run0_eq (box17503_7_gram768_run8_eq)

private def box17503_7_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram768_run8 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram768_left : Option (Grid 11) := box17503_7_gram768_leftRows.map Grid.ofRows
private theorem box17503_7_gram768_left_eq : splitChild? row17503Orientation.signs box17503_7_gram768_run8 0 0 8 10 (-134299832650934) false = box17503_7_gram768_left := by decide +kernel

private def box17503_7_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram768_run8 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram768_right : Option (Grid 11) := box17503_7_gram768_rightRows.map Grid.ofRows
private theorem box17503_7_gram768_right_eq : splitChild? row17503Orientation.signs box17503_7_gram768_run8 0 0 8 10 (-134299832650934) true = box17503_7_gram768_right := by decide +kernel

private def box17503_7_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram768_left.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a882a5a28591a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_7_gram769_run0 : Option (Grid 11) := box17503_7_gram769_run0Rows.map Grid.ofRows
private theorem box17503_7_gram769_run0_eq : (box17503_7_gram768_left.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a882a5a28591a4718387a184a1a981a081)) = box17503_7_gram769_run0 := by decide +kernel

private def box17503_7_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_run0.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a8))).map Grid.toRows)
private def box17503_7_gram769_run8 : Option (Grid 11) := box17503_7_gram769_run8Rows.map Grid.ofRows
private theorem box17503_7_gram769_run8_eq : (box17503_7_gram769_run0.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a8)) = box17503_7_gram769_run8 := by decide +kernel

private def box17503_7_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_run8.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a9))).map Grid.toRows)
private def box17503_7_gram769_run16 : Option (Grid 11) := box17503_7_gram769_run16Rows.map Grid.ofRows
private theorem box17503_7_gram769_run16_eq : (box17503_7_gram769_run8.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a9)) = box17503_7_gram769_run16 := by decide +kernel

private def box17503_7_gram769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_run16.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a186716194))).map Grid.toRows)
private def box17503_7_gram769_run24 : Option (Grid 11) := box17503_7_gram769_run24Rows.map Grid.ofRows
private theorem box17503_7_gram769_run24_eq : (box17503_7_gram769_run16.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a186716194)) = box17503_7_gram769_run24 := by decide +kernel

private def box17503_7_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_run24.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a18671519861949543))).map Grid.toRows)
private def box17503_7_gram769_run32 : Option (Grid 11) := box17503_7_gram769_run32Rows.map Grid.ofRows
private theorem box17503_7_gram769_run32_eq : (box17503_7_gram769_run24.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a164805198954354a18671519861949543)) = box17503_7_gram769_run32 := by decide +kernel

private def box17503_7_gram769_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_run32.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a1))).map Grid.toRows)
private def box17503_7_gram769_run40 : Option (Grid 11) := box17503_7_gram769_run40Rows.map Grid.ofRows
private theorem box17503_7_gram769_run40_eq : (box17503_7_gram769_run32.bind (run row17503Orientation.signs 8 0x5198954354a1867151986194954354a1)) = box17503_7_gram769_run40 := by decide +kernel

private theorem box17503_7_gram769_run : box17503_7_gram768_left.bind (run row17503Orientation.signs 48 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a882a5a28591a4718387a184a1a981a081) = box17503_7_gram769_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a882a5a28591a4718387a184a1a981a081 box17503_7_gram769_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a8 box17503_7_gram769_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a9 box17503_7_gram769_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a186716194 box17503_7_gram769_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x5198954354a1867151986194954354a164805198954354a18671519861949543 box17503_7_gram769_run32_eq (box17503_7_gram769_run40_eq)))))

private def box17503_7_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram769_run40 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram769_left : Option (Grid 11) := box17503_7_gram769_leftRows.map Grid.ofRows
private theorem box17503_7_gram769_left_eq : splitChild? row17503Orientation.signs box17503_7_gram769_run40 0 0 1 8 (111698619368893) false = box17503_7_gram769_left := by decide +kernel

private def box17503_7_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram769_run40 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram769_right : Option (Grid 11) := box17503_7_gram769_rightRows.map Grid.ofRows
private theorem box17503_7_gram769_right_eq : splitChild? row17503Orientation.signs box17503_7_gram769_run40 0 0 1 8 (111698619368893) true = box17503_7_gram769_right := by decide +kernel

private def box17503_7_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_left.bind (run row17503Orientation.signs 8 0x928082404296905292a190814081a251425180312180))).map Grid.toRows)
private def box17503_7_gram770_run0 : Option (Grid 11) := box17503_7_gram770_run0Rows.map Grid.ofRows
private theorem box17503_7_gram770_run0_eq : (box17503_7_gram769_left.bind (run row17503Orientation.signs 8 0x928082404296905292a190814081a251425180312180)) = box17503_7_gram770_run0 := by decide +kernel

private def box17503_7_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram770_run0.bind (run row17503Orientation.signs 3 0x928082404296))).map Grid.toRows)
private def box17503_7_gram770_run8 : Option (Grid 11) := box17503_7_gram770_run8Rows.map Grid.ofRows
private theorem box17503_7_gram770_run8_eq : (box17503_7_gram770_run0.bind (run row17503Orientation.signs 3 0x928082404296)) = box17503_7_gram770_run8 := by decide +kernel

private theorem box17503_7_gram770_run : box17503_7_gram769_left.bind (run row17503Orientation.signs 11 0x928082404296905292a190814081a251425180312180) = box17503_7_gram770_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x928082404296905292a190814081a251425180312180 box17503_7_gram770_run0_eq (box17503_7_gram770_run8_eq)

def box17503_7_gram770 : Tree 11 := .close 11 0x928082404296905292a190814081a251425180312180
private theorem box17503_7_gram770_checked : box17503_7_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram769_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram770_run (by decide +kernel)

private def box17503_7_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram769_right.bind (run row17503Orientation.signs 8 0xa2919281a251a941a2412180824091a851a85198429691a495a392a384a1a981a38193814081425180316480))).map Grid.toRows)
private def box17503_7_gram771_run0 : Option (Grid 11) := box17503_7_gram771_run0Rows.map Grid.ofRows
private theorem box17503_7_gram771_run0_eq : (box17503_7_gram769_right.bind (run row17503Orientation.signs 8 0xa2919281a251a941a2412180824091a851a85198429691a495a392a384a1a981a38193814081425180316480)) = box17503_7_gram771_run0 := by decide +kernel

private def box17503_7_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram771_run0.bind (run row17503Orientation.signs 8 0xa2919281a251a941a2412180824091a851a85198429691a495a392a3))).map Grid.toRows)
private def box17503_7_gram771_run8 : Option (Grid 11) := box17503_7_gram771_run8Rows.map Grid.ofRows
private theorem box17503_7_gram771_run8_eq : (box17503_7_gram771_run0.bind (run row17503Orientation.signs 8 0xa2919281a251a941a2412180824091a851a85198429691a495a392a3)) = box17503_7_gram771_run8 := by decide +kernel

private def box17503_7_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram771_run8.bind (run row17503Orientation.signs 6 0xa2919281a251a941a2412180))).map Grid.toRows)
private def box17503_7_gram771_run16 : Option (Grid 11) := box17503_7_gram771_run16Rows.map Grid.ofRows
private theorem box17503_7_gram771_run16_eq : (box17503_7_gram771_run8.bind (run row17503Orientation.signs 6 0xa2919281a251a941a2412180)) = box17503_7_gram771_run16 := by decide +kernel

private theorem box17503_7_gram771_run : box17503_7_gram769_right.bind (run row17503Orientation.signs 22 0xa2919281a251a941a2412180824091a851a85198429691a495a392a384a1a981a38193814081425180316480) = box17503_7_gram771_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa2919281a251a941a2412180824091a851a85198429691a495a392a384a1a981a38193814081425180316480 box17503_7_gram771_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa2919281a251a941a2412180824091a851a85198429691a495a392a3 box17503_7_gram771_run8_eq (box17503_7_gram771_run16_eq))

def box17503_7_gram771 : Tree 11 := .close 22 0xa2919281a251a941a2412180824091a851a85198429691a495a392a384a1a981a38193814081425180316480
private theorem box17503_7_gram771_checked : box17503_7_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram769_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram771_run (by decide +kernel)

def box17503_7_gram769 : Tree 11 := .split 48 0x5198954354a1867151986194954354a164805198954354a1867151986194954354a1648061205198954354a18671619464806052867150a8a09891a4619464a953a8938143819081a371a94191a851a882a5a28591a4718387a184a1a981a081 1 8 (111698619368893) box17503_7_gram770 box17503_7_gram771
private theorem box17503_7_gram769_checked : box17503_7_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram768_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram769_run box17503_7_gram769_left_eq box17503_7_gram769_right_eq box17503_7_gram770_checked box17503_7_gram771_checked

private theorem box17503_7_gram772_run : box17503_7_gram768_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram768_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram768_right

private def box17503_7_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram768_right 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram772_left : Option (Grid 11) := box17503_7_gram772_leftRows.map Grid.ofRows
private theorem box17503_7_gram772_left_eq : splitChild? row17503Orientation.signs box17503_7_gram768_right 0 0 1 8 (111698619368893) false = box17503_7_gram772_left := by decide +kernel

private def box17503_7_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram768_right 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram772_right : Option (Grid 11) := box17503_7_gram772_rightRows.map Grid.ofRows
private theorem box17503_7_gram772_right_eq : splitChild? row17503Orientation.signs box17503_7_gram768_right 0 0 1 8 (111698619368893) true = box17503_7_gram772_right := by decide +kernel

private def box17503_7_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram772_left.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180a25093a850a8a3819381a08190818031))).map Grid.toRows)
private def box17503_7_gram773_run0 : Option (Grid 11) := box17503_7_gram773_run0Rows.map Grid.ofRows
private theorem box17503_7_gram773_run0_eq : (box17503_7_gram772_left.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180a25093a850a8a3819381a08190818031)) = box17503_7_gram773_run0 := by decide +kernel

private def box17503_7_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram773_run0.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180))).map Grid.toRows)
private def box17503_7_gram773_run8 : Option (Grid 11) := box17503_7_gram773_run8Rows.map Grid.ofRows
private theorem box17503_7_gram773_run8_eq : (box17503_7_gram773_run0.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180)) = box17503_7_gram773_run8 := by decide +kernel

private def box17503_7_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram773_run8.bind (run row17503Orientation.signs 7 0xa92191802130a920321032a921a9))).map Grid.toRows)
private def box17503_7_gram773_run16 : Option (Grid 11) := box17503_7_gram773_run16Rows.map Grid.ofRows
private theorem box17503_7_gram773_run16_eq : (box17503_7_gram773_run8.bind (run row17503Orientation.signs 7 0xa92191802130a920321032a921a9)) = box17503_7_gram773_run16 := by decide +kernel

private theorem box17503_7_gram773_run : box17503_7_gram772_left.bind (run row17503Orientation.signs 23 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180a25093a850a8a3819381a08190818031) = box17503_7_gram773_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180a25093a850a8a3819381a08190818031 box17503_7_gram773_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180 box17503_7_gram773_run8_eq (box17503_7_gram773_run16_eq))

def box17503_7_gram773 : Tree 11 := .close 23 0xa92191802130a920321032a921a9a28590529281923182a0a98095802180a25093a850a8a3819381a08190818031
private theorem box17503_7_gram773_checked : box17503_7_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram772_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram773_run (by decide +kernel)

private def box17503_7_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram772_right.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_7_gram774_run0 : Option (Grid 11) := box17503_7_gram774_run0Rows.map Grid.ofRows
private theorem box17503_7_gram774_run0_eq : (box17503_7_gram772_right.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031)) = box17503_7_gram774_run0 := by decide +kernel

private def box17503_7_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram774_run0.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a1))).map Grid.toRows)
private def box17503_7_gram774_run8 : Option (Grid 11) := box17503_7_gram774_run8Rows.map Grid.ofRows
private theorem box17503_7_gram774_run8_eq : (box17503_7_gram774_run0.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a1)) = box17503_7_gram774_run8 := by decide +kernel

private def box17503_7_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram774_run8.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a8))).map Grid.toRows)
private def box17503_7_gram774_run16 : Option (Grid 11) := box17503_7_gram774_run16Rows.map Grid.ofRows
private theorem box17503_7_gram774_run16_eq : (box17503_7_gram774_run8.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a8)) = box17503_7_gram774_run16 := by decide +kernel

private def box17503_7_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram774_run16.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a44253954350436052))).map Grid.toRows)
private def box17503_7_gram774_run24 : Option (Grid 11) := box17503_7_gram774_run24Rows.map Grid.ofRows
private theorem box17503_7_gram774_run24_eq : (box17503_7_gram774_run16.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a44253954350436052)) = box17503_7_gram774_run24 := by decide +kernel

private def box17503_7_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram774_run24.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a25164804280))).map Grid.toRows)
private def box17503_7_gram774_run32 : Option (Grid 11) := box17503_7_gram774_run32Rows.map Grid.ofRows
private theorem box17503_7_gram774_run32_eq : (box17503_7_gram774_run24.bind (run row17503Orientation.signs 8 0x8052504254a1829192819180218082404296905292a1a25164804280)) = box17503_7_gram774_run32 := by decide +kernel

private def box17503_7_gram774_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram774_run32.bind (run row17503Orientation.signs 6 0x8052504254a1829192819180))).map Grid.toRows)
private def box17503_7_gram774_run40 : Option (Grid 11) := box17503_7_gram774_run40Rows.map Grid.ofRows
private theorem box17503_7_gram774_run40_eq : (box17503_7_gram774_run32.bind (run row17503Orientation.signs 6 0x8052504254a1829192819180)) = box17503_7_gram774_run40 := by decide +kernel

private theorem box17503_7_gram774_run : box17503_7_gram772_right.bind (run row17503Orientation.signs 46 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031) = box17503_7_gram774_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031 box17503_7_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a1 box17503_7_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a8 box17503_7_gram774_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a44253954350436052 box17503_7_gram774_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x8052504254a1829192819180218082404296905292a1a25164804280 box17503_7_gram774_run32_eq (box17503_7_gram774_run40_eq)))))

def box17503_7_gram774 : Tree 11 := .close 46 0x8052504254a1829192819180218082404296905292a1a2516480428021802150519891a4425395435043605254a14381408186714251215053a891a851a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031
private theorem box17503_7_gram774_checked : box17503_7_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram772_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram774_run (by decide +kernel)

def box17503_7_gram772 : Tree 11 := .split 0 0x0 1 8 (111698619368893) box17503_7_gram773 box17503_7_gram774
private theorem box17503_7_gram772_checked : box17503_7_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram768_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram772_run box17503_7_gram772_left_eq box17503_7_gram772_right_eq box17503_7_gram773_checked box17503_7_gram774_checked

def box17503_7_gram768 : Tree 11 := .split 12 0x91a46194504354a1a981438153a851a891a451a4a981a381 8 10 (-134299832650934) box17503_7_gram769 box17503_7_gram772
private theorem box17503_7_gram768_checked : box17503_7_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram767_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram768_run box17503_7_gram768_left_eq box17503_7_gram768_right_eq box17503_7_gram769_checked box17503_7_gram772_checked

private def box17503_7_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram767_right.bind (run row17503Orientation.signs 8 0x9081519891a495a354a3504354a193814381a94153a891a891a451a4718387a184a1a981a381a081a031))).map Grid.toRows)
private def box17503_7_gram775_run0 : Option (Grid 11) := box17503_7_gram775_run0Rows.map Grid.ofRows
private theorem box17503_7_gram775_run0_eq : (box17503_7_gram767_right.bind (run row17503Orientation.signs 8 0x9081519891a495a354a3504354a193814381a94153a891a891a451a4718387a184a1a981a381a081a031)) = box17503_7_gram775_run0 := by decide +kernel

private def box17503_7_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram775_run0.bind (run row17503Orientation.signs 8 0x9081519891a495a354a3504354a193814381a94153a891a891a4))).map Grid.toRows)
private def box17503_7_gram775_run8 : Option (Grid 11) := box17503_7_gram775_run8Rows.map Grid.ofRows
private theorem box17503_7_gram775_run8_eq : (box17503_7_gram775_run0.bind (run row17503Orientation.signs 8 0x9081519891a495a354a3504354a193814381a94153a891a891a4)) = box17503_7_gram775_run8 := by decide +kernel

private def box17503_7_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram775_run8.bind (run row17503Orientation.signs 5 0x9081519891a495a354a3))).map Grid.toRows)
private def box17503_7_gram775_run16 : Option (Grid 11) := box17503_7_gram775_run16Rows.map Grid.ofRows
private theorem box17503_7_gram775_run16_eq : (box17503_7_gram775_run8.bind (run row17503Orientation.signs 5 0x9081519891a495a354a3)) = box17503_7_gram775_run16 := by decide +kernel

private theorem box17503_7_gram775_run : box17503_7_gram767_right.bind (run row17503Orientation.signs 21 0x9081519891a495a354a3504354a193814381a94153a891a891a451a4718387a184a1a981a381a081a031) = box17503_7_gram775_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9081519891a495a354a3504354a193814381a94153a891a891a451a4718387a184a1a981a381a081a031 box17503_7_gram775_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9081519891a495a354a3504354a193814381a94153a891a891a4 box17503_7_gram775_run8_eq (box17503_7_gram775_run16_eq))

private def box17503_7_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram775_run16 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram775_left : Option (Grid 11) := box17503_7_gram775_leftRows.map Grid.ofRows
private theorem box17503_7_gram775_left_eq : splitChild? row17503Orientation.signs box17503_7_gram775_run16 0 0 8 10 (-134299832650934) false = box17503_7_gram775_left := by decide +kernel

private def box17503_7_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram775_run16 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram775_right : Option (Grid 11) := box17503_7_gram775_rightRows.map Grid.ofRows
private theorem box17503_7_gram775_right_eq : splitChild? row17503Orientation.signs box17503_7_gram775_run16 0 0 8 10 (-134299832650934) true = box17503_7_gram775_right := by decide +kernel

private def box17503_7_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram775_left.bind (run row17503Orientation.signs 8 0x93212130321032a921a991a4a2539381a251a9412180215053a891a851a850a8a09882a591a4a981a381a081))).map Grid.toRows)
private def box17503_7_gram776_run0 : Option (Grid 11) := box17503_7_gram776_run0Rows.map Grid.ofRows
private theorem box17503_7_gram776_run0_eq : (box17503_7_gram775_left.bind (run row17503Orientation.signs 8 0x93212130321032a921a991a4a2539381a251a9412180215053a891a851a850a8a09882a591a4a981a381a081)) = box17503_7_gram776_run0 := by decide +kernel

private def box17503_7_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram776_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a991a4a2539381a251a9412180215053a891a8))).map Grid.toRows)
private def box17503_7_gram776_run8 : Option (Grid 11) := box17503_7_gram776_run8Rows.map Grid.ofRows
private theorem box17503_7_gram776_run8_eq : (box17503_7_gram776_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a991a4a2539381a251a9412180215053a891a8)) = box17503_7_gram776_run8 := by decide +kernel

private def box17503_7_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram776_run8.bind (run row17503Orientation.signs 6 0x93212130321032a921a991a4))).map Grid.toRows)
private def box17503_7_gram776_run16 : Option (Grid 11) := box17503_7_gram776_run16Rows.map Grid.ofRows
private theorem box17503_7_gram776_run16_eq : (box17503_7_gram776_run8.bind (run row17503Orientation.signs 6 0x93212130321032a921a991a4)) = box17503_7_gram776_run16 := by decide +kernel

private theorem box17503_7_gram776_run : box17503_7_gram775_left.bind (run row17503Orientation.signs 22 0x93212130321032a921a991a4a2539381a251a9412180215053a891a851a850a8a09882a591a4a981a381a081) = box17503_7_gram776_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93212130321032a921a991a4a2539381a251a9412180215053a891a851a850a8a09882a591a4a981a381a081 box17503_7_gram776_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321032a921a991a4a2539381a251a9412180215053a891a8 box17503_7_gram776_run8_eq (box17503_7_gram776_run16_eq))

def box17503_7_gram776 : Tree 11 := .close 22 0x93212130321032a921a991a4a2539381a251a9412180215053a891a851a850a8a09882a591a4a981a381a081
private theorem box17503_7_gram776_checked : box17503_7_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram775_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram776_run (by decide +kernel)

private def box17503_7_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram775_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480867164a9619460524251a94151a850a8))).map Grid.toRows)
private def box17503_7_gram777_run0 : Option (Grid 11) := box17503_7_gram777_run0Rows.map Grid.ofRows
private theorem box17503_7_gram777_run0_eq : (box17503_7_gram775_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480867164a9619460524251a94151a850a8)) = box17503_7_gram777_run0 := by decide +kernel

private def box17503_7_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram777_run0.bind (run row17503Orientation.signs 6 0x867161946480867161946480))).map Grid.toRows)
private def box17503_7_gram777_run8 : Option (Grid 11) := box17503_7_gram777_run8Rows.map Grid.ofRows
private theorem box17503_7_gram777_run8_eq : (box17503_7_gram777_run0.bind (run row17503Orientation.signs 6 0x867161946480867161946480)) = box17503_7_gram777_run8 := by decide +kernel

private theorem box17503_7_gram777_run : box17503_7_gram775_right.bind (run row17503Orientation.signs 14 0x867161946480867161946480867164a9619460524251a94151a850a8) = box17503_7_gram777_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x867161946480867161946480867164a9619460524251a94151a850a8 box17503_7_gram777_run0_eq (box17503_7_gram777_run8_eq)

private def box17503_7_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram777_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram777_left : Option (Grid 11) := box17503_7_gram777_leftRows.map Grid.ofRows
private theorem box17503_7_gram777_left_eq : splitChild? row17503Orientation.signs box17503_7_gram777_run8 0 0 1 8 (111698619368893) false = box17503_7_gram777_left := by decide +kernel

private def box17503_7_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram777_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram777_right : Option (Grid 11) := box17503_7_gram777_rightRows.map Grid.ofRows
private theorem box17503_7_gram777_right_eq : splitChild? row17503Orientation.signs box17503_7_gram777_run8 0 0 1 8 (111698619368893) true = box17503_7_gram777_right := by decide +kernel

private def box17503_7_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram777_left.bind (run row17503Orientation.signs 8 0x9062605292a1a251218050a8519860849081408186718031))).map Grid.toRows)
private def box17503_7_gram778_run0 : Option (Grid 11) := box17503_7_gram778_run0Rows.map Grid.ofRows
private theorem box17503_7_gram778_run0_eq : (box17503_7_gram777_left.bind (run row17503Orientation.signs 8 0x9062605292a1a251218050a8519860849081408186718031)) = box17503_7_gram778_run0 := by decide +kernel

private def box17503_7_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram778_run0.bind (run row17503Orientation.signs 4 0x9062605292a1a251))).map Grid.toRows)
private def box17503_7_gram778_run8 : Option (Grid 11) := box17503_7_gram778_run8Rows.map Grid.ofRows
private theorem box17503_7_gram778_run8_eq : (box17503_7_gram778_run0.bind (run row17503Orientation.signs 4 0x9062605292a1a251)) = box17503_7_gram778_run8 := by decide +kernel

private theorem box17503_7_gram778_run : box17503_7_gram777_left.bind (run row17503Orientation.signs 12 0x9062605292a1a251218050a8519860849081408186718031) = box17503_7_gram778_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9062605292a1a251218050a8519860849081408186718031 box17503_7_gram778_run0_eq (box17503_7_gram778_run8_eq)

def box17503_7_gram778 : Tree 11 := .close 12 0x9062605292a1a251218050a8519860849081408186718031
private theorem box17503_7_gram778_checked : box17503_7_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram777_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram778_run (by decide +kernel)

private def box17503_7_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram777_right.bind (run row17503Orientation.signs 8 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491a981a3819381a0814081867180316480))).map Grid.toRows)
private def box17503_7_gram779_run0 : Option (Grid 11) := box17503_7_gram779_run0Rows.map Grid.ofRows
private theorem box17503_7_gram779_run0_eq : (box17503_7_gram777_right.bind (run row17503Orientation.signs 8 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491a981a3819381a0814081867180316480)) = box17503_7_gram779_run0 := by decide +kernel

private def box17503_7_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram779_run0.bind (run row17503Orientation.signs 8 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491))).map Grid.toRows)
private def box17503_7_gram779_run8 : Option (Grid 11) := box17503_7_gram779_run8Rows.map Grid.ofRows
private theorem box17503_7_gram779_run8_eq : (box17503_7_gram779_run0.bind (run row17503Orientation.signs 8 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491)) = box17503_7_gram779_run8 := by decide +kernel

private def box17503_7_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram779_run8.bind (run row17503Orientation.signs 8 0x7291978172617251218021508240612075a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram779_run16 : Option (Grid 11) := box17503_7_gram779_run16Rows.map Grid.ofRows
private theorem box17503_7_gram779_run16_eq : (box17503_7_gram779_run8.bind (run row17503Orientation.signs 8 0x7291978172617251218021508240612075a891a851a850a8)) = box17503_7_gram779_run16 := by decide +kernel

private def box17503_7_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram779_run16.bind (run row17503Orientation.signs 4 0x7291978172617251))).map Grid.toRows)
private def box17503_7_gram779_run24 : Option (Grid 11) := box17503_7_gram779_run24Rows.map Grid.ofRows
private theorem box17503_7_gram779_run24_eq : (box17503_7_gram779_run16.bind (run row17503Orientation.signs 4 0x7291978172617251)) = box17503_7_gram779_run24 := by decide +kernel

private theorem box17503_7_gram779_run : box17503_7_gram777_right.bind (run row17503Orientation.signs 28 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491a981a3819381a0814081867180316480) = box17503_7_gram779_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491a981a3819381a0814081867180316480 box17503_7_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491 box17503_7_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x7291978172617251218021508240612075a891a851a850a8 box17503_7_gram779_run16_eq (box17503_7_gram779_run24_eq)))

def box17503_7_gram779 : Tree 11 := .close 28 0x7291978172617251218021508240612075a891a851a850a8429691a4608492a3718387a184a18491a981a3819381a0814081867180316480
private theorem box17503_7_gram779_checked : box17503_7_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram777_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram779_run (by decide +kernel)

def box17503_7_gram777 : Tree 11 := .split 14 0x867161946480867161946480867164a9619460524251a94151a850a8 1 8 (111698619368893) box17503_7_gram778 box17503_7_gram779
private theorem box17503_7_gram777_checked : box17503_7_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram775_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram777_run box17503_7_gram777_left_eq box17503_7_gram777_right_eq box17503_7_gram778_checked box17503_7_gram779_checked

def box17503_7_gram775 : Tree 11 := .split 21 0x9081519891a495a354a3504354a193814381a94153a891a891a451a4718387a184a1a981a381a081a031 8 10 (-134299832650934) box17503_7_gram776 box17503_7_gram777
private theorem box17503_7_gram775_checked : box17503_7_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram767_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram775_run box17503_7_gram775_left_eq box17503_7_gram775_right_eq box17503_7_gram776_checked box17503_7_gram777_checked

def box17503_7_gram767 : Tree 11 := .split 2 0x40818031 1 10 (159642561373885) box17503_7_gram768 box17503_7_gram775
private theorem box17503_7_gram767_checked : box17503_7_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram766_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram767_run box17503_7_gram767_left_eq box17503_7_gram767_right_eq box17503_7_gram768_checked box17503_7_gram775_checked

private def box17503_7_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram766_right.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4718387a184a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram780_run0 : Option (Grid 11) := box17503_7_gram780_run0Rows.map Grid.ofRows
private theorem box17503_7_gram780_run0_eq : (box17503_7_gram766_right.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4718387a184a140a1a981a381a0818031)) = box17503_7_gram780_run0 := by decide +kernel

private def box17503_7_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram780_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4))).map Grid.toRows)
private def box17503_7_gram780_run8 : Option (Grid 11) := box17503_7_gram780_run8Rows.map Grid.ofRows
private theorem box17503_7_gram780_run8_eq : (box17503_7_gram780_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4)) = box17503_7_gram780_run8 := by decide +kernel

private def box17503_7_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram780_run8.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194438164a953a8519891a495a3))).map Grid.toRows)
private def box17503_7_gram780_run16 : Option (Grid 11) := box17503_7_gram780_run16Rows.map Grid.ofRows
private theorem box17503_7_gram780_run16_eq : (box17503_7_gram780_run8.bind (run row17503Orientation.signs 8 0x6194648086716194648086716194438164a953a8519891a495a3)) = box17503_7_gram780_run16 := by decide +kernel

private def box17503_7_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram780_run16.bind (run row17503Orientation.signs 5 0x61946480867161946480))).map Grid.toRows)
private def box17503_7_gram780_run24 : Option (Grid 11) := box17503_7_gram780_run24Rows.map Grid.ofRows
private theorem box17503_7_gram780_run24_eq : (box17503_7_gram780_run16.bind (run row17503Orientation.signs 5 0x61946480867161946480)) = box17503_7_gram780_run24 := by decide +kernel

private theorem box17503_7_gram780_run : box17503_7_gram766_right.bind (run row17503Orientation.signs 29 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4718387a184a140a1a981a381a0818031) = box17503_7_gram780_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4718387a184a140a1a981a381a0818031 box17503_7_gram780_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4 box17503_7_gram780_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x6194648086716194648086716194438164a953a8519891a495a3 box17503_7_gram780_run16_eq (box17503_7_gram780_run24_eq)))

private def box17503_7_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram780_run24 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram780_left : Option (Grid 11) := box17503_7_gram780_leftRows.map Grid.ofRows
private theorem box17503_7_gram780_left_eq : splitChild? row17503Orientation.signs box17503_7_gram780_run24 0 0 1 10 (159642561373885) false = box17503_7_gram780_left := by decide +kernel

private def box17503_7_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram780_run24 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram780_right : Option (Grid 11) := box17503_7_gram780_rightRows.map Grid.ofRows
private theorem box17503_7_gram780_right_eq : splitChild? row17503Orientation.signs box17503_7_gram780_run24 0 0 1 10 (159642561373885) true = box17503_7_gram780_right := by decide +kernel

private def box17503_7_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram780_left.bind (run row17503Orientation.signs 8 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3504375a184a154a140a18671a371a941))).map Grid.toRows)
private def box17503_7_gram781_run0 : Option (Grid 11) := box17503_7_gram781_run0Rows.map Grid.ofRows
private theorem box17503_7_gram781_run0_eq : (box17503_7_gram780_left.bind (run row17503Orientation.signs 8 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3504375a184a154a140a18671a371a941)) = box17503_7_gram781_run0 := by decide +kernel

private def box17503_7_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram781_run0.bind (run row17503Orientation.signs 8 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3))).map Grid.toRows)
private def box17503_7_gram781_run8 : Option (Grid 11) := box17503_7_gram781_run8Rows.map Grid.ofRows
private theorem box17503_7_gram781_run8_eq : (box17503_7_gram781_run0.bind (run row17503Orientation.signs 8 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3)) = box17503_7_gram781_run8 := by decide +kernel

private def box17503_7_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram781_run8.bind (run row17503Orientation.signs 8 0x605260816571869061306520509861949062605275a1908165716371))).map Grid.toRows)
private def box17503_7_gram781_run16 : Option (Grid 11) := box17503_7_gram781_run16Rows.map Grid.ofRows
private theorem box17503_7_gram781_run16_eq : (box17503_7_gram781_run8.bind (run row17503Orientation.signs 8 0x605260816571869061306520509861949062605275a1908165716371)) = box17503_7_gram781_run16 := by decide +kernel

private def box17503_7_gram781_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram781_run16.bind (run row17503Orientation.signs 6 0x605260816571869061306520))).map Grid.toRows)
private def box17503_7_gram781_run24 : Option (Grid 11) := box17503_7_gram781_run24Rows.map Grid.ofRows
private theorem box17503_7_gram781_run24_eq : (box17503_7_gram781_run16.bind (run row17503Orientation.signs 6 0x605260816571869061306520)) = box17503_7_gram781_run24 := by decide +kernel

private theorem box17503_7_gram781_run : box17503_7_gram780_left.bind (run row17503Orientation.signs 30 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3504375a184a154a140a18671a371a941) = box17503_7_gram781_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3504375a184a154a140a18671a371a941 box17503_7_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3 box17503_7_gram781_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x605260816571869061306520509861949062605275a1908165716371 box17503_7_gram781_run16_eq (box17503_7_gram781_run24_eq)))

def box17503_7_gram781 : Tree 11 := .close 30 0x605260816571869061306520509861949062605275a1908165716371648061a995a8519891a4608495a392a3504375a184a154a140a18671a371a941
private theorem box17503_7_gram781_checked : box17503_7_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram781_run (by decide +kernel)

private def box17503_7_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram780_right.bind (run row17503Orientation.signs 8 0x906260526571903161a993a891a8519891a46084508454a392a384a140a1a981a371))).map Grid.toRows)
private def box17503_7_gram782_run0 : Option (Grid 11) := box17503_7_gram782_run0Rows.map Grid.ofRows
private theorem box17503_7_gram782_run0_eq : (box17503_7_gram780_right.bind (run row17503Orientation.signs 8 0x906260526571903161a993a891a8519891a46084508454a392a384a140a1a981a371)) = box17503_7_gram782_run0 := by decide +kernel

private def box17503_7_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram782_run0.bind (run row17503Orientation.signs 8 0x906260526571903161a993a891a8519891a4))).map Grid.toRows)
private def box17503_7_gram782_run8 : Option (Grid 11) := box17503_7_gram782_run8Rows.map Grid.ofRows
private theorem box17503_7_gram782_run8_eq : (box17503_7_gram782_run0.bind (run row17503Orientation.signs 8 0x906260526571903161a993a891a8519891a4)) = box17503_7_gram782_run8 := by decide +kernel

private def box17503_7_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram782_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_7_gram782_run16 : Option (Grid 11) := box17503_7_gram782_run16Rows.map Grid.ofRows
private theorem box17503_7_gram782_run16_eq : (box17503_7_gram782_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_7_gram782_run16 := by decide +kernel

private theorem box17503_7_gram782_run : box17503_7_gram780_right.bind (run row17503Orientation.signs 17 0x906260526571903161a993a891a8519891a46084508454a392a384a140a1a981a371) = box17503_7_gram782_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x906260526571903161a993a891a8519891a46084508454a392a384a140a1a981a371 box17503_7_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x906260526571903161a993a891a8519891a4 box17503_7_gram782_run8_eq (box17503_7_gram782_run16_eq))

def box17503_7_gram782 : Tree 11 := .close 17 0x906260526571903161a993a891a8519891a46084508454a392a384a140a1a981a371
private theorem box17503_7_gram782_checked : box17503_7_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram782_run (by decide +kernel)

def box17503_7_gram780 : Tree 11 := .split 29 0x6194648086716194648086716194438164a953a8519891a495a384919381a371a94175a853a891a891a4718387a184a140a1a981a381a0818031 1 10 (159642561373885) box17503_7_gram781 box17503_7_gram782
private theorem box17503_7_gram780_checked : box17503_7_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram766_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram780_run box17503_7_gram780_left_eq box17503_7_gram780_right_eq box17503_7_gram781_checked box17503_7_gram782_checked

def box17503_7_gram766 : Tree 11 := .split 7 0x9031938191a882a5a28591a484a1 1 8 (123978338667382) box17503_7_gram767 box17503_7_gram780
theorem box17503_7_gram766_checked : box17503_7_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram765_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram766_run box17503_7_gram766_left_eq box17503_7_gram766_right_eq box17503_7_gram767_checked box17503_7_gram780_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
