module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1055_left.bind (run row17503Orientation.signs 8 0x903153a891a49381a371a94191a882a5))).map Grid.toRows)
private def box17503_11_gram1056_run0 : Option (Grid 11) := box17503_11_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1056_run0_eq : (box17503_11_gram1055_left.bind (run row17503Orientation.signs 8 0x903153a891a49381a371a94191a882a5)) = box17503_11_gram1056_run0 := by decide +kernel

private theorem box17503_11_gram1056_run : box17503_11_gram1055_left.bind (run row17503Orientation.signs 8 0x903153a891a49381a371a94191a882a5) = box17503_11_gram1056_run0 :=
  box17503_11_gram1056_run0_eq

private def box17503_11_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1056_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1056_left : Option (Grid 11) := box17503_11_gram1056_leftRows.map Grid.ofRows
private theorem box17503_11_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1056_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1056_left := by decide +kernel

private def box17503_11_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1056_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1056_right : Option (Grid 11) := box17503_11_gram1056_rightRows.map Grid.ofRows
private theorem box17503_11_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1056_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1056_right := by decide +kernel

private def box17503_11_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1056_left.bind (run row17503Orientation.signs 8 0x504354a143814081519895a384a193818031))).map Grid.toRows)
private def box17503_11_gram1057_run0 : Option (Grid 11) := box17503_11_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1057_run0_eq : (box17503_11_gram1056_left.bind (run row17503Orientation.signs 8 0x504354a143814081519895a384a193818031)) = box17503_11_gram1057_run0 := by decide +kernel

private def box17503_11_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1057_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_11_gram1057_run8 : Option (Grid 11) := box17503_11_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1057_run8_eq : (box17503_11_gram1057_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_11_gram1057_run8 := by decide +kernel

private theorem box17503_11_gram1057_run : box17503_11_gram1056_left.bind (run row17503Orientation.signs 9 0x504354a143814081519895a384a193818031) = box17503_11_gram1057_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a143814081519895a384a193818031 box17503_11_gram1057_run0_eq (box17503_11_gram1057_run8_eq)

private def box17503_11_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1057_run8 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1057_left : Option (Grid 11) := box17503_11_gram1057_leftRows.map Grid.ofRows
private theorem box17503_11_gram1057_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1057_run8 0 0 1 10 (161947168607978) false = box17503_11_gram1057_left := by decide +kernel

private def box17503_11_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1057_run8 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1057_right : Option (Grid 11) := box17503_11_gram1057_rightRows.map Grid.ofRows
private theorem box17503_11_gram1057_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1057_run8 0 0 1 10 (161947168607978) true = box17503_11_gram1057_right := by decide +kernel

private def box17503_11_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1057_left.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a941))).map Grid.toRows)
private def box17503_11_gram1058_run0 : Option (Grid 11) := box17503_11_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1058_run0_eq : (box17503_11_gram1057_left.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a941)) = box17503_11_gram1058_run0 := by decide +kernel

private theorem box17503_11_gram1058_run : box17503_11_gram1057_left.bind (run row17503Orientation.signs 6 0xa37191a4718387a184a1a941) = box17503_11_gram1058_run0 :=
  box17503_11_gram1058_run0_eq

private def box17503_11_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1058_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram1058_left : Option (Grid 11) := box17503_11_gram1058_leftRows.map Grid.ofRows
private theorem box17503_11_gram1058_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1058_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram1058_left := by decide +kernel

private def box17503_11_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1058_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram1058_right : Option (Grid 11) := box17503_11_gram1058_rightRows.map Grid.ofRows
private theorem box17503_11_gram1058_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1058_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram1058_right := by decide +kernel

private def box17503_11_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1058_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a891a8a28591a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_11_gram1059_run0 : Option (Grid 11) := box17503_11_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1059_run0_eq : (box17503_11_gram1058_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a891a8a28591a4718387a184a1a981a081)) = box17503_11_gram1059_run0 := by decide +kernel

private def box17503_11_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1059_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a8))).map Grid.toRows)
private def box17503_11_gram1059_run8 : Option (Grid 11) := box17503_11_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1059_run8_eq : (box17503_11_gram1059_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a8)) = box17503_11_gram1059_run8 := by decide +kernel

private def box17503_11_gram1059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1059_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098))).map Grid.toRows)
private def box17503_11_gram1059_run16 : Option (Grid 11) := box17503_11_gram1059_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1059_run16_eq : (box17503_11_gram1059_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098)) = box17503_11_gram1059_run16 := by decide +kernel

private def box17503_11_gram1059_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1059_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a46052))).map Grid.toRows)
private def box17503_11_gram1059_run24 : Option (Grid 11) := box17503_11_gram1059_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1059_run24_eq : (box17503_11_gram1059_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418240429692a142516480519891a46052)) = box17503_11_gram1059_run24 := by decide +kernel

private def box17503_11_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1059_run24.bind (run row17503Orientation.signs 6 0x312032a921a9a2859381a941))).map Grid.toRows)
private def box17503_11_gram1059_run32 : Option (Grid 11) := box17503_11_gram1059_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1059_run32_eq : (box17503_11_gram1059_run24.bind (run row17503Orientation.signs 6 0x312032a921a9a2859381a941)) = box17503_11_gram1059_run32 := by decide +kernel

private theorem box17503_11_gram1059_run : box17503_11_gram1058_left.bind (run row17503Orientation.signs 38 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a891a8a28591a4718387a184a1a981a081) = box17503_11_gram1059_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a891a8a28591a4718387a184a1a981a081 box17503_11_gram1059_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a8 box17503_11_gram1059_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098 box17503_11_gram1059_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9a2859381a9418240429692a142516480519891a46052 box17503_11_gram1059_run24_eq (box17503_11_gram1059_run32_eq))))

def box17503_11_gram1059 : Tree 11 := .close 38 0x312032a921a9a2859381a9418240429692a142516480519891a4605254a140818671849095a850a85198a098619495a39081a371a94164a961a953a891a8a28591a4718387a184a1a981a081
private theorem box17503_11_gram1059_checked : box17503_11_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1058_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1059_run (by decide +kernel)

private def box17503_11_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1058_right.bind (run row17503Orientation.signs 2 0x619453a8))).map Grid.toRows)
private def box17503_11_gram1060_run0 : Option (Grid 11) := box17503_11_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1060_run0_eq : (box17503_11_gram1058_right.bind (run row17503Orientation.signs 2 0x619453a8)) = box17503_11_gram1060_run0 := by decide +kernel

private theorem box17503_11_gram1060_run : box17503_11_gram1058_right.bind (run row17503Orientation.signs 2 0x619453a8) = box17503_11_gram1060_run0 :=
  box17503_11_gram1060_run0_eq

private def box17503_11_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1060_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1060_left : Option (Grid 11) := box17503_11_gram1060_leftRows.map Grid.ofRows
private theorem box17503_11_gram1060_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1060_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1060_left := by decide +kernel

private def box17503_11_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1060_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1060_right : Option (Grid 11) := box17503_11_gram1060_rightRows.map Grid.ofRows
private theorem box17503_11_gram1060_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1060_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1060_right := by decide +kernel

private def box17503_11_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1060_left.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a354a3504384a1a3814381a08190818031))).map Grid.toRows)
private def box17503_11_gram1061_run0 : Option (Grid 11) := box17503_11_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1061_run0_eq : (box17503_11_gram1060_left.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a354a3504384a1a3814381a08190818031)) = box17503_11_gram1061_run0 := by decide +kernel

private def box17503_11_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1061_run0.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a3))).map Grid.toRows)
private def box17503_11_gram1061_run8 : Option (Grid 11) := box17503_11_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1061_run8_eq : (box17503_11_gram1061_run0.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a3)) = box17503_11_gram1061_run8 := by decide +kernel

private def box17503_11_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1061_run8.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250215050a854a3425360524381a0814081))).map Grid.toRows)
private def box17503_11_gram1061_run16 : Option (Grid 11) := box17503_11_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1061_run16_eq : (box17503_11_gram1061_run8.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250215050a854a3425360524381a0814081)) = box17503_11_gram1061_run16 := by decide +kernel

private def box17503_11_gram1061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1061_run16.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250))).map Grid.toRows)
private def box17503_11_gram1061_run24 : Option (Grid 11) := box17503_11_gram1061_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1061_run24_eq : (box17503_11_gram1061_run16.bind (run row17503Orientation.signs 8 0x805250428240429692a1a251648021804250)) = box17503_11_gram1061_run24 := by decide +kernel

private def box17503_11_gram1061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1061_run24.bind (run row17503Orientation.signs 1 0x8052))).map Grid.toRows)
private def box17503_11_gram1061_run32 : Option (Grid 11) := box17503_11_gram1061_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1061_run32_eq : (box17503_11_gram1061_run24.bind (run row17503Orientation.signs 1 0x8052)) = box17503_11_gram1061_run32 := by decide +kernel

private theorem box17503_11_gram1061_run : box17503_11_gram1060_left.bind (run row17503Orientation.signs 33 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a354a3504384a1a3814381a08190818031) = box17503_11_gram1061_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a354a3504384a1a3814381a08190818031 box17503_11_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a3 box17503_11_gram1061_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x805250428240429692a1a251648021804250215050a854a3425360524381a0814081 box17503_11_gram1061_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x805250428240429692a1a251648021804250 box17503_11_gram1061_run24_eq (box17503_11_gram1061_run32_eq))))

def box17503_11_gram1061 : Tree 11 := .close 33 0x805250428240429692a1a251648021804250215050a854a3425360524381a08140818671425153a851a850a85198a09895a354a3504384a1a3814381a08190818031
private theorem box17503_11_gram1061_checked : box17503_11_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1060_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1061_run (by decide +kernel)

private def box17503_11_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1060_right.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a184a1a981a3814381a081908140818031))).map Grid.toRows)
private def box17503_11_gram1062_run0 : Option (Grid 11) := box17503_11_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run0_eq : (box17503_11_gram1060_right.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a184a1a981a3814381a081908140818031)) = box17503_11_gram1062_run0 := by decide +kernel

private def box17503_11_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1062_run0.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a1))).map Grid.toRows)
private def box17503_11_gram1062_run8 : Option (Grid 11) := box17503_11_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run8_eq : (box17503_11_gram1062_run0.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a1)) = box17503_11_gram1062_run8 := by decide +kernel

private def box17503_11_gram1062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1062_run8.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a8))).map Grid.toRows)
private def box17503_11_gram1062_run16 : Option (Grid 11) := box17503_11_gram1062_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run16_eq : (box17503_11_gram1062_run8.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a8)) = box17503_11_gram1062_run16 := by decide +kernel

private def box17503_11_gram1062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1062_run16.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a941))).map Grid.toRows)
private def box17503_11_gram1062_run24 : Option (Grid 11) := box17503_11_gram1062_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run24_eq : (box17503_11_gram1062_run16.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a941)) = box17503_11_gram1062_run24 := by decide +kernel

private def box17503_11_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1062_run24.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a941648042803210))).map Grid.toRows)
private def box17503_11_gram1062_run32 : Option (Grid 11) := box17503_11_gram1062_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run32_eq : (box17503_11_gram1062_run24.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a2539243938143814081a941648042803210)) = box17503_11_gram1062_run32 := by decide +kernel

private def box17503_11_gram1062_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1062_run32.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a253))).map Grid.toRows)
private def box17503_11_gram1062_run40 : Option (Grid 11) := box17503_11_gram1062_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run40_eq : (box17503_11_gram1062_run32.bind (run row17503Orientation.signs 8 0xa251a241218082402130842032a95198429691a4a253)) = box17503_11_gram1062_run40 := by decide +kernel

private def box17503_11_gram1062_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1062_run40.bind (run row17503Orientation.signs 3 0xa251a2412180))).map Grid.toRows)
private def box17503_11_gram1062_run48 : Option (Grid 11) := box17503_11_gram1062_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1062_run48_eq : (box17503_11_gram1062_run40.bind (run row17503Orientation.signs 3 0xa251a2412180)) = box17503_11_gram1062_run48 := by decide +kernel

private theorem box17503_11_gram1062_run : box17503_11_gram1060_right.bind (run row17503Orientation.signs 51 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a184a1a981a3814381a081908140818031) = box17503_11_gram1062_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a184a1a981a3814381a081908140818031 box17503_11_gram1062_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a1 box17503_11_gram1062_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a8 box17503_11_gram1062_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a941 box17503_11_gram1062_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa251a241218082402130842032a95198429691a4a2539243938143814081a941648042803210 box17503_11_gram1062_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa251a241218082402130842032a95198429691a4a253 box17503_11_gram1062_run40_eq (box17503_11_gram1062_run48_eq))))))

def box17503_11_gram1062 : Tree 11 := .close 51 0xa251a241218082402130842032a95198429691a4a2539243938143814081a94164804280321095a8429691a4605292a1a2514251a94184906480215053a891a851a890a850a85198a09886a791a4508495a354a387a184a1a981a3814381a081908140818031
private theorem box17503_11_gram1062_checked : box17503_11_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1060_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1062_run (by decide +kernel)

def box17503_11_gram1060 : Tree 11 := .split 2 0x619453a8 1 8 (114613570270901) box17503_11_gram1061 box17503_11_gram1062
private theorem box17503_11_gram1060_checked : box17503_11_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1058_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1060_run box17503_11_gram1060_left_eq box17503_11_gram1060_right_eq box17503_11_gram1061_checked box17503_11_gram1062_checked

def box17503_11_gram1058 : Tree 11 := .split 6 0xa37191a4718387a184a1a941 8 10 (-136994537865101) box17503_11_gram1059 box17503_11_gram1060
private theorem box17503_11_gram1058_checked : box17503_11_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1057_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1058_run box17503_11_gram1058_left_eq box17503_11_gram1058_right_eq box17503_11_gram1059_checked box17503_11_gram1060_checked

private def box17503_11_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1057_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194a371a941648091a886a7718387a184a1))).map Grid.toRows)
private def box17503_11_gram1063_run0 : Option (Grid 11) := box17503_11_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1063_run0_eq : (box17503_11_gram1057_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194a371a941648091a886a7718387a184a1)) = box17503_11_gram1063_run0 := by decide +kernel

private def box17503_11_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1063_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194))).map Grid.toRows)
private def box17503_11_gram1063_run8 : Option (Grid 11) := box17503_11_gram1063_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1063_run8_eq : (box17503_11_gram1063_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194)) = box17503_11_gram1063_run8 := by decide +kernel

private def box17503_11_gram1063_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1063_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408192714251a94164805198))).map Grid.toRows)
private def box17503_11_gram1063_run16 : Option (Grid 11) := box17503_11_gram1063_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1063_run16_eq : (box17503_11_gram1063_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408192714251a94164805198)) = box17503_11_gram1063_run16 := by decide +kernel

private def box17503_11_gram1063_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1063_run16.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_11_gram1063_run24 : Option (Grid 11) := box17503_11_gram1063_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1063_run24_eq : (box17503_11_gram1063_run16.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_11_gram1063_run24 := by decide +kernel

private theorem box17503_11_gram1063_run : box17503_11_gram1057_right.bind (run row17503Orientation.signs 28 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194a371a941648091a886a7718387a184a1) = box17503_11_gram1063_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194a371a941648091a886a7718387a184a1 box17503_11_gram1063_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194 box17503_11_gram1063_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a28582404296408192714251a94164805198 box17503_11_gram1063_run16_eq (box17503_11_gram1063_run24_eq)))

def box17503_11_gram1063 : Tree 11 := .close 28 0x312032a921a9a28582404296408192714251a9416480519895a354a3849197819381867191a46194a371a941648091a886a7718387a184a1
private theorem box17503_11_gram1063_checked : box17503_11_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1057_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1063_run (by decide +kernel)

def box17503_11_gram1057 : Tree 11 := .split 9 0x504354a143814081519895a384a193818031 1 10 (161947168607978) box17503_11_gram1058 box17503_11_gram1063
private theorem box17503_11_gram1057_checked : box17503_11_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1056_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1057_run box17503_11_gram1057_left_eq box17503_11_gram1057_right_eq box17503_11_gram1058_checked box17503_11_gram1063_checked

private def box17503_11_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1056_right.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a891a891a4718387a184a1a981a0818031))).map Grid.toRows)
private def box17503_11_gram1064_run0 : Option (Grid 11) := box17503_11_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run0_eq : (box17503_11_gram1056_right.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a891a891a4718387a184a1a981a0818031)) = box17503_11_gram1064_run0 := by decide +kernel

private def box17503_11_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run0.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a8))).map Grid.toRows)
private def box17503_11_gram1064_run8 : Option (Grid 11) := box17503_11_gram1064_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run8_eq : (box17503_11_gram1064_run0.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a8)) = box17503_11_gram1064_run8 := by decide +kernel

private def box17503_11_gram1064_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run8.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a1))).map Grid.toRows)
private def box17503_11_gram1064_run16 : Option (Grid 11) := box17503_11_gram1064_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run16_eq : (box17503_11_gram1064_run8.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a1)) = box17503_11_gram1064_run16 := by decide +kernel

private def box17503_11_gram1064_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run16.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198))).map Grid.toRows)
private def box17503_11_gram1064_run24 : Option (Grid 11) := box17503_11_gram1064_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run24_eq : (box17503_11_gram1064_run16.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198)) = box17503_11_gram1064_run24 := by decide +kernel

private def box17503_11_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run24.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a35043605284919781938143814081))).map Grid.toRows)
private def box17503_11_gram1064_run32 : Option (Grid 11) := box17503_11_gram1064_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run32_eq : (box17503_11_gram1064_run24.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a35043605284919781938143814081)) = box17503_11_gram1064_run32 := by decide +kernel

private def box17503_11_gram1064_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run32.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a461946084))).map Grid.toRows)
private def box17503_11_gram1064_run40 : Option (Grid 11) := box17503_11_gram1064_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run40_eq : (box17503_11_gram1064_run32.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a461946084)) = box17503_11_gram1064_run40 := by decide +kernel

private def box17503_11_gram1064_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run40.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a39062506260528491938140818671657163719271))).map Grid.toRows)
private def box17503_11_gram1064_run48 : Option (Grid 11) := box17503_11_gram1064_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run48_eq : (box17503_11_gram1064_run40.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a39062506260528491938140818671657163719271)) = box17503_11_gram1064_run48 := by decide +kernel

private def box17503_11_gram1064_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run48.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062))).map Grid.toRows)
private def box17503_11_gram1064_run56 : Option (Grid 11) := box17503_11_gram1064_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run56_eq : (box17503_11_gram1064_run48.bind (run row17503Orientation.signs 8 0x7261725161805160215061306520519850986194608495a390625062)) = box17503_11_gram1064_run56 := by decide +kernel

private def box17503_11_gram1064_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1064_run56.bind (run row17503Orientation.signs 6 0x726172516180516021506130))).map Grid.toRows)
private def box17503_11_gram1064_run64 : Option (Grid 11) := box17503_11_gram1064_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1064_run64_eq : (box17503_11_gram1064_run56.bind (run row17503Orientation.signs 6 0x726172516180516021506130)) = box17503_11_gram1064_run64 := by decide +kernel

private theorem box17503_11_gram1064_run : box17503_11_gram1056_right.bind (run row17503Orientation.signs 70 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a891a891a4718387a184a1a981a0818031) = box17503_11_gram1064_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a891a891a4718387a184a1a981a0818031 box17503_11_gram1064_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a8 box17503_11_gram1064_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a1 box17503_11_gram1064_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198 box17503_11_gram1064_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a35043605284919781938143814081 box17503_11_gram1064_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a461946084 box17503_11_gram1064_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x7261725161805160215061306520519850986194608495a39062506260528491938140818671657163719271 box17503_11_gram1064_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x7261725161805160215061306520519850986194608495a390625062 box17503_11_gram1064_run56_eq (box17503_11_gram1064_run64_eq))))))))

def box17503_11_gram1064 : Tree 11 := .close 70 0x7261725161805160215061306520519850986194608495a390625062605284919381408186716571637192717251a941648061a9519891a46194608495a3504360528491978193814381408186716571a94164a961a953a850a85198a09891a46194508495a354a354a150a18491439193819081a371a94164a975a891a891a4718387a184a1a981a0818031
private theorem box17503_11_gram1064_checked : box17503_11_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1056_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1064_run (by decide +kernel)

def box17503_11_gram1056 : Tree 11 := .split 8 0x903153a891a49381a371a94191a882a5 1 8 (126722505192529) box17503_11_gram1057 box17503_11_gram1064
theorem box17503_11_gram1056_checked : box17503_11_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1055_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1056_run box17503_11_gram1056_left_eq box17503_11_gram1056_right_eq box17503_11_gram1057_checked box17503_11_gram1064_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
