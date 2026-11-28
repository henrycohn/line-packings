module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram701_right.bind (run row17503Orientation.signs 3 0x903191a88431))).map Grid.toRows)
private def box17503_10_gram749_run0 : Option (Grid 11) := box17503_10_gram749_run0Rows.map Grid.ofRows
private theorem box17503_10_gram749_run0_eq : (box17503_10_gram701_right.bind (run row17503Orientation.signs 3 0x903191a88431)) = box17503_10_gram749_run0 := by decide +kernel

private theorem box17503_10_gram749_run : box17503_10_gram701_right.bind (run row17503Orientation.signs 3 0x903191a88431) = box17503_10_gram749_run0 :=
  box17503_10_gram749_run0_eq

private def box17503_10_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram749_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram749_left : Option (Grid 11) := box17503_10_gram749_leftRows.map Grid.ofRows
private theorem box17503_10_gram749_left_eq : splitChild? row17503Orientation.signs box17503_10_gram749_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram749_left := by decide +kernel

private def box17503_10_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram749_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram749_right : Option (Grid 11) := box17503_10_gram749_rightRows.map Grid.ofRows
private theorem box17503_10_gram749_right_eq : splitChild? row17503Orientation.signs box17503_10_gram749_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram749_right := by decide +kernel

private def box17503_10_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram749_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram750_run0 : Option (Grid 11) := box17503_10_gram750_run0Rows.map Grid.ofRows
private theorem box17503_10_gram750_run0_eq : (box17503_10_gram749_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram750_run0 := by decide +kernel

private theorem box17503_10_gram750_run : box17503_10_gram749_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram750_run0 :=
  box17503_10_gram750_run0_eq

def box17503_10_gram750 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram750_checked : box17503_10_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram749_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram750_run (by decide +kernel)

private theorem box17503_10_gram751_run : box17503_10_gram749_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram749_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram749_right

private def box17503_10_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram749_right 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram751_left : Option (Grid 11) := box17503_10_gram751_leftRows.map Grid.ofRows
private theorem box17503_10_gram751_left_eq : splitChild? row17503Orientation.signs box17503_10_gram749_right 0 0 1 8 (174642295447019) false = box17503_10_gram751_left := by decide +kernel

private def box17503_10_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram749_right 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram751_right : Option (Grid 11) := box17503_10_gram751_rightRows.map Grid.ofRows
private theorem box17503_10_gram751_right_eq : splitChild? row17503Orientation.signs box17503_10_gram749_right 0 0 1 8 (174642295447019) true = box17503_10_gram751_right := by decide +kernel

private def box17503_10_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram751_left.bind (run row17503Orientation.signs 3 0x718387a18031))).map Grid.toRows)
private def box17503_10_gram752_run0 : Option (Grid 11) := box17503_10_gram752_run0Rows.map Grid.ofRows
private theorem box17503_10_gram752_run0_eq : (box17503_10_gram751_left.bind (run row17503Orientation.signs 3 0x718387a18031)) = box17503_10_gram752_run0 := by decide +kernel

private theorem box17503_10_gram752_run : box17503_10_gram751_left.bind (run row17503Orientation.signs 3 0x718387a18031) = box17503_10_gram752_run0 :=
  box17503_10_gram752_run0_eq

private def box17503_10_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram752_run0 0 0 1 10 (122896308726283) false).map Grid.toRows)
private def box17503_10_gram752_left : Option (Grid 11) := box17503_10_gram752_leftRows.map Grid.ofRows
private theorem box17503_10_gram752_left_eq : splitChild? row17503Orientation.signs box17503_10_gram752_run0 0 0 1 10 (122896308726283) false = box17503_10_gram752_left := by decide +kernel

private def box17503_10_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram752_run0 0 0 1 10 (122896308726283) true).map Grid.toRows)
private def box17503_10_gram752_right : Option (Grid 11) := box17503_10_gram752_rightRows.map Grid.ofRows
private theorem box17503_10_gram752_right_eq : splitChild? row17503Orientation.signs box17503_10_gram752_run0 0 0 1 10 (122896308726283) true = box17503_10_gram752_right := by decide +kernel

private def box17503_10_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram752_left.bind (run row17503Orientation.signs 5 0x619464a961a984a1a941))).map Grid.toRows)
private def box17503_10_gram753_run0 : Option (Grid 11) := box17503_10_gram753_run0Rows.map Grid.ofRows
private theorem box17503_10_gram753_run0_eq : (box17503_10_gram752_left.bind (run row17503Orientation.signs 5 0x619464a961a984a1a941)) = box17503_10_gram753_run0 := by decide +kernel

private theorem box17503_10_gram753_run : box17503_10_gram752_left.bind (run row17503Orientation.signs 5 0x619464a961a984a1a941) = box17503_10_gram753_run0 :=
  box17503_10_gram753_run0_eq

private def box17503_10_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram753_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram753_left : Option (Grid 11) := box17503_10_gram753_leftRows.map Grid.ofRows
private theorem box17503_10_gram753_left_eq : splitChild? row17503Orientation.signs box17503_10_gram753_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram753_left := by decide +kernel

private def box17503_10_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram753_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram753_right : Option (Grid 11) := box17503_10_gram753_rightRows.map Grid.ofRows
private theorem box17503_10_gram753_right_eq : splitChild? row17503Orientation.signs box17503_10_gram753_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram753_right := by decide +kernel

private def box17503_10_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram753_left.bind (run row17503Orientation.signs 8 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a21064a961a995a853a891a8a981a381a081))).map Grid.toRows)
private def box17503_10_gram754_run0 : Option (Grid 11) := box17503_10_gram754_run0Rows.map Grid.ofRows
private theorem box17503_10_gram754_run0_eq : (box17503_10_gram753_left.bind (run row17503Orientation.signs 8 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a21064a961a995a853a891a8a981a381a081)) = box17503_10_gram754_run0 := by decide +kernel

private def box17503_10_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram754_run0.bind (run row17503Orientation.signs 8 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a210))).map Grid.toRows)
private def box17503_10_gram754_run8 : Option (Grid 11) := box17503_10_gram754_run8Rows.map Grid.ofRows
private theorem box17503_10_gram754_run8_eq : (box17503_10_gram754_run0.bind (run row17503Orientation.signs 8 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a210)) = box17503_10_gram754_run8 := by decide +kernel

private def box17503_10_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram754_run8.bind (run row17503Orientation.signs 7 0x715275a17261213032a851a8a398))).map Grid.toRows)
private def box17503_10_gram754_run16 : Option (Grid 11) := box17503_10_gram754_run16Rows.map Grid.ofRows
private theorem box17503_10_gram754_run16_eq : (box17503_10_gram754_run8.bind (run row17503Orientation.signs 7 0x715275a17261213032a851a8a398)) = box17503_10_gram754_run16 := by decide +kernel

private theorem box17503_10_gram754_run : box17503_10_gram753_left.bind (run row17503Orientation.signs 23 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a21064a961a995a853a891a8a981a381a081) = box17503_10_gram754_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a21064a961a995a853a891a8a981a381a081 box17503_10_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a210 box17503_10_gram754_run8_eq (box17503_10_gram754_run16_eq))

def box17503_10_gram754 : Tree 11 := .close 23 0x715275a17261213032a851a8a398519882a5a194619495a39381a941a21064a961a995a853a891a8a981a381a081
private theorem box17503_10_gram754_checked : box17503_10_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram753_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram754_run (by decide +kernel)

private def box17503_10_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram753_right.bind (run row17503Orientation.signs 4 0x503153a851a8a381))).map Grid.toRows)
private def box17503_10_gram755_run0 : Option (Grid 11) := box17503_10_gram755_run0Rows.map Grid.ofRows
private theorem box17503_10_gram755_run0_eq : (box17503_10_gram753_right.bind (run row17503Orientation.signs 4 0x503153a851a8a381)) = box17503_10_gram755_run0 := by decide +kernel

private theorem box17503_10_gram755_run : box17503_10_gram753_right.bind (run row17503Orientation.signs 4 0x503153a851a8a381) = box17503_10_gram755_run0 :=
  box17503_10_gram755_run0_eq

private def box17503_10_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram755_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram755_left : Option (Grid 11) := box17503_10_gram755_leftRows.map Grid.ofRows
private theorem box17503_10_gram755_left_eq : splitChild? row17503Orientation.signs box17503_10_gram755_run0 0 0 1 8 (162490318342379) false = box17503_10_gram755_left := by decide +kernel

private def box17503_10_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram755_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram755_right : Option (Grid 11) := box17503_10_gram755_rightRows.map Grid.ofRows
private theorem box17503_10_gram755_right_eq : splitChild? row17503Orientation.signs box17503_10_gram755_run0 0 0 1 8 (162490318342379) true = box17503_10_gram755_right := by decide +kernel

private def box17503_10_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram755_left.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3718384a1a38193814381a08190818031))).map Grid.toRows)
private def box17503_10_gram756_run0 : Option (Grid 11) := box17503_10_gram756_run0Rows.map Grid.ofRows
private theorem box17503_10_gram756_run0_eq : (box17503_10_gram755_left.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3718384a1a38193814381a08190818031)) = box17503_10_gram756_run0 := by decide +kernel

private def box17503_10_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram756_run0.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3))).map Grid.toRows)
private def box17503_10_gram756_run8 : Option (Grid 11) := box17503_10_gram756_run8Rows.map Grid.ofRows
private theorem box17503_10_gram756_run8_eq : (box17503_10_gram756_run0.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3)) = box17503_10_gram756_run8 := by decide +kernel

private def box17503_10_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram756_run8.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a0))).map Grid.toRows)
private def box17503_10_gram756_run16 : Option (Grid 11) := box17503_10_gram756_run16Rows.map Grid.ofRows
private theorem box17503_10_gram756_run16_eq : (box17503_10_gram756_run8.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a0)) = box17503_10_gram756_run16 := by decide +kernel

private def box17503_10_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram756_run16.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a1))).map Grid.toRows)
private def box17503_10_gram756_run24 : Option (Grid 11) := box17503_10_gram756_run24Rows.map Grid.ofRows
private theorem box17503_10_gram756_run24_eq : (box17503_10_gram756_run16.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a1)) = box17503_10_gram756_run24 := by decide +kernel

private def box17503_10_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram756_run24.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a1))).map Grid.toRows)
private def box17503_10_gram756_run32 : Option (Grid 11) := box17503_10_gram756_run32Rows.map Grid.ofRows
private theorem box17503_10_gram756_run32_eq : (box17503_10_gram756_run24.bind (run row17503Orientation.signs 8 0x4053506254a1608165718690612090766194605275a1)) = box17503_10_gram756_run32 := by decide +kernel

private def box17503_10_gram756_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram756_run32.bind (run row17503Orientation.signs 3 0x4053506254a1))).map Grid.toRows)
private def box17503_10_gram756_run40 : Option (Grid 11) := box17503_10_gram756_run40Rows.map Grid.ofRows
private theorem box17503_10_gram756_run40_eq : (box17503_10_gram756_run32.bind (run row17503Orientation.signs 3 0x4053506254a1)) = box17503_10_gram756_run40 := by decide +kernel

private theorem box17503_10_gram756_run : box17503_10_gram755_left.bind (run row17503Orientation.signs 43 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3718384a1a38193814381a08190818031) = box17503_10_gram756_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3718384a1a38193814381a08190818031 box17503_10_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3 box17503_10_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a0 box17503_10_gram756_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a1 box17503_10_gram756_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x4053506254a1608165718690612090766194605275a1 box17503_10_gram756_run32_eq (box17503_10_gram756_run40_eq)))))

def box17503_10_gram756 : Tree 11 := .close 43 0x4053506254a1608165718690612090766194605275a165716480519895435043605297a175a154a143817081408186716571403121a075a853a851a850a8a3985198a09895a3718384a1a38193814381a08190818031
private theorem box17503_10_gram756_checked : box17503_10_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram755_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram756_run (by decide +kernel)

private def box17503_10_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram755_right.bind (run row17503Orientation.signs 8 0x321032a8a398217682a56194725121a0a21064a975a851a85198a09895a387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram757_run0 : Option (Grid 11) := box17503_10_gram757_run0Rows.map Grid.ofRows
private theorem box17503_10_gram757_run0_eq : (box17503_10_gram755_right.bind (run row17503Orientation.signs 8 0x321032a8a398217682a56194725121a0a21064a975a851a85198a09895a387a1a981a3819381a08190818031)) = box17503_10_gram757_run0 := by decide +kernel

private def box17503_10_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram757_run0.bind (run row17503Orientation.signs 8 0x321032a8a398217682a56194725121a0a21064a975a851a85198a098))).map Grid.toRows)
private def box17503_10_gram757_run8 : Option (Grid 11) := box17503_10_gram757_run8Rows.map Grid.ofRows
private theorem box17503_10_gram757_run8_eq : (box17503_10_gram757_run0.bind (run row17503Orientation.signs 8 0x321032a8a398217682a56194725121a0a21064a975a851a85198a098)) = box17503_10_gram757_run8 := by decide +kernel

private def box17503_10_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram757_run8.bind (run row17503Orientation.signs 6 0x321032a8a398217682a56194))).map Grid.toRows)
private def box17503_10_gram757_run16 : Option (Grid 11) := box17503_10_gram757_run16Rows.map Grid.ofRows
private theorem box17503_10_gram757_run16_eq : (box17503_10_gram757_run8.bind (run row17503Orientation.signs 6 0x321032a8a398217682a56194)) = box17503_10_gram757_run16 := by decide +kernel

private theorem box17503_10_gram757_run : box17503_10_gram755_right.bind (run row17503Orientation.signs 22 0x321032a8a398217682a56194725121a0a21064a975a851a85198a09895a387a1a981a3819381a08190818031) = box17503_10_gram757_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a8a398217682a56194725121a0a21064a975a851a85198a09895a387a1a981a3819381a08190818031 box17503_10_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a8a398217682a56194725121a0a21064a975a851a85198a098 box17503_10_gram757_run8_eq (box17503_10_gram757_run16_eq))

def box17503_10_gram757 : Tree 11 := .close 22 0x321032a8a398217682a56194725121a0a21064a975a851a85198a09895a387a1a981a3819381a08190818031
private theorem box17503_10_gram757_checked : box17503_10_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram755_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram757_run (by decide +kernel)

def box17503_10_gram755 : Tree 11 := .split 4 0x503153a851a8a381 1 8 (162490318342379) box17503_10_gram756 box17503_10_gram757
private theorem box17503_10_gram755_checked : box17503_10_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram753_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram755_run box17503_10_gram755_left_eq box17503_10_gram755_right_eq box17503_10_gram756_checked box17503_10_gram757_checked

def box17503_10_gram753 : Tree 11 := .split 5 0x619464a961a984a1a941 8 10 (-161370278254331) box17503_10_gram754 box17503_10_gram755
private theorem box17503_10_gram753_checked : box17503_10_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram752_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram753_run box17503_10_gram753_left_eq box17503_10_gram753_right_eq box17503_10_gram754_checked box17503_10_gram755_checked

private def box17503_10_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram752_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram758_run0 : Option (Grid 11) := box17503_10_gram758_run0Rows.map Grid.ofRows
private theorem box17503_10_gram758_run0_eq : (box17503_10_gram752_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram758_run0 := by decide +kernel

private theorem box17503_10_gram758_run : box17503_10_gram752_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram758_run0 :=
  box17503_10_gram758_run0_eq

def box17503_10_gram758 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram758_checked : box17503_10_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram752_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram758_run (by decide +kernel)

def box17503_10_gram752 : Tree 11 := .split 3 0x718387a18031 1 10 (122896308726283) box17503_10_gram753 box17503_10_gram758
private theorem box17503_10_gram752_checked : box17503_10_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram752_run box17503_10_gram752_left_eq box17503_10_gram752_right_eq box17503_10_gram753_checked box17503_10_gram758_checked

private def box17503_10_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram751_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram759_run0 : Option (Grid 11) := box17503_10_gram759_run0Rows.map Grid.ofRows
private theorem box17503_10_gram759_run0_eq : (box17503_10_gram751_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram759_run0 := by decide +kernel

private theorem box17503_10_gram759_run : box17503_10_gram751_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram759_run0 :=
  box17503_10_gram759_run0_eq

def box17503_10_gram759 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram759_checked : box17503_10_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram751_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram759_run (by decide +kernel)

def box17503_10_gram751 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram752 box17503_10_gram759
private theorem box17503_10_gram751_checked : box17503_10_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram749_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram751_run box17503_10_gram751_left_eq box17503_10_gram751_right_eq box17503_10_gram752_checked box17503_10_gram759_checked

def box17503_10_gram749 : Tree 11 := .split 3 0x903191a88431 8 10 (-173895602054987) box17503_10_gram750 box17503_10_gram751
theorem box17503_10_gram749_checked : box17503_10_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram701_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram749_run box17503_10_gram749_left_eq box17503_10_gram749_right_eq box17503_10_gram750_checked box17503_10_gram751_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
