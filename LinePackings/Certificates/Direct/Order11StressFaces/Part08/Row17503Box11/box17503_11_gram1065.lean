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
private theorem box17503_11_gram1065_run : box17503_11_gram1055_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1055_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1055_right

private def box17503_11_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1055_right 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1065_left : Option (Grid 11) := box17503_11_gram1065_leftRows.map Grid.ofRows
private theorem box17503_11_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1055_right 0 0 1 8 (126722505192529) false = box17503_11_gram1065_left := by decide +kernel

private def box17503_11_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1055_right 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1065_right : Option (Grid 11) := box17503_11_gram1065_rightRows.map Grid.ofRows
private theorem box17503_11_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1055_right 0 0 1 8 (126722505192529) true = box17503_11_gram1065_right := by decide +kernel

private def box17503_11_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1065_left.bind (run row17503Orientation.signs 4 0x938191a4a9818031))).map Grid.toRows)
private def box17503_11_gram1066_run0 : Option (Grid 11) := box17503_11_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1066_run0_eq : (box17503_11_gram1065_left.bind (run row17503Orientation.signs 4 0x938191a4a9818031)) = box17503_11_gram1066_run0 := by decide +kernel

private theorem box17503_11_gram1066_run : box17503_11_gram1065_left.bind (run row17503Orientation.signs 4 0x938191a4a9818031) = box17503_11_gram1066_run0 :=
  box17503_11_gram1066_run0_eq

private def box17503_11_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1066_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram1066_left : Option (Grid 11) := box17503_11_gram1066_leftRows.map Grid.ofRows
private theorem box17503_11_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1066_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram1066_left := by decide +kernel

private def box17503_11_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1066_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram1066_right : Option (Grid 11) := box17503_11_gram1066_rightRows.map Grid.ofRows
private theorem box17503_11_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1066_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram1066_right := by decide +kernel

private def box17503_11_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1066_left.bind (run row17503Orientation.signs 8 0x504354a143814081903153a891a851a882a5a28584a1a381))).map Grid.toRows)
private def box17503_11_gram1067_run0 : Option (Grid 11) := box17503_11_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1067_run0_eq : (box17503_11_gram1066_left.bind (run row17503Orientation.signs 8 0x504354a143814081903153a891a851a882a5a28584a1a381)) = box17503_11_gram1067_run0 := by decide +kernel

private def box17503_11_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1067_run0.bind (run row17503Orientation.signs 4 0x504354a143814081))).map Grid.toRows)
private def box17503_11_gram1067_run8 : Option (Grid 11) := box17503_11_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1067_run8_eq : (box17503_11_gram1067_run0.bind (run row17503Orientation.signs 4 0x504354a143814081)) = box17503_11_gram1067_run8 := by decide +kernel

private theorem box17503_11_gram1067_run : box17503_11_gram1066_left.bind (run row17503Orientation.signs 12 0x504354a143814081903153a891a851a882a5a28584a1a381) = box17503_11_gram1067_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a143814081903153a891a851a882a5a28584a1a381 box17503_11_gram1067_run0_eq (box17503_11_gram1067_run8_eq)

private def box17503_11_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1067_run8 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1067_left : Option (Grid 11) := box17503_11_gram1067_leftRows.map Grid.ofRows
private theorem box17503_11_gram1067_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1067_run8 0 0 1 10 (161947168607978) false = box17503_11_gram1067_left := by decide +kernel

private def box17503_11_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1067_run8 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1067_right : Option (Grid 11) := box17503_11_gram1067_rightRows.map Grid.ofRows
private theorem box17503_11_gram1067_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1067_run8 0 0 1 10 (161947168607978) true = box17503_11_gram1067_right := by decide +kernel

private def box17503_11_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1067_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram1068_run0 : Option (Grid 11) := box17503_11_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1068_run0_eq : (box17503_11_gram1067_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram1068_run0 := by decide +kernel

private theorem box17503_11_gram1068_run : box17503_11_gram1067_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram1068_run0 :=
  box17503_11_gram1068_run0_eq

private def box17503_11_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1068_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1068_left : Option (Grid 11) := box17503_11_gram1068_leftRows.map Grid.ofRows
private theorem box17503_11_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1068_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1068_left := by decide +kernel

private def box17503_11_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1068_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1068_right : Option (Grid 11) := box17503_11_gram1068_rightRows.map Grid.ofRows
private theorem box17503_11_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1068_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1068_right := by decide +kernel

private def box17503_11_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1068_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a851a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1069_run0 : Option (Grid 11) := box17503_11_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1069_run0_eq : (box17503_11_gram1068_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a851a850a891a484a1a981a381a0818031)) = box17503_11_gram1069_run0 := by decide +kernel

private def box17503_11_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1069_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a8))).map Grid.toRows)
private def box17503_11_gram1069_run8 : Option (Grid 11) := box17503_11_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1069_run8_eq : (box17503_11_gram1069_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a8)) = box17503_11_gram1069_run8 := by decide +kernel

private def box17503_11_gram1069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1069_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a190812180a285a9439543))).map Grid.toRows)
private def box17503_11_gram1069_run16 : Option (Grid 11) := box17503_11_gram1069_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1069_run16_eq : (box17503_11_gram1069_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a190812180a285a9439543)) = box17503_11_gram1069_run16 := by decide +kernel

private def box17503_11_gram1069_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1069_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_11_gram1069_run24 : Option (Grid 11) := box17503_11_gram1069_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1069_run24_eq : (box17503_11_gram1069_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_11_gram1069_run24 := by decide +kernel

private theorem box17503_11_gram1069_run : box17503_11_gram1068_left.bind (run row17503Orientation.signs 26 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a851a850a891a484a1a981a381a0818031) = box17503_11_gram1069_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a851a850a891a484a1a981a381a0818031 box17503_11_gram1069_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a8 box17503_11_gram1069_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2a092905292a190812180a285a9439543 box17503_11_gram1069_run16_eq (box17503_11_gram1069_run24_eq)))

def box17503_11_gram1069 : Tree 11 := .close 26 0x809490a2a092905292a190812180a285a943954354a193814381408182a0a250215093a851a850a891a484a1a981a381a0818031
private theorem box17503_11_gram1069_checked : box17503_11_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1068_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1069_run (by decide +kernel)

private def box17503_11_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1068_right.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a891a851a886a787a184a1a38140818031))).map Grid.toRows)
private def box17503_11_gram1070_run0 : Option (Grid 11) := box17503_11_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1070_run0_eq : (box17503_11_gram1068_right.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a891a851a886a787a184a1a38140818031)) = box17503_11_gram1070_run0 := by decide +kernel

private def box17503_11_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1070_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a8))).map Grid.toRows)
private def box17503_11_gram1070_run8 : Option (Grid 11) := box17503_11_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1070_run8_eq : (box17503_11_gram1070_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a8)) = box17503_11_gram1070_run8 := by decide +kernel

private def box17503_11_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1070_run8.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a02150))).map Grid.toRows)
private def box17503_11_gram1070_run16 : Option (Grid 11) := box17503_11_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1070_run16_eq : (box17503_11_gram1070_run8.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a02150)) = box17503_11_gram1070_run16 := by decide +kernel

private def box17503_11_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1070_run16.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a193816480))).map Grid.toRows)
private def box17503_11_gram1070_run24 : Option (Grid 11) := box17503_11_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1070_run24_eq : (box17503_11_gram1070_run16.bind (run row17503Orientation.signs 8 0x321032a921a8a28521a4a25382403240429692a193816480)) = box17503_11_gram1070_run24 := by decide +kernel

private def box17503_11_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1070_run24.bind (run row17503Orientation.signs 4 0x321032a921a8a285))).map Grid.toRows)
private def box17503_11_gram1070_run32 : Option (Grid 11) := box17503_11_gram1070_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1070_run32_eq : (box17503_11_gram1070_run24.bind (run row17503Orientation.signs 4 0x321032a921a8a285)) = box17503_11_gram1070_run32 := by decide +kernel

private theorem box17503_11_gram1070_run : box17503_11_gram1068_right.bind (run row17503Orientation.signs 36 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a891a851a886a787a184a1a38140818031) = box17503_11_gram1070_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a891a851a886a787a184a1a38140818031 box17503_11_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a8 box17503_11_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a02150 box17503_11_gram1070_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a8a28521a4a25382403240429692a193816480 box17503_11_gram1070_run24_eq (box17503_11_gram1070_run32_eq))))

def box17503_11_gram1070 : Tree 11 := .close 36 0x321032a921a8a28521a4a25382403240429692a1938164804250a28591a4a9436052425182a0215050a854a193814381a0814081a04153a891a851a886a787a184a1a38140818031
private theorem box17503_11_gram1070_checked : box17503_11_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1068_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1070_run (by decide +kernel)

def box17503_11_gram1068 : Tree 11 := .split 1 0x84a1 1 8 (114613570270901) box17503_11_gram1069 box17503_11_gram1070
private theorem box17503_11_gram1068_checked : box17503_11_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1067_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1068_run box17503_11_gram1068_left_eq box17503_11_gram1068_right_eq box17503_11_gram1069_checked box17503_11_gram1070_checked

private def box17503_11_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1067_right.bind (run row17503Orientation.signs 8 0x6194648086716194648086718490619490816480605291a850a886a791a4718387a184a1a981a081a031))).map Grid.toRows)
private def box17503_11_gram1071_run0 : Option (Grid 11) := box17503_11_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1071_run0_eq : (box17503_11_gram1067_right.bind (run row17503Orientation.signs 8 0x6194648086716194648086718490619490816480605291a850a886a791a4718387a184a1a981a081a031)) = box17503_11_gram1071_run0 := by decide +kernel

private def box17503_11_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1071_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648086718490619490816480605291a850a8))).map Grid.toRows)
private def box17503_11_gram1071_run8 : Option (Grid 11) := box17503_11_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1071_run8_eq : (box17503_11_gram1071_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648086718490619490816480605291a850a8)) = box17503_11_gram1071_run8 := by decide +kernel

private def box17503_11_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1071_run8.bind (run row17503Orientation.signs 5 0x61946480867161946480))).map Grid.toRows)
private def box17503_11_gram1071_run16 : Option (Grid 11) := box17503_11_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1071_run16_eq : (box17503_11_gram1071_run8.bind (run row17503Orientation.signs 5 0x61946480867161946480)) = box17503_11_gram1071_run16 := by decide +kernel

private theorem box17503_11_gram1071_run : box17503_11_gram1067_right.bind (run row17503Orientation.signs 21 0x6194648086716194648086718490619490816480605291a850a886a791a4718387a184a1a981a081a031) = box17503_11_gram1071_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x6194648086716194648086718490619490816480605291a850a886a791a4718387a184a1a981a081a031 box17503_11_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x6194648086716194648086718490619490816480605291a850a8 box17503_11_gram1071_run8_eq (box17503_11_gram1071_run16_eq))

private def box17503_11_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1071_run16 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1071_left : Option (Grid 11) := box17503_11_gram1071_leftRows.map Grid.ofRows
private theorem box17503_11_gram1071_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1071_run16 0 0 1 8 (114613570270901) false = box17503_11_gram1071_left := by decide +kernel

private def box17503_11_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1071_run16 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1071_right : Option (Grid 11) := box17503_11_gram1071_rightRows.map Grid.ofRows
private theorem box17503_11_gram1071_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1071_run16 0 0 1 8 (114613570270901) true = box17503_11_gram1071_right := by decide +kernel

private def box17503_11_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1071_left.bind (run row17503Orientation.signs 8 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a85198608495a384a19781a3819381a08140818031))).map Grid.toRows)
private def box17503_11_gram1072_run0 : Option (Grid 11) := box17503_11_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1072_run0_eq : (box17503_11_gram1071_left.bind (run row17503Orientation.signs 8 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a85198608495a384a19781a3819381a08140818031)) = box17503_11_gram1072_run0 := by decide +kernel

private def box17503_11_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1072_run0.bind (run row17503Orientation.signs 8 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a851986084))).map Grid.toRows)
private def box17503_11_gram1072_run8 : Option (Grid 11) := box17503_11_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1072_run8_eq : (box17503_11_gram1072_run0.bind (run row17503Orientation.signs 8 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a851986084)) = box17503_11_gram1072_run8 := by decide +kernel

private def box17503_11_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1072_run8.bind (run row17503Orientation.signs 8 0x869086406430841043104096609490626052908140816371927192316480))).map Grid.toRows)
private def box17503_11_gram1072_run16 : Option (Grid 11) := box17503_11_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1072_run16_eq : (box17503_11_gram1072_run8.bind (run row17503Orientation.signs 8 0x869086406430841043104096609490626052908140816371927192316480)) = box17503_11_gram1072_run16 := by decide +kernel

private def box17503_11_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1072_run16.bind (run row17503Orientation.signs 7 0x8690864064308410431040966094))).map Grid.toRows)
private def box17503_11_gram1072_run24 : Option (Grid 11) := box17503_11_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1072_run24_eq : (box17503_11_gram1072_run16.bind (run row17503Orientation.signs 7 0x8690864064308410431040966094)) = box17503_11_gram1072_run24 := by decide +kernel

private theorem box17503_11_gram1072_run : box17503_11_gram1071_left.bind (run row17503Orientation.signs 31 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a85198608495a384a19781a3819381a08140818031) = box17503_11_gram1072_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a85198608495a384a19781a3819381a08140818031 box17503_11_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a851986084 box17503_11_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x869086406430841043104096609490626052908140816371927192316480 box17503_11_gram1072_run16_eq (box17503_11_gram1072_run24_eq)))

def box17503_11_gram1072 : Tree 11 := .close 31 0x86908640643084104310409660949062605290814081637192719231648063802150652093a851a850a85198608495a384a19781a3819381a08140818031
private theorem box17503_11_gram1072_checked : box17503_11_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1071_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1072_run (by decide +kernel)

private def box17503_11_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1071_right.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a9819781a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_11_gram1073_run0 : Option (Grid 11) := box17503_11_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1073_run0_eq : (box17503_11_gram1071_right.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a9819781a3819381a0819081408186718031)) = box17503_11_gram1073_run0 := by decide +kernel

private def box17503_11_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1073_run0.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a981))).map Grid.toRows)
private def box17503_11_gram1073_run8 : Option (Grid 11) := box17503_11_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1073_run8_eq : (box17503_11_gram1073_run0.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a981)) = box17503_11_gram1073_run8 := by decide +kernel

private def box17503_11_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1073_run8.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a85198))).map Grid.toRows)
private def box17503_11_gram1073_run16 : Option (Grid 11) := box17503_11_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1073_run16_eq : (box17503_11_gram1073_run8.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a85198)) = box17503_11_gram1073_run16 := by decide +kernel

private def box17503_11_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1073_run16.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a94184906480))).map Grid.toRows)
private def box17503_11_gram1073_run24 : Option (Grid 11) := box17503_11_gram1073_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1073_run24_eq : (box17503_11_gram1073_run16.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a94184906480)) = box17503_11_gram1073_run24 := by decide +kernel

private def box17503_11_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1073_run24.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a25390626052938143819081))).map Grid.toRows)
private def box17503_11_gram1073_run32 : Option (Grid 11) := box17503_11_gram1073_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1073_run32_eq : (box17503_11_gram1073_run24.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096609492a3a25390626052938143819081)) = box17503_11_gram1073_run32 := by decide +kernel

private def box17503_11_gram1073_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1073_run32.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096))).map Grid.toRows)
private def box17503_11_gram1073_run40 : Option (Grid 11) := box17503_11_gram1073_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1073_run40_eq : (box17503_11_gram1073_run32.bind (run row17503Orientation.signs 8 0x6290928092608240423032a942964096)) = box17503_11_gram1073_run40 := by decide +kernel

private theorem box17503_11_gram1073_run : box17503_11_gram1071_right.bind (run row17503Orientation.signs 48 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a9819781a3819381a0819081408186718031) = box17503_11_gram1073_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a9819781a3819381a0819081408186718031 box17503_11_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a981 box17503_11_gram1073_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a85198 box17503_11_gram1073_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a94184906480 box17503_11_gram1073_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x6290928092608240423032a942964096609492a3a25390626052938143819081 box17503_11_gram1073_run32_eq (box17503_11_gram1073_run40_eq)))))

def box17503_11_gram1073 : Tree 11 := .close 48 0x6290928092608240423032a942964096609492a3a2539062605293814381908140819271a25172514251a941849064802150652075a853a891a851a850a8519891a4608495a354a3718387a184a1a9819781a3819381a0819081408186718031
private theorem box17503_11_gram1073_checked : box17503_11_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1071_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1073_run (by decide +kernel)

def box17503_11_gram1071 : Tree 11 := .split 21 0x6194648086716194648086718490619490816480605291a850a886a791a4718387a184a1a981a081a031 1 8 (114613570270901) box17503_11_gram1072 box17503_11_gram1073
private theorem box17503_11_gram1071_checked : box17503_11_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1067_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1071_run box17503_11_gram1071_left_eq box17503_11_gram1071_right_eq box17503_11_gram1072_checked box17503_11_gram1073_checked

def box17503_11_gram1067 : Tree 11 := .split 12 0x504354a143814081903153a891a851a882a5a28584a1a381 1 10 (161947168607978) box17503_11_gram1068 box17503_11_gram1071
private theorem box17503_11_gram1067_checked : box17503_11_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1066_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1067_run box17503_11_gram1067_left_eq box17503_11_gram1067_right_eq box17503_11_gram1068_checked box17503_11_gram1071_checked

private def box17503_11_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1066_right.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_11_gram1074_run0 : Option (Grid 11) := box17503_11_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1074_run0_eq : (box17503_11_gram1066_right.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_11_gram1074_run0 := by decide +kernel

private theorem box17503_11_gram1074_run : box17503_11_gram1066_right.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_11_gram1074_run0 :=
  box17503_11_gram1074_run0_eq

private def box17503_11_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1074_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1074_left : Option (Grid 11) := box17503_11_gram1074_leftRows.map Grid.ofRows
private theorem box17503_11_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1074_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1074_left := by decide +kernel

private def box17503_11_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1074_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1074_right : Option (Grid 11) := box17503_11_gram1074_rightRows.map Grid.ofRows
private theorem box17503_11_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1074_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1074_right := by decide +kernel

private theorem box17503_11_gram1075_run : box17503_11_gram1074_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1074_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1074_left

private def box17503_11_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1074_left 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1075_left : Option (Grid 11) := box17503_11_gram1075_leftRows.map Grid.ofRows
private theorem box17503_11_gram1075_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1074_left 0 0 1 8 (114613570270901) false = box17503_11_gram1075_left := by decide +kernel

private def box17503_11_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1074_left 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1075_right : Option (Grid 11) := box17503_11_gram1075_rightRows.map Grid.ofRows
private theorem box17503_11_gram1075_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1074_left 0 0 1 8 (114613570270901) true = box17503_11_gram1075_right := by decide +kernel

private def box17503_11_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1075_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580a25050a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_11_gram1076_run0 : Option (Grid 11) := box17503_11_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1076_run0_eq : (box17503_11_gram1075_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580a25050a8918484a1a381a08190818031)) = box17503_11_gram1076_run0 := by decide +kernel

private def box17503_11_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1076_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580))).map Grid.toRows)
private def box17503_11_gram1076_run8 : Option (Grid 11) := box17503_11_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1076_run8_eq : (box17503_11_gram1076_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580)) = box17503_11_gram1076_run8 := by decide +kernel

private def box17503_11_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1076_run8.bind (run row17503Orientation.signs 7 0xa940a920a285905292a182a021a0))).map Grid.toRows)
private def box17503_11_gram1076_run16 : Option (Grid 11) := box17503_11_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1076_run16_eq : (box17503_11_gram1076_run8.bind (run row17503Orientation.signs 7 0xa940a920a285905292a182a021a0)) = box17503_11_gram1076_run16 := by decide +kernel

private theorem box17503_11_gram1076_run : box17503_11_gram1075_left.bind (run row17503Orientation.signs 23 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580a25050a8918484a1a381a08190818031) = box17503_11_gram1076_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580a25050a8918484a1a381a08190818031 box17503_11_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580 box17503_11_gram1076_run8_eq (box17503_11_gram1076_run16_eq))

def box17503_11_gram1076 : Tree 11 := .close 23 0xa940a920a285905292a182a021a0a285a943938143819081408182a09580a25050a8918484a1a381a08190818031
private theorem box17503_11_gram1076_checked : box17503_11_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1075_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1076_run (by decide +kernel)

private def box17503_11_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1075_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251215053a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1077_run0 : Option (Grid 11) := box17503_11_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1077_run0_eq : (box17503_11_gram1075_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251215053a851a850a884a1a381a0818031)) = box17503_11_gram1077_run0 := by decide +kernel

private def box17503_11_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1077_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251))).map Grid.toRows)
private def box17503_11_gram1077_run8 : Option (Grid 11) := box17503_11_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1077_run8_eq : (box17503_11_gram1077_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251)) = box17503_11_gram1077_run8 := by decide +kernel

private def box17503_11_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1077_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28591a4))).map Grid.toRows)
private def box17503_11_gram1077_run16 : Option (Grid 11) := box17503_11_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1077_run16_eq : (box17503_11_gram1077_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a28591a4)) = box17503_11_gram1077_run16 := by decide +kernel

private theorem box17503_11_gram1077_run : box17503_11_gram1075_right.bind (run row17503Orientation.signs 23 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251215053a851a850a884a1a381a0818031) = box17503_11_gram1077_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251215053a851a850a884a1a381a0818031 box17503_11_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251 box17503_11_gram1077_run8_eq (box17503_11_gram1077_run16_eq))

def box17503_11_gram1077 : Tree 11 := .close 23 0x809490a2905292a121a0a28591a4a94382a0954354a1938143814081a251215053a851a850a884a1a381a0818031
private theorem box17503_11_gram1077_checked : box17503_11_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1075_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1077_run (by decide +kernel)

def box17503_11_gram1075 : Tree 11 := .split 0 0x0 1 8 (114613570270901) box17503_11_gram1076 box17503_11_gram1077
private theorem box17503_11_gram1075_checked : box17503_11_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1074_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1075_run box17503_11_gram1075_left_eq box17503_11_gram1075_right_eq box17503_11_gram1076_checked box17503_11_gram1077_checked

private def box17503_11_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1074_right.bind (run row17503Orientation.signs 7 0x91a4a98053a884a1a381a081a031))).map Grid.toRows)
private def box17503_11_gram1078_run0 : Option (Grid 11) := box17503_11_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1078_run0_eq : (box17503_11_gram1074_right.bind (run row17503Orientation.signs 7 0x91a4a98053a884a1a381a081a031)) = box17503_11_gram1078_run0 := by decide +kernel

private theorem box17503_11_gram1078_run : box17503_11_gram1074_right.bind (run row17503Orientation.signs 7 0x91a4a98053a884a1a381a081a031) = box17503_11_gram1078_run0 :=
  box17503_11_gram1078_run0_eq

private def box17503_11_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1078_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1078_left : Option (Grid 11) := box17503_11_gram1078_leftRows.map Grid.ofRows
private theorem box17503_11_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1078_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1078_left := by decide +kernel

private def box17503_11_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1078_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1078_right : Option (Grid 11) := box17503_11_gram1078_rightRows.map Grid.ofRows
private theorem box17503_11_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1078_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1078_right := by decide +kernel

private def box17503_11_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1078_left.bind (run row17503Orientation.signs 8 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a25050a886a787a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1079_run0 : Option (Grid 11) := box17503_11_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1079_run0_eq : (box17503_11_gram1078_left.bind (run row17503Orientation.signs 8 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a25050a886a787a184a1a981a381a0818031)) = box17503_11_gram1079_run0 := by decide +kernel

private def box17503_11_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1079_run0.bind (run row17503Orientation.signs 8 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a250))).map Grid.toRows)
private def box17503_11_gram1079_run8 : Option (Grid 11) := box17503_11_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1079_run8_eq : (box17503_11_gram1079_run0.bind (run row17503Orientation.signs 8 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a250)) = box17503_11_gram1079_run8 := by decide +kernel

private def box17503_11_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1079_run8.bind (run row17503Orientation.signs 8 0xa241218082402130321032a94296a285a94392a1938182a042a021a06480))).map Grid.toRows)
private def box17503_11_gram1079_run16 : Option (Grid 11) := box17503_11_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1079_run16_eq : (box17503_11_gram1079_run8.bind (run row17503Orientation.signs 8 0xa241218082402130321032a94296a285a94392a1938182a042a021a06480)) = box17503_11_gram1079_run16 := by decide +kernel

private def box17503_11_gram1079_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1079_run16.bind (run row17503Orientation.signs 7 0xa241218082402130321032a94296))).map Grid.toRows)
private def box17503_11_gram1079_run24 : Option (Grid 11) := box17503_11_gram1079_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1079_run24_eq : (box17503_11_gram1079_run16.bind (run row17503Orientation.signs 7 0xa241218082402130321032a94296)) = box17503_11_gram1079_run24 := by decide +kernel

private theorem box17503_11_gram1079_run : box17503_11_gram1078_left.bind (run row17503Orientation.signs 31 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a25050a886a787a184a1a981a381a0818031) = box17503_11_gram1079_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a25050a886a787a184a1a981a381a0818031 box17503_11_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a250 box17503_11_gram1079_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa241218082402130321032a94296a285a94392a1938182a042a021a06480 box17503_11_gram1079_run16_eq (box17503_11_gram1079_run24_eq)))

def box17503_11_gram1079 : Tree 11 := .close 31 0xa241218082402130321032a94296a285a94392a1938182a042a021a0648093a8a28591a460524381408182a0a25050a886a787a184a1a981a381a0818031
private theorem box17503_11_gram1079_checked : box17503_11_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1078_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1079_run (by decide +kernel)

private def box17503_11_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1078_right.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1080_run0 : Option (Grid 11) := box17503_11_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1080_run0_eq : (box17503_11_gram1078_right.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3a94387a184a1a38193814381a0818031)) = box17503_11_gram1080_run0 := by decide +kernel

private def box17503_11_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1080_run0.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3))).map Grid.toRows)
private def box17503_11_gram1080_run8 : Option (Grid 11) := box17503_11_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1080_run8_eq : (box17503_11_gram1080_run0.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3)) = box17503_11_gram1080_run8 := by decide +kernel

private def box17503_11_gram1080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1080_run8.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a8))).map Grid.toRows)
private def box17503_11_gram1080_run16 : Option (Grid 11) := box17503_11_gram1080_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1080_run16_eq : (box17503_11_gram1080_run8.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a8)) = box17503_11_gram1080_run16 := by decide +kernel

private def box17503_11_gram1080_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1080_run16.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3))).map Grid.toRows)
private def box17503_11_gram1080_run24 : Option (Grid 11) := box17503_11_gram1080_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1080_run24_eq : (box17503_11_gram1080_run16.bind (run row17503Orientation.signs 8 0x5042429692a3a253a251648021503210519891a454a3)) = box17503_11_gram1080_run24 := by decide +kernel

private def box17503_11_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1080_run24.bind (run row17503Orientation.signs 3 0x5042429692a3))).map Grid.toRows)
private def box17503_11_gram1080_run32 : Option (Grid 11) := box17503_11_gram1080_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1080_run32_eq : (box17503_11_gram1080_run24.bind (run row17503Orientation.signs 3 0x5042429692a3)) = box17503_11_gram1080_run32 := by decide +kernel

private theorem box17503_11_gram1080_run : box17503_11_gram1078_right.bind (run row17503Orientation.signs 35 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3a94387a184a1a38193814381a0818031) = box17503_11_gram1080_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3a94387a184a1a38193814381a0818031 box17503_11_gram1080_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3 box17503_11_gram1080_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a8 box17503_11_gram1080_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x5042429692a3a253a251648021503210519891a454a3 box17503_11_gram1080_run24_eq (box17503_11_gram1080_run32_eq))))

def box17503_11_gram1080 : Tree 11 := .close 35 0x5042429692a3a253a251648021503210519891a454a3a94360529381438140814251215095a853a891a851a850a886a751a495a354a3a94387a184a1a38193814381a0818031
private theorem box17503_11_gram1080_checked : box17503_11_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1078_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1080_run (by decide +kernel)

def box17503_11_gram1078 : Tree 11 := .split 7 0x91a4a98053a884a1a381a081a031 1 8 (114613570270901) box17503_11_gram1079 box17503_11_gram1080
private theorem box17503_11_gram1078_checked : box17503_11_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1074_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1078_run box17503_11_gram1078_left_eq box17503_11_gram1078_right_eq box17503_11_gram1079_checked box17503_11_gram1080_checked

def box17503_11_gram1074 : Tree 11 := .split 2 0x903191a8 1 10 (161947168607978) box17503_11_gram1075 box17503_11_gram1078
private theorem box17503_11_gram1074_checked : box17503_11_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1066_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1074_run box17503_11_gram1074_left_eq box17503_11_gram1074_right_eq box17503_11_gram1075_checked box17503_11_gram1078_checked

def box17503_11_gram1066 : Tree 11 := .split 4 0x938191a4a9818031 8 10 (-112041907122223) box17503_11_gram1067 box17503_11_gram1074
private theorem box17503_11_gram1066_checked : box17503_11_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1065_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1066_run box17503_11_gram1066_left_eq box17503_11_gram1066_right_eq box17503_11_gram1067_checked box17503_11_gram1074_checked

private def box17503_11_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1065_right.bind (run row17503Orientation.signs 8 0x504353a854a354a14381a371903153a891a87183518387a184a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1081_run0 : Option (Grid 11) := box17503_11_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1081_run0_eq : (box17503_11_gram1065_right.bind (run row17503Orientation.signs 8 0x504353a854a354a14381a371903153a891a87183518387a184a140a1a3819381a0818031)) = box17503_11_gram1081_run0 := by decide +kernel

private def box17503_11_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1081_run0.bind (run row17503Orientation.signs 8 0x504353a854a354a14381a371903153a891a87183))).map Grid.toRows)
private def box17503_11_gram1081_run8 : Option (Grid 11) := box17503_11_gram1081_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1081_run8_eq : (box17503_11_gram1081_run0.bind (run row17503Orientation.signs 8 0x504353a854a354a14381a371903153a891a87183)) = box17503_11_gram1081_run8 := by decide +kernel

private def box17503_11_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1081_run8.bind (run row17503Orientation.signs 2 0x504353a8))).map Grid.toRows)
private def box17503_11_gram1081_run16 : Option (Grid 11) := box17503_11_gram1081_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1081_run16_eq : (box17503_11_gram1081_run8.bind (run row17503Orientation.signs 2 0x504353a8)) = box17503_11_gram1081_run16 := by decide +kernel

private theorem box17503_11_gram1081_run : box17503_11_gram1065_right.bind (run row17503Orientation.signs 18 0x504353a854a354a14381a371903153a891a87183518387a184a140a1a3819381a0818031) = box17503_11_gram1081_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x504353a854a354a14381a371903153a891a87183518387a184a140a1a3819381a0818031 box17503_11_gram1081_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x504353a854a354a14381a371903153a891a87183 box17503_11_gram1081_run8_eq (box17503_11_gram1081_run16_eq))

private def box17503_11_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1081_run16 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram1081_left : Option (Grid 11) := box17503_11_gram1081_leftRows.map Grid.ofRows
private theorem box17503_11_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1081_run16 0 0 8 10 (-112041907122223) false = box17503_11_gram1081_left := by decide +kernel

private def box17503_11_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1081_run16 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram1081_right : Option (Grid 11) := box17503_11_gram1081_rightRows.map Grid.ofRows
private theorem box17503_11_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1081_run16 0 0 8 10 (-112041907122223) true = box17503_11_gram1081_right := by decide +kernel

private def box17503_11_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1081_left.bind (run row17503Orientation.signs 7 0x91a495a39381a94191a8718387a1))).map Grid.toRows)
private def box17503_11_gram1082_run0 : Option (Grid 11) := box17503_11_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1082_run0_eq : (box17503_11_gram1081_left.bind (run row17503Orientation.signs 7 0x91a495a39381a94191a8718387a1)) = box17503_11_gram1082_run0 := by decide +kernel

private theorem box17503_11_gram1082_run : box17503_11_gram1081_left.bind (run row17503Orientation.signs 7 0x91a495a39381a94191a8718387a1) = box17503_11_gram1082_run0 :=
  box17503_11_gram1082_run0_eq

private def box17503_11_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1082_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1082_left : Option (Grid 11) := box17503_11_gram1082_leftRows.map Grid.ofRows
private theorem box17503_11_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1082_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1082_left := by decide +kernel

private def box17503_11_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1082_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1082_right : Option (Grid 11) := box17503_11_gram1082_rightRows.map Grid.ofRows
private theorem box17503_11_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1082_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1082_right := by decide +kernel

private def box17503_11_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1082_left.bind (run row17503Orientation.signs 8 0x61946480867161946480867195a8619484916052a94164a950a891a484a140a1a941a031))).map Grid.toRows)
private def box17503_11_gram1083_run0 : Option (Grid 11) := box17503_11_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1083_run0_eq : (box17503_11_gram1082_left.bind (run row17503Orientation.signs 8 0x61946480867161946480867195a8619484916052a94164a950a891a484a140a1a941a031)) = box17503_11_gram1083_run0 := by decide +kernel

private def box17503_11_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1083_run0.bind (run row17503Orientation.signs 8 0x61946480867161946480867195a8619484916052))).map Grid.toRows)
private def box17503_11_gram1083_run8 : Option (Grid 11) := box17503_11_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1083_run8_eq : (box17503_11_gram1083_run0.bind (run row17503Orientation.signs 8 0x61946480867161946480867195a8619484916052)) = box17503_11_gram1083_run8 := by decide +kernel

private def box17503_11_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1083_run8.bind (run row17503Orientation.signs 2 0x61946480))).map Grid.toRows)
private def box17503_11_gram1083_run16 : Option (Grid 11) := box17503_11_gram1083_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1083_run16_eq : (box17503_11_gram1083_run8.bind (run row17503Orientation.signs 2 0x61946480)) = box17503_11_gram1083_run16 := by decide +kernel

private theorem box17503_11_gram1083_run : box17503_11_gram1082_left.bind (run row17503Orientation.signs 18 0x61946480867161946480867195a8619484916052a94164a950a891a484a140a1a941a031) = box17503_11_gram1083_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x61946480867161946480867195a8619484916052a94164a950a891a484a140a1a941a031 box17503_11_gram1083_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x61946480867161946480867195a8619484916052 box17503_11_gram1083_run8_eq (box17503_11_gram1083_run16_eq))

private def box17503_11_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1083_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1083_left : Option (Grid 11) := box17503_11_gram1083_leftRows.map Grid.ofRows
private theorem box17503_11_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1083_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1083_left := by decide +kernel

private def box17503_11_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1083_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1083_right : Option (Grid 11) := box17503_11_gram1083_rightRows.map Grid.ofRows
private theorem box17503_11_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1083_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1083_right := by decide +kernel

private def box17503_11_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1083_left.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198608484a18491a0819081408186718031))).map Grid.toRows)
private def box17503_11_gram1084_run0 : Option (Grid 11) := box17503_11_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1084_run0_eq : (box17503_11_gram1083_left.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198608484a18491a0819081408186718031)) = box17503_11_gram1084_run0 := by decide +kernel

private def box17503_11_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1084_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198))).map Grid.toRows)
private def box17503_11_gram1084_run8 : Option (Grid 11) := box17503_11_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1084_run8_eq : (box17503_11_gram1084_run0.bind (run row17503Orientation.signs 8 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198)) = box17503_11_gram1084_run8 := by decide +kernel

private def box17503_11_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1084_run8.bind (run row17503Orientation.signs 8 0x9062605292a16081a251869021506520612050986194))).map Grid.toRows)
private def box17503_11_gram1084_run16 : Option (Grid 11) := box17503_11_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1084_run16_eq : (box17503_11_gram1084_run8.bind (run row17503Orientation.signs 8 0x9062605292a16081a251869021506520612050986194)) = box17503_11_gram1084_run16 := by decide +kernel

private def box17503_11_gram1084_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1084_run16.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_11_gram1084_run24 : Option (Grid 11) := box17503_11_gram1084_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1084_run24_eq : (box17503_11_gram1084_run16.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_11_gram1084_run24 := by decide +kernel

private theorem box17503_11_gram1084_run : box17503_11_gram1083_left.bind (run row17503Orientation.signs 27 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198608484a18491a0819081408186718031) = box17503_11_gram1084_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198608484a18491a0819081408186718031 box17503_11_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198 box17503_11_gram1084_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a16081a251869021506520612050986194 box17503_11_gram1084_run16_eq (box17503_11_gram1084_run24_eq)))

def box17503_11_gram1084 : Tree 11 := .close 27 0x9062605292a16081a2518690215065206120509861949062605292a1a2516480215050a85198608484a18491a0819081408186718031
private theorem box17503_11_gram1084_checked : box17503_11_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1083_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1084_run (by decide +kernel)

private def box17503_11_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1083_right.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a850a85198608487a184a1a08186718031))).map Grid.toRows)
private def box17503_11_gram1085_run0 : Option (Grid 11) := box17503_11_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1085_run0_eq : (box17503_11_gram1083_right.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a850a85198608487a184a1a08186718031)) = box17503_11_gram1085_run0 := by decide +kernel

private def box17503_11_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1085_run0.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a8))).map Grid.toRows)
private def box17503_11_gram1085_run8 : Option (Grid 11) := box17503_11_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1085_run8_eq : (box17503_11_gram1085_run0.bind (run row17503Orientation.signs 8 0x9062605292a190816571a251215075a861a851a8)) = box17503_11_gram1085_run8 := by decide +kernel

private def box17503_11_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1085_run8.bind (run row17503Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box17503_11_gram1085_run16 : Option (Grid 11) := box17503_11_gram1085_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1085_run16_eq : (box17503_11_gram1085_run8.bind (run row17503Orientation.signs 2 0x90626052)) = box17503_11_gram1085_run16 := by decide +kernel

private theorem box17503_11_gram1085_run : box17503_11_gram1083_right.bind (run row17503Orientation.signs 18 0x9062605292a190816571a251215075a861a851a850a85198608487a184a1a08186718031) = box17503_11_gram1085_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9062605292a190816571a251215075a861a851a850a85198608487a184a1a08186718031 box17503_11_gram1085_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9062605292a190816571a251215075a861a851a8 box17503_11_gram1085_run8_eq (box17503_11_gram1085_run16_eq))

def box17503_11_gram1085 : Tree 11 := .close 18 0x9062605292a190816571a251215075a861a851a850a85198608487a184a1a08186718031
private theorem box17503_11_gram1085_checked : box17503_11_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1083_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1085_run (by decide +kernel)

def box17503_11_gram1083 : Tree 11 := .split 18 0x61946480867161946480867195a8619484916052a94164a950a891a484a140a1a941a031 1 8 (138831440114157) box17503_11_gram1084 box17503_11_gram1085
private theorem box17503_11_gram1083_checked : box17503_11_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1082_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1083_run box17503_11_gram1083_left_eq box17503_11_gram1083_right_eq box17503_11_gram1084_checked box17503_11_gram1085_checked

private def box17503_11_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1082_right.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a454a387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_11_gram1086_run0 : Option (Grid 11) := box17503_11_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1086_run0_eq : (box17503_11_gram1082_right.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a454a387a184a140a1a981a081a371a031)) = box17503_11_gram1086_run0 := by decide +kernel

private def box17503_11_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1086_run0.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a4))).map Grid.toRows)
private def box17503_11_gram1086_run8 : Option (Grid 11) := box17503_11_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1086_run8_eq : (box17503_11_gram1086_run0.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a4)) = box17503_11_gram1086_run8 := by decide +kernel

private def box17503_11_gram1086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1086_run8.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a8))).map Grid.toRows)
private def box17503_11_gram1086_run16 : Option (Grid 11) := box17503_11_gram1086_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1086_run16_eq : (box17503_11_gram1086_run8.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a8)) = box17503_11_gram1086_run16 := by decide +kernel

private def box17503_11_gram1086_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1086_run16.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a39781))).map Grid.toRows)
private def box17503_11_gram1086_run24 : Option (Grid 11) := box17503_11_gram1086_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1086_run24_eq : (box17503_11_gram1086_run16.bind (run row17503Orientation.signs 8 0x72917261725121808240213042968295329591a4619495a39781)) = box17503_11_gram1086_run24 := by decide +kernel

private def box17503_11_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1086_run24.bind (run row17503Orientation.signs 5 0x72917261725121808240))).map Grid.toRows)
private def box17503_11_gram1086_run32 : Option (Grid 11) := box17503_11_gram1086_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1086_run32_eq : (box17503_11_gram1086_run24.bind (run row17503Orientation.signs 5 0x72917261725121808240)) = box17503_11_gram1086_run32 := by decide +kernel

private theorem box17503_11_gram1086_run : box17503_11_gram1082_right.bind (run row17503Orientation.signs 37 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a454a387a184a140a1a981a081a371a031) = box17503_11_gram1086_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a454a387a184a140a1a981a081a371a031 box17503_11_gram1086_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a4 box17503_11_gram1086_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a8 box17503_11_gram1086_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x72917261725121808240213042968295329591a4619495a39781 box17503_11_gram1086_run24_eq (box17503_11_gram1086_run32_eq))))

def box17503_11_gram1086 : Tree 11 := .close 37 0x72917261725121808240213042968295329591a4619495a397819381927172514251a9416480215097a875a853a891a851a850a886a791a451a454a387a184a140a1a981a081a371a031
private theorem box17503_11_gram1086_checked : box17503_11_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1082_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1086_run (by decide +kernel)

def box17503_11_gram1082 : Tree 11 := .split 7 0x91a495a39381a94191a8718387a1 1 10 (161947168607978) box17503_11_gram1083 box17503_11_gram1086
private theorem box17503_11_gram1082_checked : box17503_11_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1081_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1082_run box17503_11_gram1082_left_eq box17503_11_gram1082_right_eq box17503_11_gram1083_checked box17503_11_gram1086_checked

private def box17503_11_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1081_right.bind (run row17503Orientation.signs 5 0x938191a4a94153a891a8))).map Grid.toRows)
private def box17503_11_gram1087_run0 : Option (Grid 11) := box17503_11_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1087_run0_eq : (box17503_11_gram1081_right.bind (run row17503Orientation.signs 5 0x938191a4a94153a891a8)) = box17503_11_gram1087_run0 := by decide +kernel

private theorem box17503_11_gram1087_run : box17503_11_gram1081_right.bind (run row17503Orientation.signs 5 0x938191a4a94153a891a8) = box17503_11_gram1087_run0 :=
  box17503_11_gram1087_run0_eq

private def box17503_11_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1087_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1087_left : Option (Grid 11) := box17503_11_gram1087_leftRows.map Grid.ofRows
private theorem box17503_11_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1087_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1087_left := by decide +kernel

private def box17503_11_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1087_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1087_right : Option (Grid 11) := box17503_11_gram1087_rightRows.map Grid.ofRows
private theorem box17503_11_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1087_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1087_right := by decide +kernel

private def box17503_11_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1087_left.bind (run row17503Orientation.signs 8 0x95a86052a94150a891a495a340a1a371a941a031))).map Grid.toRows)
private def box17503_11_gram1088_run0 : Option (Grid 11) := box17503_11_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1088_run0_eq : (box17503_11_gram1087_left.bind (run row17503Orientation.signs 8 0x95a86052a94150a891a495a340a1a371a941a031)) = box17503_11_gram1088_run0 := by decide +kernel

private def box17503_11_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1088_run0.bind (run row17503Orientation.signs 2 0x95a86052))).map Grid.toRows)
private def box17503_11_gram1088_run8 : Option (Grid 11) := box17503_11_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1088_run8_eq : (box17503_11_gram1088_run0.bind (run row17503Orientation.signs 2 0x95a86052)) = box17503_11_gram1088_run8 := by decide +kernel

private theorem box17503_11_gram1088_run : box17503_11_gram1087_left.bind (run row17503Orientation.signs 10 0x95a86052a94150a891a495a340a1a371a941a031) = box17503_11_gram1088_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x95a86052a94150a891a495a340a1a371a941a031 box17503_11_gram1088_run0_eq (box17503_11_gram1088_run8_eq)

private def box17503_11_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1088_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1088_left : Option (Grid 11) := box17503_11_gram1088_leftRows.map Grid.ofRows
private theorem box17503_11_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1088_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1088_left := by decide +kernel

private def box17503_11_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1088_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1088_right : Option (Grid 11) := box17503_11_gram1088_rightRows.map Grid.ofRows
private theorem box17503_11_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1088_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1088_right := by decide +kernel

private def box17503_11_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1088_left.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081a25150a8519886a784a19381a0818031))).map Grid.toRows)
private def box17503_11_gram1089_run0 : Option (Grid 11) := box17503_11_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1089_run0_eq : (box17503_11_gram1088_left.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081a25150a8519886a784a19381a0818031)) = box17503_11_gram1089_run0 := by decide +kernel

private def box17503_11_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1089_run0.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081))).map Grid.toRows)
private def box17503_11_gram1089_run8 : Option (Grid 11) := box17503_11_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1089_run8_eq : (box17503_11_gram1089_run0.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081)) = box17503_11_gram1089_run8 := by decide +kernel

private def box17503_11_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1089_run8.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a06480))).map Grid.toRows)
private def box17503_11_gram1089_run16 : Option (Grid 11) := box17503_11_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1089_run16_eq : (box17503_11_gram1089_run8.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a06480)) = box17503_11_gram1089_run16 := by decide +kernel

private def box17503_11_gram1089_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1089_run16.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296))).map Grid.toRows)
private def box17503_11_gram1089_run24 : Option (Grid 11) := box17503_11_gram1089_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1089_run24_eq : (box17503_11_gram1089_run16.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296)) = box17503_11_gram1089_run24 := by decide +kernel

private def box17503_11_gram1089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1089_run24.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a9))).map Grid.toRows)
private def box17503_11_gram1089_run32 : Option (Grid 11) := box17503_11_gram1089_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1089_run32_eq : (box17503_11_gram1089_run24.bind (run row17503Orientation.signs 8 0x21a7a28521a44293927172618240324042302130612032a9)) = box17503_11_gram1089_run32 := by decide +kernel

private def box17503_11_gram1089_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1089_run32.bind (run row17503Orientation.signs 4 0x21a7a28521a44293))).map Grid.toRows)
private def box17503_11_gram1089_run40 : Option (Grid 11) := box17503_11_gram1089_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1089_run40_eq : (box17503_11_gram1089_run32.bind (run row17503Orientation.signs 4 0x21a7a28521a44293)) = box17503_11_gram1089_run40 := by decide +kernel

private theorem box17503_11_gram1089_run : box17503_11_gram1088_left.bind (run row17503Orientation.signs 44 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081a25150a8519886a784a19381a0818031) = box17503_11_gram1089_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081a25150a8519886a784a19381a0818031 box17503_11_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081 box17503_11_gram1089_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a06480 box17503_11_gram1089_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296 box17503_11_gram1089_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7a28521a44293927172618240324042302130612032a9 box17503_11_gram1089_run32_eq (box17503_11_gram1089_run40_eq)))))

def box17503_11_gram1089 : Tree 11 := .close 44 0x21a7a28521a44293927172618240324042302130612032a94296a285928542508240324095a84296619492a197819381a251425182a064802150519891a4a943605254a143814081a25150a8519886a784a19381a0818031
private theorem box17503_11_gram1089_checked : box17503_11_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1088_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1089_run (by decide +kernel)

private def box17503_11_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1088_right.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a850a886a7718387a184a18491a0818031))).map Grid.toRows)
private def box17503_11_gram1090_run0 : Option (Grid 11) := box17503_11_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1090_run0_eq : (box17503_11_gram1088_right.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a850a886a7718387a184a18491a0818031)) = box17503_11_gram1090_run0 := by decide +kernel

private def box17503_11_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1090_run0.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a8))).map Grid.toRows)
private def box17503_11_gram1090_run8 : Option (Grid 11) := box17503_11_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1090_run8_eq : (box17503_11_gram1090_run0.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a8)) = box17503_11_gram1090_run8 := by decide +kernel

private def box17503_11_gram1090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1090_run8.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a94164802150))).map Grid.toRows)
private def box17503_11_gram1090_run16 : Option (Grid 11) := box17503_11_gram1090_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1090_run16_eq : (box17503_11_gram1090_run8.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a94164802150)) = box17503_11_gram1090_run16 := by decide +kernel

private def box17503_11_gram1090_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1090_run16.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a461946084))).map Grid.toRows)
private def box17503_11_gram1090_run24 : Option (Grid 11) := box17503_11_gram1090_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1090_run24_eq : (box17503_11_gram1090_run16.bind (run row17503Orientation.signs 8 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a461946084)) = box17503_11_gram1090_run24 := by decide +kernel

private def box17503_11_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1090_run24.bind (run row17503Orientation.signs 8 0x6052608165718690652061205098619460849062605286716571))).map Grid.toRows)
private def box17503_11_gram1090_run32 : Option (Grid 11) := box17503_11_gram1090_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1090_run32_eq : (box17503_11_gram1090_run24.bind (run row17503Orientation.signs 8 0x6052608165718690652061205098619460849062605286716571)) = box17503_11_gram1090_run32 := by decide +kernel

private def box17503_11_gram1090_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1090_run32.bind (run row17503Orientation.signs 5 0x60526081657186906520))).map Grid.toRows)
private def box17503_11_gram1090_run40 : Option (Grid 11) := box17503_11_gram1090_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1090_run40_eq : (box17503_11_gram1090_run32.bind (run row17503Orientation.signs 5 0x60526081657186906520)) = box17503_11_gram1090_run40 := by decide +kernel

private theorem box17503_11_gram1090_run : box17503_11_gram1088_right.bind (run row17503Orientation.signs 45 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a850a886a7718387a184a18491a0818031) = box17503_11_gram1090_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a850a886a7718387a184a18491a0818031 box17503_11_gram1090_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a8 box17503_11_gram1090_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a94164802150 box17503_11_gram1090_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a461946084 box17503_11_gram1090_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x6052608165718690652061205098619460849062605286716571 box17503_11_gram1090_run32_eq (box17503_11_gram1090_run40_eq)))))

def box17503_11_gram1090 : Tree 11 := .close 45 0x605260816571869065206120509861946084906260528671657164802150612095a8519891a46194608475a192a190818671a251a941648021506120519891a4619460528491648091a850a886a7718387a184a18491a0818031
private theorem box17503_11_gram1090_checked : box17503_11_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1088_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1090_run (by decide +kernel)

def box17503_11_gram1088 : Tree 11 := .split 10 0x95a86052a94150a891a495a340a1a371a941a031 1 8 (138831440114157) box17503_11_gram1089 box17503_11_gram1090
private theorem box17503_11_gram1088_checked : box17503_11_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1087_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1088_run box17503_11_gram1088_left_eq box17503_11_gram1088_right_eq box17503_11_gram1089_checked box17503_11_gram1090_checked

private def box17503_11_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1087_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a791a4718387a184a140a1a981a081a031))).map Grid.toRows)
private def box17503_11_gram1091_run0 : Option (Grid 11) := box17503_11_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1091_run0_eq : (box17503_11_gram1087_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a791a4718387a184a140a1a981a081a031)) = box17503_11_gram1091_run0 := by decide +kernel

private def box17503_11_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1091_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a7))).map Grid.toRows)
private def box17503_11_gram1091_run8 : Option (Grid 11) := box17503_11_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1091_run8_eq : (box17503_11_gram1091_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a7)) = box17503_11_gram1091_run8 := by decide +kernel

private def box17503_11_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1091_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052))).map Grid.toRows)
private def box17503_11_gram1091_run16 : Option (Grid 11) := box17503_11_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1091_run16_eq : (box17503_11_gram1091_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052)) = box17503_11_gram1091_run16 := by decide +kernel

private def box17503_11_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1091_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a941))).map Grid.toRows)
private def box17503_11_gram1091_run24 : Option (Grid 11) := box17503_11_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1091_run24_eq : (box17503_11_gram1091_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429642539381438192714251a941)) = box17503_11_gram1091_run24 := by decide +kernel

private def box17503_11_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1091_run24.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_11_gram1091_run32 : Option (Grid 11) := box17503_11_gram1091_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1091_run32_eq : (box17503_11_gram1091_run24.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_11_gram1091_run32 := by decide +kernel

private theorem box17503_11_gram1091_run : box17503_11_gram1087_right.bind (run row17503Orientation.signs 36 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a791a4718387a184a140a1a981a081a031) = box17503_11_gram1091_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a791a4718387a184a140a1a981a081a031 box17503_11_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a7 box17503_11_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052 box17503_11_gram1091_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a2858240429642539381438192714251a941 box17503_11_gram1091_run24_eq (box17503_11_gram1091_run32_eq))))

def box17503_11_gram1091 : Tree 11 := .close 36 0x312032a921a9a2858240429642539381438192714251a9416480215053a8519891a495a354a36052849197814381a371a94191a850a886a791a4718387a184a140a1a981a081a031
private theorem box17503_11_gram1091_checked : box17503_11_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1087_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1091_run (by decide +kernel)

def box17503_11_gram1087 : Tree 11 := .split 5 0x938191a4a94153a891a8 1 10 (161947168607978) box17503_11_gram1088 box17503_11_gram1091
private theorem box17503_11_gram1087_checked : box17503_11_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1081_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1087_run box17503_11_gram1087_left_eq box17503_11_gram1087_right_eq box17503_11_gram1088_checked box17503_11_gram1091_checked

def box17503_11_gram1081 : Tree 11 := .split 18 0x504353a854a354a14381a371903153a891a87183518387a184a140a1a3819381a0818031 8 10 (-112041907122223) box17503_11_gram1082 box17503_11_gram1087
private theorem box17503_11_gram1081_checked : box17503_11_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1065_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1081_run box17503_11_gram1081_left_eq box17503_11_gram1081_right_eq box17503_11_gram1082_checked box17503_11_gram1087_checked

def box17503_11_gram1065 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1066 box17503_11_gram1081
theorem box17503_11_gram1065_checked : box17503_11_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1055_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1065_run box17503_11_gram1065_left_eq box17503_11_gram1065_right_eq box17503_11_gram1066_checked box17503_11_gram1081_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
