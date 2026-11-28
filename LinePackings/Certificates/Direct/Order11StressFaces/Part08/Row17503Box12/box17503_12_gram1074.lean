module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram976_right.bind (run row17503Orientation.signs 4 0x91a451a487a1a371))).map Grid.toRows)
private def box17503_12_gram1074_run0 : Option (Grid 11) := box17503_12_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1074_run0_eq : (box17503_12_gram976_right.bind (run row17503Orientation.signs 4 0x91a451a487a1a371)) = box17503_12_gram1074_run0 := by decide +kernel

private theorem box17503_12_gram1074_run : box17503_12_gram976_right.bind (run row17503Orientation.signs 4 0x91a451a487a1a371) = box17503_12_gram1074_run0 :=
  box17503_12_gram1074_run0_eq

private def box17503_12_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1074_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram1074_left : Option (Grid 11) := box17503_12_gram1074_leftRows.map Grid.ofRows
private theorem box17503_12_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1074_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram1074_left := by decide +kernel

private def box17503_12_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1074_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram1074_right : Option (Grid 11) := box17503_12_gram1074_rightRows.map Grid.ofRows
private theorem box17503_12_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1074_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram1074_right := by decide +kernel

private def box17503_12_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1074_left.bind (run row17503Orientation.signs 8 0x64a961a995a895a39381a941a31075a853a891a8a28587a1a081))).map Grid.toRows)
private def box17503_12_gram1075_run0 : Option (Grid 11) := box17503_12_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1075_run0_eq : (box17503_12_gram1074_left.bind (run row17503Orientation.signs 8 0x64a961a995a895a39381a941a31075a853a891a8a28587a1a081)) = box17503_12_gram1075_run0 := by decide +kernel

private def box17503_12_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1075_run0.bind (run row17503Orientation.signs 5 0x64a961a995a895a39381))).map Grid.toRows)
private def box17503_12_gram1075_run8 : Option (Grid 11) := box17503_12_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1075_run8_eq : (box17503_12_gram1075_run0.bind (run row17503Orientation.signs 5 0x64a961a995a895a39381)) = box17503_12_gram1075_run8 := by decide +kernel

private theorem box17503_12_gram1075_run : box17503_12_gram1074_left.bind (run row17503Orientation.signs 13 0x64a961a995a895a39381a941a31075a853a891a8a28587a1a081) = box17503_12_gram1075_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a961a995a895a39381a941a31075a853a891a8a28587a1a081 box17503_12_gram1075_run0_eq (box17503_12_gram1075_run8_eq)

private def box17503_12_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1075_run8 0 0 1 8 (172172680086009) false).map Grid.toRows)
private def box17503_12_gram1075_left : Option (Grid 11) := box17503_12_gram1075_leftRows.map Grid.ofRows
private theorem box17503_12_gram1075_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1075_run8 0 0 1 8 (172172680086009) false = box17503_12_gram1075_left := by decide +kernel

private def box17503_12_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1075_run8 0 0 1 8 (172172680086009) true).map Grid.toRows)
private def box17503_12_gram1075_right : Option (Grid 11) := box17503_12_gram1075_rightRows.map Grid.ofRows
private theorem box17503_12_gram1075_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1075_run8 0 0 1 8 (172172680086009) true = box17503_12_gram1075_right := by decide +kernel

private def box17503_12_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1075_left.bind (run row17503Orientation.signs 8 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a843819031a3105198718384a1a0818031))).map Grid.toRows)
private def box17503_12_gram1076_run0 : Option (Grid 11) := box17503_12_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1076_run0_eq : (box17503_12_gram1075_left.bind (run row17503Orientation.signs 8 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a843819031a3105198718384a1a0818031)) = box17503_12_gram1076_run0 := by decide +kernel

private def box17503_12_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1076_run0.bind (run row17503Orientation.signs 8 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a8))).map Grid.toRows)
private def box17503_12_gram1076_run8 : Option (Grid 11) := box17503_12_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1076_run8_eq : (box17503_12_gram1076_run0.bind (run row17503Orientation.signs 8 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a8)) = box17503_12_gram1076_run8 := by decide +kernel

private def box17503_12_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1076_run8.bind (run row17503Orientation.signs 8 0x6052a6816571619464806052657161946480605286716571619464806052867165716194))).map Grid.toRows)
private def box17503_12_gram1076_run16 : Option (Grid 11) := box17503_12_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1076_run16_eq : (box17503_12_gram1076_run8.bind (run row17503Orientation.signs 8 0x6052a6816571619464806052657161946480605286716571619464806052867165716194)) = box17503_12_gram1076_run16 := by decide +kernel

private def box17503_12_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1076_run16.bind (run row17503Orientation.signs 8 0x6052a68165716194648060526571619464806052))).map Grid.toRows)
private def box17503_12_gram1076_run24 : Option (Grid 11) := box17503_12_gram1076_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1076_run24_eq : (box17503_12_gram1076_run16.bind (run row17503Orientation.signs 8 0x6052a68165716194648060526571619464806052)) = box17503_12_gram1076_run24 := by decide +kernel

private def box17503_12_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1076_run24.bind (run row17503Orientation.signs 2 0x6052a681))).map Grid.toRows)
private def box17503_12_gram1076_run32 : Option (Grid 11) := box17503_12_gram1076_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1076_run32_eq : (box17503_12_gram1076_run24.bind (run row17503Orientation.signs 2 0x6052a681)) = box17503_12_gram1076_run32 := by decide +kernel

private theorem box17503_12_gram1076_run : box17503_12_gram1075_left.bind (run row17503Orientation.signs 34 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a843819031a3105198718384a1a0818031) = box17503_12_gram1076_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a843819031a3105198718384a1a0818031 box17503_12_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a8 box17503_12_gram1076_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x6052a6816571619464806052657161946480605286716571619464806052867165716194 box17503_12_gram1076_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x6052a68165716194648060526571619464806052 box17503_12_gram1076_run24_eq (box17503_12_gram1076_run32_eq))))

private def box17503_12_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1076_run32 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1076_left : Option (Grid 11) := box17503_12_gram1076_leftRows.map Grid.ofRows
private theorem box17503_12_gram1076_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1076_run32 0 0 1 10 (137670265682877) false = box17503_12_gram1076_left := by decide +kernel

private def box17503_12_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1076_run32 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1076_right : Option (Grid 11) := box17503_12_gram1076_rightRows.map Grid.ofRows
private theorem box17503_12_gram1076_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1076_run32 0 0 1 10 (137670265682877) true = box17503_12_gram1076_right := by decide +kernel

private def box17503_12_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1076_left.bind (run row17503Orientation.signs 8 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a184a154a192a140a1a6718671a9416480))).map Grid.toRows)
private def box17503_12_gram1077_run0 : Option (Grid 11) := box17503_12_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1077_run0_eq : (box17503_12_gram1076_left.bind (run row17503Orientation.signs 8 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a184a154a192a140a1a6718671a9416480)) = box17503_12_gram1077_run0 := by decide +kernel

private def box17503_12_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1077_run0.bind (run row17503Orientation.signs 8 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a1))).map Grid.toRows)
private def box17503_12_gram1077_run8 : Option (Grid 11) := box17503_12_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1077_run8_eq : (box17503_12_gram1077_run0.bind (run row17503Orientation.signs 8 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a1)) = box17503_12_gram1077_run8 := by decide +kernel

private def box17503_12_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1077_run8.bind (run row17503Orientation.signs 8 0x765165215160216061502150613065205098619460849062506260526571))).map Grid.toRows)
private def box17503_12_gram1077_run16 : Option (Grid 11) := box17503_12_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1077_run16_eq : (box17503_12_gram1077_run8.bind (run row17503Orientation.signs 8 0x765165215160216061502150613065205098619460849062506260526571)) = box17503_12_gram1077_run16 := by decide +kernel

private def box17503_12_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1077_run16.bind (run row17503Orientation.signs 7 0x7651652151602160615021506130))).map Grid.toRows)
private def box17503_12_gram1077_run24 : Option (Grid 11) := box17503_12_gram1077_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1077_run24_eq : (box17503_12_gram1077_run16.bind (run row17503Orientation.signs 7 0x7651652151602160615021506130)) = box17503_12_gram1077_run24 := by decide +kernel

private theorem box17503_12_gram1077_run : box17503_12_gram1076_left.bind (run row17503Orientation.signs 31 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a184a154a192a140a1a6718671a9416480) = box17503_12_gram1077_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a184a154a192a140a1a6718671a9416480 box17503_12_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a1 box17503_12_gram1077_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x765165215160216061502150613065205098619460849062506260526571 box17503_12_gram1077_run16_eq (box17503_12_gram1077_run24_eq)))

def box17503_12_gram1077 : Tree 11 := .close 31 0x765165215160216061502150613065205098619460849062506260526571648086a963a995a861946084508475a184a154a192a140a1a6718671a9416480
private theorem box17503_12_gram1077_checked : box17503_12_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1076_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1077_run (by decide +kernel)

private def box17503_12_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1076_right.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_12_gram1078_run0 : Option (Grid 11) := box17503_12_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1078_run0_eq : (box17503_12_gram1076_right.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_12_gram1078_run0 := by decide +kernel

private theorem box17503_12_gram1078_run : box17503_12_gram1076_right.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_12_gram1078_run0 :=
  box17503_12_gram1078_run0_eq

def box17503_12_gram1078 : Tree 11 := .close 2 0x91a891a4
private theorem box17503_12_gram1078_checked : box17503_12_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1076_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1078_run (by decide +kernel)

def box17503_12_gram1076 : Tree 11 := .split 34 0x6052a6816571619464806052657161946480605286716571619464806052867165716194648060528671657161945031403153a843819031a3105198718384a1a0818031 1 10 (137670265682877) box17503_12_gram1077 box17503_12_gram1078
private theorem box17503_12_gram1076_checked : box17503_12_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1075_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1076_run box17503_12_gram1076_left_eq box17503_12_gram1076_right_eq box17503_12_gram1077_checked box17503_12_gram1078_checked

private def box17503_12_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1075_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_12_gram1079_run0 : Option (Grid 11) := box17503_12_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1079_run0_eq : (box17503_12_gram1075_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_12_gram1079_run0 := by decide +kernel

private theorem box17503_12_gram1079_run : box17503_12_gram1075_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_12_gram1079_run0 :=
  box17503_12_gram1079_run0_eq

def box17503_12_gram1079 : Tree 11 := .close 1 0xa081
private theorem box17503_12_gram1079_checked : box17503_12_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1075_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1079_run (by decide +kernel)

def box17503_12_gram1075 : Tree 11 := .split 13 0x64a961a995a895a39381a941a31075a853a891a8a28587a1a081 1 8 (172172680086009) box17503_12_gram1076 box17503_12_gram1079
private theorem box17503_12_gram1075_checked : box17503_12_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1074_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1075_run box17503_12_gram1075_left_eq box17503_12_gram1075_right_eq box17503_12_gram1076_checked box17503_12_gram1079_checked

private theorem box17503_12_gram1080_run : box17503_12_gram1074_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1074_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1074_right

private def box17503_12_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1074_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram1080_left : Option (Grid 11) := box17503_12_gram1080_leftRows.map Grid.ofRows
private theorem box17503_12_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1074_right 0 0 1 8 (175674654394200) false = box17503_12_gram1080_left := by decide +kernel

private def box17503_12_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1074_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram1080_right : Option (Grid 11) := box17503_12_gram1080_rightRows.map Grid.ofRows
private theorem box17503_12_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1074_right 0 0 1 8 (175674654394200) true = box17503_12_gram1080_right := by decide +kernel

private def box17503_12_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1080_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram1081_run0 : Option (Grid 11) := box17503_12_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1081_run0_eq : (box17503_12_gram1080_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1081_run0 := by decide +kernel

private theorem box17503_12_gram1081_run : box17503_12_gram1080_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1081_run0 :=
  box17503_12_gram1081_run0_eq

private def box17503_12_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1081_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1081_left : Option (Grid 11) := box17503_12_gram1081_leftRows.map Grid.ofRows
private theorem box17503_12_gram1081_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1081_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1081_left := by decide +kernel

private def box17503_12_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1081_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1081_right : Option (Grid 11) := box17503_12_gram1081_rightRows.map Grid.ofRows
private theorem box17503_12_gram1081_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1081_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1081_right := by decide +kernel

private def box17503_12_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1081_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_12_gram1082_run0 : Option (Grid 11) := box17503_12_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1082_run0_eq : (box17503_12_gram1081_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram1082_run0 := by decide +kernel

private theorem box17503_12_gram1082_run : box17503_12_gram1081_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram1082_run0 :=
  box17503_12_gram1082_run0_eq

private def box17503_12_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1082_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1082_left : Option (Grid 11) := box17503_12_gram1082_leftRows.map Grid.ofRows
private theorem box17503_12_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1082_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram1082_left := by decide +kernel

private def box17503_12_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1082_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1082_right : Option (Grid 11) := box17503_12_gram1082_rightRows.map Grid.ofRows
private theorem box17503_12_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1082_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram1082_right := by decide +kernel

private def box17503_12_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1082_left.bind (run row17503Orientation.signs 8 0x75a15198619464a995a8954354a193814381a941903153a891a861a851a8718387a184a1))).map Grid.toRows)
private def box17503_12_gram1083_run0 : Option (Grid 11) := box17503_12_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1083_run0_eq : (box17503_12_gram1082_left.bind (run row17503Orientation.signs 8 0x75a15198619464a995a8954354a193814381a941903153a891a861a851a8718387a184a1)) = box17503_12_gram1083_run0 := by decide +kernel

private def box17503_12_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1083_run0.bind (run row17503Orientation.signs 8 0x75a15198619464a995a8954354a193814381a941))).map Grid.toRows)
private def box17503_12_gram1083_run8 : Option (Grid 11) := box17503_12_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1083_run8_eq : (box17503_12_gram1083_run0.bind (run row17503Orientation.signs 8 0x75a15198619464a995a8954354a193814381a941)) = box17503_12_gram1083_run8 := by decide +kernel

private def box17503_12_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1083_run8.bind (run row17503Orientation.signs 2 0x75a15198))).map Grid.toRows)
private def box17503_12_gram1083_run16 : Option (Grid 11) := box17503_12_gram1083_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1083_run16_eq : (box17503_12_gram1083_run8.bind (run row17503Orientation.signs 2 0x75a15198)) = box17503_12_gram1083_run16 := by decide +kernel

private theorem box17503_12_gram1083_run : box17503_12_gram1082_left.bind (run row17503Orientation.signs 18 0x75a15198619464a995a8954354a193814381a941903153a891a861a851a8718387a184a1) = box17503_12_gram1083_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x75a15198619464a995a8954354a193814381a941903153a891a861a851a8718387a184a1 box17503_12_gram1083_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x75a15198619464a995a8954354a193814381a941 box17503_12_gram1083_run8_eq (box17503_12_gram1083_run16_eq))

private def box17503_12_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1083_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1083_left : Option (Grid 11) := box17503_12_gram1083_leftRows.map Grid.ofRows
private theorem box17503_12_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1083_run16 0 0 1 8 (163608991697155) false = box17503_12_gram1083_left := by decide +kernel

private def box17503_12_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1083_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1083_right : Option (Grid 11) := box17503_12_gram1083_rightRows.map Grid.ofRows
private theorem box17503_12_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1083_run16 0 0 1 8 (163608991697155) true = box17503_12_gram1083_right := by decide +kernel

private def box17503_12_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1083_left.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671503153a85198718384a1a38190818031))).map Grid.toRows)
private def box17503_12_gram1084_run0 : Option (Grid 11) := box17503_12_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1084_run0_eq : (box17503_12_gram1083_left.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671503153a85198718384a1a38190818031)) = box17503_12_gram1084_run0 := by decide +kernel

private def box17503_12_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1084_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671))).map Grid.toRows)
private def box17503_12_gram1084_run8 : Option (Grid 11) := box17503_12_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1084_run8_eq : (box17503_12_gram1084_run0.bind (run row17503Orientation.signs 8 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671)) = box17503_12_gram1084_run8 := by decide +kernel

private def box17503_12_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1084_run8.bind (run row17503Orientation.signs 8 0x806460526571869064808630612063105098907661946052657164806120))).map Grid.toRows)
private def box17503_12_gram1084_run16 : Option (Grid 11) := box17503_12_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1084_run16_eq : (box17503_12_gram1084_run8.bind (run row17503Orientation.signs 8 0x806460526571869064808630612063105098907661946052657164806120)) = box17503_12_gram1084_run16 := by decide +kernel

private def box17503_12_gram1084_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1084_run16.bind (run row17503Orientation.signs 7 0x8064605265718690648086306120))).map Grid.toRows)
private def box17503_12_gram1084_run24 : Option (Grid 11) := box17503_12_gram1084_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1084_run24_eq : (box17503_12_gram1084_run16.bind (run row17503Orientation.signs 7 0x8064605265718690648086306120)) = box17503_12_gram1084_run24 := by decide +kernel

private theorem box17503_12_gram1084_run : box17503_12_gram1083_left.bind (run row17503Orientation.signs 31 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671503153a85198718384a1a38190818031) = box17503_12_gram1084_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671503153a85198718384a1a38190818031 box17503_12_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671 box17503_12_gram1084_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x806460526571869064808630612063105098907661946052657164806120 box17503_12_gram1084_run16_eq (box17503_12_gram1084_run24_eq)))

def box17503_12_gram1084 : Tree 11 := .close 31 0x80646052657186906480863061206310509890766194605265716480612060526571403197a175a1438170818671503153a85198718384a1a38190818031
private theorem box17503_12_gram1084_checked : box17503_12_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1083_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1084_run (by decide +kernel)

private def box17503_12_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1083_right.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a184a140a1a981a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1085_run0 : Option (Grid 11) := box17503_12_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run0_eq : (box17503_12_gram1083_right.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a184a140a1a981a3814381a08184318031)) = box17503_12_gram1085_run0 := by decide +kernel

private def box17503_12_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run0.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a1))).map Grid.toRows)
private def box17503_12_gram1085_run8 : Option (Grid 11) := box17503_12_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run8_eq : (box17503_12_gram1085_run0.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a1)) = box17503_12_gram1085_run8 := by decide +kernel

private def box17503_12_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run8.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a94150314031))).map Grid.toRows)
private def box17503_12_gram1085_run16 : Option (Grid 11) := box17503_12_gram1085_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run16_eq : (box17503_12_gram1085_run8.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a94150314031)) = box17503_12_gram1085_run16 := by decide +kernel

private def box17503_12_gram1085_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run16.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a1))).map Grid.toRows)
private def box17503_12_gram1085_run24 : Option (Grid 11) := box17503_12_gram1085_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run24_eq : (box17503_12_gram1085_run16.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a1)) = box17503_12_gram1085_run24 := by decide +kernel

private def box17503_12_gram1085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run24.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a2515031403164802150))).map Grid.toRows)
private def box17503_12_gram1085_run32 : Option (Grid 11) := box17503_12_gram1085_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run32_eq : (box17503_12_gram1085_run24.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a2515031403164802150)) = box17503_12_gram1085_run32 := by decide +kernel

private def box17503_12_gram1085_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run32.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3))).map Grid.toRows)
private def box17503_12_gram1085_run40 : Option (Grid 11) := box17503_12_gram1085_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run40_eq : (box17503_12_gram1085_run32.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130612063103210519832956194608492a3)) = box17503_12_gram1085_run40 := by decide +kernel

private def box17503_12_gram1085_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run40.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130))).map Grid.toRows)
private def box17503_12_gram1085_run48 : Option (Grid 11) := box17503_12_gram1085_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run48_eq : (box17503_12_gram1085_run40.bind (run row17503Orientation.signs 8 0x80648654605254a165716521648086302130)) = box17503_12_gram1085_run48 := by decide +kernel

private def box17503_12_gram1085_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1085_run48.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_12_gram1085_run56 : Option (Grid 11) := box17503_12_gram1085_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1085_run56_eq : (box17503_12_gram1085_run48.bind (run row17503Orientation.signs 1 0x8064)) = box17503_12_gram1085_run56 := by decide +kernel

private theorem box17503_12_gram1085_run : box17503_12_gram1083_right.bind (run row17503Orientation.signs 57 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a184a140a1a981a3814381a08184318031) = box17503_12_gram1085_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a184a140a1a981a3814381a08184318031 box17503_12_gram1085_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a1 box17503_12_gram1085_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a94150314031 box17503_12_gram1085_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a1 box17503_12_gram1085_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a2515031403164802150 box17503_12_gram1085_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x80648654605254a165716521648086302130612063103210519832956194608492a3 box17503_12_gram1085_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x80648654605254a165716521648086302130 box17503_12_gram1085_run48_eq (box17503_12_gram1085_run56_eq)))))))

def box17503_12_gram1085 : Tree 11 := .close 57 0x80648654605254a165716521648086302130612063103210519832956194608492a3605286716571a251503140316480215061a995a893a8519861945043605275a154a19381438186716571a9415031403164a995a853a891a861a851a8519887a184a140a1a981a3814381a08184318031
private theorem box17503_12_gram1085_checked : box17503_12_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1083_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1085_run (by decide +kernel)

def box17503_12_gram1083 : Tree 11 := .split 18 0x75a15198619464a995a8954354a193814381a941903153a891a861a851a8718387a184a1 1 8 (163608991697155) box17503_12_gram1084 box17503_12_gram1085
private theorem box17503_12_gram1083_checked : box17503_12_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1082_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1083_run box17503_12_gram1083_left_eq box17503_12_gram1083_right_eq box17503_12_gram1084_checked box17503_12_gram1085_checked

private def box17503_12_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1082_right.bind (run row17503Orientation.signs 5 0x54a1903153a891a851a8))).map Grid.toRows)
private def box17503_12_gram1086_run0 : Option (Grid 11) := box17503_12_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1086_run0_eq : (box17503_12_gram1082_right.bind (run row17503Orientation.signs 5 0x54a1903153a891a851a8)) = box17503_12_gram1086_run0 := by decide +kernel

private theorem box17503_12_gram1086_run : box17503_12_gram1082_right.bind (run row17503Orientation.signs 5 0x54a1903153a891a851a8) = box17503_12_gram1086_run0 :=
  box17503_12_gram1086_run0_eq

private def box17503_12_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1086_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1086_left : Option (Grid 11) := box17503_12_gram1086_leftRows.map Grid.ofRows
private theorem box17503_12_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1086_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1086_left := by decide +kernel

private def box17503_12_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1086_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1086_right : Option (Grid 11) := box17503_12_gram1086_rightRows.map Grid.ofRows
private theorem box17503_12_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1086_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1086_right := by decide +kernel

private def box17503_12_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1086_left.bind (run row17503Orientation.signs 3 0xa031a3818031))).map Grid.toRows)
private def box17503_12_gram1087_run0 : Option (Grid 11) := box17503_12_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1087_run0_eq : (box17503_12_gram1086_left.bind (run row17503Orientation.signs 3 0xa031a3818031)) = box17503_12_gram1087_run0 := by decide +kernel

private theorem box17503_12_gram1087_run : box17503_12_gram1086_left.bind (run row17503Orientation.signs 3 0xa031a3818031) = box17503_12_gram1087_run0 :=
  box17503_12_gram1087_run0_eq

private def box17503_12_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1087_run0 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram1087_left : Option (Grid 11) := box17503_12_gram1087_leftRows.map Grid.ofRows
private theorem box17503_12_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1087_run0 0 0 8 10 (-106602408630173) false = box17503_12_gram1087_left := by decide +kernel

private def box17503_12_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1087_run0 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram1087_right : Option (Grid 11) := box17503_12_gram1087_rightRows.map Grid.ofRows
private theorem box17503_12_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1087_run0 0 0 8 10 (-106602408630173) true = box17503_12_gram1087_right := by decide +kernel

private def box17503_12_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1087_left.bind (run row17503Orientation.signs 8 0x60522150504354a193814381408153a891a851a8718387a184a1a381))).map Grid.toRows)
private def box17503_12_gram1088_run0 : Option (Grid 11) := box17503_12_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1088_run0_eq : (box17503_12_gram1087_left.bind (run row17503Orientation.signs 8 0x60522150504354a193814381408153a891a851a8718387a184a1a381)) = box17503_12_gram1088_run0 := by decide +kernel

private def box17503_12_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1088_run0.bind (run row17503Orientation.signs 6 0x60522150504354a193814381))).map Grid.toRows)
private def box17503_12_gram1088_run8 : Option (Grid 11) := box17503_12_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1088_run8_eq : (box17503_12_gram1088_run0.bind (run row17503Orientation.signs 6 0x60522150504354a193814381)) = box17503_12_gram1088_run8 := by decide +kernel

private theorem box17503_12_gram1088_run : box17503_12_gram1087_left.bind (run row17503Orientation.signs 14 0x60522150504354a193814381408153a891a851a8718387a184a1a381) = box17503_12_gram1088_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x60522150504354a193814381408153a891a851a8718387a184a1a381 box17503_12_gram1088_run0_eq (box17503_12_gram1088_run8_eq)

private def box17503_12_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1088_run8 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1088_left : Option (Grid 11) := box17503_12_gram1088_leftRows.map Grid.ofRows
private theorem box17503_12_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1088_run8 0 0 1 10 (131456694272336) false = box17503_12_gram1088_left := by decide +kernel

private def box17503_12_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1088_run8 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1088_right : Option (Grid 11) := box17503_12_gram1088_rightRows.map Grid.ofRows
private theorem box17503_12_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1088_run8 0 0 1 10 (131456694272336) true = box17503_12_gram1088_right := by decide +kernel

private def box17503_12_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1088_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a081a251a941))).map Grid.toRows)
private def box17503_12_gram1089_run0 : Option (Grid 11) := box17503_12_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1089_run0_eq : (box17503_12_gram1088_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a051a897a175a1a081a251a941)) = box17503_12_gram1089_run0 := by decide +kernel

private def box17503_12_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1089_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a251))).map Grid.toRows)
private def box17503_12_gram1089_run8 : Option (Grid 11) := box17503_12_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1089_run8_eq : (box17503_12_gram1089_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a251)) = box17503_12_gram1089_run8 := by decide +kernel

private theorem box17503_12_gram1089_run : box17503_12_gram1088_left.bind (run row17503Orientation.signs 13 0x312032a921a99276a251725121a051a897a175a1a081a251a941) = box17503_12_gram1089_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a99276a251725121a051a897a175a1a081a251a941 box17503_12_gram1089_run0_eq (box17503_12_gram1089_run8_eq)

def box17503_12_gram1089 : Tree 11 := .close 13 0x312032a921a99276a251725121a051a897a175a1a081a251a941
private theorem box17503_12_gram1089_checked : box17503_12_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1088_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1089_run (by decide +kernel)

private def box17503_12_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1088_right.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a184a154a140a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_12_gram1090_run0 : Option (Grid 11) := box17503_12_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run0_eq : (box17503_12_gram1088_right.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a184a154a140a1a381a081a251a941a031)) = box17503_12_gram1090_run0 := by decide +kernel

private def box17503_12_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1090_run0.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a1))).map Grid.toRows)
private def box17503_12_gram1090_run8 : Option (Grid 11) := box17503_12_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run8_eq : (box17503_12_gram1090_run0.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a1)) = box17503_12_gram1090_run8 := by decide +kernel

private def box17503_12_gram1090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1090_run8.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a8))).map Grid.toRows)
private def box17503_12_gram1090_run16 : Option (Grid 11) := box17503_12_gram1090_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run16_eq : (box17503_12_gram1090_run8.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a8)) = box17503_12_gram1090_run16 := by decide +kernel

private def box17503_12_gram1090_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1090_run16.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1))).map Grid.toRows)
private def box17503_12_gram1090_run24 : Option (Grid 11) := box17503_12_gram1090_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run24_eq : (box17503_12_gram1090_run16.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1)) = box17503_12_gram1090_run24 := by decide +kernel

private def box17503_12_gram1090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1090_run24.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a251725132512130612032107296))).map Grid.toRows)
private def box17503_12_gram1090_run32 : Option (Grid 11) := box17503_12_gram1090_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run32_eq : (box17503_12_gram1090_run24.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a2717261a251725132512130612032107296)) = box17503_12_gram1090_run32 := by decide +kernel

private def box17503_12_gram1090_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1090_run32.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a271))).map Grid.toRows)
private def box17503_12_gram1090_run40 : Option (Grid 11) := box17503_12_gram1090_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run40_eq : (box17503_12_gram1090_run32.bind (run row17503Orientation.signs 8 0x60946084645365926092637290729762605292a186716571a271)) = box17503_12_gram1090_run40 := by decide +kernel

private def box17503_12_gram1090_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1090_run40.bind (run row17503Orientation.signs 5 0x60946084645365926092))).map Grid.toRows)
private def box17503_12_gram1090_run48 : Option (Grid 11) := box17503_12_gram1090_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1090_run48_eq : (box17503_12_gram1090_run40.bind (run row17503Orientation.signs 5 0x60946084645365926092)) = box17503_12_gram1090_run48 := by decide +kernel

private theorem box17503_12_gram1090_run : box17503_12_gram1088_right.bind (run row17503Orientation.signs 53 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a184a154a140a1a381a081a251a941a031) = box17503_12_gram1090_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a184a154a140a1a381a081a251a941a031 box17503_12_gram1090_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a1 box17503_12_gram1090_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a8 box17503_12_gram1090_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1 box17503_12_gram1090_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x60946084645365926092637290729762605292a186716571a2717261a251725132512130612032107296 box17503_12_gram1090_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x60946084645365926092637290729762605292a186716571a271 box17503_12_gram1090_run40_eq (box17503_12_gram1090_run48_eq))))))

def box17503_12_gram1090 : Tree 11 := .close 53 0x60946084645365926092637290729762605292a186716571a2717261a25172513251213061203210729692766194605297a175a154a192a170a1438190817251325121a0648053a891a851a890a886a791a47183504387a175a184a154a140a1a381a081a251a941a031
private theorem box17503_12_gram1090_checked : box17503_12_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1088_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1090_run (by decide +kernel)

def box17503_12_gram1088 : Tree 11 := .split 14 0x60522150504354a193814381408153a891a851a8718387a184a1a381 1 10 (131456694272336) box17503_12_gram1089 box17503_12_gram1090
private theorem box17503_12_gram1088_checked : box17503_12_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1087_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1088_run box17503_12_gram1088_left_eq box17503_12_gram1088_right_eq box17503_12_gram1089_checked box17503_12_gram1090_checked

private def box17503_12_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1087_right.bind (run row17503Orientation.signs 8 0x87a575a171836120a28582a021a0605293814381a251a941215051a850a884a1a081))).map Grid.toRows)
private def box17503_12_gram1091_run0 : Option (Grid 11) := box17503_12_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1091_run0_eq : (box17503_12_gram1087_right.bind (run row17503Orientation.signs 8 0x87a575a171836120a28582a021a0605293814381a251a941215051a850a884a1a081)) = box17503_12_gram1091_run0 := by decide +kernel

private def box17503_12_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1091_run0.bind (run row17503Orientation.signs 8 0x87a575a171836120a28582a021a060529381))).map Grid.toRows)
private def box17503_12_gram1091_run8 : Option (Grid 11) := box17503_12_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1091_run8_eq : (box17503_12_gram1091_run0.bind (run row17503Orientation.signs 8 0x87a575a171836120a28582a021a060529381)) = box17503_12_gram1091_run8 := by decide +kernel

private def box17503_12_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1091_run8.bind (run row17503Orientation.signs 1 0x87a5))).map Grid.toRows)
private def box17503_12_gram1091_run16 : Option (Grid 11) := box17503_12_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1091_run16_eq : (box17503_12_gram1091_run8.bind (run row17503Orientation.signs 1 0x87a5)) = box17503_12_gram1091_run16 := by decide +kernel

private theorem box17503_12_gram1091_run : box17503_12_gram1087_right.bind (run row17503Orientation.signs 17 0x87a575a171836120a28582a021a0605293814381a251a941215051a850a884a1a081) = box17503_12_gram1091_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x87a575a171836120a28582a021a0605293814381a251a941215051a850a884a1a081 box17503_12_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x87a575a171836120a28582a021a060529381 box17503_12_gram1091_run8_eq (box17503_12_gram1091_run16_eq))

private def box17503_12_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1091_run16 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1091_left : Option (Grid 11) := box17503_12_gram1091_leftRows.map Grid.ofRows
private theorem box17503_12_gram1091_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1091_run16 0 0 1 10 (131456694272336) false = box17503_12_gram1091_left := by decide +kernel

private def box17503_12_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1091_run16 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1091_right : Option (Grid 11) := box17503_12_gram1091_rightRows.map Grid.ofRows
private theorem box17503_12_gram1091_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1091_run16 0 0 1 10 (131456694272336) true = box17503_12_gram1091_right := by decide +kernel

private def box17503_12_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1091_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183a94375a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1092_run0 : Option (Grid 11) := box17503_12_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1092_run0_eq : (box17503_12_gram1091_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183a94375a184a140a1a381a081a25121a0)) = box17503_12_gram1092_run0 := by decide +kernel

private def box17503_12_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1092_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183))).map Grid.toRows)
private def box17503_12_gram1092_run8 : Option (Grid 11) := box17503_12_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1092_run8_eq : (box17503_12_gram1092_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183)) = box17503_12_gram1092_run8 := by decide +kernel

private def box17503_12_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1092_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a1))).map Grid.toRows)
private def box17503_12_gram1092_run16 : Option (Grid 11) := box17503_12_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1092_run16_eq : (box17503_12_gram1092_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a1)) = box17503_12_gram1092_run16 := by decide +kernel

private def box17503_12_gram1092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1092_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276))).map Grid.toRows)
private def box17503_12_gram1092_run24 : Option (Grid 11) := box17503_12_gram1092_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1092_run24_eq : (box17503_12_gram1092_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a271a2512130321032a993a872969276)) = box17503_12_gram1092_run24 := by decide +kernel

private def box17503_12_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1092_run24.bind (run row17503Orientation.signs 5 0x8094409390a2905292a1))).map Grid.toRows)
private def box17503_12_gram1092_run32 : Option (Grid 11) := box17503_12_gram1092_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1092_run32_eq : (box17503_12_gram1092_run24.bind (run row17503Orientation.signs 5 0x8094409390a2905292a1)) = box17503_12_gram1092_run32 := by decide +kernel

private theorem box17503_12_gram1092_run : box17503_12_gram1091_left.bind (run row17503Orientation.signs 37 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183a94375a184a140a1a381a081a25121a0) = box17503_12_gram1092_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183a94375a184a140a1a381a081a25121a0 box17503_12_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183 box17503_12_gram1092_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a1 box17503_12_gram1092_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390a2905292a1a271a2512130321032a993a872969276 box17503_12_gram1092_run24_eq (box17503_12_gram1092_run32_eq))))

def box17503_12_gram1092 : Tree 11 := .close 37 0x8094409390a2905292a1a271a2512130321032a993a872969276a2857183a9439543976297a187a192a14381a251725182a021a051a887a37183a94375a184a140a1a381a081a25121a0
private theorem box17503_12_gram1092_checked : box17503_12_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1091_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1092_run (by decide +kernel)

private def box17503_12_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1091_right.bind (run row17503Orientation.signs 8 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a37183a94387a175a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1093_run0 : Option (Grid 11) := box17503_12_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1093_run0_eq : (box17503_12_gram1091_right.bind (run row17503Orientation.signs 8 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a37183a94387a175a184a140a1a381a081)) = box17503_12_gram1093_run0 := by decide +kernel

private def box17503_12_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1093_run0.bind (run row17503Orientation.signs 8 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a3))).map Grid.toRows)
private def box17503_12_gram1093_run8 : Option (Grid 11) := box17503_12_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1093_run8_eq : (box17503_12_gram1093_run0.bind (run row17503Orientation.signs 8 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a3)) = box17503_12_gram1093_run8 := by decide +kernel

private def box17503_12_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1093_run8.bind (run row17503Orientation.signs 8 0x312032a99276217661947183a94397a187a193814381a2517251))).map Grid.toRows)
private def box17503_12_gram1093_run16 : Option (Grid 11) := box17503_12_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1093_run16_eq : (box17503_12_gram1093_run8.bind (run row17503Orientation.signs 8 0x312032a99276217661947183a94397a187a193814381a2517251)) = box17503_12_gram1093_run16 := by decide +kernel

private def box17503_12_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1093_run16.bind (run row17503Orientation.signs 5 0x312032a9927621766194))).map Grid.toRows)
private def box17503_12_gram1093_run24 : Option (Grid 11) := box17503_12_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1093_run24_eq : (box17503_12_gram1093_run16.bind (run row17503Orientation.signs 5 0x312032a9927621766194)) = box17503_12_gram1093_run24 := by decide +kernel

private theorem box17503_12_gram1093_run : box17503_12_gram1091_right.bind (run row17503Orientation.signs 29 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a37183a94387a175a184a140a1a381a081) = box17503_12_gram1093_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a37183a94387a175a184a140a1a381a081 box17503_12_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a3 box17503_12_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a99276217661947183a94397a187a193814381a2517251 box17503_12_gram1093_run16_eq (box17503_12_gram1093_run24_eq)))

def box17503_12_gram1093 : Tree 11 := .close 29 0x312032a99276217661947183a94397a187a193814381a251725121a0648064a991a851a886a791a487a37183a94387a175a184a140a1a381a081
private theorem box17503_12_gram1093_checked : box17503_12_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1091_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1093_run (by decide +kernel)

def box17503_12_gram1091 : Tree 11 := .split 17 0x87a575a171836120a28582a021a0605293814381a251a941215051a850a884a1a081 1 10 (131456694272336) box17503_12_gram1092 box17503_12_gram1093
private theorem box17503_12_gram1091_checked : box17503_12_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1087_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1091_run box17503_12_gram1091_left_eq box17503_12_gram1091_right_eq box17503_12_gram1092_checked box17503_12_gram1093_checked

def box17503_12_gram1087 : Tree 11 := .split 3 0xa031a3818031 8 10 (-106602408630173) box17503_12_gram1088 box17503_12_gram1091
private theorem box17503_12_gram1087_checked : box17503_12_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1086_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1087_run box17503_12_gram1087_left_eq box17503_12_gram1087_right_eq box17503_12_gram1088_checked box17503_12_gram1091_checked

private def box17503_12_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1086_right.bind (run row17503Orientation.signs 8 0x619475a154a164a95198a94195a891a87183954387a140a1a98193814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1094_run0 : Option (Grid 11) := box17503_12_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1094_run0_eq : (box17503_12_gram1086_right.bind (run row17503Orientation.signs 8 0x619475a154a164a95198a94195a891a87183954387a140a1a98193814381a08184318031)) = box17503_12_gram1094_run0 := by decide +kernel

private def box17503_12_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1094_run0.bind (run row17503Orientation.signs 8 0x619475a154a164a95198a94195a891a871839543))).map Grid.toRows)
private def box17503_12_gram1094_run8 : Option (Grid 11) := box17503_12_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1094_run8_eq : (box17503_12_gram1094_run0.bind (run row17503Orientation.signs 8 0x619475a154a164a95198a94195a891a871839543)) = box17503_12_gram1094_run8 := by decide +kernel

private def box17503_12_gram1094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1094_run8.bind (run row17503Orientation.signs 2 0x619475a1))).map Grid.toRows)
private def box17503_12_gram1094_run16 : Option (Grid 11) := box17503_12_gram1094_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1094_run16_eq : (box17503_12_gram1094_run8.bind (run row17503Orientation.signs 2 0x619475a1)) = box17503_12_gram1094_run16 := by decide +kernel

private theorem box17503_12_gram1094_run : box17503_12_gram1086_right.bind (run row17503Orientation.signs 18 0x619475a154a164a95198a94195a891a87183954387a140a1a98193814381a08184318031) = box17503_12_gram1094_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x619475a154a164a95198a94195a891a87183954387a140a1a98193814381a08184318031 box17503_12_gram1094_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x619475a154a164a95198a94195a891a871839543 box17503_12_gram1094_run8_eq (box17503_12_gram1094_run16_eq))

private def box17503_12_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1094_run16 0 0 8 10 (-106602408630173) false).map Grid.toRows)
private def box17503_12_gram1094_left : Option (Grid 11) := box17503_12_gram1094_leftRows.map Grid.ofRows
private theorem box17503_12_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1094_run16 0 0 8 10 (-106602408630173) false = box17503_12_gram1094_left := by decide +kernel

private def box17503_12_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1094_run16 0 0 8 10 (-106602408630173) true).map Grid.toRows)
private def box17503_12_gram1094_right : Option (Grid 11) := box17503_12_gram1094_rightRows.map Grid.ofRows
private theorem box17503_12_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1094_run16 0 0 8 10 (-106602408630173) true = box17503_12_gram1094_right := by decide +kernel

private def box17503_12_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1094_left.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a886a77183504387a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1095_run0 : Option (Grid 11) := box17503_12_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1095_run0_eq : (box17503_12_gram1094_left.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a886a77183504387a184a140a1a381a081)) = box17503_12_gram1095_run0 := by decide +kernel

private def box17503_12_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1095_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a8))).map Grid.toRows)
private def box17503_12_gram1095_run8 : Option (Grid 11) := box17503_12_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1095_run8_eq : (box17503_12_gram1095_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a8)) = box17503_12_gram1095_run8 := by decide +kernel

private def box17503_12_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1095_run8.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a16571))).map Grid.toRows)
private def box17503_12_gram1095_run16 : Option (Grid 11) := box17503_12_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1095_run16_eq : (box17503_12_gram1095_run8.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a16571)) = box17503_12_gram1095_run16 := by decide +kernel

private def box17503_12_gram1095_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1095_run16.bind (run row17503Orientation.signs 8 0x86308610631061946084615260528671657164802150612061945043))).map Grid.toRows)
private def box17503_12_gram1095_run24 : Option (Grid 11) := box17503_12_gram1095_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1095_run24_eq : (box17503_12_gram1095_run16.bind (run row17503Orientation.signs 8 0x86308610631061946084615260528671657164802150612061945043)) = box17503_12_gram1095_run24 := by decide +kernel

private def box17503_12_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1095_run24.bind (run row17503Orientation.signs 6 0x863086106310619460846152))).map Grid.toRows)
private def box17503_12_gram1095_run32 : Option (Grid 11) := box17503_12_gram1095_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1095_run32_eq : (box17503_12_gram1095_run24.bind (run row17503Orientation.signs 6 0x863086106310619460846152)) = box17503_12_gram1095_run32 := by decide +kernel

private theorem box17503_12_gram1095_run : box17503_12_gram1094_left.bind (run row17503Orientation.signs 38 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a886a77183504387a184a140a1a381a081) = box17503_12_gram1095_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a886a77183504387a184a140a1a381a081 box17503_12_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a8 box17503_12_gram1095_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a16571 box17503_12_gram1095_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x86308610631061946084615260528671657164802150612061945043 box17503_12_gram1095_run24_eq (box17503_12_gram1095_run32_eq))))

def box17503_12_gram1095 : Tree 11 := .close 38 0x8630861063106194608461526052867165716480215061206194504360528671657140316480605275a1657143515031215053a891a861a851a850a886a77183504387a184a140a1a381a081
private theorem box17503_12_gram1095_checked : box17503_12_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1094_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1095_run (by decide +kernel)

private def box17503_12_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1094_right.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a954a14351a94153a891a861a851a8a381))).map Grid.toRows)
private def box17503_12_gram1096_run0 : Option (Grid 11) := box17503_12_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run0_eq : (box17503_12_gram1094_right.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a954a14351a94153a891a861a851a8a381)) = box17503_12_gram1096_run0 := by decide +kernel

private def box17503_12_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a9))).map Grid.toRows)
private def box17503_12_gram1096_run8 : Option (Grid 11) := box17503_12_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run8_eq : (box17503_12_gram1096_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a9)) = box17503_12_gram1096_run8 := by decide +kernel

private def box17503_12_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052))).map Grid.toRows)
private def box17503_12_gram1096_run16 : Option (Grid 11) := box17503_12_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run16_eq : (box17503_12_gram1096_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052)) = box17503_12_gram1096_run16 := by decide +kernel

private def box17503_12_gram1096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657164808630612063106194605265716480612061946052867165716480612061946052867165716480619460526571648061206052))).map Grid.toRows)
private def box17503_12_gram1096_run24 : Option (Grid 11) := box17503_12_gram1096_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run24_eq : (box17503_12_gram1096_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657164808630612063106194605265716480612061946052867165716480612061946052867165716480619460526571648061206052)) = box17503_12_gram1096_run24 := by decide +kernel

private def box17503_12_gram1096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run24.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571648086306120631061946052657164806120619460528671657164806120619460528671))).map Grid.toRows)
private def box17503_12_gram1096_run32 : Option (Grid 11) := box17503_12_gram1096_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run32_eq : (box17503_12_gram1096_run24.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571648086306120631061946052657164806120619460528671657164806120619460528671)) = box17503_12_gram1096_run32 := by decide +kernel

private def box17503_12_gram1096_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run32.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194))).map Grid.toRows)
private def box17503_12_gram1096_run40 : Option (Grid 11) := box17503_12_gram1096_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run40_eq : (box17503_12_gram1096_run32.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061206310619460526571648061206194)) = box17503_12_gram1096_run40 := by decide +kernel

private def box17503_12_gram1096_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run40.bind (run row17503Orientation.signs 8 0x863086106310619460846052657164808630))).map Grid.toRows)
private def box17503_12_gram1096_run48 : Option (Grid 11) := box17503_12_gram1096_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run48_eq : (box17503_12_gram1096_run40.bind (run row17503Orientation.signs 8 0x863086106310619460846052657164808630)) = box17503_12_gram1096_run48 := by decide +kernel

private def box17503_12_gram1096_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1096_run48.bind (run row17503Orientation.signs 1 0x8630))).map Grid.toRows)
private def box17503_12_gram1096_run56 : Option (Grid 11) := box17503_12_gram1096_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1096_run56_eq : (box17503_12_gram1096_run48.bind (run row17503Orientation.signs 1 0x8630)) = box17503_12_gram1096_run56 := by decide +kernel

private theorem box17503_12_gram1096_run : box17503_12_gram1094_right.bind (run row17503Orientation.signs 57 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a954a14351a94153a891a861a851a8a381) = box17503_12_gram1096_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a954a14351a94153a891a861a851a8a381 box17503_12_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a9 box17503_12_gram1096_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052 box17503_12_gram1096_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x863086106310619460846052657164808630612063106194605265716480612061946052867165716480612061946052867165716480619460526571648061206052 box17503_12_gram1096_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x8630861063106194608460526571648086306120631061946052657164806120619460528671657164806120619460528671 box17503_12_gram1096_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x86308610631061946084605265716480863061206310619460526571648061206194 box17503_12_gram1096_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x863086106310619460846052657164808630 box17503_12_gram1096_run48_eq (box17503_12_gram1096_run56_eq)))))))

def box17503_12_gram1096 : Tree 11 := .close 57 0x86308610631061946084605265716480863061206310619460526571648061206194605286716571648061206194605286716571648061946052657164806120605286716571612060526571612050436052657140312150619450434351403164a954a14351a94153a891a861a851a8a381
private theorem box17503_12_gram1096_checked : box17503_12_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1094_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1096_run (by decide +kernel)

def box17503_12_gram1094 : Tree 11 := .split 18 0x619475a154a164a95198a94195a891a87183954387a140a1a98193814381a08184318031 8 10 (-106602408630173) box17503_12_gram1095 box17503_12_gram1096
private theorem box17503_12_gram1094_checked : box17503_12_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1086_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1094_run box17503_12_gram1094_left_eq box17503_12_gram1094_right_eq box17503_12_gram1095_checked box17503_12_gram1096_checked

def box17503_12_gram1086 : Tree 11 := .split 5 0x54a1903153a891a851a8 1 8 (163608991697155) box17503_12_gram1087 box17503_12_gram1094
private theorem box17503_12_gram1086_checked : box17503_12_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1082_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1086_run box17503_12_gram1086_left_eq box17503_12_gram1086_right_eq box17503_12_gram1087_checked box17503_12_gram1094_checked

def box17503_12_gram1082 : Tree 11 := .split 1 0x84a1 8 10 (-112815980040714) box17503_12_gram1083 box17503_12_gram1086
private theorem box17503_12_gram1082_checked : box17503_12_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1081_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1082_run box17503_12_gram1082_left_eq box17503_12_gram1082_right_eq box17503_12_gram1083_checked box17503_12_gram1086_checked

private def box17503_12_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1081_right.bind (run row17503Orientation.signs 8 0x95a350a19381a941903153a891a891a451a4718387a1a381a081a031))).map Grid.toRows)
private def box17503_12_gram1097_run0 : Option (Grid 11) := box17503_12_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1097_run0_eq : (box17503_12_gram1081_right.bind (run row17503Orientation.signs 8 0x95a350a19381a941903153a891a891a451a4718387a1a381a081a031)) = box17503_12_gram1097_run0 := by decide +kernel

private def box17503_12_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1097_run0.bind (run row17503Orientation.signs 6 0x95a350a19381a941903153a8))).map Grid.toRows)
private def box17503_12_gram1097_run8 : Option (Grid 11) := box17503_12_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1097_run8_eq : (box17503_12_gram1097_run0.bind (run row17503Orientation.signs 6 0x95a350a19381a941903153a8)) = box17503_12_gram1097_run8 := by decide +kernel

private theorem box17503_12_gram1097_run : box17503_12_gram1081_right.bind (run row17503Orientation.signs 14 0x95a350a19381a941903153a891a891a451a4718387a1a381a081a031) = box17503_12_gram1097_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x95a350a19381a941903153a891a891a451a4718387a1a381a081a031 box17503_12_gram1097_run0_eq (box17503_12_gram1097_run8_eq)

private def box17503_12_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1097_run8 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1097_left : Option (Grid 11) := box17503_12_gram1097_leftRows.map Grid.ofRows
private theorem box17503_12_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1097_run8 0 0 8 10 (-112815980040714) false = box17503_12_gram1097_left := by decide +kernel

private def box17503_12_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1097_run8 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1097_right : Option (Grid 11) := box17503_12_gram1097_rightRows.map Grid.ofRows
private theorem box17503_12_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1097_run8 0 0 8 10 (-112815980040714) true = box17503_12_gram1097_right := by decide +kernel

private def box17503_12_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1097_left.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a995a875a891a887a184a140a1a981a381))).map Grid.toRows)
private def box17503_12_gram1098_run0 : Option (Grid 11) := box17503_12_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1098_run0_eq : (box17503_12_gram1097_left.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a995a875a891a887a184a140a1a981a381)) = box17503_12_gram1098_run0 := by decide +kernel

private def box17503_12_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1098_run0.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a9))).map Grid.toRows)
private def box17503_12_gram1098_run8 : Option (Grid 11) := box17503_12_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1098_run8_eq : (box17503_12_gram1098_run0.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a9)) = box17503_12_gram1098_run8 := by decide +kernel

private def box17503_12_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1098_run8.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a9))).map Grid.toRows)
private def box17503_12_gram1098_run16 : Option (Grid 11) := box17503_12_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1098_run16_eq : (box17503_12_gram1098_run8.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a9)) = box17503_12_gram1098_run16 := by decide +kernel

private def box17503_12_gram1098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1098_run16.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084))).map Grid.toRows)
private def box17503_12_gram1098_run24 : Option (Grid 11) := box17503_12_gram1098_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1098_run24_eq : (box17503_12_gram1098_run16.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084)) = box17503_12_gram1098_run24 := by decide +kernel

private def box17503_12_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1098_run24.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986394619460849062))).map Grid.toRows)
private def box17503_12_gram1098_run32 : Option (Grid 11) := box17503_12_gram1098_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1098_run32_eq : (box17503_12_gram1098_run24.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986394619460849062)) = box17503_12_gram1098_run32 := by decide +kernel

private def box17503_12_gram1098_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1098_run32.bind (run row17503Orientation.signs 5 0x90859062506260526081))).map Grid.toRows)
private def box17503_12_gram1098_run40 : Option (Grid 11) := box17503_12_gram1098_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1098_run40_eq : (box17503_12_gram1098_run32.bind (run row17503Orientation.signs 5 0x90859062506260526081)) = box17503_12_gram1098_run40 := by decide +kernel

private theorem box17503_12_gram1098_run : box17503_12_gram1097_left.bind (run row17503Orientation.signs 45 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a995a875a891a887a184a140a1a981a381) = box17503_12_gram1098_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a995a875a891a887a184a140a1a981a381 box17503_12_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a9 box17503_12_gram1098_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a9 box17503_12_gram1098_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084 box17503_12_gram1098_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9085906250626052608165718690613050986394619460849062 box17503_12_gram1098_run32_eq (box17503_12_gram1098_run40_eq)))))

def box17503_12_gram1098 : Tree 11 := .close 45 0x908590625062605260816571869061305098639461946084906260528671657143516480928561946084605254a1867165719031503164a961a995a853a85198619484919381a94164a995a875a891a887a184a140a1a981a381
private theorem box17503_12_gram1098_checked : box17503_12_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1097_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1098_run (by decide +kernel)

private def box17503_12_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1097_right.bind (run row17503Orientation.signs 5 0x619464a995a891a861a8))).map Grid.toRows)
private def box17503_12_gram1099_run0 : Option (Grid 11) := box17503_12_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1099_run0_eq : (box17503_12_gram1097_right.bind (run row17503Orientation.signs 5 0x619464a995a891a861a8)) = box17503_12_gram1099_run0 := by decide +kernel

private theorem box17503_12_gram1099_run : box17503_12_gram1097_right.bind (run row17503Orientation.signs 5 0x619464a995a891a861a8) = box17503_12_gram1099_run0 :=
  box17503_12_gram1099_run0_eq

private def box17503_12_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1099_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1099_left : Option (Grid 11) := box17503_12_gram1099_leftRows.map Grid.ofRows
private theorem box17503_12_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1099_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1099_left := by decide +kernel

private def box17503_12_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1099_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1099_right : Option (Grid 11) := box17503_12_gram1099_rightRows.map Grid.ofRows
private theorem box17503_12_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1099_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1099_right := by decide +kernel

private def box17503_12_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1099_left.bind (run row17503Orientation.signs 8 0x6052867150a851987183a08190818031))).map Grid.toRows)
private def box17503_12_gram1100_run0 : Option (Grid 11) := box17503_12_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1100_run0_eq : (box17503_12_gram1099_left.bind (run row17503Orientation.signs 8 0x6052867150a851987183a08190818031)) = box17503_12_gram1100_run0 := by decide +kernel

private theorem box17503_12_gram1100_run : box17503_12_gram1099_left.bind (run row17503Orientation.signs 8 0x6052867150a851987183a08190818031) = box17503_12_gram1100_run0 :=
  box17503_12_gram1100_run0_eq

private def box17503_12_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1100_run0 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1100_left : Option (Grid 11) := box17503_12_gram1100_leftRows.map Grid.ofRows
private theorem box17503_12_gram1100_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1100_run0 0 0 1 10 (143883837093418) false = box17503_12_gram1100_left := by decide +kernel

private def box17503_12_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1100_run0 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1100_right : Option (Grid 11) := box17503_12_gram1100_rightRows.map Grid.ofRows
private theorem box17503_12_gram1100_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1100_run0 0 0 1 10 (143883837093418) true = box17503_12_gram1100_right := by decide +kernel

private def box17503_12_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1100_left.bind (run row17503Orientation.signs 8 0x4096907660846052657186906480612090766194605265716480215050a897a175a184a170a140a1a031))).map Grid.toRows)
private def box17503_12_gram1101_run0 : Option (Grid 11) := box17503_12_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1101_run0_eq : (box17503_12_gram1100_left.bind (run row17503Orientation.signs 8 0x4096907660846052657186906480612090766194605265716480215050a897a175a184a170a140a1a031)) = box17503_12_gram1101_run0 := by decide +kernel

private def box17503_12_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1101_run0.bind (run row17503Orientation.signs 8 0x4096907660846052657186906480612090766194605265716480))).map Grid.toRows)
private def box17503_12_gram1101_run8 : Option (Grid 11) := box17503_12_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1101_run8_eq : (box17503_12_gram1101_run0.bind (run row17503Orientation.signs 8 0x4096907660846052657186906480612090766194605265716480)) = box17503_12_gram1101_run8 := by decide +kernel

private def box17503_12_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1101_run8.bind (run row17503Orientation.signs 5 0x40969076608460526571))).map Grid.toRows)
private def box17503_12_gram1101_run16 : Option (Grid 11) := box17503_12_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1101_run16_eq : (box17503_12_gram1101_run8.bind (run row17503Orientation.signs 5 0x40969076608460526571)) = box17503_12_gram1101_run16 := by decide +kernel

private theorem box17503_12_gram1101_run : box17503_12_gram1100_left.bind (run row17503Orientation.signs 21 0x4096907660846052657186906480612090766194605265716480215050a897a175a184a170a140a1a031) = box17503_12_gram1101_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4096907660846052657186906480612090766194605265716480215050a897a175a184a170a140a1a031 box17503_12_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4096907660846052657186906480612090766194605265716480 box17503_12_gram1101_run8_eq (box17503_12_gram1101_run16_eq))

def box17503_12_gram1101 : Tree 11 := .close 21 0x4096907660846052657186906480612090766194605265716480215050a897a175a184a170a140a1a031
private theorem box17503_12_gram1101_checked : box17503_12_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1100_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1101_run (by decide +kernel)

private def box17503_12_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1100_right.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a791a4608487a175a184a140a1a081a031))).map Grid.toRows)
private def box17503_12_gram1102_run0 : Option (Grid 11) := box17503_12_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1102_run0_eq : (box17503_12_gram1100_right.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a791a4608487a175a184a140a1a081a031)) = box17503_12_gram1102_run0 := by decide +kernel

private def box17503_12_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1102_run0.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a7))).map Grid.toRows)
private def box17503_12_gram1102_run8 : Option (Grid 11) := box17503_12_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1102_run8_eq : (box17503_12_gram1102_run0.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a7)) = box17503_12_gram1102_run8 := by decide +kernel

private def box17503_12_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1102_run8.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098619460849062605275a192a16571a251))).map Grid.toRows)
private def box17503_12_gram1102_run16 : Option (Grid 11) := box17503_12_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1102_run16_eq : (box17503_12_gram1102_run8.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098619460849062605275a192a16571a251)) = box17503_12_gram1102_run16 := by decide +kernel

private def box17503_12_gram1102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1102_run16.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098))).map Grid.toRows)
private def box17503_12_gram1102_run24 : Option (Grid 11) := box17503_12_gram1102_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1102_run24_eq : (box17503_12_gram1102_run16.bind (run row17503Orientation.signs 8 0x60526081657186906520612051985098)) = box17503_12_gram1102_run24 := by decide +kernel

private theorem box17503_12_gram1102_run : box17503_12_gram1100_right.bind (run row17503Orientation.signs 32 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a791a4608487a175a184a140a1a081a031) = box17503_12_gram1102_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a791a4608487a175a184a140a1a081a031 box17503_12_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a7 box17503_12_gram1102_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x60526081657186906520612051985098619460849062605275a192a16571a251 box17503_12_gram1102_run16_eq (box17503_12_gram1102_run24_eq)))

def box17503_12_gram1102 : Tree 11 := .close 32 0x60526081657186906520612051985098619460849062605275a192a16571a2516480215091a861a851a850a8519886a791a4608487a175a184a140a1a081a031
private theorem box17503_12_gram1102_checked : box17503_12_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1100_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1102_run (by decide +kernel)

def box17503_12_gram1100 : Tree 11 := .split 8 0x6052867150a851987183a08190818031 1 10 (143883837093418) box17503_12_gram1101 box17503_12_gram1102
private theorem box17503_12_gram1100_checked : box17503_12_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1099_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1100_run box17503_12_gram1100_left_eq box17503_12_gram1100_right_eq box17503_12_gram1101_checked box17503_12_gram1102_checked

private def box17503_12_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1099_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a941503164a995a853a891a851a85198a981a381))).map Grid.toRows)
private def box17503_12_gram1103_run0 : Option (Grid 11) := box17503_12_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1103_run0_eq : (box17503_12_gram1099_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a941503164a995a853a891a851a85198a981a381)) = box17503_12_gram1103_run0 := by decide +kernel

private def box17503_12_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1103_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a9415031))).map Grid.toRows)
private def box17503_12_gram1103_run8 : Option (Grid 11) := box17503_12_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1103_run8_eq : (box17503_12_gram1103_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a9415031)) = box17503_12_gram1103_run8 := by decide +kernel

private def box17503_12_gram1103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1103_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a96194605275a16571a251213064a961a95198))).map Grid.toRows)
private def box17503_12_gram1103_run16 : Option (Grid 11) := box17503_12_gram1103_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1103_run16_eq : (box17503_12_gram1103_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a96194605275a16571a251213064a961a95198)) = box17503_12_gram1103_run16 := by decide +kernel

private def box17503_12_gram1103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1103_run16.bind (run row17503Orientation.signs 7 0x7261725121306120321032a96194))).map Grid.toRows)
private def box17503_12_gram1103_run24 : Option (Grid 11) := box17503_12_gram1103_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1103_run24_eq : (box17503_12_gram1103_run16.bind (run row17503Orientation.signs 7 0x7261725121306120321032a96194)) = box17503_12_gram1103_run24 := by decide +kernel

private theorem box17503_12_gram1103_run : box17503_12_gram1099_right.bind (run row17503Orientation.signs 31 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a941503164a995a853a891a851a85198a981a381) = box17503_12_gram1103_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a941503164a995a853a891a851a85198a981a381 box17503_12_gram1103_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a9415031 box17503_12_gram1103_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7261725121306120321032a96194605275a16571a251213064a961a95198 box17503_12_gram1103_run16_eq (box17503_12_gram1103_run24_eq)))

def box17503_12_gram1103 : Tree 11 := .close 31 0x7261725121306120321032a96194605275a16571a251213064a961a951983295619492a375a19381a251a941503164a995a853a891a851a85198a981a381
private theorem box17503_12_gram1103_checked : box17503_12_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1099_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1103_run (by decide +kernel)

def box17503_12_gram1099 : Tree 11 := .split 5 0x619464a995a891a861a8 1 8 (163608991697155) box17503_12_gram1100 box17503_12_gram1103
private theorem box17503_12_gram1099_checked : box17503_12_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1097_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1099_run box17503_12_gram1099_left_eq box17503_12_gram1099_right_eq box17503_12_gram1100_checked box17503_12_gram1103_checked

def box17503_12_gram1097 : Tree 11 := .split 14 0x95a350a19381a941903153a891a891a451a4718387a1a381a081a031 8 10 (-112815980040714) box17503_12_gram1098 box17503_12_gram1099
private theorem box17503_12_gram1097_checked : box17503_12_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1081_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1097_run box17503_12_gram1097_left_eq box17503_12_gram1097_right_eq box17503_12_gram1098_checked box17503_12_gram1099_checked

def box17503_12_gram1081 : Tree 11 := .split 1 0x8031 1 10 (137670265682877) box17503_12_gram1082 box17503_12_gram1097
private theorem box17503_12_gram1081_checked : box17503_12_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1080_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1081_run box17503_12_gram1081_left_eq box17503_12_gram1081_right_eq box17503_12_gram1082_checked box17503_12_gram1097_checked

private def box17503_12_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1080_right.bind (run row17503Orientation.signs 8 0x95a39381a94153a891a887a1a08184318031))).map Grid.toRows)
private def box17503_12_gram1104_run0 : Option (Grid 11) := box17503_12_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1104_run0_eq : (box17503_12_gram1080_right.bind (run row17503Orientation.signs 8 0x95a39381a94153a891a887a1a08184318031)) = box17503_12_gram1104_run0 := by decide +kernel

private def box17503_12_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1104_run0.bind (run row17503Orientation.signs 1 0x95a3))).map Grid.toRows)
private def box17503_12_gram1104_run8 : Option (Grid 11) := box17503_12_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1104_run8_eq : (box17503_12_gram1104_run0.bind (run row17503Orientation.signs 1 0x95a3)) = box17503_12_gram1104_run8 := by decide +kernel

private theorem box17503_12_gram1104_run : box17503_12_gram1080_right.bind (run row17503Orientation.signs 9 0x95a39381a94153a891a887a1a08184318031) = box17503_12_gram1104_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x95a39381a94153a891a887a1a08184318031 box17503_12_gram1104_run0_eq (box17503_12_gram1104_run8_eq)

private def box17503_12_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1104_run8 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1104_left : Option (Grid 11) := box17503_12_gram1104_leftRows.map Grid.ofRows
private theorem box17503_12_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1104_run8 0 0 1 10 (137670265682877) false = box17503_12_gram1104_left := by decide +kernel

private def box17503_12_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1104_run8 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1104_right : Option (Grid 11) := box17503_12_gram1104_rightRows.map Grid.ofRows
private theorem box17503_12_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1104_run8 0 0 1 10 (137670265682877) true = box17503_12_gram1104_right := by decide +kernel

private def box17503_12_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1104_left.bind (run row17503Orientation.signs 8 0x4031435154a15198619464a995a853a884a140a1a941a310))).map Grid.toRows)
private def box17503_12_gram1105_run0 : Option (Grid 11) := box17503_12_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1105_run0_eq : (box17503_12_gram1104_left.bind (run row17503Orientation.signs 8 0x4031435154a15198619464a995a853a884a140a1a941a310)) = box17503_12_gram1105_run0 := by decide +kernel

private def box17503_12_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1105_run0.bind (run row17503Orientation.signs 4 0x4031435154a15198))).map Grid.toRows)
private def box17503_12_gram1105_run8 : Option (Grid 11) := box17503_12_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1105_run8_eq : (box17503_12_gram1105_run0.bind (run row17503Orientation.signs 4 0x4031435154a15198)) = box17503_12_gram1105_run8 := by decide +kernel

private theorem box17503_12_gram1105_run : box17503_12_gram1104_left.bind (run row17503Orientation.signs 12 0x4031435154a15198619464a995a853a884a140a1a941a310) = box17503_12_gram1105_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4031435154a15198619464a995a853a884a140a1a941a310 box17503_12_gram1105_run0_eq (box17503_12_gram1105_run8_eq)

private def box17503_12_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1105_run8 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1105_left : Option (Grid 11) := box17503_12_gram1105_leftRows.map Grid.ofRows
private theorem box17503_12_gram1105_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1105_run8 0 0 8 10 (-112815980040714) false = box17503_12_gram1105_left := by decide +kernel

private def box17503_12_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1105_run8 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1105_right : Option (Grid 11) := box17503_12_gram1105_rightRows.map Grid.ofRows
private theorem box17503_12_gram1105_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1105_run8 0 0 8 10 (-112815980040714) true = box17503_12_gram1105_right := by decide +kernel

private def box17503_12_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1105_left.bind (run row17503Orientation.signs 8 0x9062605292a16571607190315031502121a0a21061a975a893a853a891a851a8708387a170a1a381a081))).map Grid.toRows)
private def box17503_12_gram1106_run0 : Option (Grid 11) := box17503_12_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1106_run0_eq : (box17503_12_gram1105_left.bind (run row17503Orientation.signs 8 0x9062605292a16571607190315031502121a0a21061a975a893a853a891a851a8708387a170a1a381a081)) = box17503_12_gram1106_run0 := by decide +kernel

private def box17503_12_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1106_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571607190315031502121a0a21061a975a893a8))).map Grid.toRows)
private def box17503_12_gram1106_run8 : Option (Grid 11) := box17503_12_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1106_run8_eq : (box17503_12_gram1106_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571607190315031502121a0a21061a975a893a8)) = box17503_12_gram1106_run8 := by decide +kernel

private def box17503_12_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1106_run8.bind (run row17503Orientation.signs 5 0x9062605292a165716071))).map Grid.toRows)
private def box17503_12_gram1106_run16 : Option (Grid 11) := box17503_12_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1106_run16_eq : (box17503_12_gram1106_run8.bind (run row17503Orientation.signs 5 0x9062605292a165716071)) = box17503_12_gram1106_run16 := by decide +kernel

private theorem box17503_12_gram1106_run : box17503_12_gram1105_left.bind (run row17503Orientation.signs 21 0x9062605292a16571607190315031502121a0a21061a975a893a853a891a851a8708387a170a1a381a081) = box17503_12_gram1106_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9062605292a16571607190315031502121a0a21061a975a893a853a891a851a8708387a170a1a381a081 box17503_12_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a16571607190315031502121a0a21061a975a893a8 box17503_12_gram1106_run8_eq (box17503_12_gram1106_run16_eq))

def box17503_12_gram1106 : Tree 11 := .close 21 0x9062605292a16571607190315031502121a0a21061a975a893a853a891a851a8708387a170a1a381a081
private theorem box17503_12_gram1106_checked : box17503_12_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1105_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1106_run (by decide +kernel)

private def box17503_12_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1105_right.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a697429692855043938186714351a94161a997a895a853a891a8))).map Grid.toRows)
private def box17503_12_gram1107_run0 : Option (Grid 11) := box17503_12_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run0_eq : (box17503_12_gram1105_right.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a697429692855043938186714351a94161a997a895a853a891a8)) = box17503_12_gram1107_run0 := by decide +kernel

private def box17503_12_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run0.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a6974296928550439381))).map Grid.toRows)
private def box17503_12_gram1107_run8 : Option (Grid 11) := box17503_12_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run8_eq : (box17503_12_gram1107_run0.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a6974296928550439381)) = box17503_12_gram1107_run8 := by decide +kernel

private def box17503_12_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run8.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a14351903140312150))).map Grid.toRows)
private def box17503_12_gram1107_run16 : Option (Grid 11) := box17503_12_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run16_eq : (box17503_12_gram1107_run8.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a14351903140312150)) = box17503_12_gram1107_run16 := by decide +kernel

private def box17503_12_gram1107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run16.bind (run row17503Orientation.signs 8 0x61a7a69797a6a68561946152652186906480613021306194608432549062605286906480321065984296608492435043906260528671425140316480215065984296869463946194608492435043435142514031))).map Grid.toRows)
private def box17503_12_gram1107_run24 : Option (Grid 11) := box17503_12_gram1107_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run24_eq : (box17503_12_gram1107_run16.bind (run row17503Orientation.signs 8 0x61a7a69797a6a68561946152652186906480613021306194608432549062605286906480321065984296608492435043906260528671425140316480215065984296869463946194608492435043435142514031)) = box17503_12_gram1107_run24 := by decide +kernel

private def box17503_12_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run24.bind (run row17503Orientation.signs 8 0x61a7a69797a6a685619461526521869064806130213061946084325490626052869064803210659842966084924350439062605286714251403164802150659842968694))).map Grid.toRows)
private def box17503_12_gram1107_run32 : Option (Grid 11) := box17503_12_gram1107_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run32_eq : (box17503_12_gram1107_run24.bind (run row17503Orientation.signs 8 0x61a7a69797a6a685619461526521869064806130213061946084325490626052869064803210659842966084924350439062605286714251403164802150659842968694)) = box17503_12_gram1107_run32 := by decide +kernel

private def box17503_12_gram1107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run32.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052))).map Grid.toRows)
private def box17503_12_gram1107_run40 : Option (Grid 11) := box17503_12_gram1107_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run40_eq : (box17503_12_gram1107_run32.bind (run row17503Orientation.signs 8 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052)) = box17503_12_gram1107_run40 := by decide +kernel

private def box17503_12_gram1107_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run40.bind (run row17503Orientation.signs 8 0x61a7a69797a6a68561946152652186906480613021306194608432549062605286906480))).map Grid.toRows)
private def box17503_12_gram1107_run48 : Option (Grid 11) := box17503_12_gram1107_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run48_eq : (box17503_12_gram1107_run40.bind (run row17503Orientation.signs 8 0x61a7a69797a6a68561946152652186906480613021306194608432549062605286906480)) = box17503_12_gram1107_run48 := by decide +kernel

private def box17503_12_gram1107_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run48.bind (run row17503Orientation.signs 8 0x61a7a69797a6a685619461526521869064806130))).map Grid.toRows)
private def box17503_12_gram1107_run56 : Option (Grid 11) := box17503_12_gram1107_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run56_eq : (box17503_12_gram1107_run48.bind (run row17503Orientation.signs 8 0x61a7a69797a6a685619461526521869064806130)) = box17503_12_gram1107_run56 := by decide +kernel

private def box17503_12_gram1107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1107_run56.bind (run row17503Orientation.signs 2 0x61a7a697))).map Grid.toRows)
private def box17503_12_gram1107_run64 : Option (Grid 11) := box17503_12_gram1107_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1107_run64_eq : (box17503_12_gram1107_run56.bind (run row17503Orientation.signs 2 0x61a7a697)) = box17503_12_gram1107_run64 := by decide +kernel

private theorem box17503_12_gram1107_run : box17503_12_gram1105_right.bind (run row17503Orientation.signs 66 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a697429692855043938186714351a94161a997a895a853a891a8) = box17503_12_gram1107_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a697429692855043938186714351a94161a997a895a853a891a8 box17503_12_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a6974296928550439381 box17503_12_gram1107_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a14351903140312150 box17503_12_gram1107_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x61a7a69797a6a68561946152652186906480613021306194608432549062605286906480321065984296608492435043906260528671425140316480215065984296869463946194608492435043435142514031 box17503_12_gram1107_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x61a7a69797a6a685619461526521869064806130213061946084325490626052869064803210659842966084924350439062605286714251403164802150659842968694 box17503_12_gram1107_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052 box17503_12_gram1107_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x61a7a69797a6a68561946152652186906480613021306194608432549062605286906480 box17503_12_gram1107_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x61a7a69797a6a685619461526521869064806130 box17503_12_gram1107_run56_eq (box17503_12_gram1107_run64_eq))))))))

def box17503_12_gram1107 : Tree 11 := .close 66 0x61a7a69797a6a6856194615265218690648061302130619460843254906260528690648032106598429660849243504390626052867142514031648021506598429686946394619460849243504343514251403164803210605254a1435190314031215095a865985198a697429692855043938186714351a94161a997a895a853a891a8
private theorem box17503_12_gram1107_checked : box17503_12_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1105_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1107_run (by decide +kernel)

def box17503_12_gram1105 : Tree 11 := .split 12 0x4031435154a15198619464a995a853a884a140a1a941a310 8 10 (-112815980040714) box17503_12_gram1106 box17503_12_gram1107
private theorem box17503_12_gram1105_checked : box17503_12_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1104_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1105_run box17503_12_gram1105_left_eq box17503_12_gram1105_right_eq box17503_12_gram1106_checked box17503_12_gram1107_checked

private def box17503_12_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1104_right.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_12_gram1108_run0 : Option (Grid 11) := box17503_12_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1108_run0_eq : (box17503_12_gram1104_right.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_12_gram1108_run0 := by decide +kernel

private theorem box17503_12_gram1108_run : box17503_12_gram1104_right.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_12_gram1108_run0 :=
  box17503_12_gram1108_run0_eq

def box17503_12_gram1108 : Tree 11 := .close 2 0x91a891a4
private theorem box17503_12_gram1108_checked : box17503_12_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1108_run (by decide +kernel)

def box17503_12_gram1104 : Tree 11 := .split 9 0x95a39381a94153a891a887a1a08184318031 1 10 (137670265682877) box17503_12_gram1105 box17503_12_gram1108
private theorem box17503_12_gram1104_checked : box17503_12_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1080_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1104_run box17503_12_gram1104_left_eq box17503_12_gram1104_right_eq box17503_12_gram1105_checked box17503_12_gram1108_checked

def box17503_12_gram1080 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram1081 box17503_12_gram1104
private theorem box17503_12_gram1080_checked : box17503_12_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1074_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1080_run box17503_12_gram1080_left_eq box17503_12_gram1080_right_eq box17503_12_gram1081_checked box17503_12_gram1104_checked

def box17503_12_gram1074 : Tree 11 := .split 4 0x91a451a487a1a371 8 10 (-125243122861796) box17503_12_gram1075 box17503_12_gram1080
theorem box17503_12_gram1074_checked : box17503_12_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram976_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1074_run box17503_12_gram1074_left_eq box17503_12_gram1074_right_eq box17503_12_gram1075_checked box17503_12_gram1080_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
