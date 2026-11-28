module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram280_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_3_gram310_run0 : Option (Grid 11) := box36653_3_gram310_run0Rows.map Grid.ofRows
private theorem box36653_3_gram310_run0_eq : (box36653_3_gram280_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_3_gram310_run0 := by decide +kernel

private theorem box36653_3_gram310_run : box36653_3_gram280_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_3_gram310_run0 :=
  box36653_3_gram310_run0_eq

private def box36653_3_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram310_run0 0 0 0 8 (144482044541165) false).map Grid.toRows)
private def box36653_3_gram310_left : Option (Grid 11) := box36653_3_gram310_leftRows.map Grid.ofRows
private theorem box36653_3_gram310_left_eq : splitChild? row36653Orientation.signs box36653_3_gram310_run0 0 0 0 8 (144482044541165) false = box36653_3_gram310_left := by decide +kernel

private def box36653_3_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram310_run0 0 0 0 8 (144482044541165) true).map Grid.toRows)
private def box36653_3_gram310_right : Option (Grid 11) := box36653_3_gram310_rightRows.map Grid.ofRows
private theorem box36653_3_gram310_right_eq : splitChild? row36653Orientation.signs box36653_3_gram310_run0 0 0 0 8 (144482044541165) true = box36653_3_gram310_right := by decide +kernel

private def box36653_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram310_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_3_gram311_run0 : Option (Grid 11) := box36653_3_gram311_run0Rows.map Grid.ofRows
private theorem box36653_3_gram311_run0_eq : (box36653_3_gram310_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_3_gram311_run0 := by decide +kernel

private theorem box36653_3_gram311_run : box36653_3_gram310_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_3_gram311_run0 :=
  box36653_3_gram311_run0_eq

private def box36653_3_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram311_run0 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram311_left : Option (Grid 11) := box36653_3_gram311_leftRows.map Grid.ofRows
private theorem box36653_3_gram311_left_eq : splitChild? row36653Orientation.signs box36653_3_gram311_run0 0 0 5 8 (-41571745234832) false = box36653_3_gram311_left := by decide +kernel

private def box36653_3_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram311_run0 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram311_right : Option (Grid 11) := box36653_3_gram311_rightRows.map Grid.ofRows
private theorem box36653_3_gram311_right_eq : splitChild? row36653Orientation.signs box36653_3_gram311_run0 0 0 5 8 (-41571745234832) true = box36653_3_gram311_right := by decide +kernel

private theorem box36653_3_gram312_run : box36653_3_gram311_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram311_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram311_left

private def box36653_3_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram311_left 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram312_left : Option (Grid 11) := box36653_3_gram312_leftRows.map Grid.ofRows
private theorem box36653_3_gram312_left_eq : splitChild? row36653Orientation.signs box36653_3_gram311_left 0 0 0 5 (170209619367749) false = box36653_3_gram312_left := by decide +kernel

private def box36653_3_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram311_left 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram312_right : Option (Grid 11) := box36653_3_gram312_rightRows.map Grid.ofRows
private theorem box36653_3_gram312_right_eq : splitChild? row36653Orientation.signs box36653_3_gram311_left 0 0 0 5 (170209619367749) true = box36653_3_gram312_right := by decide +kernel

private def box36653_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram312_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_3_gram313_run0 : Option (Grid 11) := box36653_3_gram313_run0Rows.map Grid.ofRows
private theorem box36653_3_gram313_run0_eq : (box36653_3_gram312_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_3_gram313_run0 := by decide +kernel

private theorem box36653_3_gram313_run : box36653_3_gram312_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_3_gram313_run0 :=
  box36653_3_gram313_run0_eq

private def box36653_3_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram313_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram313_left : Option (Grid 11) := box36653_3_gram313_leftRows.map Grid.ofRows
private theorem box36653_3_gram313_left_eq : splitChild? row36653Orientation.signs box36653_3_gram313_run0 0 0 0 8 (118754469714581) false = box36653_3_gram313_left := by decide +kernel

private def box36653_3_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram313_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram313_right : Option (Grid 11) := box36653_3_gram313_rightRows.map Grid.ofRows
private theorem box36653_3_gram313_right_eq : splitChild? row36653Orientation.signs box36653_3_gram313_run0 0 0 0 8 (118754469714581) true = box36653_3_gram313_right := by decide +kernel

private def box36653_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram313_left.bind (run row36653Orientation.signs 4 0xa083531031808150))).map Grid.toRows)
private def box36653_3_gram314_run0 : Option (Grid 11) := box36653_3_gram314_run0Rows.map Grid.ofRows
private theorem box36653_3_gram314_run0_eq : (box36653_3_gram313_left.bind (run row36653Orientation.signs 4 0xa083531031808150)) = box36653_3_gram314_run0 := by decide +kernel

private theorem box36653_3_gram314_run : box36653_3_gram313_left.bind (run row36653Orientation.signs 4 0xa083531031808150) = box36653_3_gram314_run0 :=
  box36653_3_gram314_run0_eq

private def box36653_3_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram314_run0 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram314_left : Option (Grid 11) := box36653_3_gram314_leftRows.map Grid.ofRows
private theorem box36653_3_gram314_left_eq : splitChild? row36653Orientation.signs box36653_3_gram314_run0 0 0 5 8 (-67299320061416) false = box36653_3_gram314_left := by decide +kernel

private def box36653_3_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram314_run0 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram314_right : Option (Grid 11) := box36653_3_gram314_rightRows.map Grid.ofRows
private theorem box36653_3_gram314_right_eq : splitChild? row36653Orientation.signs box36653_3_gram314_run0 0 0 5 8 (-67299320061416) true = box36653_3_gram314_right := by decide +kernel

private def box36653_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram314_left.bind (run row36653Orientation.signs 3 0x53a8a3844380))).map Grid.toRows)
private def box36653_3_gram315_run0 : Option (Grid 11) := box36653_3_gram315_run0Rows.map Grid.ofRows
private theorem box36653_3_gram315_run0_eq : (box36653_3_gram314_left.bind (run row36653Orientation.signs 3 0x53a8a3844380)) = box36653_3_gram315_run0 := by decide +kernel

private theorem box36653_3_gram315_run : box36653_3_gram314_left.bind (run row36653Orientation.signs 3 0x53a8a3844380) = box36653_3_gram315_run0 :=
  box36653_3_gram315_run0_eq

private def box36653_3_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram315_run0 0 0 0 5 (157345831954457) false).map Grid.toRows)
private def box36653_3_gram315_left : Option (Grid 11) := box36653_3_gram315_leftRows.map Grid.ofRows
private theorem box36653_3_gram315_left_eq : splitChild? row36653Orientation.signs box36653_3_gram315_run0 0 0 0 5 (157345831954457) false = box36653_3_gram315_left := by decide +kernel

private def box36653_3_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram315_run0 0 0 0 5 (157345831954457) true).map Grid.toRows)
private def box36653_3_gram315_right : Option (Grid 11) := box36653_3_gram315_rightRows.map Grid.ofRows
private theorem box36653_3_gram315_right_eq : splitChild? row36653Orientation.signs box36653_3_gram315_run0 0 0 0 5 (157345831954457) true = box36653_3_gram315_right := by decide +kernel

private def box36653_3_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram315_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_3_gram316_run0 : Option (Grid 11) := box36653_3_gram316_run0Rows.map Grid.ofRows
private theorem box36653_3_gram316_run0_eq : (box36653_3_gram315_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_3_gram316_run0 := by decide +kernel

private theorem box36653_3_gram316_run : box36653_3_gram315_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_3_gram316_run0 :=
  box36653_3_gram316_run0_eq

def box36653_3_gram316 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_3_gram316_checked : box36653_3_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram315_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram316_run (by decide +kernel)

private def box36653_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram315_right.bind (run row36653Orientation.signs 8 0x53a8a3404051a05254a1a285a18582508150))).map Grid.toRows)
private def box36653_3_gram317_run0 : Option (Grid 11) := box36653_3_gram317_run0Rows.map Grid.ofRows
private theorem box36653_3_gram317_run0_eq : (box36653_3_gram315_right.bind (run row36653Orientation.signs 8 0x53a8a3404051a05254a1a285a18582508150)) = box36653_3_gram317_run0 := by decide +kernel

private def box36653_3_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram317_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram317_run8 : Option (Grid 11) := box36653_3_gram317_run8Rows.map Grid.ofRows
private theorem box36653_3_gram317_run8_eq : (box36653_3_gram317_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram317_run8 := by decide +kernel

private theorem box36653_3_gram317_run : box36653_3_gram315_right.bind (run row36653Orientation.signs 9 0x53a8a3404051a05254a1a285a18582508150) = box36653_3_gram317_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3404051a05254a1a285a18582508150 box36653_3_gram317_run0_eq (box36653_3_gram317_run8_eq)

private def box36653_3_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram317_run8 0 0 0 8 (105890682301289) false).map Grid.toRows)
private def box36653_3_gram317_left : Option (Grid 11) := box36653_3_gram317_leftRows.map Grid.ofRows
private theorem box36653_3_gram317_left_eq : splitChild? row36653Orientation.signs box36653_3_gram317_run8 0 0 0 8 (105890682301289) false = box36653_3_gram317_left := by decide +kernel

private def box36653_3_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram317_run8 0 0 0 8 (105890682301289) true).map Grid.toRows)
private def box36653_3_gram317_right : Option (Grid 11) := box36653_3_gram317_rightRows.map Grid.ofRows
private theorem box36653_3_gram317_right_eq : splitChild? row36653Orientation.signs box36653_3_gram317_run8 0 0 0 8 (105890682301289) true = box36653_3_gram317_right := by decide +kernel

private def box36653_3_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram317_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380438031808150))).map Grid.toRows)
private def box36653_3_gram318_run0 : Option (Grid 11) := box36653_3_gram318_run0Rows.map Grid.ofRows
private theorem box36653_3_gram318_run0_eq : (box36653_3_gram317_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380438031808150)) = box36653_3_gram318_run0 := by decide +kernel

private theorem box36653_3_gram318_run : box36653_3_gram317_left.bind (run row36653Orientation.signs 7 0x53a8a35454315380438031808150) = box36653_3_gram318_run0 :=
  box36653_3_gram318_run0_eq

def box36653_3_gram318 : Tree 11 := .close 7 0x53a8a35454315380438031808150
private theorem box36653_3_gram318_checked : box36653_3_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram317_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram318_run (by decide +kernel)

private def box36653_3_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram317_right.bind (run row36653Orientation.signs 8 0x513053a831656184a35464536582543154805380318082508150))).map Grid.toRows)
private def box36653_3_gram319_run0 : Option (Grid 11) := box36653_3_gram319_run0Rows.map Grid.ofRows
private theorem box36653_3_gram319_run0_eq : (box36653_3_gram317_right.bind (run row36653Orientation.signs 8 0x513053a831656184a35464536582543154805380318082508150)) = box36653_3_gram319_run0 := by decide +kernel

private def box36653_3_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram319_run0.bind (run row36653Orientation.signs 5 0x513053a831656184a354))).map Grid.toRows)
private def box36653_3_gram319_run8 : Option (Grid 11) := box36653_3_gram319_run8Rows.map Grid.ofRows
private theorem box36653_3_gram319_run8_eq : (box36653_3_gram319_run0.bind (run row36653Orientation.signs 5 0x513053a831656184a354)) = box36653_3_gram319_run8 := by decide +kernel

private theorem box36653_3_gram319_run : box36653_3_gram317_right.bind (run row36653Orientation.signs 13 0x513053a831656184a35464536582543154805380318082508150) = box36653_3_gram319_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x513053a831656184a35464536582543154805380318082508150 box36653_3_gram319_run0_eq (box36653_3_gram319_run8_eq)

def box36653_3_gram319 : Tree 11 := .close 13 0x513053a831656184a35464536582543154805380318082508150
private theorem box36653_3_gram319_checked : box36653_3_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram317_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram319_run (by decide +kernel)

def box36653_3_gram317 : Tree 11 := .split 9 0x53a8a3404051a05254a1a285a18582508150 0 8 (105890682301289) box36653_3_gram318 box36653_3_gram319
private theorem box36653_3_gram317_checked : box36653_3_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram315_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram317_run box36653_3_gram317_left_eq box36653_3_gram317_right_eq box36653_3_gram318_checked box36653_3_gram319_checked

def box36653_3_gram315 : Tree 11 := .split 3 0x53a8a3844380 0 5 (157345831954457) box36653_3_gram316 box36653_3_gram317
private theorem box36653_3_gram315_checked : box36653_3_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram314_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram315_run box36653_3_gram315_left_eq box36653_3_gram315_right_eq box36653_3_gram316_checked box36653_3_gram317_checked

private def box36653_3_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram314_right.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8a340a0524380a2854081538082508150))).map Grid.toRows)
private def box36653_3_gram320_run0 : Option (Grid 11) := box36653_3_gram320_run0Rows.map Grid.ofRows
private theorem box36653_3_gram320_run0_eq : (box36653_3_gram314_right.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8a340a0524380a2854081538082508150)) = box36653_3_gram320_run0 := by decide +kernel

private def box36653_3_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram320_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8))).map Grid.toRows)
private def box36653_3_gram320_run8 : Option (Grid 11) := box36653_3_gram320_run8Rows.map Grid.ofRows
private theorem box36653_3_gram320_run8_eq : (box36653_3_gram320_run0.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8)) = box36653_3_gram320_run8 := by decide +kernel

private def box36653_3_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram320_run8.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a0525380))).map Grid.toRows)
private def box36653_3_gram320_run16 : Option (Grid 11) := box36653_3_gram320_run16Rows.map Grid.ofRows
private theorem box36653_3_gram320_run16_eq : (box36653_3_gram320_run8.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a0525380)) = box36653_3_gram320_run16 := by decide +kernel

private def box36653_3_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram320_run16.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a28550834081))).map Grid.toRows)
private def box36653_3_gram320_run24 : Option (Grid 11) := box36653_3_gram320_run24Rows.map Grid.ofRows
private theorem box36653_3_gram320_run24_eq : (box36653_3_gram320_run16.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a28550834081)) = box36653_3_gram320_run24 := by decide +kernel

private def box36653_3_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram320_run24.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285))).map Grid.toRows)
private def box36653_3_gram320_run32 : Option (Grid 11) := box36653_3_gram320_run32Rows.map Grid.ofRows
private theorem box36653_3_gram320_run32_eq : (box36653_3_gram320_run24.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a34053a8a285)) = box36653_3_gram320_run32 := by decide +kernel

private def box36653_3_gram320_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram320_run32.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_3_gram320_run40 : Option (Grid 11) := box36653_3_gram320_run40Rows.map Grid.ofRows
private theorem box36653_3_gram320_run40_eq : (box36653_3_gram320_run32.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_3_gram320_run40 := by decide +kernel

private theorem box36653_3_gram320_run : box36653_3_gram314_right.bind (run row36653Orientation.signs 41 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8a340a0524380a2854081538082508150) = box36653_3_gram320_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8a340a0524380a2854081538082508150 box36653_3_gram320_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8 box36653_3_gram320_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a0525380 box36653_3_gram320_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a28550834081 box36653_3_gram320_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a085a0835083a0525380a34053a8a285 box36653_3_gram320_run32_eq (box36653_3_gram320_run40_eq)))))

def box36653_3_gram320 : Tree 11 := .close 41 0x80a5a085a0835083a0525380a34053a8a285a052408182508150a340a285508340818250815053a85083a34053a8a05253804380a340a285408182508150508353a8a340a0524380a2854081538082508150
private theorem box36653_3_gram320_checked : box36653_3_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram314_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram320_run (by decide +kernel)

def box36653_3_gram314 : Tree 11 := .split 4 0xa083531031808150 5 8 (-67299320061416) box36653_3_gram315 box36653_3_gram320
private theorem box36653_3_gram314_checked : box36653_3_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram313_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram314_run box36653_3_gram314_left_eq box36653_3_gram314_right_eq box36653_3_gram315_checked box36653_3_gram320_checked

private def box36653_3_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram313_right.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a38440514380326054103210608340833180))).map Grid.toRows)
private def box36653_3_gram321_run0 : Option (Grid 11) := box36653_3_gram321_run0Rows.map Grid.ofRows
private theorem box36653_3_gram321_run0_eq : (box36653_3_gram313_right.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a38440514380326054103210608340833180)) = box36653_3_gram321_run0 := by decide +kernel

private def box36653_3_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram321_run0.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a384))).map Grid.toRows)
private def box36653_3_gram321_run8 : Option (Grid 11) := box36653_3_gram321_run8Rows.map Grid.ofRows
private theorem box36653_3_gram321_run8_eq : (box36653_3_gram321_run0.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a384)) = box36653_3_gram321_run8 := by decide +kernel

private def box36653_3_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram321_run8.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8))).map Grid.toRows)
private def box36653_3_gram321_run16 : Option (Grid 11) := box36653_3_gram321_run16Rows.map Grid.ofRows
private theorem box36653_3_gram321_run16_eq : (box36653_3_gram321_run8.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8)) = box36653_3_gram321_run16 := by decide +kernel

private def box36653_3_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram321_run16.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8))).map Grid.toRows)
private def box36653_3_gram321_run24 : Option (Grid 11) := box36653_3_gram321_run24Rows.map Grid.ofRows
private theorem box36653_3_gram321_run24_eq : (box36653_3_gram321_run16.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8)) = box36653_3_gram321_run24 := by decide +kernel

private def box36653_3_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram321_run24.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410))).map Grid.toRows)
private def box36653_3_gram321_run32 : Option (Grid 11) := box36653_3_gram321_run32Rows.map Grid.ofRows
private theorem box36653_3_gram321_run32_eq : (box36653_3_gram321_run24.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410)) = box36653_3_gram321_run32 := by decide +kernel

private def box36653_3_gram321_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram321_run32.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a354))).map Grid.toRows)
private def box36653_3_gram321_run40 : Option (Grid 11) := box36653_3_gram321_run40Rows.map Grid.ofRows
private theorem box36653_3_gram321_run40_eq : (box36653_3_gram321_run32.bind (run row36653Orientation.signs 8 0x6153614331805360436081406430652053a84086a354)) = box36653_3_gram321_run40 := by decide +kernel

private def box36653_3_gram321_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram321_run40.bind (run row36653Orientation.signs 3 0x615361433180))).map Grid.toRows)
private def box36653_3_gram321_run48 : Option (Grid 11) := box36653_3_gram321_run48Rows.map Grid.ofRows
private theorem box36653_3_gram321_run48_eq : (box36653_3_gram321_run40.bind (run row36653Orientation.signs 3 0x615361433180)) = box36653_3_gram321_run48 := by decide +kernel

private theorem box36653_3_gram321_run : box36653_3_gram313_right.bind (run row36653Orientation.signs 51 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a38440514380326054103210608340833180) = box36653_3_gram321_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a38440514380326054103210608340833180 box36653_3_gram321_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a384 box36653_3_gram321_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8 box36653_3_gram321_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8 box36653_3_gram321_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410 box36653_3_gram321_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x6153614331805360436081406430652053a84086a354 box36653_3_gram321_run40_eq (box36653_3_gram321_run48_eq))))))

def box36653_3_gram321 : Tree 11 := .close 51 0x6153614331805360436081406430652053a84086a35440636453605240514380536065205410406365436052543143805340652053a8a35440636543605254314380534053a8a3546543405154314380532053a8a38440514380326054103210608340833180
private theorem box36653_3_gram321_checked : box36653_3_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram313_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram321_run (by decide +kernel)

def box36653_3_gram313 : Tree 11 := .split 2 0x40512150 0 8 (118754469714581) box36653_3_gram314 box36653_3_gram321
private theorem box36653_3_gram313_checked : box36653_3_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram312_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram313_run box36653_3_gram313_left_eq box36653_3_gram313_right_eq box36653_3_gram314_checked box36653_3_gram321_checked

private def box36653_3_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram312_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram322_run0 : Option (Grid 11) := box36653_3_gram322_run0Rows.map Grid.ofRows
private theorem box36653_3_gram322_run0_eq : (box36653_3_gram312_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram322_run0 := by decide +kernel

private theorem box36653_3_gram322_run : box36653_3_gram312_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram322_run0 :=
  box36653_3_gram322_run0_eq

private def box36653_3_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram322_run0 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram322_left : Option (Grid 11) := box36653_3_gram322_leftRows.map Grid.ofRows
private theorem box36653_3_gram322_left_eq : splitChild? row36653Orientation.signs box36653_3_gram322_run0 0 0 0 8 (118754469714581) false = box36653_3_gram322_left := by decide +kernel

private def box36653_3_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram322_run0 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram322_right : Option (Grid 11) := box36653_3_gram322_rightRows.map Grid.ofRows
private theorem box36653_3_gram322_right_eq : splitChild? row36653Orientation.signs box36653_3_gram322_run0 0 0 0 8 (118754469714581) true = box36653_3_gram322_right := by decide +kernel

private theorem box36653_3_gram323_run : box36653_3_gram322_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram322_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram322_left

private def box36653_3_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram322_left 0 0 5 8 (-67299320061416) false).map Grid.toRows)
private def box36653_3_gram323_left : Option (Grid 11) := box36653_3_gram323_leftRows.map Grid.ofRows
private theorem box36653_3_gram323_left_eq : splitChild? row36653Orientation.signs box36653_3_gram322_left 0 0 5 8 (-67299320061416) false = box36653_3_gram323_left := by decide +kernel

private def box36653_3_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram322_left 0 0 5 8 (-67299320061416) true).map Grid.toRows)
private def box36653_3_gram323_right : Option (Grid 11) := box36653_3_gram323_rightRows.map Grid.ofRows
private theorem box36653_3_gram323_right_eq : splitChild? row36653Orientation.signs box36653_3_gram322_left 0 0 5 8 (-67299320061416) true = box36653_3_gram323_right := by decide +kernel

private theorem box36653_3_gram324_run : box36653_3_gram323_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram323_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram323_left

private def box36653_3_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram323_left 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram324_left : Option (Grid 11) := box36653_3_gram324_leftRows.map Grid.ofRows
private theorem box36653_3_gram324_left_eq : splitChild? row36653Orientation.signs box36653_3_gram323_left 0 0 0 5 (183073406781041) false = box36653_3_gram324_left := by decide +kernel

private def box36653_3_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram323_left 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram324_right : Option (Grid 11) := box36653_3_gram324_rightRows.map Grid.ofRows
private theorem box36653_3_gram324_right_eq : splitChild? row36653Orientation.signs box36653_3_gram323_left 0 0 0 5 (183073406781041) true = box36653_3_gram324_right := by decide +kernel

private def box36653_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram324_left.bind (run row36653Orientation.signs 8 0x5320612053a8a3846184648360324380405154a142103210a185318081502150))).map Grid.toRows)
private def box36653_3_gram325_run0 : Option (Grid 11) := box36653_3_gram325_run0Rows.map Grid.ofRows
private theorem box36653_3_gram325_run0_eq : (box36653_3_gram324_left.bind (run row36653Orientation.signs 8 0x5320612053a8a3846184648360324380405154a142103210a185318081502150)) = box36653_3_gram325_run0 := by decide +kernel

private def box36653_3_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram325_run0.bind (run row36653Orientation.signs 8 0x5320612053a8a3846184648360324380))).map Grid.toRows)
private def box36653_3_gram325_run8 : Option (Grid 11) := box36653_3_gram325_run8Rows.map Grid.ofRows
private theorem box36653_3_gram325_run8_eq : (box36653_3_gram325_run0.bind (run row36653Orientation.signs 8 0x5320612053a8a3846184648360324380)) = box36653_3_gram325_run8 := by decide +kernel

private theorem box36653_3_gram325_run : box36653_3_gram324_left.bind (run row36653Orientation.signs 16 0x5320612053a8a3846184648360324380405154a142103210a185318081502150) = box36653_3_gram325_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5320612053a8a3846184648360324380405154a142103210a185318081502150 box36653_3_gram325_run0_eq (box36653_3_gram325_run8_eq)

private def box36653_3_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram325_run8 0 0 0 8 (105890682301289) false).map Grid.toRows)
private def box36653_3_gram325_left : Option (Grid 11) := box36653_3_gram325_leftRows.map Grid.ofRows
private theorem box36653_3_gram325_left_eq : splitChild? row36653Orientation.signs box36653_3_gram325_run8 0 0 0 8 (105890682301289) false = box36653_3_gram325_left := by decide +kernel

private def box36653_3_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram325_run8 0 0 0 8 (105890682301289) true).map Grid.toRows)
private def box36653_3_gram325_right : Option (Grid 11) := box36653_3_gram325_rightRows.map Grid.ofRows
private theorem box36653_3_gram325_right_eq : splitChild? row36653Orientation.signs box36653_3_gram325_run8 0 0 0 8 (105890682301289) true = box36653_3_gram325_right := by decide +kernel

private def box36653_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram325_left.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380326053a860a84286a685a384a083546365824081643153804380318082508150))).map Grid.toRows)
private def box36653_3_gram326_run0 : Option (Grid 11) := box36653_3_gram326_run0Rows.map Grid.ofRows
private theorem box36653_3_gram326_run0_eq : (box36653_3_gram325_left.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380326053a860a84286a685a384a083546365824081643153804380318082508150)) = box36653_3_gram326_run0 := by decide +kernel

private def box36653_3_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram326_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380326053a860a84286a685a384a0835463))).map Grid.toRows)
private def box36653_3_gram326_run8 : Option (Grid 11) := box36653_3_gram326_run8Rows.map Grid.ofRows
private theorem box36653_3_gram326_run8_eq : (box36653_3_gram326_run0.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380326053a860a84286a685a384a0835463)) = box36653_3_gram326_run8 := by decide +kernel

private def box36653_3_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram326_run8.bind (run row36653Orientation.signs 7 0x4032425140513241543143214380))).map Grid.toRows)
private def box36653_3_gram326_run16 : Option (Grid 11) := box36653_3_gram326_run16Rows.map Grid.ofRows
private theorem box36653_3_gram326_run16_eq : (box36653_3_gram326_run8.bind (run row36653Orientation.signs 7 0x4032425140513241543143214380)) = box36653_3_gram326_run16 := by decide +kernel

private theorem box36653_3_gram326_run : box36653_3_gram325_left.bind (run row36653Orientation.signs 23 0x4032425140513241543143214380326053a860a84286a685a384a083546365824081643153804380318082508150) = box36653_3_gram326_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x4032425140513241543143214380326053a860a84286a685a384a083546365824081643153804380318082508150 box36653_3_gram326_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x4032425140513241543143214380326053a860a84286a685a384a0835463 box36653_3_gram326_run8_eq (box36653_3_gram326_run16_eq))

def box36653_3_gram326 : Tree 11 := .close 23 0x4032425140513241543143214380326053a860a84286a685a384a083546365824081643153804380318082508150
private theorem box36653_3_gram326_checked : box36653_3_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram325_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram326_run (by decide +kernel)

private def box36653_3_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram325_right.bind (run row36653Orientation.signs 8 0x4251543143214380315053a84286a35440516431543153804380318082508150))).map Grid.toRows)
private def box36653_3_gram327_run0 : Option (Grid 11) := box36653_3_gram327_run0Rows.map Grid.ofRows
private theorem box36653_3_gram327_run0_eq : (box36653_3_gram325_right.bind (run row36653Orientation.signs 8 0x4251543143214380315053a84286a35440516431543153804380318082508150)) = box36653_3_gram327_run0 := by decide +kernel

private def box36653_3_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram327_run0.bind (run row36653Orientation.signs 8 0x4251543143214380315053a84286a354))).map Grid.toRows)
private def box36653_3_gram327_run8 : Option (Grid 11) := box36653_3_gram327_run8Rows.map Grid.ofRows
private theorem box36653_3_gram327_run8_eq : (box36653_3_gram327_run0.bind (run row36653Orientation.signs 8 0x4251543143214380315053a84286a354)) = box36653_3_gram327_run8 := by decide +kernel

private theorem box36653_3_gram327_run : box36653_3_gram325_right.bind (run row36653Orientation.signs 16 0x4251543143214380315053a84286a35440516431543153804380318082508150) = box36653_3_gram327_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4251543143214380315053a84286a35440516431543153804380318082508150 box36653_3_gram327_run0_eq (box36653_3_gram327_run8_eq)

def box36653_3_gram327 : Tree 11 := .close 16 0x4251543143214380315053a84286a35440516431543153804380318082508150
private theorem box36653_3_gram327_checked : box36653_3_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram325_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram327_run (by decide +kernel)

def box36653_3_gram325 : Tree 11 := .split 16 0x5320612053a8a3846184648360324380405154a142103210a185318081502150 0 8 (105890682301289) box36653_3_gram326 box36653_3_gram327
private theorem box36653_3_gram325_checked : box36653_3_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram324_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram325_run box36653_3_gram325_left_eq box36653_3_gram325_right_eq box36653_3_gram326_checked box36653_3_gram327_checked

private def box36653_3_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram324_right.bind (run row36653Orientation.signs 8 0x612060324051548053203210318081502150))).map Grid.toRows)
private def box36653_3_gram328_run0 : Option (Grid 11) := box36653_3_gram328_run0Rows.map Grid.ofRows
private theorem box36653_3_gram328_run0_eq : (box36653_3_gram324_right.bind (run row36653Orientation.signs 8 0x612060324051548053203210318081502150)) = box36653_3_gram328_run0 := by decide +kernel

private def box36653_3_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram328_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_3_gram328_run8 : Option (Grid 11) := box36653_3_gram328_run8Rows.map Grid.ofRows
private theorem box36653_3_gram328_run8_eq : (box36653_3_gram328_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_3_gram328_run8 := by decide +kernel

private theorem box36653_3_gram328_run : box36653_3_gram324_right.bind (run row36653Orientation.signs 9 0x612060324051548053203210318081502150) = box36653_3_gram328_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612060324051548053203210318081502150 box36653_3_gram328_run0_eq (box36653_3_gram328_run8_eq)

private def box36653_3_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram328_run8 0 0 0 8 (105890682301289) false).map Grid.toRows)
private def box36653_3_gram328_left : Option (Grid 11) := box36653_3_gram328_leftRows.map Grid.ofRows
private theorem box36653_3_gram328_left_eq : splitChild? row36653Orientation.signs box36653_3_gram328_run8 0 0 0 8 (105890682301289) false = box36653_3_gram328_left := by decide +kernel

private def box36653_3_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram328_run8 0 0 0 8 (105890682301289) true).map Grid.toRows)
private def box36653_3_gram328_right : Option (Grid 11) := box36653_3_gram328_rightRows.map Grid.ofRows
private theorem box36653_3_gram328_right_eq : splitChild? row36653Orientation.signs box36653_3_gram328_run8 0 0 0 8 (105890682301289) true = box36653_3_gram328_right := by decide +kernel

private def box36653_3_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram328_left.bind (run row36653Orientation.signs 8 0x803282413241423143214380326042863261405164315431438053a8a384618464834051548043803180825081504210))).map Grid.toRows)
private def box36653_3_gram329_run0 : Option (Grid 11) := box36653_3_gram329_run0Rows.map Grid.ofRows
private theorem box36653_3_gram329_run0_eq : (box36653_3_gram328_left.bind (run row36653Orientation.signs 8 0x803282413241423143214380326042863261405164315431438053a8a384618464834051548043803180825081504210)) = box36653_3_gram329_run0 := by decide +kernel

private def box36653_3_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram329_run0.bind (run row36653Orientation.signs 8 0x803282413241423143214380326042863261405164315431438053a8a3846184))).map Grid.toRows)
private def box36653_3_gram329_run8 : Option (Grid 11) := box36653_3_gram329_run8Rows.map Grid.ofRows
private theorem box36653_3_gram329_run8_eq : (box36653_3_gram329_run0.bind (run row36653Orientation.signs 8 0x803282413241423143214380326042863261405164315431438053a8a3846184)) = box36653_3_gram329_run8 := by decide +kernel

private def box36653_3_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram329_run8.bind (run row36653Orientation.signs 8 0x80328241324142314321438032604286))).map Grid.toRows)
private def box36653_3_gram329_run16 : Option (Grid 11) := box36653_3_gram329_run16Rows.map Grid.ofRows
private theorem box36653_3_gram329_run16_eq : (box36653_3_gram329_run8.bind (run row36653Orientation.signs 8 0x80328241324142314321438032604286)) = box36653_3_gram329_run16 := by decide +kernel

private theorem box36653_3_gram329_run : box36653_3_gram328_left.bind (run row36653Orientation.signs 24 0x803282413241423143214380326042863261405164315431438053a8a384618464834051548043803180825081504210) = box36653_3_gram329_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x803282413241423143214380326042863261405164315431438053a8a384618464834051548043803180825081504210 box36653_3_gram329_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x803282413241423143214380326042863261405164315431438053a8a3846184 box36653_3_gram329_run8_eq (box36653_3_gram329_run16_eq))

def box36653_3_gram329 : Tree 11 := .close 24 0x803282413241423143214380326042863261405164315431438053a8a384618464834051548043803180825081504210
private theorem box36653_3_gram329_checked : box36653_3_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram328_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram329_run (by decide +kernel)

private def box36653_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram328_right.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a3546453654360524051543165805480538043803180825081504210))).map Grid.toRows)
private def box36653_3_gram330_run0 : Option (Grid 11) := box36653_3_gram330_run0Rows.map Grid.ofRows
private theorem box36653_3_gram330_run0_eq : (box36653_3_gram328_right.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a3546453654360524051543165805480538043803180825081504210)) = box36653_3_gram330_run0 := by decide +kernel

private def box36653_3_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram330_run0.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a35464536543605240515431))).map Grid.toRows)
private def box36653_3_gram330_run8 : Option (Grid 11) := box36653_3_gram330_run8Rows.map Grid.ofRows
private theorem box36653_3_gram330_run8_eq : (box36653_3_gram330_run0.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a35464536543605240515431)) = box36653_3_gram330_run8 := by decide +kernel

private def box36653_3_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram330_run8.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051543143215380438065205320321053a8))).map Grid.toRows)
private def box36653_3_gram330_run16 : Option (Grid 11) := box36653_3_gram330_run16Rows.map Grid.ofRows
private theorem box36653_3_gram330_run16_eq : (box36653_3_gram330_run8.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051543143215380438065205320321053a8)) = box36653_3_gram330_run16 := by decide +kernel

private def box36653_3_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram330_run16.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051))).map Grid.toRows)
private def box36653_3_gram330_run24 : Option (Grid 11) := box36653_3_gram330_run24Rows.map Grid.ofRows
private theorem box36653_3_gram330_run24_eq : (box36653_3_gram330_run16.bind (run row36653Orientation.signs 8 0x42104286408682656584608464536052405242514051)) = box36653_3_gram330_run24 := by decide +kernel

private def box36653_3_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram330_run24.bind (run row36653Orientation.signs 3 0x421042864086))).map Grid.toRows)
private def box36653_3_gram330_run32 : Option (Grid 11) := box36653_3_gram330_run32Rows.map Grid.ofRows
private theorem box36653_3_gram330_run32_eq : (box36653_3_gram330_run24.bind (run row36653Orientation.signs 3 0x421042864086)) = box36653_3_gram330_run32 := by decide +kernel

private theorem box36653_3_gram330_run : box36653_3_gram328_right.bind (run row36653Orientation.signs 35 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a3546453654360524051543165805480538043803180825081504210) = box36653_3_gram330_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a3546453654360524051543165805480538043803180825081504210 box36653_3_gram330_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a35464536543605240515431 box36653_3_gram330_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x42104286408682656584608464536052405242514051543143215380438065205320321053a8 box36653_3_gram330_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x42104286408682656584608464536052405242514051 box36653_3_gram330_run24_eq (box36653_3_gram330_run32_eq))))

def box36653_3_gram330 : Tree 11 := .close 35 0x42104286408682656584608464536052405242514051543143215380438065205320321053a842864085a3546453654360524051543165805480538043803180825081504210
private theorem box36653_3_gram330_checked : box36653_3_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram328_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram330_run (by decide +kernel)

def box36653_3_gram328 : Tree 11 := .split 9 0x612060324051548053203210318081502150 0 8 (105890682301289) box36653_3_gram329 box36653_3_gram330
private theorem box36653_3_gram328_checked : box36653_3_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram324_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram328_run box36653_3_gram328_left_eq box36653_3_gram328_right_eq box36653_3_gram329_checked box36653_3_gram330_checked

def box36653_3_gram324 : Tree 11 := .split 0 0x0 0 5 (183073406781041) box36653_3_gram325 box36653_3_gram328
private theorem box36653_3_gram324_checked : box36653_3_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram323_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram324_run box36653_3_gram324_left_eq box36653_3_gram324_right_eq box36653_3_gram325_checked box36653_3_gram328_checked

private def box36653_3_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram323_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a15310a18531808150))).map Grid.toRows)
private def box36653_3_gram331_run0 : Option (Grid 11) := box36653_3_gram331_run0Rows.map Grid.ofRows
private theorem box36653_3_gram331_run0_eq : (box36653_3_gram323_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a15310a18531808150)) = box36653_3_gram331_run0 := by decide +kernel

private def box36653_3_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram331_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram331_run8 : Option (Grid 11) := box36653_3_gram331_run8Rows.map Grid.ofRows
private theorem box36653_3_gram331_run8_eq : (box36653_3_gram331_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram331_run8 := by decide +kernel

private theorem box36653_3_gram331_run : box36653_3_gram323_right.bind (run row36653Orientation.signs 9 0x53a8a3844380405154a15310a18531808150) = box36653_3_gram331_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380405154a15310a18531808150 box36653_3_gram331_run0_eq (box36653_3_gram331_run8_eq)

private def box36653_3_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram331_run8 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram331_left : Option (Grid 11) := box36653_3_gram331_leftRows.map Grid.ofRows
private theorem box36653_3_gram331_left_eq : splitChild? row36653Orientation.signs box36653_3_gram331_run8 0 0 0 5 (183073406781041) false = box36653_3_gram331_left := by decide +kernel

private def box36653_3_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram331_run8 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram331_right : Option (Grid 11) := box36653_3_gram331_rightRows.map Grid.ofRows
private theorem box36653_3_gram331_right_eq : splitChild? row36653Orientation.signs box36653_3_gram331_run8 0 0 0 5 (183073406781041) true = box36653_3_gram331_right := by decide +kernel

private def box36653_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram331_left.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_3_gram332_run0 : Option (Grid 11) := box36653_3_gram332_run0Rows.map Grid.ofRows
private theorem box36653_3_gram332_run0_eq : (box36653_3_gram331_left.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210a1856582408153803180825081502150)) = box36653_3_gram332_run0 := by decide +kernel

private def box36653_3_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram332_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210))).map Grid.toRows)
private def box36653_3_gram332_run8 : Option (Grid 11) := box36653_3_gram332_run8Rows.map Grid.ofRows
private theorem box36653_3_gram332_run8_eq : (box36653_3_gram332_run0.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210)) = box36653_3_gram332_run8 := by decide +kernel

private def box36653_3_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram332_run8.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414231326053a8))).map Grid.toRows)
private def box36653_3_gram332_run16 : Option (Grid 11) := box36653_3_gram332_run16Rows.map Grid.ofRows
private theorem box36653_3_gram332_run16_eq : (box36653_3_gram332_run8.bind (run row36653Orientation.signs 8 0x21a4a152a142a2414286a2856453658282414231326053a8)) = box36653_3_gram332_run16 := by decide +kernel

private def box36653_3_gram332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram332_run16.bind (run row36653Orientation.signs 4 0x21a4a152a142a241))).map Grid.toRows)
private def box36653_3_gram332_run24 : Option (Grid 11) := box36653_3_gram332_run24Rows.map Grid.ofRows
private theorem box36653_3_gram332_run24_eq : (box36653_3_gram332_run16.bind (run row36653Orientation.signs 4 0x21a4a152a142a241)) = box36653_3_gram332_run24 := by decide +kernel

private theorem box36653_3_gram332_run : box36653_3_gram331_left.bind (run row36653Orientation.signs 28 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210a1856582408153803180825081502150) = box36653_3_gram332_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210a1856582408153803180825081502150 box36653_3_gram332_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210 box36653_3_gram332_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x21a4a152a142a2414286a2856453658282414231326053a8 box36653_3_gram332_run16_eq (box36653_3_gram332_run24_eq)))

def box36653_3_gram332 : Tree 11 := .close 28 0x21a4a152a142a2414286a2856453658282414231326053a84286a3846453603254a1438042103210a1856582408153803180825081502150
private theorem box36653_3_gram332_checked : box36653_3_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram331_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram332_run (by decide +kernel)

private def box36653_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram331_right.bind (run row36653Orientation.signs 3 0x612081502150))).map Grid.toRows)
private def box36653_3_gram333_run0 : Option (Grid 11) := box36653_3_gram333_run0Rows.map Grid.ofRows
private theorem box36653_3_gram333_run0_eq : (box36653_3_gram331_right.bind (run row36653Orientation.signs 3 0x612081502150)) = box36653_3_gram333_run0 := by decide +kernel

private theorem box36653_3_gram333_run : box36653_3_gram331_right.bind (run row36653Orientation.signs 3 0x612081502150) = box36653_3_gram333_run0 :=
  box36653_3_gram333_run0_eq

private def box36653_3_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram333_run0 0 0 5 8 (-54435532648124) false).map Grid.toRows)
private def box36653_3_gram333_left : Option (Grid 11) := box36653_3_gram333_leftRows.map Grid.ofRows
private theorem box36653_3_gram333_left_eq : splitChild? row36653Orientation.signs box36653_3_gram333_run0 0 0 5 8 (-54435532648124) false = box36653_3_gram333_left := by decide +kernel

private def box36653_3_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram333_run0 0 0 5 8 (-54435532648124) true).map Grid.toRows)
private def box36653_3_gram333_right : Option (Grid 11) := box36653_3_gram333_rightRows.map Grid.ofRows
private theorem box36653_3_gram333_right_eq : splitChild? row36653Orientation.signs box36653_3_gram333_run0 0 0 5 8 (-54435532648124) true = box36653_3_gram333_right := by decide +kernel

private def box36653_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram333_left.bind (run row36653Orientation.signs 8 0x4286645353a8a38443804210405154a1a185658253808250))).map Grid.toRows)
private def box36653_3_gram334_run0 : Option (Grid 11) := box36653_3_gram334_run0Rows.map Grid.ofRows
private theorem box36653_3_gram334_run0_eq : (box36653_3_gram333_left.bind (run row36653Orientation.signs 8 0x4286645353a8a38443804210405154a1a185658253808250)) = box36653_3_gram334_run0 := by decide +kernel

private def box36653_3_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram334_run0.bind (run row36653Orientation.signs 4 0x4286645353a8a384))).map Grid.toRows)
private def box36653_3_gram334_run8 : Option (Grid 11) := box36653_3_gram334_run8Rows.map Grid.ofRows
private theorem box36653_3_gram334_run8_eq : (box36653_3_gram334_run0.bind (run row36653Orientation.signs 4 0x4286645353a8a384)) = box36653_3_gram334_run8 := by decide +kernel

private theorem box36653_3_gram334_run : box36653_3_gram333_left.bind (run row36653Orientation.signs 12 0x4286645353a8a38443804210405154a1a185658253808250) = box36653_3_gram334_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x4286645353a8a38443804210405154a1a185658253808250 box36653_3_gram334_run0_eq (box36653_3_gram334_run8_eq)

private def box36653_3_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram334_run8 0 0 0 8 (105890682301289) false).map Grid.toRows)
private def box36653_3_gram334_left : Option (Grid 11) := box36653_3_gram334_leftRows.map Grid.ofRows
private theorem box36653_3_gram334_left_eq : splitChild? row36653Orientation.signs box36653_3_gram334_run8 0 0 0 8 (105890682301289) false = box36653_3_gram334_left := by decide +kernel

private def box36653_3_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram334_run8 0 0 0 8 (105890682301289) true).map Grid.toRows)
private def box36653_3_gram334_right : Option (Grid 11) := box36653_3_gram334_rightRows.map Grid.ofRows
private theorem box36653_3_gram334_right_eq : splitChild? row36653Orientation.signs box36653_3_gram334_run8 0 0 0 8 (105890682301289) true = box36653_3_gram334_right := by decide +kernel

private def box36653_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram334_left.bind (run row36653Orientation.signs 8 0x42868265658454636453654365828241543142315380438031808150))).map Grid.toRows)
private def box36653_3_gram335_run0 : Option (Grid 11) := box36653_3_gram335_run0Rows.map Grid.ofRows
private theorem box36653_3_gram335_run0_eq : (box36653_3_gram334_left.bind (run row36653Orientation.signs 8 0x42868265658454636453654365828241543142315380438031808150)) = box36653_3_gram335_run0 := by decide +kernel

private def box36653_3_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram335_run0.bind (run row36653Orientation.signs 6 0x428682656584546364536543))).map Grid.toRows)
private def box36653_3_gram335_run8 : Option (Grid 11) := box36653_3_gram335_run8Rows.map Grid.ofRows
private theorem box36653_3_gram335_run8_eq : (box36653_3_gram335_run0.bind (run row36653Orientation.signs 6 0x428682656584546364536543)) = box36653_3_gram335_run8 := by decide +kernel

private theorem box36653_3_gram335_run : box36653_3_gram334_left.bind (run row36653Orientation.signs 14 0x42868265658454636453654365828241543142315380438031808150) = box36653_3_gram335_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42868265658454636453654365828241543142315380438031808150 box36653_3_gram335_run0_eq (box36653_3_gram335_run8_eq)

def box36653_3_gram335 : Tree 11 := .close 14 0x42868265658454636453654365828241543142315380438031808150
private theorem box36653_3_gram335_checked : box36653_3_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram334_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram335_run (by decide +kernel)

private def box36653_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram334_right.bind (run row36653Orientation.signs 8 0x61846453615365828241543142314380318082508150))).map Grid.toRows)
private def box36653_3_gram336_run0 : Option (Grid 11) := box36653_3_gram336_run0Rows.map Grid.ofRows
private theorem box36653_3_gram336_run0_eq : (box36653_3_gram334_right.bind (run row36653Orientation.signs 8 0x61846453615365828241543142314380318082508150)) = box36653_3_gram336_run0 := by decide +kernel

private def box36653_3_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram336_run0.bind (run row36653Orientation.signs 3 0x618464536153))).map Grid.toRows)
private def box36653_3_gram336_run8 : Option (Grid 11) := box36653_3_gram336_run8Rows.map Grid.ofRows
private theorem box36653_3_gram336_run8_eq : (box36653_3_gram336_run0.bind (run row36653Orientation.signs 3 0x618464536153)) = box36653_3_gram336_run8 := by decide +kernel

private theorem box36653_3_gram336_run : box36653_3_gram334_right.bind (run row36653Orientation.signs 11 0x61846453615365828241543142314380318082508150) = box36653_3_gram336_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846453615365828241543142314380318082508150 box36653_3_gram336_run0_eq (box36653_3_gram336_run8_eq)

def box36653_3_gram336 : Tree 11 := .close 11 0x61846453615365828241543142314380318082508150
private theorem box36653_3_gram336_checked : box36653_3_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram334_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram336_run (by decide +kernel)

def box36653_3_gram334 : Tree 11 := .split 12 0x4286645353a8a38443804210405154a1a185658253808250 0 8 (105890682301289) box36653_3_gram335 box36653_3_gram336
private theorem box36653_3_gram334_checked : box36653_3_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram333_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram334_run box36653_3_gram334_left_eq box36653_3_gram334_right_eq box36653_3_gram335_checked box36653_3_gram336_checked

private def box36653_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram333_right.bind (run row36653Orientation.signs 8 0x43214380324043a64286a68532854085546364536582824142314380421053a842866453658240815380318082508150))).map Grid.toRows)
private def box36653_3_gram337_run0 : Option (Grid 11) := box36653_3_gram337_run0Rows.map Grid.ofRows
private theorem box36653_3_gram337_run0_eq : (box36653_3_gram333_right.bind (run row36653Orientation.signs 8 0x43214380324043a64286a68532854085546364536582824142314380421053a842866453658240815380318082508150)) = box36653_3_gram337_run0 := by decide +kernel

private def box36653_3_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram337_run0.bind (run row36653Orientation.signs 8 0x43214380324043a64286a68532854085546364536582824142314380421053a8))).map Grid.toRows)
private def box36653_3_gram337_run8 : Option (Grid 11) := box36653_3_gram337_run8Rows.map Grid.ofRows
private theorem box36653_3_gram337_run8_eq : (box36653_3_gram337_run0.bind (run row36653Orientation.signs 8 0x43214380324043a64286a68532854085546364536582824142314380421053a8)) = box36653_3_gram337_run8 := by decide +kernel

private def box36653_3_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram337_run8.bind (run row36653Orientation.signs 8 0x43214380324043a64286a68532854085))).map Grid.toRows)
private def box36653_3_gram337_run16 : Option (Grid 11) := box36653_3_gram337_run16Rows.map Grid.ofRows
private theorem box36653_3_gram337_run16_eq : (box36653_3_gram337_run8.bind (run row36653Orientation.signs 8 0x43214380324043a64286a68532854085)) = box36653_3_gram337_run16 := by decide +kernel

private theorem box36653_3_gram337_run : box36653_3_gram333_right.bind (run row36653Orientation.signs 24 0x43214380324043a64286a68532854085546364536582824142314380421053a842866453658240815380318082508150) = box36653_3_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x43214380324043a64286a68532854085546364536582824142314380421053a842866453658240815380318082508150 box36653_3_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x43214380324043a64286a68532854085546364536582824142314380421053a8 box36653_3_gram337_run8_eq (box36653_3_gram337_run16_eq))

def box36653_3_gram337 : Tree 11 := .close 24 0x43214380324043a64286a68532854085546364536582824142314380421053a842866453658240815380318082508150
private theorem box36653_3_gram337_checked : box36653_3_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram333_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram337_run (by decide +kernel)

def box36653_3_gram333 : Tree 11 := .split 3 0x612081502150 5 8 (-54435532648124) box36653_3_gram334 box36653_3_gram337
private theorem box36653_3_gram333_checked : box36653_3_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram331_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram333_run box36653_3_gram333_left_eq box36653_3_gram333_right_eq box36653_3_gram334_checked box36653_3_gram337_checked

def box36653_3_gram331 : Tree 11 := .split 9 0x53a8a3844380405154a15310a18531808150 0 5 (183073406781041) box36653_3_gram332 box36653_3_gram333
private theorem box36653_3_gram331_checked : box36653_3_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram323_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram331_run box36653_3_gram331_left_eq box36653_3_gram331_right_eq box36653_3_gram332_checked box36653_3_gram333_checked

def box36653_3_gram323 : Tree 11 := .split 0 0x0 5 8 (-67299320061416) box36653_3_gram324 box36653_3_gram331
private theorem box36653_3_gram323_checked : box36653_3_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram322_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram323_run box36653_3_gram323_left_eq box36653_3_gram323_right_eq box36653_3_gram324_checked box36653_3_gram331_checked

private def box36653_3_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram322_right.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a3846543405154314380532053a8a384405143805410321040833180))).map Grid.toRows)
private def box36653_3_gram338_run0 : Option (Grid 11) := box36653_3_gram338_run0Rows.map Grid.ofRows
private theorem box36653_3_gram338_run0_eq : (box36653_3_gram322_right.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a3846543405154314380532053a8a384405143805410321040833180)) = box36653_3_gram338_run0 := by decide +kernel

private def box36653_3_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram338_run0.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a38465434051543143805320))).map Grid.toRows)
private def box36653_3_gram338_run8 : Option (Grid 11) := box36653_3_gram338_run8Rows.map Grid.ofRows
private theorem box36653_3_gram338_run8_eq : (box36653_3_gram338_run0.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a38465434051543143805320)) = box36653_3_gram338_run8 := by decide +kernel

private def box36653_3_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram338_run8.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431))).map Grid.toRows)
private def box36653_3_gram338_run16 : Option (Grid 11) := box36653_3_gram338_run16Rows.map Grid.ofRows
private theorem box36653_3_gram338_run16_eq : (box36653_3_gram338_run8.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431)) = box36653_3_gram338_run16 := by decide +kernel

private def box36653_3_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram338_run16.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a3544063654360524380652054104063654360525431))).map Grid.toRows)
private def box36653_3_gram338_run24 : Option (Grid 11) := box36653_3_gram338_run24Rows.map Grid.ofRows
private theorem box36653_3_gram338_run24_eq : (box36653_3_gram338_run16.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a3544063654360524380652054104063654360525431)) = box36653_3_gram338_run24 := by decide +kernel

private def box36653_3_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram338_run24.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543))).map Grid.toRows)
private def box36653_3_gram338_run32 : Option (Grid 11) := box36653_3_gram338_run32Rows.map Grid.ofRows
private theorem box36653_3_gram338_run32_eq : (box36653_3_gram338_run24.bind (run row36653Orientation.signs 8 0x504154634063605243805360652053a8a35440636543)) = box36653_3_gram338_run32 := by decide +kernel

private def box36653_3_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram338_run32.bind (run row36653Orientation.signs 3 0x504154634063))).map Grid.toRows)
private def box36653_3_gram338_run40 : Option (Grid 11) := box36653_3_gram338_run40Rows.map Grid.ofRows
private theorem box36653_3_gram338_run40_eq : (box36653_3_gram338_run32.bind (run row36653Orientation.signs 3 0x504154634063)) = box36653_3_gram338_run40 := by decide +kernel

private theorem box36653_3_gram338_run : box36653_3_gram322_right.bind (run row36653Orientation.signs 43 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a3846543405154314380532053a8a384405143805410321040833180) = box36653_3_gram338_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a3846543405154314380532053a8a384405143805410321040833180 box36653_3_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a38465434051543143805320 box36653_3_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431 box36653_3_gram338_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x504154634063605243805360652053a8a3544063654360524380652054104063654360525431 box36653_3_gram338_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x504154634063605243805360652053a8a35440636543 box36653_3_gram338_run32_eq (box36653_3_gram338_run40_eq)))))

def box36653_3_gram338 : Tree 11 := .close 43 0x504154634063605243805360652053a8a35440636543605243806520541040636543605254314380652053a8a3846543605240515431438053a8a3846543405154314380532053a8a384405143805410321040833180
private theorem box36653_3_gram338_checked : box36653_3_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram322_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram338_run (by decide +kernel)

def box36653_3_gram322 : Tree 11 := .split 1 0x2150 0 8 (118754469714581) box36653_3_gram323 box36653_3_gram338
private theorem box36653_3_gram322_checked : box36653_3_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram312_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram322_run box36653_3_gram322_left_eq box36653_3_gram322_right_eq box36653_3_gram323_checked box36653_3_gram338_checked

def box36653_3_gram312 : Tree 11 := .split 0 0x0 0 5 (170209619367749) box36653_3_gram313 box36653_3_gram322
private theorem box36653_3_gram312_checked : box36653_3_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram311_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram312_run box36653_3_gram312_left_eq box36653_3_gram312_right_eq box36653_3_gram313_checked box36653_3_gram322_checked

private def box36653_3_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram311_right.bind (run row36653Orientation.signs 4 0xa3844380405154a8))).map Grid.toRows)
private def box36653_3_gram339_run0 : Option (Grid 11) := box36653_3_gram339_run0Rows.map Grid.ofRows
private theorem box36653_3_gram339_run0_eq : (box36653_3_gram311_right.bind (run row36653Orientation.signs 4 0xa3844380405154a8)) = box36653_3_gram339_run0 := by decide +kernel

private theorem box36653_3_gram339_run : box36653_3_gram311_right.bind (run row36653Orientation.signs 4 0xa3844380405154a8) = box36653_3_gram339_run0 :=
  box36653_3_gram339_run0_eq

private def box36653_3_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram339_run0 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram339_left : Option (Grid 11) := box36653_3_gram339_leftRows.map Grid.ofRows
private theorem box36653_3_gram339_left_eq : splitChild? row36653Orientation.signs box36653_3_gram339_run0 0 0 0 5 (170209619367749) false = box36653_3_gram339_left := by decide +kernel

private def box36653_3_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram339_run0 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram339_right : Option (Grid 11) := box36653_3_gram339_rightRows.map Grid.ofRows
private theorem box36653_3_gram339_right_eq : splitChild? row36653Orientation.signs box36653_3_gram339_run0 0 0 0 5 (170209619367749) true = box36653_3_gram339_right := by decide +kernel

private def box36653_3_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram339_left.bind (run row36653Orientation.signs 6 0x54a1a1858150814040512150))).map Grid.toRows)
private def box36653_3_gram340_run0 : Option (Grid 11) := box36653_3_gram340_run0Rows.map Grid.ofRows
private theorem box36653_3_gram340_run0_eq : (box36653_3_gram339_left.bind (run row36653Orientation.signs 6 0x54a1a1858150814040512150)) = box36653_3_gram340_run0 := by decide +kernel

private theorem box36653_3_gram340_run : box36653_3_gram339_left.bind (run row36653Orientation.signs 6 0x54a1a1858150814040512150) = box36653_3_gram340_run0 :=
  box36653_3_gram340_run0_eq

private def box36653_3_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram340_run0 0 0 5 8 (-15844170408248) false).map Grid.toRows)
private def box36653_3_gram340_left : Option (Grid 11) := box36653_3_gram340_leftRows.map Grid.ofRows
private theorem box36653_3_gram340_left_eq : splitChild? row36653Orientation.signs box36653_3_gram340_run0 0 0 5 8 (-15844170408248) false = box36653_3_gram340_left := by decide +kernel

private def box36653_3_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram340_run0 0 0 5 8 (-15844170408248) true).map Grid.toRows)
private def box36653_3_gram340_right : Option (Grid 11) := box36653_3_gram340_rightRows.map Grid.ofRows
private theorem box36653_3_gram340_right_eq : splitChild? row36653Orientation.signs box36653_3_gram340_run0 0 0 5 8 (-15844170408248) true = box36653_3_gram340_right := by decide +kernel

private def box36653_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram340_left.bind (run row36653Orientation.signs 8 0x53a8a340a0834380a3405320a083a052a2858250))).map Grid.toRows)
private def box36653_3_gram341_run0 : Option (Grid 11) := box36653_3_gram341_run0Rows.map Grid.ofRows
private theorem box36653_3_gram341_run0_eq : (box36653_3_gram340_left.bind (run row36653Orientation.signs 8 0x53a8a340a0834380a3405320a083a052a2858250)) = box36653_3_gram341_run0 := by decide +kernel

private def box36653_3_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram341_run0.bind (run row36653Orientation.signs 2 0x53a8a340))).map Grid.toRows)
private def box36653_3_gram341_run8 : Option (Grid 11) := box36653_3_gram341_run8Rows.map Grid.ofRows
private theorem box36653_3_gram341_run8_eq : (box36653_3_gram341_run0.bind (run row36653Orientation.signs 2 0x53a8a340)) = box36653_3_gram341_run8 := by decide +kernel

private theorem box36653_3_gram341_run : box36653_3_gram340_left.bind (run row36653Orientation.signs 10 0x53a8a340a0834380a3405320a083a052a2858250) = box36653_3_gram341_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a340a0834380a3405320a083a052a2858250 box36653_3_gram341_run0_eq (box36653_3_gram341_run8_eq)

private def box36653_3_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram341_run8 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram341_left : Option (Grid 11) := box36653_3_gram341_leftRows.map Grid.ofRows
private theorem box36653_3_gram341_left_eq : splitChild? row36653Orientation.signs box36653_3_gram341_run8 0 0 0 8 (118754469714581) false = box36653_3_gram341_left := by decide +kernel

private def box36653_3_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram341_run8 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram341_right : Option (Grid 11) := box36653_3_gram341_rightRows.map Grid.ofRows
private theorem box36653_3_gram341_right_eq : splitChild? row36653Orientation.signs box36653_3_gram341_run8 0 0 0 8 (118754469714581) true = box36653_3_gram341_right := by decide +kernel

private def box36653_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram341_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a340a285405153415480438031808250))).map Grid.toRows)
private def box36653_3_gram342_run0 : Option (Grid 11) := box36653_3_gram342_run0Rows.map Grid.ofRows
private theorem box36653_3_gram342_run0_eq : (box36653_3_gram341_left.bind (run row36653Orientation.signs 8 0x80a5a085a0835083a0525380a340a285405153415480438031808250)) = box36653_3_gram342_run0 := by decide +kernel

private def box36653_3_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram342_run0.bind (run row36653Orientation.signs 6 0x80a5a085a0835083a0525380))).map Grid.toRows)
private def box36653_3_gram342_run8 : Option (Grid 11) := box36653_3_gram342_run8Rows.map Grid.ofRows
private theorem box36653_3_gram342_run8_eq : (box36653_3_gram342_run0.bind (run row36653Orientation.signs 6 0x80a5a085a0835083a0525380)) = box36653_3_gram342_run8 := by decide +kernel

private theorem box36653_3_gram342_run : box36653_3_gram341_left.bind (run row36653Orientation.signs 14 0x80a5a085a0835083a0525380a340a285405153415480438031808250) = box36653_3_gram342_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a5a085a0835083a0525380a340a285405153415480438031808250 box36653_3_gram342_run0_eq (box36653_3_gram342_run8_eq)

def box36653_3_gram342 : Tree 11 := .close 14 0x80a5a085a0835083a0525380a340a285405153415480438031808250
private theorem box36653_3_gram342_checked : box36653_3_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram341_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram342_run (by decide +kernel)

private def box36653_3_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram341_right.bind (run row36653Orientation.signs 8 0x40a5a083546340636052543153804380a34053406520a0546083408365436043405153415431438031808150))).map Grid.toRows)
private def box36653_3_gram343_run0 : Option (Grid 11) := box36653_3_gram343_run0Rows.map Grid.ofRows
private theorem box36653_3_gram343_run0_eq : (box36653_3_gram341_right.bind (run row36653Orientation.signs 8 0x40a5a083546340636052543153804380a34053406520a0546083408365436043405153415431438031808150)) = box36653_3_gram343_run0 := by decide +kernel

private def box36653_3_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram343_run0.bind (run row36653Orientation.signs 8 0x40a5a083546340636052543153804380a34053406520a05460834083))).map Grid.toRows)
private def box36653_3_gram343_run8 : Option (Grid 11) := box36653_3_gram343_run8Rows.map Grid.ofRows
private theorem box36653_3_gram343_run8_eq : (box36653_3_gram343_run0.bind (run row36653Orientation.signs 8 0x40a5a083546340636052543153804380a34053406520a05460834083)) = box36653_3_gram343_run8 := by decide +kernel

private def box36653_3_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram343_run8.bind (run row36653Orientation.signs 6 0x40a5a0835463406360525431))).map Grid.toRows)
private def box36653_3_gram343_run16 : Option (Grid 11) := box36653_3_gram343_run16Rows.map Grid.ofRows
private theorem box36653_3_gram343_run16_eq : (box36653_3_gram343_run8.bind (run row36653Orientation.signs 6 0x40a5a0835463406360525431)) = box36653_3_gram343_run16 := by decide +kernel

private theorem box36653_3_gram343_run : box36653_3_gram341_right.bind (run row36653Orientation.signs 22 0x40a5a083546340636052543153804380a34053406520a0546083408365436043405153415431438031808150) = box36653_3_gram343_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x40a5a083546340636052543153804380a34053406520a0546083408365436043405153415431438031808150 box36653_3_gram343_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40a5a083546340636052543153804380a34053406520a05460834083 box36653_3_gram343_run8_eq (box36653_3_gram343_run16_eq))

def box36653_3_gram343 : Tree 11 := .close 22 0x40a5a083546340636052543153804380a34053406520a0546083408365436043405153415431438031808150
private theorem box36653_3_gram343_checked : box36653_3_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram341_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram343_run (by decide +kernel)

def box36653_3_gram341 : Tree 11 := .split 10 0x53a8a340a0834380a3405320a083a052a2858250 0 8 (118754469714581) box36653_3_gram342 box36653_3_gram343
private theorem box36653_3_gram341_checked : box36653_3_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram340_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram341_run box36653_3_gram341_left_eq box36653_3_gram341_right_eq box36653_3_gram342_checked box36653_3_gram343_checked

private def box36653_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram340_right.bind (run row36653Orientation.signs 8 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a853a882a5a18531846582405182508150))).map Grid.toRows)
private def box36653_3_gram344_run0 : Option (Grid 11) := box36653_3_gram344_run0Rows.map Grid.ofRows
private theorem box36653_3_gram344_run0_eq : (box36653_3_gram340_right.bind (run row36653Orientation.signs 8 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a853a882a5a18531846582405182508150)) = box36653_3_gram344_run0 := by decide +kernel

private def box36653_3_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram344_run0.bind (run row36653Orientation.signs 8 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a8))).map Grid.toRows)
private def box36653_3_gram344_run8 : Option (Grid 11) := box36653_3_gram344_run8Rows.map Grid.ofRows
private theorem box36653_3_gram344_run8_eq : (box36653_3_gram344_run0.bind (run row36653Orientation.signs 8 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a8)) = box36653_3_gram344_run8 := by decide +kernel

private def box36653_3_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram344_run8.bind (run row36653Orientation.signs 8 0x632132406120428661843264604343806430421042864385))).map Grid.toRows)
private def box36653_3_gram344_run16 : Option (Grid 11) := box36653_3_gram344_run16Rows.map Grid.ofRows
private theorem box36653_3_gram344_run16_eq : (box36653_3_gram344_run8.bind (run row36653Orientation.signs 8 0x632132406120428661843264604343806430421042864385)) = box36653_3_gram344_run16 := by decide +kernel

private def box36653_3_gram344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram344_run16.bind (run row36653Orientation.signs 4 0x6321324061204286))).map Grid.toRows)
private def box36653_3_gram344_run24 : Option (Grid 11) := box36653_3_gram344_run24Rows.map Grid.ofRows
private theorem box36653_3_gram344_run24_eq : (box36653_3_gram344_run16.bind (run row36653Orientation.signs 4 0x6321324061204286)) = box36653_3_gram344_run24 := by decide +kernel

private theorem box36653_3_gram344_run : box36653_3_gram340_right.bind (run row36653Orientation.signs 28 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a853a882a5a18531846582405182508150) = box36653_3_gram344_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a853a882a5a18531846582405182508150 box36653_3_gram344_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a8 box36653_3_gram344_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x632132406120428661843264604343806430421042864385 box36653_3_gram344_run16_eq (box36653_3_gram344_run24_eq)))

def box36653_3_gram344 : Tree 11 := .close 28 0x6321324061204286618432646043438064304210428643856483605254a1405153804380531054a853a882a5a18531846582405182508150
private theorem box36653_3_gram344_checked : box36653_3_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram340_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram344_run (by decide +kernel)

def box36653_3_gram340 : Tree 11 := .split 6 0x54a1a1858150814040512150 5 8 (-15844170408248) box36653_3_gram341 box36653_3_gram344
private theorem box36653_3_gram340_checked : box36653_3_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram340_run box36653_3_gram340_left_eq box36653_3_gram340_right_eq box36653_3_gram341_checked box36653_3_gram344_checked

private def box36653_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram339_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram345_run0 : Option (Grid 11) := box36653_3_gram345_run0Rows.map Grid.ofRows
private theorem box36653_3_gram345_run0_eq : (box36653_3_gram339_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram345_run0 := by decide +kernel

private theorem box36653_3_gram345_run : box36653_3_gram339_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram345_run0 :=
  box36653_3_gram345_run0_eq

private def box36653_3_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram345_run0 0 0 5 8 (-15844170408248) false).map Grid.toRows)
private def box36653_3_gram345_left : Option (Grid 11) := box36653_3_gram345_leftRows.map Grid.ofRows
private theorem box36653_3_gram345_left_eq : splitChild? row36653Orientation.signs box36653_3_gram345_run0 0 0 5 8 (-15844170408248) false = box36653_3_gram345_left := by decide +kernel

private def box36653_3_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram345_run0 0 0 5 8 (-15844170408248) true).map Grid.toRows)
private def box36653_3_gram345_right : Option (Grid 11) := box36653_3_gram345_rightRows.map Grid.ofRows
private theorem box36653_3_gram345_right_eq : splitChild? row36653Orientation.signs box36653_3_gram345_run0 0 0 5 8 (-15844170408248) true = box36653_3_gram345_right := by decide +kernel

private theorem box36653_3_gram346_run : box36653_3_gram345_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram345_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram345_left

private def box36653_3_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram345_left 0 0 0 8 (118754469714581) false).map Grid.toRows)
private def box36653_3_gram346_left : Option (Grid 11) := box36653_3_gram346_leftRows.map Grid.ofRows
private theorem box36653_3_gram346_left_eq : splitChild? row36653Orientation.signs box36653_3_gram345_left 0 0 0 8 (118754469714581) false = box36653_3_gram346_left := by decide +kernel

private def box36653_3_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram345_left 0 0 0 8 (118754469714581) true).map Grid.toRows)
private def box36653_3_gram346_right : Option (Grid 11) := box36653_3_gram346_rightRows.map Grid.ofRows
private theorem box36653_3_gram346_right_eq : splitChild? row36653Orientation.signs box36653_3_gram345_left 0 0 0 8 (118754469714581) true = box36653_3_gram346_right := by decide +kernel

private def box36653_3_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram346_left.bind (run row36653Orientation.signs 8 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8a285a185a38465824380318082508150))).map Grid.toRows)
private def box36653_3_gram347_run0 : Option (Grid 11) := box36653_3_gram347_run0Rows.map Grid.ofRows
private theorem box36653_3_gram347_run0_eq : (box36653_3_gram346_left.bind (run row36653Orientation.signs 8 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8a285a185a38465824380318082508150)) = box36653_3_gram347_run0 := by decide +kernel

private def box36653_3_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram347_run0.bind (run row36653Orientation.signs 8 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8))).map Grid.toRows)
private def box36653_3_gram347_run8 : Option (Grid 11) := box36653_3_gram347_run8Rows.map Grid.ofRows
private theorem box36653_3_gram347_run8_eq : (box36653_3_gram347_run0.bind (run row36653Orientation.signs 8 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8)) = box36653_3_gram347_run8 := by decide +kernel

private def box36653_3_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram347_run8.bind (run row36653Orientation.signs 8 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a340))).map Grid.toRows)
private def box36653_3_gram347_run16 : Option (Grid 11) := box36653_3_gram347_run16Rows.map Grid.ofRows
private theorem box36653_3_gram347_run16_eq : (box36653_3_gram347_run8.bind (run row36653Orientation.signs 8 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a340)) = box36653_3_gram347_run16 := by decide +kernel

private def box36653_3_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram347_run16.bind (run row36653Orientation.signs 8 0x43213240432042104286406382536032326164313260612061846453))).map Grid.toRows)
private def box36653_3_gram347_run24 : Option (Grid 11) := box36653_3_gram347_run24Rows.map Grid.ofRows
private theorem box36653_3_gram347_run24_eq : (box36653_3_gram347_run16.bind (run row36653Orientation.signs 8 0x43213240432042104286406382536032326164313260612061846453)) = box36653_3_gram347_run24 := by decide +kernel

private def box36653_3_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram347_run24.bind (run row36653Orientation.signs 6 0x432132404320421042864063))).map Grid.toRows)
private def box36653_3_gram347_run32 : Option (Grid 11) := box36653_3_gram347_run32Rows.map Grid.ofRows
private theorem box36653_3_gram347_run32_eq : (box36653_3_gram347_run24.bind (run row36653Orientation.signs 6 0x432132404320421042864063)) = box36653_3_gram347_run32 := by decide +kernel

private theorem box36653_3_gram347_run : box36653_3_gram346_left.bind (run row36653Orientation.signs 38 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8a285a185a38465824380318082508150) = box36653_3_gram347_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8a285a185a38465824380318082508150 box36653_3_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8 box36653_3_gram347_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a340 box36653_3_gram347_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x43213240432042104286406382536032326164313260612061846453 box36653_3_gram347_run24_eq (box36653_3_gram347_run32_eq))))

def box36653_3_gram347 : Tree 11 := .close 38 0x4321324043204210428640638253603232616431326061206184645360436052405153a8546365434380a34040515463a05254a153805310321053a8a285a185a38465824380318082508150
private theorem box36653_3_gram347_checked : box36653_3_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram346_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram347_run (by decide +kernel)

private def box36653_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram346_right.bind (run row36653Orientation.signs 8 0x50626543604340515380438053405320541053a84083))).map Grid.toRows)
private def box36653_3_gram348_run0 : Option (Grid 11) := box36653_3_gram348_run0Rows.map Grid.ofRows
private theorem box36653_3_gram348_run0_eq : (box36653_3_gram346_right.bind (run row36653Orientation.signs 8 0x50626543604340515380438053405320541053a84083)) = box36653_3_gram348_run0 := by decide +kernel

private def box36653_3_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram348_run0.bind (run row36653Orientation.signs 3 0x506265436043))).map Grid.toRows)
private def box36653_3_gram348_run8 : Option (Grid 11) := box36653_3_gram348_run8Rows.map Grid.ofRows
private theorem box36653_3_gram348_run8_eq : (box36653_3_gram348_run0.bind (run row36653Orientation.signs 3 0x506265436043)) = box36653_3_gram348_run8 := by decide +kernel

private theorem box36653_3_gram348_run : box36653_3_gram346_right.bind (run row36653Orientation.signs 11 0x50626543604340515380438053405320541053a84083) = box36653_3_gram348_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x50626543604340515380438053405320541053a84083 box36653_3_gram348_run0_eq (box36653_3_gram348_run8_eq)

def box36653_3_gram348 : Tree 11 := .close 11 0x50626543604340515380438053405320541053a84083
private theorem box36653_3_gram348_checked : box36653_3_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram346_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram348_run (by decide +kernel)

def box36653_3_gram346 : Tree 11 := .split 0 0x0 0 8 (118754469714581) box36653_3_gram347 box36653_3_gram348
private theorem box36653_3_gram346_checked : box36653_3_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram345_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram346_run box36653_3_gram346_left_eq box36653_3_gram346_right_eq box36653_3_gram347_checked box36653_3_gram348_checked

private def box36653_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram345_right.bind (run row36653Orientation.signs 8 0x3261632161503240314065206120421042866184645365436043605240515380438053408140541065824051534154a882a58250))).map Grid.toRows)
private def box36653_3_gram349_run0 : Option (Grid 11) := box36653_3_gram349_run0Rows.map Grid.ofRows
private theorem box36653_3_gram349_run0_eq : (box36653_3_gram345_right.bind (run row36653Orientation.signs 8 0x3261632161503240314065206120421042866184645365436043605240515380438053408140541065824051534154a882a58250)) = box36653_3_gram349_run0 := by decide +kernel

private def box36653_3_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram349_run0.bind (run row36653Orientation.signs 8 0x326163216150324031406520612042104286618464536543604360524051538043805340))).map Grid.toRows)
private def box36653_3_gram349_run8 : Option (Grid 11) := box36653_3_gram349_run8Rows.map Grid.ofRows
private theorem box36653_3_gram349_run8_eq : (box36653_3_gram349_run0.bind (run row36653Orientation.signs 8 0x326163216150324031406520612042104286618464536543604360524051538043805340)) = box36653_3_gram349_run8 := by decide +kernel

private def box36653_3_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram349_run8.bind (run row36653Orientation.signs 8 0x3261632161503240314065206120421042866184))).map Grid.toRows)
private def box36653_3_gram349_run16 : Option (Grid 11) := box36653_3_gram349_run16Rows.map Grid.ofRows
private theorem box36653_3_gram349_run16_eq : (box36653_3_gram349_run8.bind (run row36653Orientation.signs 8 0x3261632161503240314065206120421042866184)) = box36653_3_gram349_run16 := by decide +kernel

private def box36653_3_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram349_run16.bind (run row36653Orientation.signs 2 0x32616321))).map Grid.toRows)
private def box36653_3_gram349_run24 : Option (Grid 11) := box36653_3_gram349_run24Rows.map Grid.ofRows
private theorem box36653_3_gram349_run24_eq : (box36653_3_gram349_run16.bind (run row36653Orientation.signs 2 0x32616321)) = box36653_3_gram349_run24 := by decide +kernel

private theorem box36653_3_gram349_run : box36653_3_gram345_right.bind (run row36653Orientation.signs 26 0x3261632161503240314065206120421042866184645365436043605240515380438053408140541065824051534154a882a58250) = box36653_3_gram349_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x3261632161503240314065206120421042866184645365436043605240515380438053408140541065824051534154a882a58250 box36653_3_gram349_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x326163216150324031406520612042104286618464536543604360524051538043805340 box36653_3_gram349_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x3261632161503240314065206120421042866184 box36653_3_gram349_run16_eq (box36653_3_gram349_run24_eq)))

def box36653_3_gram349 : Tree 11 := .close 26 0x3261632161503240314065206120421042866184645365436043605240515380438053408140541065824051534154a882a58250
private theorem box36653_3_gram349_checked : box36653_3_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram345_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram349_run (by decide +kernel)

def box36653_3_gram345 : Tree 11 := .split 1 0x2150 5 8 (-15844170408248) box36653_3_gram346 box36653_3_gram349
private theorem box36653_3_gram345_checked : box36653_3_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram339_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram345_run box36653_3_gram345_left_eq box36653_3_gram345_right_eq box36653_3_gram346_checked box36653_3_gram349_checked

def box36653_3_gram339 : Tree 11 := .split 4 0xa3844380405154a8 0 5 (170209619367749) box36653_3_gram340 box36653_3_gram345
private theorem box36653_3_gram339_checked : box36653_3_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram311_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram339_run box36653_3_gram339_left_eq box36653_3_gram339_right_eq box36653_3_gram340_checked box36653_3_gram345_checked

def box36653_3_gram311 : Tree 11 := .split 1 0x3180 5 8 (-41571745234832) box36653_3_gram312 box36653_3_gram339
private theorem box36653_3_gram311_checked : box36653_3_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram310_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram311_run box36653_3_gram311_left_eq box36653_3_gram311_right_eq box36653_3_gram312_checked box36653_3_gram339_checked

private def box36653_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram310_right.bind (run row36653Orientation.signs 8 0xa3844083438053204083405143805410608340838130))).map Grid.toRows)
private def box36653_3_gram350_run0 : Option (Grid 11) := box36653_3_gram350_run0Rows.map Grid.ofRows
private theorem box36653_3_gram350_run0_eq : (box36653_3_gram310_right.bind (run row36653Orientation.signs 8 0xa3844083438053204083405143805410608340838130)) = box36653_3_gram350_run0 := by decide +kernel

private def box36653_3_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram350_run0.bind (run row36653Orientation.signs 3 0xa38440834380))).map Grid.toRows)
private def box36653_3_gram350_run8 : Option (Grid 11) := box36653_3_gram350_run8Rows.map Grid.ofRows
private theorem box36653_3_gram350_run8_eq : (box36653_3_gram350_run0.bind (run row36653Orientation.signs 3 0xa38440834380)) = box36653_3_gram350_run8 := by decide +kernel

private theorem box36653_3_gram350_run : box36653_3_gram310_right.bind (run row36653Orientation.signs 11 0xa3844083438053204083405143805410608340838130) = box36653_3_gram350_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa3844083438053204083405143805410608340838130 box36653_3_gram350_run0_eq (box36653_3_gram350_run8_eq)

private def box36653_3_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram350_run8 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram350_left : Option (Grid 11) := box36653_3_gram350_leftRows.map Grid.ofRows
private theorem box36653_3_gram350_left_eq : splitChild? row36653Orientation.signs box36653_3_gram350_run8 0 0 5 8 (-41571745234832) false = box36653_3_gram350_left := by decide +kernel

private def box36653_3_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram350_run8 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram350_right : Option (Grid 11) := box36653_3_gram350_rightRows.map Grid.ofRows
private theorem box36653_3_gram350_right_eq : splitChild? row36653Orientation.signs box36653_3_gram350_run8 0 0 5 8 (-41571745234832) true = box36653_3_gram350_right := by decide +kernel

private def box36653_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram350_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram351_run0 : Option (Grid 11) := box36653_3_gram351_run0Rows.map Grid.ofRows
private theorem box36653_3_gram351_run0_eq : (box36653_3_gram350_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram351_run0 := by decide +kernel

private theorem box36653_3_gram351_run : box36653_3_gram350_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_3_gram351_run0 :=
  box36653_3_gram351_run0_eq

private def box36653_3_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram351_run0 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram351_left : Option (Grid 11) := box36653_3_gram351_leftRows.map Grid.ofRows
private theorem box36653_3_gram351_left_eq : splitChild? row36653Orientation.signs box36653_3_gram351_run0 0 0 0 5 (170209619367749) false = box36653_3_gram351_left := by decide +kernel

private def box36653_3_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram351_run0 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram351_right : Option (Grid 11) := box36653_3_gram351_rightRows.map Grid.ofRows
private theorem box36653_3_gram351_right_eq : splitChild? row36653Orientation.signs box36653_3_gram351_run0 0 0 0 5 (170209619367749) true = box36653_3_gram351_right := by decide +kernel

private def box36653_3_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram351_left.bind (run row36653Orientation.signs 8 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380541053a8a35465434051215053405410))).map Grid.toRows)
private def box36653_3_gram352_run0 : Option (Grid 11) := box36653_3_gram352_run0Rows.map Grid.ofRows
private theorem box36653_3_gram352_run0_eq : (box36653_3_gram351_left.bind (run row36653Orientation.signs 8 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380541053a8a35465434051215053405410)) = box36653_3_gram352_run0 := by decide +kernel

private def box36653_3_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram352_run0.bind (run row36653Orientation.signs 8 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380))).map Grid.toRows)
private def box36653_3_gram352_run8 : Option (Grid 11) := box36653_3_gram352_run8Rows.map Grid.ofRows
private theorem box36653_3_gram352_run8_eq : (box36653_3_gram352_run0.bind (run row36653Orientation.signs 8 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380)) = box36653_3_gram352_run8 := by decide +kernel

private def box36653_3_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram352_run8.bind (run row36653Orientation.signs 8 0x543153604360316054866584546364536143605240513160652061205410438565846184406364536052405143805360))).map Grid.toRows)
private def box36653_3_gram352_run16 : Option (Grid 11) := box36653_3_gram352_run16Rows.map Grid.ofRows
private theorem box36653_3_gram352_run16_eq : (box36653_3_gram352_run8.bind (run row36653Orientation.signs 8 0x543153604360316054866584546364536143605240513160652061205410438565846184406364536052405143805360)) = box36653_3_gram352_run16 := by decide +kernel

private def box36653_3_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram352_run16.bind (run row36653Orientation.signs 8 0x5431536043603160548665845463645361436052405131606520612054104385))).map Grid.toRows)
private def box36653_3_gram352_run24 : Option (Grid 11) := box36653_3_gram352_run24Rows.map Grid.ofRows
private theorem box36653_3_gram352_run24_eq : (box36653_3_gram352_run16.bind (run row36653Orientation.signs 8 0x5431536043603160548665845463645361436052405131606520612054104385)) = box36653_3_gram352_run24 := by decide +kernel

private def box36653_3_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram352_run24.bind (run row36653Orientation.signs 8 0x54315360436031605486658454636453))).map Grid.toRows)
private def box36653_3_gram352_run32 : Option (Grid 11) := box36653_3_gram352_run32Rows.map Grid.ofRows
private theorem box36653_3_gram352_run32_eq : (box36653_3_gram352_run24.bind (run row36653Orientation.signs 8 0x54315360436031605486658454636453)) = box36653_3_gram352_run32 := by decide +kernel

private theorem box36653_3_gram352_run : box36653_3_gram351_left.bind (run row36653Orientation.signs 40 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380541053a8a35465434051215053405410) = box36653_3_gram352_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380541053a8a35465434051215053405410 box36653_3_gram352_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380 box36653_3_gram352_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x543153604360316054866584546364536143605240513160652061205410438565846184406364536052405143805360 box36653_3_gram352_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x5431536043603160548665845463645361436052405131606520612054104385 box36653_3_gram352_run24_eq (box36653_3_gram352_run32_eq))))

def box36653_3_gram352 : Tree 11 := .close 40 0x54315360436031605486658454636453614360524051316065206120541043856584618440636453605240514380536065205410406360526520654360524380541053a8a35465434051215053405410
private theorem box36653_3_gram352_checked : box36653_3_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram351_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram352_run (by decide +kernel)

private def box36653_3_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram351_right.bind (run row36653Orientation.signs 8 0x504154606430652040636052652065846453654360524051438053406520541053a8a354605240516580534065205410))).map Grid.toRows)
private def box36653_3_gram353_run0 : Option (Grid 11) := box36653_3_gram353_run0Rows.map Grid.ofRows
private theorem box36653_3_gram353_run0_eq : (box36653_3_gram351_right.bind (run row36653Orientation.signs 8 0x504154606430652040636052652065846453654360524051438053406520541053a8a354605240516580534065205410)) = box36653_3_gram353_run0 := by decide +kernel

private def box36653_3_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram353_run0.bind (run row36653Orientation.signs 8 0x5041546064306520406360526520658464536543605240514380534065205410))).map Grid.toRows)
private def box36653_3_gram353_run8 : Option (Grid 11) := box36653_3_gram353_run8Rows.map Grid.ofRows
private theorem box36653_3_gram353_run8_eq : (box36653_3_gram353_run0.bind (run row36653Orientation.signs 8 0x5041546064306520406360526520658464536543605240514380534065205410)) = box36653_3_gram353_run8 := by decide +kernel

private def box36653_3_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram353_run8.bind (run row36653Orientation.signs 8 0x50415460643065204063605265206584))).map Grid.toRows)
private def box36653_3_gram353_run16 : Option (Grid 11) := box36653_3_gram353_run16Rows.map Grid.ofRows
private theorem box36653_3_gram353_run16_eq : (box36653_3_gram353_run8.bind (run row36653Orientation.signs 8 0x50415460643065204063605265206584)) = box36653_3_gram353_run16 := by decide +kernel

private theorem box36653_3_gram353_run : box36653_3_gram351_right.bind (run row36653Orientation.signs 24 0x504154606430652040636052652065846453654360524051438053406520541053a8a354605240516580534065205410) = box36653_3_gram353_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x504154606430652040636052652065846453654360524051438053406520541053a8a354605240516580534065205410 box36653_3_gram353_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5041546064306520406360526520658464536543605240514380534065205410 box36653_3_gram353_run8_eq (box36653_3_gram353_run16_eq))

def box36653_3_gram353 : Tree 11 := .close 24 0x504154606430652040636052652065846453654360524051438053406520541053a8a354605240516580534065205410
private theorem box36653_3_gram353_checked : box36653_3_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram351_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram353_run (by decide +kernel)

def box36653_3_gram351 : Tree 11 := .split 1 0x53a8 0 5 (170209619367749) box36653_3_gram352 box36653_3_gram353
private theorem box36653_3_gram351_checked : box36653_3_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram350_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram351_run box36653_3_gram351_left_eq box36653_3_gram351_right_eq box36653_3_gram352_checked box36653_3_gram353_checked

private def box36653_3_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram350_right.bind (run row36653Orientation.signs 8 0x6520658460435062605264306520541043856584604340514380534064305410405154a8))).map Grid.toRows)
private def box36653_3_gram354_run0 : Option (Grid 11) := box36653_3_gram354_run0Rows.map Grid.ofRows
private theorem box36653_3_gram354_run0_eq : (box36653_3_gram350_right.bind (run row36653Orientation.signs 8 0x6520658460435062605264306520541043856584604340514380534064305410405154a8)) = box36653_3_gram354_run0 := by decide +kernel

private def box36653_3_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram354_run0.bind (run row36653Orientation.signs 8 0x6520658460435062605264306520541043856584))).map Grid.toRows)
private def box36653_3_gram354_run8 : Option (Grid 11) := box36653_3_gram354_run8Rows.map Grid.ofRows
private theorem box36653_3_gram354_run8_eq : (box36653_3_gram354_run0.bind (run row36653Orientation.signs 8 0x6520658460435062605264306520541043856584)) = box36653_3_gram354_run8 := by decide +kernel

private def box36653_3_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram354_run8.bind (run row36653Orientation.signs 2 0x65206584))).map Grid.toRows)
private def box36653_3_gram354_run16 : Option (Grid 11) := box36653_3_gram354_run16Rows.map Grid.ofRows
private theorem box36653_3_gram354_run16_eq : (box36653_3_gram354_run8.bind (run row36653Orientation.signs 2 0x65206584)) = box36653_3_gram354_run16 := by decide +kernel

private theorem box36653_3_gram354_run : box36653_3_gram350_right.bind (run row36653Orientation.signs 18 0x6520658460435062605264306520541043856584604340514380534064305410405154a8) = box36653_3_gram354_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6520658460435062605264306520541043856584604340514380534064305410405154a8 box36653_3_gram354_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6520658460435062605264306520541043856584 box36653_3_gram354_run8_eq (box36653_3_gram354_run16_eq))

def box36653_3_gram354 : Tree 11 := .close 18 0x6520658460435062605264306520541043856584604340514380534064305410405154a8
private theorem box36653_3_gram354_checked : box36653_3_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram350_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram354_run (by decide +kernel)

def box36653_3_gram350 : Tree 11 := .split 11 0xa3844083438053204083405143805410608340838130 5 8 (-41571745234832) box36653_3_gram351 box36653_3_gram354
private theorem box36653_3_gram350_checked : box36653_3_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram310_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram350_run box36653_3_gram350_left_eq box36653_3_gram350_right_eq box36653_3_gram351_checked box36653_3_gram354_checked

def box36653_3_gram310 : Tree 11 := .split 1 0x4051 0 8 (144482044541165) box36653_3_gram311 box36653_3_gram350
theorem box36653_3_gram310_checked : box36653_3_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram280_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram310_run box36653_3_gram310_left_eq box36653_3_gram310_right_eq box36653_3_gram311_checked box36653_3_gram350_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
