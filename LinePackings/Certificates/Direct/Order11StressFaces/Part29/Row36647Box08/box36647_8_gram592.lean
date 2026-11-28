module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram592_run : box36647_8_gram564_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram564_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram564_right

private def box36647_8_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram564_right 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram592_left : Option (Grid 11) := box36647_8_gram592_leftRows.map Grid.ofRows
private theorem box36647_8_gram592_left_eq : splitChild? row36647Orientation.signs box36647_8_gram564_right 0 0 5 6 (147595126341609) false = box36647_8_gram592_left := by decide +kernel

private def box36647_8_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram564_right 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram592_right : Option (Grid 11) := box36647_8_gram592_rightRows.map Grid.ofRows
private theorem box36647_8_gram592_right_eq : splitChild? row36647Orientation.signs box36647_8_gram564_right 0 0 5 6 (147595126341609) true = box36647_8_gram592_right := by decide +kernel

private def box36647_8_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram592_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_8_gram593_run0 : Option (Grid 11) := box36647_8_gram593_run0Rows.map Grid.ofRows
private theorem box36647_8_gram593_run0_eq : (box36647_8_gram592_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_8_gram593_run0 := by decide +kernel

private theorem box36647_8_gram593_run : box36647_8_gram592_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_8_gram593_run0 :=
  box36647_8_gram593_run0_eq

private def box36647_8_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram593_run0 0 0 4 5 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram593_left : Option (Grid 11) := box36647_8_gram593_leftRows.map Grid.ofRows
private theorem box36647_8_gram593_left_eq : splitChild? row36647Orientation.signs box36647_8_gram593_run0 0 0 4 5 (122349429750258) false = box36647_8_gram593_left := by decide +kernel

private def box36647_8_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram593_run0 0 0 4 5 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram593_right : Option (Grid 11) := box36647_8_gram593_rightRows.map Grid.ofRows
private theorem box36647_8_gram593_right_eq : splitChild? row36647Orientation.signs box36647_8_gram593_run0 0 0 4 5 (122349429750258) true = box36647_8_gram593_right := by decide +kernel

private theorem box36647_8_gram594_run : box36647_8_gram593_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram593_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram593_left

private def box36647_8_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram593_left 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram594_left : Option (Grid 11) := box36647_8_gram594_leftRows.map Grid.ofRows
private theorem box36647_8_gram594_left_eq : splitChild? row36647Orientation.signs box36647_8_gram593_left 0 0 4 6 (-122349429750259) false = box36647_8_gram594_left := by decide +kernel

private def box36647_8_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram593_left 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram594_right : Option (Grid 11) := box36647_8_gram594_rightRows.map Grid.ofRows
private theorem box36647_8_gram594_right_eq : splitChild? row36647Orientation.signs box36647_8_gram593_left 0 0 4 6 (-122349429750259) true = box36647_8_gram594_right := by decide +kernel

private def box36647_8_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram594_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_8_gram595_run0 : Option (Grid 11) := box36647_8_gram595_run0Rows.map Grid.ofRows
private theorem box36647_8_gram595_run0_eq : (box36647_8_gram594_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_8_gram595_run0 := by decide +kernel

private theorem box36647_8_gram595_run : box36647_8_gram594_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_8_gram595_run0 :=
  box36647_8_gram595_run0_eq

private def box36647_8_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram595_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram595_left : Option (Grid 11) := box36647_8_gram595_leftRows.map Grid.ofRows
private theorem box36647_8_gram595_left_eq : splitChild? row36647Orientation.signs box36647_8_gram595_run0 0 0 5 6 (122349429750258) false = box36647_8_gram595_left := by decide +kernel

private def box36647_8_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram595_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram595_right : Option (Grid 11) := box36647_8_gram595_rightRows.map Grid.ofRows
private theorem box36647_8_gram595_right_eq : splitChild? row36647Orientation.signs box36647_8_gram595_run0 0 0 5 6 (122349429750258) true = box36647_8_gram595_right := by decide +kernel

private def box36647_8_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram595_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265))).map Grid.toRows)
private def box36647_8_gram596_run0 : Option (Grid 11) := box36647_8_gram596_run0Rows.map Grid.ofRows
private theorem box36647_8_gram596_run0_eq : (box36647_8_gram595_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265)) = box36647_8_gram596_run0 := by decide +kernel

private theorem box36647_8_gram596_run : box36647_8_gram595_left.bind (run row36647Orientation.signs 6 0x6542425142a621a6a465a265) = box36647_8_gram596_run0 :=
  box36647_8_gram596_run0_eq

def box36647_8_gram596 : Tree 11 := .close 6 0x6542425142a621a6a465a265
private theorem box36647_8_gram596_checked : box36647_8_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram595_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram596_run (by decide +kernel)

private def box36647_8_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram595_right.bind (run row36647Orientation.signs 8 0xa294a964a264a492a46292a1a961425121a9a96491649154a4526152425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_8_gram597_run0 : Option (Grid 11) := box36647_8_gram597_run0Rows.map Grid.ofRows
private theorem box36647_8_gram597_run0_eq : (box36647_8_gram595_right.bind (run row36647Orientation.signs 8 0xa294a964a264a492a46292a1a961425121a9a96491649154a4526152425142a6927621a5a26595647652)) = box36647_8_gram597_run0 := by decide +kernel

private def box36647_8_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram597_run0.bind (run row36647Orientation.signs 8 0xa294a964a264a492a46292a1a961425121a9a96491649154a452))).map Grid.toRows)
private def box36647_8_gram597_run8 : Option (Grid 11) := box36647_8_gram597_run8Rows.map Grid.ofRows
private theorem box36647_8_gram597_run8_eq : (box36647_8_gram597_run0.bind (run row36647Orientation.signs 8 0xa294a964a264a492a46292a1a961425121a9a96491649154a452)) = box36647_8_gram597_run8 := by decide +kernel

private def box36647_8_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram597_run8.bind (run row36647Orientation.signs 5 0xa294a964a264a492a462))).map Grid.toRows)
private def box36647_8_gram597_run16 : Option (Grid 11) := box36647_8_gram597_run16Rows.map Grid.ofRows
private theorem box36647_8_gram597_run16_eq : (box36647_8_gram597_run8.bind (run row36647Orientation.signs 5 0xa294a964a264a492a462)) = box36647_8_gram597_run16 := by decide +kernel

private theorem box36647_8_gram597_run : box36647_8_gram595_right.bind (run row36647Orientation.signs 21 0xa294a964a264a492a46292a1a961425121a9a96491649154a4526152425142a6927621a5a26595647652) = box36647_8_gram597_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa294a964a264a492a46292a1a961425121a9a96491649154a4526152425142a6927621a5a26595647652 box36647_8_gram597_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa294a964a264a492a46292a1a961425121a9a96491649154a452 box36647_8_gram597_run8_eq (box36647_8_gram597_run16_eq))

def box36647_8_gram597 : Tree 11 := .close 21 0xa294a964a264a492a46292a1a961425121a9a96491649154a4526152425142a6927621a5a26595647652
private theorem box36647_8_gram597_checked : box36647_8_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram595_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram597_run (by decide +kernel)

def box36647_8_gram595 : Tree 11 := .split 3 0x619491549564 5 6 (122349429750258) box36647_8_gram596 box36647_8_gram597
private theorem box36647_8_gram595_checked : box36647_8_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram594_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram595_run box36647_8_gram595_left_eq box36647_8_gram595_right_eq box36647_8_gram596_checked box36647_8_gram597_checked

private def box36647_8_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram594_right.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_8_gram598_run0 : Option (Grid 11) := box36647_8_gram598_run0Rows.map Grid.ofRows
private theorem box36647_8_gram598_run0_eq : (box36647_8_gram594_right.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425121a66194915442a6a4659564)) = box36647_8_gram598_run0 := by decide +kernel

private def box36647_8_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram598_run0.bind (run row36647Orientation.signs 4 0x425121a5a2654265))).map Grid.toRows)
private def box36647_8_gram598_run8 : Option (Grid 11) := box36647_8_gram598_run8Rows.map Grid.ofRows
private theorem box36647_8_gram598_run8_eq : (box36647_8_gram598_run0.bind (run row36647Orientation.signs 4 0x425121a5a2654265)) = box36647_8_gram598_run8 := by decide +kernel

private theorem box36647_8_gram598_run : box36647_8_gram594_right.bind (run row36647Orientation.signs 12 0x425121a5a26542656542425121a66194915442a6a4659564) = box36647_8_gram598_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x425121a5a26542656542425121a66194915442a6a4659564 box36647_8_gram598_run0_eq (box36647_8_gram598_run8_eq)

def box36647_8_gram598 : Tree 11 := .close 12 0x425121a5a26542656542425121a66194915442a6a4659564
private theorem box36647_8_gram598_checked : box36647_8_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram594_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram598_run (by decide +kernel)

def box36647_8_gram594 : Tree 11 := .split 0 0x0 4 6 (-122349429750259) box36647_8_gram595 box36647_8_gram598
private theorem box36647_8_gram594_checked : box36647_8_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram593_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram594_run box36647_8_gram594_left_eq box36647_8_gram594_right_eq box36647_8_gram595_checked box36647_8_gram598_checked

private def box36647_8_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram593_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_8_gram599_run0 : Option (Grid 11) := box36647_8_gram599_run0Rows.map Grid.ofRows
private theorem box36647_8_gram599_run0_eq : (box36647_8_gram593_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_8_gram599_run0 := by decide +kernel

private theorem box36647_8_gram599_run : box36647_8_gram593_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_8_gram599_run0 :=
  box36647_8_gram599_run0_eq

private def box36647_8_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram599_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram599_left : Option (Grid 11) := box36647_8_gram599_leftRows.map Grid.ofRows
private theorem box36647_8_gram599_left_eq : splitChild? row36647Orientation.signs box36647_8_gram599_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram599_left := by decide +kernel

private def box36647_8_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram599_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram599_right : Option (Grid 11) := box36647_8_gram599_rightRows.map Grid.ofRows
private theorem box36647_8_gram599_right_eq : splitChild? row36647Orientation.signs box36647_8_gram599_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram599_right := by decide +kernel

private def box36647_8_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram599_left.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a961949154615221a9a964986495648654))).map Grid.toRows)
private def box36647_8_gram600_run0 : Option (Grid 11) := box36647_8_gram600_run0Rows.map Grid.ofRows
private theorem box36647_8_gram600_run0_eq : (box36647_8_gram599_left.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a961949154615221a9a964986495648654)) = box36647_8_gram600_run0 := by decide +kernel

private def box36647_8_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram600_run0.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a9))).map Grid.toRows)
private def box36647_8_gram600_run8 : Option (Grid 11) := box36647_8_gram600_run8Rows.map Grid.ofRows
private theorem box36647_8_gram600_run8_eq : (box36647_8_gram600_run0.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a9)) = box36647_8_gram600_run8 := by decide +kernel

private def box36647_8_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram600_run8.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1))).map Grid.toRows)
private def box36647_8_gram600_run16 : Option (Grid 11) := box36647_8_gram600_run16Rows.map Grid.ofRows
private theorem box36647_8_gram600_run16_eq : (box36647_8_gram600_run8.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1)) = box36647_8_gram600_run16 := by decide +kernel

private def box36647_8_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram600_run16.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1))).map Grid.toRows)
private def box36647_8_gram600_run24 : Option (Grid 11) := box36647_8_gram600_run24Rows.map Grid.ofRows
private theorem box36647_8_gram600_run24_eq : (box36647_8_gram600_run16.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a26491647692a492a46292a1)) = box36647_8_gram600_run24 := by decide +kernel

private def box36647_8_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram600_run24.bind (run row36647Orientation.signs 3 0x425121a94296))).map Grid.toRows)
private def box36647_8_gram600_run32 : Option (Grid 11) := box36647_8_gram600_run32Rows.map Grid.ofRows
private theorem box36647_8_gram600_run32_eq : (box36647_8_gram600_run24.bind (run row36647Orientation.signs 3 0x425121a94296)) = box36647_8_gram600_run32 := by decide +kernel

private theorem box36647_8_gram600_run : box36647_8_gram599_left.bind (run row36647Orientation.signs 35 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a961949154615221a9a964986495648654) = box36647_8_gram600_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a961949154615221a9a964986495648654 box36647_8_gram600_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a9 box36647_8_gram600_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1 box36647_8_gram600_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x425121a94296927692a4a26491647692a492a46292a1 box36647_8_gram600_run24_eq (box36647_8_gram600_run32_eq))))

def box36647_8_gram600 : Tree 11 := .close 35 0x425121a94296927692a4a26491647692a492a46292a1a961425121a9429661849164615292a1a96181a921a9619491646152a96121a961949154615221a9a964986495648654
private theorem box36647_8_gram600_checked : box36647_8_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram599_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram600_run (by decide +kernel)

private def box36647_8_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram599_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a991649154615221a942a66194a9649564))).map Grid.toRows)
private def box36647_8_gram601_run0 : Option (Grid 11) := box36647_8_gram601_run0Rows.map Grid.ofRows
private theorem box36647_8_gram601_run0_eq : (box36647_8_gram599_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462425121a991649154615221a942a66194a9649564)) = box36647_8_gram601_run0 := by decide +kernel

private def box36647_8_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram601_run0.bind (run row36647Orientation.signs 6 0x429692a4a264a462425121a9))).map Grid.toRows)
private def box36647_8_gram601_run8 : Option (Grid 11) := box36647_8_gram601_run8Rows.map Grid.ofRows
private theorem box36647_8_gram601_run8_eq : (box36647_8_gram601_run0.bind (run row36647Orientation.signs 6 0x429692a4a264a462425121a9)) = box36647_8_gram601_run8 := by decide +kernel

private theorem box36647_8_gram601_run : box36647_8_gram599_right.bind (run row36647Orientation.signs 14 0x429692a4a264a462425121a991649154615221a942a66194a9649564) = box36647_8_gram601_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x429692a4a264a462425121a991649154615221a942a66194a9649564 box36647_8_gram601_run0_eq (box36647_8_gram601_run8_eq)

def box36647_8_gram601 : Tree 11 := .close 14 0x429692a4a264a462425121a991649154615221a942a66194a9649564
private theorem box36647_8_gram601_checked : box36647_8_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram599_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram601_run (by decide +kernel)

def box36647_8_gram599 : Tree 11 := .split 2 0x9154a451 4 6 (-122349429750259) box36647_8_gram600 box36647_8_gram601
private theorem box36647_8_gram599_checked : box36647_8_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram593_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram599_run box36647_8_gram599_left_eq box36647_8_gram599_right_eq box36647_8_gram600_checked box36647_8_gram601_checked

def box36647_8_gram593 : Tree 11 := .split 3 0x615221a5a265 4 5 (122349429750258) box36647_8_gram594 box36647_8_gram599
private theorem box36647_8_gram593_checked : box36647_8_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram592_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram593_run box36647_8_gram593_left_eq box36647_8_gram593_right_eq box36647_8_gram594_checked box36647_8_gram599_checked

private def box36647_8_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram592_right.bind (run row36647Orientation.signs 8 0x2150506261526052215050626052745171a25062a265956276526052))).map Grid.toRows)
private def box36647_8_gram602_run0 : Option (Grid 11) := box36647_8_gram602_run0Rows.map Grid.ofRows
private theorem box36647_8_gram602_run0_eq : (box36647_8_gram592_right.bind (run row36647Orientation.signs 8 0x2150506261526052215050626052745171a25062a265956276526052)) = box36647_8_gram602_run0 := by decide +kernel

private def box36647_8_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram602_run0.bind (run row36647Orientation.signs 6 0x215050626152605221505062))).map Grid.toRows)
private def box36647_8_gram602_run8 : Option (Grid 11) := box36647_8_gram602_run8Rows.map Grid.ofRows
private theorem box36647_8_gram602_run8_eq : (box36647_8_gram602_run0.bind (run row36647Orientation.signs 6 0x215050626152605221505062)) = box36647_8_gram602_run8 := by decide +kernel

private theorem box36647_8_gram602_run : box36647_8_gram592_right.bind (run row36647Orientation.signs 14 0x2150506261526052215050626052745171a25062a265956276526052) = box36647_8_gram602_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x2150506261526052215050626052745171a25062a265956276526052 box36647_8_gram602_run0_eq (box36647_8_gram602_run8_eq)

private def box36647_8_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram602_run8 0 0 4 5 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram602_left : Option (Grid 11) := box36647_8_gram602_leftRows.map Grid.ofRows
private theorem box36647_8_gram602_left_eq : splitChild? row36647Orientation.signs box36647_8_gram602_run8 0 0 4 5 (122349429750258) false = box36647_8_gram602_left := by decide +kernel

private def box36647_8_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram602_run8 0 0 4 5 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram602_right : Option (Grid 11) := box36647_8_gram602_rightRows.map Grid.ofRows
private theorem box36647_8_gram602_right_eq : splitChild? row36647Orientation.signs box36647_8_gram602_run8 0 0 4 5 (122349429750258) true = box36647_8_gram602_right := by decide +kernel

private def box36647_8_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram602_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_8_gram603_run0 : Option (Grid 11) := box36647_8_gram603_run0Rows.map Grid.ofRows
private theorem box36647_8_gram603_run0_eq : (box36647_8_gram602_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_8_gram603_run0 := by decide +kernel

private theorem box36647_8_gram603_run : box36647_8_gram602_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_8_gram603_run0 :=
  box36647_8_gram603_run0_eq

private def box36647_8_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram603_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram603_left : Option (Grid 11) := box36647_8_gram603_leftRows.map Grid.ofRows
private theorem box36647_8_gram603_left_eq : splitChild? row36647Orientation.signs box36647_8_gram603_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram603_left := by decide +kernel

private def box36647_8_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram603_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram603_right : Option (Grid 11) := box36647_8_gram603_rightRows.map Grid.ofRows
private theorem box36647_8_gram603_right_eq : splitChild? row36647Orientation.signs box36647_8_gram603_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram603_right := by decide +kernel

private def box36647_8_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram603_left.bind (run row36647Orientation.signs 8 0x629492649254425121a94296a964a45292a14296915492a1a9649564))).map Grid.toRows)
private def box36647_8_gram604_run0 : Option (Grid 11) := box36647_8_gram604_run0Rows.map Grid.ofRows
private theorem box36647_8_gram604_run0_eq : (box36647_8_gram603_left.bind (run row36647Orientation.signs 8 0x629492649254425121a94296a964a45292a14296915492a1a9649564)) = box36647_8_gram604_run0 := by decide +kernel

private def box36647_8_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram604_run0.bind (run row36647Orientation.signs 6 0x629492649254425121a94296))).map Grid.toRows)
private def box36647_8_gram604_run8 : Option (Grid 11) := box36647_8_gram604_run8Rows.map Grid.ofRows
private theorem box36647_8_gram604_run8_eq : (box36647_8_gram604_run0.bind (run row36647Orientation.signs 6 0x629492649254425121a94296)) = box36647_8_gram604_run8 := by decide +kernel

private theorem box36647_8_gram604_run : box36647_8_gram603_left.bind (run row36647Orientation.signs 14 0x629492649254425121a94296a964a45292a14296915492a1a9649564) = box36647_8_gram604_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x629492649254425121a94296a964a45292a14296915492a1a9649564 box36647_8_gram604_run0_eq (box36647_8_gram604_run8_eq)

def box36647_8_gram604 : Tree 11 := .close 14 0x629492649254425121a94296a964a45292a14296915492a1a9649564
private theorem box36647_8_gram604_checked : box36647_8_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram603_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram604_run (by decide +kernel)

private def box36647_8_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram603_right.bind (run row36647Orientation.signs 8 0x7642425142762176769461949154715474624297769495647462))).map Grid.toRows)
private def box36647_8_gram605_run0 : Option (Grid 11) := box36647_8_gram605_run0Rows.map Grid.ofRows
private theorem box36647_8_gram605_run0_eq : (box36647_8_gram603_right.bind (run row36647Orientation.signs 8 0x7642425142762176769461949154715474624297769495647462)) = box36647_8_gram605_run0 := by decide +kernel

private def box36647_8_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram605_run0.bind (run row36647Orientation.signs 5 0x76424251427621767694))).map Grid.toRows)
private def box36647_8_gram605_run8 : Option (Grid 11) := box36647_8_gram605_run8Rows.map Grid.ofRows
private theorem box36647_8_gram605_run8_eq : (box36647_8_gram605_run0.bind (run row36647Orientation.signs 5 0x76424251427621767694)) = box36647_8_gram605_run8 := by decide +kernel

private theorem box36647_8_gram605_run : box36647_8_gram603_right.bind (run row36647Orientation.signs 13 0x7642425142762176769461949154715474624297769495647462) = box36647_8_gram605_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x7642425142762176769461949154715474624297769495647462 box36647_8_gram605_run0_eq (box36647_8_gram605_run8_eq)

def box36647_8_gram605 : Tree 11 := .close 13 0x7642425142762176769461949154715474624297769495647462
private theorem box36647_8_gram605_checked : box36647_8_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram603_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram605_run (by decide +kernel)

def box36647_8_gram603 : Tree 11 := .split 2 0x91544251 4 6 (-122349429750259) box36647_8_gram604 box36647_8_gram605
private theorem box36647_8_gram603_checked : box36647_8_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram602_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram603_run box36647_8_gram603_left_eq box36647_8_gram603_right_eq box36647_8_gram604_checked box36647_8_gram605_checked

private def box36647_8_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram602_right.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a942969154956292a17465a9649154a451))).map Grid.toRows)
private def box36647_8_gram606_run0 : Option (Grid 11) := box36647_8_gram606_run0Rows.map Grid.ofRows
private theorem box36647_8_gram606_run0_eq : (box36647_8_gram602_right.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a942969154956292a17465a9649154a451)) = box36647_8_gram606_run0 := by decide +kernel

private def box36647_8_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram606_run0.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a9))).map Grid.toRows)
private def box36647_8_gram606_run8 : Option (Grid 11) := box36647_8_gram606_run8Rows.map Grid.ofRows
private theorem box36647_8_gram606_run8_eq : (box36647_8_gram606_run0.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a9)) = box36647_8_gram606_run8 := by decide +kernel

private def box36647_8_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram606_run8.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4))).map Grid.toRows)
private def box36647_8_gram606_run16 : Option (Grid 11) := box36647_8_gram606_run16Rows.map Grid.ofRows
private theorem box36647_8_gram606_run16_eq : (box36647_8_gram606_run8.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4)) = box36647_8_gram606_run16 := by decide +kernel

private def box36647_8_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram606_run16.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175))).map Grid.toRows)
private def box36647_8_gram606_run24 : Option (Grid 11) := box36647_8_gram606_run24Rows.map Grid.ofRows
private theorem box36647_8_gram606_run24_eq : (box36647_8_gram606_run16.bind (run row36647Orientation.signs 8 0x429692a4a492a45292a1a9614251429692766175)) = box36647_8_gram606_run24 := by decide +kernel

private def box36647_8_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram606_run24.bind (run row36647Orientation.signs 2 0x429692a4))).map Grid.toRows)
private def box36647_8_gram606_run32 : Option (Grid 11) := box36647_8_gram606_run32Rows.map Grid.ofRows
private theorem box36647_8_gram606_run32_eq : (box36647_8_gram606_run24.bind (run row36647Orientation.signs 2 0x429692a4)) = box36647_8_gram606_run32 := by decide +kernel

private theorem box36647_8_gram606_run : box36647_8_gram602_right.bind (run row36647Orientation.signs 34 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a942969154956292a17465a9649154a451) = box36647_8_gram606_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a942969154956292a17465a9649154a451 box36647_8_gram606_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a9 box36647_8_gram606_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4 box36647_8_gram606_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x429692a4a492a45292a1a9614251429692766175 box36647_8_gram606_run24_eq (box36647_8_gram606_run32_eq))))

def box36647_8_gram606 : Tree 11 := .close 34 0x429692a4a492a45292a1a9614251429692766175715421547462615292a14251429621a4a964a25491549562a45292a1425121a942969154956292a17465a9649154a451
private theorem box36647_8_gram606_checked : box36647_8_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram602_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram606_run (by decide +kernel)

def box36647_8_gram602 : Tree 11 := .split 14 0x2150506261526052215050626052745171a25062a265956276526052 4 5 (122349429750258) box36647_8_gram603 box36647_8_gram606
private theorem box36647_8_gram602_checked : box36647_8_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram592_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram602_run box36647_8_gram602_left_eq box36647_8_gram602_right_eq box36647_8_gram603_checked box36647_8_gram606_checked

def box36647_8_gram592 : Tree 11 := .split 0 0x0 5 6 (147595126341609) box36647_8_gram593 box36647_8_gram602
theorem box36647_8_gram592_checked : box36647_8_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram564_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram592_run box36647_8_gram592_left_eq box36647_8_gram592_right_eq box36647_8_gram593_checked box36647_8_gram602_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
