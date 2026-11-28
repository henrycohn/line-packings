module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram308_right.bind (run row36647Orientation.signs 4 0x82a642a69276a265))).map Grid.toRows)
private def box36647_12_gram330_run0 : Option (Grid 11) := box36647_12_gram330_run0Rows.map Grid.ofRows
private theorem box36647_12_gram330_run0_eq : (box36647_12_gram308_right.bind (run row36647Orientation.signs 4 0x82a642a69276a265)) = box36647_12_gram330_run0 := by decide +kernel

private theorem box36647_12_gram330_run : box36647_12_gram308_right.bind (run row36647Orientation.signs 4 0x82a642a69276a265) = box36647_12_gram330_run0 :=
  box36647_12_gram330_run0_eq

private def box36647_12_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram330_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram330_left : Option (Grid 11) := box36647_12_gram330_leftRows.map Grid.ofRows
private theorem box36647_12_gram330_left_eq : splitChild? row36647Orientation.signs box36647_12_gram330_run0 0 0 4 5 (38253123114217) false = box36647_12_gram330_left := by decide +kernel

private def box36647_12_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram330_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram330_right : Option (Grid 11) := box36647_12_gram330_rightRows.map Grid.ofRows
private theorem box36647_12_gram330_right_eq : splitChild? row36647Orientation.signs box36647_12_gram330_run0 0 0 4 5 (38253123114217) true = box36647_12_gram330_right := by decide +kernel

private theorem box36647_12_gram331_run : box36647_12_gram330_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram330_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram330_left

private def box36647_12_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram330_left 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram331_left : Option (Grid 11) := box36647_12_gram331_leftRows.map Grid.ofRows
private theorem box36647_12_gram331_left_eq : splitChild? row36647Orientation.signs box36647_12_gram330_left 0 0 4 6 (-187378836967209) false = box36647_12_gram331_left := by decide +kernel

private def box36647_12_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram330_left 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram331_right : Option (Grid 11) := box36647_12_gram331_rightRows.map Grid.ofRows
private theorem box36647_12_gram331_right_eq : splitChild? row36647Orientation.signs box36647_12_gram330_left 0 0 4 6 (-187378836967209) true = box36647_12_gram331_right := by decide +kernel

private def box36647_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram331_left.bind (run row36647Orientation.signs 6 0x21a661949154869498649564))).map Grid.toRows)
private def box36647_12_gram332_run0 : Option (Grid 11) := box36647_12_gram332_run0Rows.map Grid.ofRows
private theorem box36647_12_gram332_run0_eq : (box36647_12_gram331_left.bind (run row36647Orientation.signs 6 0x21a661949154869498649564)) = box36647_12_gram332_run0 := by decide +kernel

private theorem box36647_12_gram332_run : box36647_12_gram331_left.bind (run row36647Orientation.signs 6 0x21a661949154869498649564) = box36647_12_gram332_run0 :=
  box36647_12_gram332_run0_eq

private def box36647_12_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram332_run0 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram332_left : Option (Grid 11) := box36647_12_gram332_leftRows.map Grid.ofRows
private theorem box36647_12_gram332_left_eq : splitChild? row36647Orientation.signs box36647_12_gram332_run0 0 0 5 6 (137670265682877) false = box36647_12_gram332_left := by decide +kernel

private def box36647_12_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram332_run0 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram332_right : Option (Grid 11) := box36647_12_gram332_rightRows.map Grid.ofRows
private theorem box36647_12_gram332_right_eq : splitChild? row36647Orientation.signs box36647_12_gram332_run0 0 0 5 6 (137670265682877) true = box36647_12_gram332_right := by decide +kernel

private def box36647_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram332_left.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a6865485a681a6a16586a4a9646152a465a265216595646154a0626052))).map Grid.toRows)
private def box36647_12_gram333_run0 : Option (Grid 11) := box36647_12_gram333_run0Rows.map Grid.ofRows
private theorem box36647_12_gram333_run0_eq : (box36647_12_gram332_left.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a6865485a681a6a16586a4a9646152a465a265216595646154a0626052)) = box36647_12_gram333_run0 := by decide +kernel

private def box36647_12_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram333_run0.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a6865485a681a6a16586a4a964))).map Grid.toRows)
private def box36647_12_gram333_run8 : Option (Grid 11) := box36647_12_gram333_run8Rows.map Grid.ofRows
private theorem box36647_12_gram333_run8_eq : (box36647_12_gram333_run0.bind (run row36647Orientation.signs 8 0x85a68654506185a686546052506185a6865485a681a6a16586a4a964)) = box36647_12_gram333_run8 := by decide +kernel

private def box36647_12_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram333_run8.bind (run row36647Orientation.signs 6 0x85a68654506185a686546052))).map Grid.toRows)
private def box36647_12_gram333_run16 : Option (Grid 11) := box36647_12_gram333_run16Rows.map Grid.ofRows
private theorem box36647_12_gram333_run16_eq : (box36647_12_gram333_run8.bind (run row36647Orientation.signs 6 0x85a68654506185a686546052)) = box36647_12_gram333_run16 := by decide +kernel

private theorem box36647_12_gram333_run : box36647_12_gram332_left.bind (run row36647Orientation.signs 22 0x85a68654506185a686546052506185a6865485a681a6a16586a4a9646152a465a265216595646154a0626052) = box36647_12_gram333_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a68654506185a686546052506185a6865485a681a6a16586a4a9646152a465a265216595646154a0626052 box36647_12_gram333_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a68654506185a686546052506185a6865485a681a6a16586a4a964 box36647_12_gram333_run8_eq (box36647_12_gram333_run16_eq))

private def box36647_12_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram333_run16 0 0 4 5 (32039551703676) false).map Grid.toRows)
private def box36647_12_gram333_left : Option (Grid 11) := box36647_12_gram333_leftRows.map Grid.ofRows
private theorem box36647_12_gram333_left_eq : splitChild? row36647Orientation.signs box36647_12_gram333_run16 0 0 4 5 (32039551703676) false = box36647_12_gram333_left := by decide +kernel

private def box36647_12_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram333_run16 0 0 4 5 (32039551703676) true).map Grid.toRows)
private def box36647_12_gram333_right : Option (Grid 11) := box36647_12_gram333_rightRows.map Grid.ofRows
private theorem box36647_12_gram333_right_eq : splitChild? row36647Orientation.signs box36647_12_gram333_run16 0 0 4 5 (32039551703676) true = box36647_12_gram333_right := by decide +kernel

private def box36647_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram333_left.bind (run row36647Orientation.signs 8 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465a1652165956486549154815461544051))).map Grid.toRows)
private def box36647_12_gram334_run0 : Option (Grid 11) := box36647_12_gram334_run0Rows.map Grid.ofRows
private theorem box36647_12_gram334_run0_eq : (box36647_12_gram333_left.bind (run row36647Orientation.signs 8 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465a1652165956486549154815461544051)) = box36647_12_gram334_run0 := by decide +kernel

private def box36647_12_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram334_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465))).map Grid.toRows)
private def box36647_12_gram334_run8 : Option (Grid 11) := box36647_12_gram334_run8Rows.map Grid.ofRows
private theorem box36647_12_gram334_run8_eq : (box36647_12_gram334_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465)) = box36647_12_gram334_run8 := by decide +kernel

private def box36647_12_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram334_run8.bind (run row36647Orientation.signs 8 0x21a0a120a09890858065a08450849854865490a14081))).map Grid.toRows)
private def box36647_12_gram334_run16 : Option (Grid 11) := box36647_12_gram334_run16Rows.map Grid.ofRows
private theorem box36647_12_gram334_run16_eq : (box36647_12_gram334_run8.bind (run row36647Orientation.signs 8 0x21a0a120a09890858065a08450849854865490a14081)) = box36647_12_gram334_run16 := by decide +kernel

private def box36647_12_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram334_run16.bind (run row36647Orientation.signs 3 0x21a0a120a098))).map Grid.toRows)
private def box36647_12_gram334_run24 : Option (Grid 11) := box36647_12_gram334_run24Rows.map Grid.ofRows
private theorem box36647_12_gram334_run24_eq : (box36647_12_gram334_run16.bind (run row36647Orientation.signs 3 0x21a0a120a098)) = box36647_12_gram334_run24 := by decide +kernel

private theorem box36647_12_gram334_run : box36647_12_gram333_left.bind (run row36647Orientation.signs 27 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465a1652165956486549154815461544051) = box36647_12_gram334_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465a1652165956486549154815461544051 box36647_12_gram334_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465 box36647_12_gram334_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a120a09890858065a08450849854865490a14081 box36647_12_gram334_run16_eq (box36647_12_gram334_run24_eq)))

def box36647_12_gram334 : Tree 11 := .close 27 0x21a0a120a09890858065a08450849854865490a14081a961a061405190418041502185a6a465a1652165956486549154815461544051
private theorem box36647_12_gram334_checked : box36647_12_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram333_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram334_run (by decide +kernel)

private def box36647_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram333_right.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a16521659564865481546154605242514051))).map Grid.toRows)
private def box36647_12_gram335_run0 : Option (Grid 11) := box36647_12_gram335_run0Rows.map Grid.ofRows
private theorem box36647_12_gram335_run0_eq : (box36647_12_gram333_right.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a16521659564865481546154605242514051)) = box36647_12_gram335_run0 := by decide +kernel

private def box36647_12_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram335_run0.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a165))).map Grid.toRows)
private def box36647_12_gram335_run8 : Option (Grid 11) := box36647_12_gram335_run8Rows.map Grid.ofRows
private theorem box36647_12_gram335_run8_eq : (box36647_12_gram335_run0.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a165)) = box36647_12_gram335_run8 := by decide +kernel

private def box36647_12_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram335_run8.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061))).map Grid.toRows)
private def box36647_12_gram335_run16 : Option (Grid 11) := box36647_12_gram335_run16Rows.map Grid.ofRows
private theorem box36647_12_gram335_run16_eq : (box36647_12_gram335_run8.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061)) = box36647_12_gram335_run16 := by decide +kernel

private def box36647_12_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram335_run16.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6))).map Grid.toRows)
private def box36647_12_gram335_run24 : Option (Grid 11) := box36647_12_gram335_run24Rows.map Grid.ofRows
private theorem box36647_12_gram335_run24_eq : (box36647_12_gram335_run16.bind (run row36647Orientation.signs 8 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6)) = box36647_12_gram335_run24 := by decide +kernel

private def box36647_12_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram335_run24.bind (run row36647Orientation.signs 7 0xa051a021502121a0a120a210a098))).map Grid.toRows)
private def box36647_12_gram335_run32 : Option (Grid 11) := box36647_12_gram335_run32Rows.map Grid.ofRows
private theorem box36647_12_gram335_run32_eq : (box36647_12_gram335_run24.bind (run row36647Orientation.signs 7 0xa051a021502121a0a120a210a098)) = box36647_12_gram335_run32 := by decide +kernel

private theorem box36647_12_gram335_run : box36647_12_gram333_right.bind (run row36647Orientation.signs 39 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a16521659564865481546154605242514051) = box36647_12_gram335_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a16521659564865481546154605242514051 box36647_12_gram335_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a165 box36647_12_gram335_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061 box36647_12_gram335_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6 box36647_12_gram335_run24_eq (box36647_12_gram335_run32_eq))))

def box36647_12_gram335 : Tree 11 := .close 39 0xa051a021502121a0a120a210a098806550849854605290a1a961a06185a6a0845084865491542154605240815061405190418041502185a6a4654265a16521659564865481546154605242514051
private theorem box36647_12_gram335_checked : box36647_12_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram333_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram335_run (by decide +kernel)

def box36647_12_gram333 : Tree 11 := .split 22 0x85a68654506185a686546052506185a6865485a681a6a16586a4a9646152a465a265216595646154a0626052 4 5 (32039551703676) box36647_12_gram334 box36647_12_gram335
private theorem box36647_12_gram333_checked : box36647_12_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram332_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram333_run box36647_12_gram333_left_eq box36647_12_gram333_right_eq box36647_12_gram334_checked box36647_12_gram335_checked

private def box36647_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram332_right.bind (run row36647Orientation.signs 8 0x312085a6865485a6867282a99854a9612154a0626152605285a621656194a96491546152a265426595646354))).map Grid.toRows)
private def box36647_12_gram336_run0 : Option (Grid 11) := box36647_12_gram336_run0Rows.map Grid.ofRows
private theorem box36647_12_gram336_run0_eq : (box36647_12_gram332_right.bind (run row36647Orientation.signs 8 0x312085a6865485a6867282a99854a9612154a0626152605285a621656194a96491546152a265426595646354)) = box36647_12_gram336_run0 := by decide +kernel

private def box36647_12_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram336_run0.bind (run row36647Orientation.signs 8 0x312085a6865485a6867282a99854a9612154a0626152605285a62165))).map Grid.toRows)
private def box36647_12_gram336_run8 : Option (Grid 11) := box36647_12_gram336_run8Rows.map Grid.ofRows
private theorem box36647_12_gram336_run8_eq : (box36647_12_gram336_run0.bind (run row36647Orientation.signs 8 0x312085a6865485a6867282a99854a9612154a0626152605285a62165)) = box36647_12_gram336_run8 := by decide +kernel

private def box36647_12_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram336_run8.bind (run row36647Orientation.signs 6 0x312085a6865485a6867282a9))).map Grid.toRows)
private def box36647_12_gram336_run16 : Option (Grid 11) := box36647_12_gram336_run16Rows.map Grid.ofRows
private theorem box36647_12_gram336_run16_eq : (box36647_12_gram336_run8.bind (run row36647Orientation.signs 6 0x312085a6865485a6867282a9)) = box36647_12_gram336_run16 := by decide +kernel

private theorem box36647_12_gram336_run : box36647_12_gram332_right.bind (run row36647Orientation.signs 22 0x312085a6865485a6867282a99854a9612154a0626152605285a621656194a96491546152a265426595646354) = box36647_12_gram336_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x312085a6865485a6867282a99854a9612154a0626152605285a621656194a96491546152a265426595646354 box36647_12_gram336_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x312085a6865485a6867282a99854a9612154a0626152605285a62165 box36647_12_gram336_run8_eq (box36647_12_gram336_run16_eq))

private def box36647_12_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram336_run16 0 0 5 6 (143883837093418) false).map Grid.toRows)
private def box36647_12_gram336_left : Option (Grid 11) := box36647_12_gram336_leftRows.map Grid.ofRows
private theorem box36647_12_gram336_left_eq : splitChild? row36647Orientation.signs box36647_12_gram336_run16 0 0 5 6 (143883837093418) false = box36647_12_gram336_left := by decide +kernel

private def box36647_12_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram336_run16 0 0 5 6 (143883837093418) true).map Grid.toRows)
private def box36647_12_gram336_right : Option (Grid 11) := box36647_12_gram336_rightRows.map Grid.ofRows
private theorem box36647_12_gram336_right_eq : splitChild? row36647Orientation.signs box36647_12_gram336_run16 0 0 5 6 (143883837093418) true = box36647_12_gram336_right := by decide +kernel

private def box36647_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram336_left.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465a2654265a16521659564865461546152))).map Grid.toRows)
private def box36647_12_gram337_run0 : Option (Grid 11) := box36647_12_gram337_run0Rows.map Grid.ofRows
private theorem box36647_12_gram337_run0_eq : (box36647_12_gram336_left.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465a2654265a16521659564865461546152)) = box36647_12_gram337_run0 := by decide +kernel

private def box36647_12_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram337_run0.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465))).map Grid.toRows)
private def box36647_12_gram337_run8 : Option (Grid 11) := box36647_12_gram337_run8Rows.map Grid.ofRows
private theorem box36647_12_gram337_run8_eq : (box36647_12_gram337_run0.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465)) = box36647_12_gram337_run8 := by decide +kernel

private def box36647_12_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram337_run8.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052))).map Grid.toRows)
private def box36647_12_gram337_run16 : Option (Grid 11) := box36647_12_gram337_run16Rows.map Grid.ofRows
private theorem box36647_12_gram337_run16_eq : (box36647_12_gram337_run8.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052)) = box36647_12_gram337_run16 := by decide +kernel

private def box36647_12_gram337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram337_run16.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a0615061904180418120))).map Grid.toRows)
private def box36647_12_gram337_run24 : Option (Grid 11) := box36647_12_gram337_run24Rows.map Grid.ofRows
private theorem box36647_12_gram337_run24_eq : (box36647_12_gram337_run16.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083a34290a14081a0615061904180418120)) = box36647_12_gram337_run24 := by decide +kernel

private def box36647_12_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram337_run24.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083))).map Grid.toRows)
private def box36647_12_gram337_run32 : Option (Grid 11) := box36647_12_gram337_run32Rows.map Grid.ofRows
private theorem box36647_12_gram337_run32_eq : (box36647_12_gram337_run24.bind (run row36647Orientation.signs 8 0xa420a410421040a8a098908540859854a083)) = box36647_12_gram337_run32 := by decide +kernel

private def box36647_12_gram337_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram337_run32.bind (run row36647Orientation.signs 1 0xa420))).map Grid.toRows)
private def box36647_12_gram337_run40 : Option (Grid 11) := box36647_12_gram337_run40Rows.map Grid.ofRows
private theorem box36647_12_gram337_run40_eq : (box36647_12_gram337_run32.bind (run row36647Orientation.signs 1 0xa420)) = box36647_12_gram337_run40 := by decide +kernel

private theorem box36647_12_gram337_run : box36647_12_gram336_left.bind (run row36647Orientation.signs 41 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465a2654265a16521659564865461546152) = box36647_12_gram337_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465a2654265a16521659564865461546152 box36647_12_gram337_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465 box36647_12_gram337_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052 box36647_12_gram337_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa420a410421040a8a098908540859854a083a34290a14081a0615061904180418120 box36647_12_gram337_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa420a410421040a8a098908540859854a083 box36647_12_gram337_run32_eq (box36647_12_gram337_run40_eq)))))

def box36647_12_gram337 : Tree 11 := .close 41 0xa420a410421040a8a098908540859854a083a34290a14081a061506190418041812082a943a885a680659854865491546052a961a36150614051502185a681a6a465a2654265a16521659564865461546152
private theorem box36647_12_gram337_checked : box36647_12_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram336_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram337_run (by decide +kernel)

private def box36647_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram336_right.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a2654265a165216595648654635461546152))).map Grid.toRows)
private def box36647_12_gram338_run0 : Option (Grid 11) := box36647_12_gram338_run0Rows.map Grid.ofRows
private theorem box36647_12_gram338_run0_eq : (box36647_12_gram336_right.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a2654265a165216595648654635461546152)) = box36647_12_gram338_run0 := by decide +kernel

private def box36647_12_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram338_run0.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a265))).map Grid.toRows)
private def box36647_12_gram338_run8 : Option (Grid 11) := box36647_12_gram338_run8Rows.map Grid.ofRows
private theorem box36647_12_gram338_run8_eq : (box36647_12_gram338_run0.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a265)) = box36647_12_gram338_run8 := by decide +kernel

private def box36647_12_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram338_run8.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961))).map Grid.toRows)
private def box36647_12_gram338_run16 : Option (Grid 11) := box36647_12_gram338_run16Rows.map Grid.ofRows
private theorem box36647_12_gram338_run16_eq : (box36647_12_gram338_run8.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961)) = box36647_12_gram338_run16 := by decide +kernel

private def box36647_12_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram338_run16.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a9))).map Grid.toRows)
private def box36647_12_gram338_run24 : Option (Grid 11) := box36647_12_gram338_run24Rows.map Grid.ofRows
private theorem box36647_12_gram338_run24_eq : (box36647_12_gram338_run16.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a9)) = box36647_12_gram338_run24 := by decide +kernel

private def box36647_12_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram338_run24.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a9))).map Grid.toRows)
private def box36647_12_gram338_run32 : Option (Grid 11) := box36647_12_gram338_run32Rows.map Grid.ofRows
private theorem box36647_12_gram338_run32_eq : (box36647_12_gram338_run24.bind (run row36647Orientation.signs 8 0x40a840a6a08360a2a3424081a0618041812082a9)) = box36647_12_gram338_run32 := by decide +kernel

private def box36647_12_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram338_run32.bind (run row36647Orientation.signs 2 0x40a840a6))).map Grid.toRows)
private def box36647_12_gram338_run40 : Option (Grid 11) := box36647_12_gram338_run40Rows.map Grid.ofRows
private theorem box36647_12_gram338_run40_eq : (box36647_12_gram338_run32.bind (run row36647Orientation.signs 2 0x40a840a6)) = box36647_12_gram338_run40 := by decide +kernel

private theorem box36647_12_gram338_run : box36647_12_gram336_right.bind (run row36647Orientation.signs 42 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a2654265a165216595648654635461546152) = box36647_12_gram338_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a2654265a165216595648654635461546152 box36647_12_gram338_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a265 box36647_12_gram338_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961 box36647_12_gram338_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a9 box36647_12_gram338_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x40a840a6a08360a2a3424081a0618041812082a9 box36647_12_gram338_run32_eq (box36647_12_gram338_run40_eq)))))

def box36647_12_gram338 : Tree 11 := .close 42 0x40a840a6a08360a2a3424081a0618041812082a943a89854a083a34280418120821082a943a885a680659854865461526052a961a36150614051502185a681a6a465a2654265a165216595648654635461546152
private theorem box36647_12_gram338_checked : box36647_12_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram336_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram338_run (by decide +kernel)

def box36647_12_gram336 : Tree 11 := .split 22 0x312085a6865485a6867282a99854a9612154a0626152605285a621656194a96491546152a265426595646354 5 6 (143883837093418) box36647_12_gram337 box36647_12_gram338
private theorem box36647_12_gram336_checked : box36647_12_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram332_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram336_run box36647_12_gram336_left_eq box36647_12_gram336_right_eq box36647_12_gram337_checked box36647_12_gram338_checked

def box36647_12_gram332 : Tree 11 := .split 6 0x21a661949154869498649564 5 6 (137670265682877) box36647_12_gram333 box36647_12_gram336
private theorem box36647_12_gram332_checked : box36647_12_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram332_run box36647_12_gram332_left_eq box36647_12_gram332_right_eq box36647_12_gram333_checked box36647_12_gram336_checked

private def box36647_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram331_right.bind (run row36647Orientation.signs 8 0x90416152a0524051502121656154425121a66194a964915498649564))).map Grid.toRows)
private def box36647_12_gram339_run0 : Option (Grid 11) := box36647_12_gram339_run0Rows.map Grid.ofRows
private theorem box36647_12_gram339_run0_eq : (box36647_12_gram331_right.bind (run row36647Orientation.signs 8 0x90416152a0524051502121656154425121a66194a964915498649564)) = box36647_12_gram339_run0 := by decide +kernel

private def box36647_12_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram339_run0.bind (run row36647Orientation.signs 6 0x90416152a052405150212165))).map Grid.toRows)
private def box36647_12_gram339_run8 : Option (Grid 11) := box36647_12_gram339_run8Rows.map Grid.ofRows
private theorem box36647_12_gram339_run8_eq : (box36647_12_gram339_run0.bind (run row36647Orientation.signs 6 0x90416152a052405150212165)) = box36647_12_gram339_run8 := by decide +kernel

private theorem box36647_12_gram339_run : box36647_12_gram331_right.bind (run row36647Orientation.signs 14 0x90416152a0524051502121656154425121a66194a964915498649564) = box36647_12_gram339_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x90416152a0524051502121656154425121a66194a964915498649564 box36647_12_gram339_run0_eq (box36647_12_gram339_run8_eq)

private def box36647_12_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram339_run8 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram339_left : Option (Grid 11) := box36647_12_gram339_leftRows.map Grid.ofRows
private theorem box36647_12_gram339_left_eq : splitChild? row36647Orientation.signs box36647_12_gram339_run8 0 0 5 6 (137670265682877) false = box36647_12_gram339_left := by decide +kernel

private def box36647_12_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram339_run8 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram339_right : Option (Grid 11) := box36647_12_gram339_rightRows.map Grid.ofRows
private theorem box36647_12_gram339_right_eq : splitChild? row36647Orientation.signs box36647_12_gram339_run8 0 0 5 6 (137670265682877) true = box36647_12_gram339_right := by decide +kernel

private def box36647_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram339_left.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram340_run0 : Option (Grid 11) := box36647_12_gram340_run0Rows.map Grid.ofRows
private theorem box36647_12_gram340_run0_eq : (box36647_12_gram339_left.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021a465a2654265a1652165956461546152)) = box36647_12_gram340_run0 := by decide +kernel

private def box36647_12_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run0.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021))).map Grid.toRows)
private def box36647_12_gram340_run8 : Option (Grid 11) := box36647_12_gram340_run8Rows.map Grid.ofRows
private theorem box36647_12_gram340_run8_eq : (box36647_12_gram340_run0.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021)) = box36647_12_gram340_run8 := by decide +kernel

private def box36647_12_gram340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run8.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a6))).map Grid.toRows)
private def box36647_12_gram340_run16 : Option (Grid 11) := box36647_12_gram340_run16Rows.map Grid.ofRows
private theorem box36647_12_gram340_run16_eq : (box36647_12_gram340_run8.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a6)) = box36647_12_gram340_run16 := by decide +kernel

private def box36647_12_gram340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run16.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654))).map Grid.toRows)
private def box36647_12_gram340_run24 : Option (Grid 11) := box36647_12_gram340_run24Rows.map Grid.ofRows
private theorem box36647_12_gram340_run24_eq : (box36647_12_gram340_run16.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654)) = box36647_12_gram340_run24 := by decide +kernel

private def box36647_12_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run24.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a69854))).map Grid.toRows)
private def box36647_12_gram340_run32 : Option (Grid 11) := box36647_12_gram340_run32Rows.map Grid.ofRows
private theorem box36647_12_gram340_run32_eq : (box36647_12_gram340_run24.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a69854)) = box36647_12_gram340_run32 := by decide +kernel

private def box36647_12_gram340_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run32.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a69854865443826052))).map Grid.toRows)
private def box36647_12_gram340_run40 : Option (Grid 11) := box36647_12_gram340_run40Rows.map Grid.ofRows
private theorem box36647_12_gram340_run40_eq : (box36647_12_gram340_run32.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a0618041812082a985a69854865443826052)) = box36647_12_gram340_run40 := by decide +kernel

private def box36647_12_gram340_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run40.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a061))).map Grid.toRows)
private def box36647_12_gram340_run48 : Option (Grid 11) := box36647_12_gram340_run48Rows.map Grid.ofRows
private theorem box36647_12_gram340_run48_eq : (box36647_12_gram340_run40.bind (run row36647Orientation.signs 8 0x4085804150418140812040a885a68654a083a342a061)) = box36647_12_gram340_run48 := by decide +kernel

private def box36647_12_gram340_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram340_run48.bind (run row36647Orientation.signs 3 0x408580415041))).map Grid.toRows)
private def box36647_12_gram340_run56 : Option (Grid 11) := box36647_12_gram340_run56Rows.map Grid.ofRows
private theorem box36647_12_gram340_run56_eq : (box36647_12_gram340_run48.bind (run row36647Orientation.signs 3 0x408580415041)) = box36647_12_gram340_run56 := by decide +kernel

private theorem box36647_12_gram340_run : box36647_12_gram339_left.bind (run row36647Orientation.signs 59 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021a465a2654265a1652165956461546152) = box36647_12_gram340_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021a465a2654265a1652165956461546152 box36647_12_gram340_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021 box36647_12_gram340_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a6 box36647_12_gram340_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654 box36647_12_gram340_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a69854 box36647_12_gram340_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x4085804150418140812040a885a68654a083a342a0618041812082a985a69854865443826052 box36647_12_gram340_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x4085804150418140812040a885a68654a083a342a061 box36647_12_gram340_run48_eq (box36647_12_gram340_run56_eq)))))))

def box36647_12_gram340 : Tree 11 := .close 59 0x4085804150418140812040a885a68654a083a342a0618041812082a985a698548654438260524051804132708120821082a985a6985450618041865481546052405185a68654506185a686546052a961506143a885a681a686a492547062a452605250615021a465a2654265a1652165956461546152
private theorem box36647_12_gram340_checked : box36647_12_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram339_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram340_run (by decide +kernel)

private def box36647_12_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram339_right.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a45261525061a465a26542659564615460525061))).map Grid.toRows)
private def box36647_12_gram341_run0 : Option (Grid 11) := box36647_12_gram341_run0Rows.map Grid.ofRows
private theorem box36647_12_gram341_run0_eq : (box36647_12_gram339_right.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a45261525061a465a26542659564615460525061)) = box36647_12_gram341_run0 := by decide +kernel

private def box36647_12_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram341_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a4526152))).map Grid.toRows)
private def box36647_12_gram341_run8 : Option (Grid 11) := box36647_12_gram341_run8Rows.map Grid.ofRows
private theorem box36647_12_gram341_run8_eq : (box36647_12_gram341_run0.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a4526152)) = box36647_12_gram341_run8 := by decide +kernel

private def box36647_12_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram341_run8.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961))).map Grid.toRows)
private def box36647_12_gram341_run16 : Option (Grid 11) := box36647_12_gram341_run16Rows.map Grid.ofRows
private theorem box36647_12_gram341_run16_eq : (box36647_12_gram341_run8.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961)) = box36647_12_gram341_run16 := by decide +kernel

private def box36647_12_gram341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram341_run16.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a96150618041))).map Grid.toRows)
private def box36647_12_gram341_run24 : Option (Grid 11) := box36647_12_gram341_run24Rows.map Grid.ofRows
private theorem box36647_12_gram341_run24_eq : (box36647_12_gram341_run16.bind (run row36647Orientation.signs 8 0x914090a840a8a061405180418120821082a9985481546052a96150618041)) = box36647_12_gram341_run24 := by decide +kernel

private def box36647_12_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram341_run24.bind (run row36647Orientation.signs 7 0x914090a840a8a061405180418120))).map Grid.toRows)
private def box36647_12_gram341_run32 : Option (Grid 11) := box36647_12_gram341_run32Rows.map Grid.ofRows
private theorem box36647_12_gram341_run32_eq : (box36647_12_gram341_run24.bind (run row36647Orientation.signs 7 0x914090a840a8a061405180418120)) = box36647_12_gram341_run32 := by decide +kernel

private theorem box36647_12_gram341_run : box36647_12_gram339_right.bind (run row36647Orientation.signs 39 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a45261525061a465a26542659564615460525061) = box36647_12_gram341_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a45261525061a465a26542659564615460525061 box36647_12_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a4526152 box36647_12_gram341_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961 box36647_12_gram341_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x914090a840a8a061405180418120821082a9985481546052a96150618041 box36647_12_gram341_run24_eq (box36647_12_gram341_run32_eq))))

def box36647_12_gram341 : Tree 11 := .close 39 0x914090a840a8a061405180418120821082a9985481546052a9615061804185a981a9a1659854905461526052a961405185a6a16586a491542154a45261525061a465a26542659564615460525061
private theorem box36647_12_gram341_checked : box36647_12_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram339_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram341_run (by decide +kernel)

def box36647_12_gram339 : Tree 11 := .split 14 0x90416152a0524051502121656154425121a66194a964915498649564 5 6 (137670265682877) box36647_12_gram340 box36647_12_gram341
private theorem box36647_12_gram339_checked : box36647_12_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram331_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram339_run box36647_12_gram339_left_eq box36647_12_gram339_right_eq box36647_12_gram340_checked box36647_12_gram341_checked

def box36647_12_gram331 : Tree 11 := .split 0 0x0 4 6 (-187378836967209) box36647_12_gram332 box36647_12_gram339
private theorem box36647_12_gram331_checked : box36647_12_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram330_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram331_run box36647_12_gram331_left_eq box36647_12_gram331_right_eq box36647_12_gram332_checked box36647_12_gram339_checked

private theorem box36647_12_gram342_run : box36647_12_gram330_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram330_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram330_right

private def box36647_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram330_right 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram342_left : Option (Grid 11) := box36647_12_gram342_leftRows.map Grid.ofRows
private theorem box36647_12_gram342_left_eq : splitChild? row36647Orientation.signs box36647_12_gram330_right 0 0 4 6 (-187378836967209) false = box36647_12_gram342_left := by decide +kernel

private def box36647_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram330_right 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram342_right : Option (Grid 11) := box36647_12_gram342_rightRows.map Grid.ofRows
private theorem box36647_12_gram342_right_eq : splitChild? row36647Orientation.signs box36647_12_gram330_right 0 0 4 6 (-187378836967209) true = box36647_12_gram342_right := by decide +kernel

private def box36647_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram342_left.bind (run row36647Orientation.signs 8 0x21a9a961615221a9a961615242a621a66194a9649154a49698649564))).map Grid.toRows)
private def box36647_12_gram343_run0 : Option (Grid 11) := box36647_12_gram343_run0Rows.map Grid.ofRows
private theorem box36647_12_gram343_run0_eq : (box36647_12_gram342_left.bind (run row36647Orientation.signs 8 0x21a9a961615221a9a961615242a621a66194a9649154a49698649564)) = box36647_12_gram343_run0 := by decide +kernel

private def box36647_12_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram343_run0.bind (run row36647Orientation.signs 6 0x21a9a961615221a9a9616152))).map Grid.toRows)
private def box36647_12_gram343_run8 : Option (Grid 11) := box36647_12_gram343_run8Rows.map Grid.ofRows
private theorem box36647_12_gram343_run8_eq : (box36647_12_gram343_run0.bind (run row36647Orientation.signs 6 0x21a9a961615221a9a9616152)) = box36647_12_gram343_run8 := by decide +kernel

private theorem box36647_12_gram343_run : box36647_12_gram342_left.bind (run row36647Orientation.signs 14 0x21a9a961615221a9a961615242a621a66194a9649154a49698649564) = box36647_12_gram343_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x21a9a961615221a9a961615242a621a66194a9649154a49698649564 box36647_12_gram343_run0_eq (box36647_12_gram343_run8_eq)

private def box36647_12_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram343_run8 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram343_left : Option (Grid 11) := box36647_12_gram343_leftRows.map Grid.ofRows
private theorem box36647_12_gram343_left_eq : splitChild? row36647Orientation.signs box36647_12_gram343_run8 0 0 5 6 (137670265682877) false = box36647_12_gram343_left := by decide +kernel

private def box36647_12_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram343_run8 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram343_right : Option (Grid 11) := box36647_12_gram343_rightRows.map Grid.ofRows
private theorem box36647_12_gram343_right_eq : splitChild? row36647Orientation.signs box36647_12_gram343_run8 0 0 5 6 (137670265682877) true = box36647_12_gram343_right := by decide +kernel

private def box36647_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram343_left.bind (run row36647Orientation.signs 8 0xa96181a9a165985461546194a9649154615285a6a465a265216595646152))).map Grid.toRows)
private def box36647_12_gram344_run0 : Option (Grid 11) := box36647_12_gram344_run0Rows.map Grid.ofRows
private theorem box36647_12_gram344_run0_eq : (box36647_12_gram343_left.bind (run row36647Orientation.signs 8 0xa96181a9a165985461546194a9649154615285a6a465a265216595646152)) = box36647_12_gram344_run0 := by decide +kernel

private def box36647_12_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram344_run0.bind (run row36647Orientation.signs 7 0xa96181a9a165985461546194a964))).map Grid.toRows)
private def box36647_12_gram344_run8 : Option (Grid 11) := box36647_12_gram344_run8Rows.map Grid.ofRows
private theorem box36647_12_gram344_run8_eq : (box36647_12_gram344_run0.bind (run row36647Orientation.signs 7 0xa96181a9a165985461546194a964)) = box36647_12_gram344_run8 := by decide +kernel

private theorem box36647_12_gram344_run : box36647_12_gram343_left.bind (run row36647Orientation.signs 15 0xa96181a9a165985461546194a9649154615285a6a465a265216595646152) = box36647_12_gram344_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa96181a9a165985461546194a9649154615285a6a465a265216595646152 box36647_12_gram344_run0_eq (box36647_12_gram344_run8_eq)

private def box36647_12_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram344_run8 0 0 4 5 (44466694524758) false).map Grid.toRows)
private def box36647_12_gram344_left : Option (Grid 11) := box36647_12_gram344_leftRows.map Grid.ofRows
private theorem box36647_12_gram344_left_eq : splitChild? row36647Orientation.signs box36647_12_gram344_run8 0 0 4 5 (44466694524758) false = box36647_12_gram344_left := by decide +kernel

private def box36647_12_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram344_run8 0 0 4 5 (44466694524758) true).map Grid.toRows)
private def box36647_12_gram344_right : Option (Grid 11) := box36647_12_gram344_rightRows.map Grid.ofRows
private theorem box36647_12_gram344_right_eq : splitChild? row36647Orientation.signs box36647_12_gram344_run8 0 0 4 5 (44466694524758) true = box36647_12_gram344_right := by decide +kernel

private def box36647_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram344_left.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a4654265a165216595649854915461544251))).map Grid.toRows)
private def box36647_12_gram345_run0 : Option (Grid 11) := box36647_12_gram345_run0Rows.map Grid.ofRows
private theorem box36647_12_gram345_run0_eq : (box36647_12_gram344_left.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a4654265a165216595649854915461544251)) = box36647_12_gram345_run0 := by decide +kernel

private def box36647_12_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram345_run0.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a465))).map Grid.toRows)
private def box36647_12_gram345_run8 : Option (Grid 11) := box36647_12_gram345_run8Rows.map Grid.ofRows
private theorem box36647_12_gram345_run8_eq : (box36647_12_gram345_run0.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a465)) = box36647_12_gram345_run8 := by decide +kernel

private def box36647_12_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram345_run8.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a9927698549154))).map Grid.toRows)
private def box36647_12_gram345_run16 : Option (Grid 11) := box36647_12_gram345_run16Rows.map Grid.ofRows
private theorem box36647_12_gram345_run16_eq : (box36647_12_gram345_run8.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a9927698549154)) = box36647_12_gram345_run16 := by decide +kernel

private def box36647_12_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram345_run16.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154))).map Grid.toRows)
private def box36647_12_gram345_run24 : Option (Grid 11) := box36647_12_gram345_run24Rows.map Grid.ofRows
private theorem box36647_12_gram345_run24_eq : (box36647_12_gram345_run16.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154)) = box36647_12_gram345_run24 := by decide +kernel

private def box36647_12_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram345_run24.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854))).map Grid.toRows)
private def box36647_12_gram345_run32 : Option (Grid 11) := box36647_12_gram345_run32Rows.map Grid.ofRows
private theorem box36647_12_gram345_run32_eq : (box36647_12_gram345_run24.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854)) = box36647_12_gram345_run32 := by decide +kernel

private def box36647_12_gram345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram345_run32.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a3428210539793544382))).map Grid.toRows)
private def box36647_12_gram345_run40 : Option (Grid 11) := box36647_12_gram345_run40Rows.map Grid.ofRows
private theorem box36647_12_gram345_run40_eq : (box36647_12_gram345_run32.bind (run row36647Orientation.signs 8 0x823032103254312043a85397935432544382a3428210539793544382)) = box36647_12_gram345_run40 := by decide +kernel

private def box36647_12_gram345_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram345_run40.bind (run row36647Orientation.signs 6 0x823032103254312043a85397))).map Grid.toRows)
private def box36647_12_gram345_run48 : Option (Grid 11) := box36647_12_gram345_run48Rows.map Grid.ofRows
private theorem box36647_12_gram345_run48_eq : (box36647_12_gram345_run40.bind (run row36647Orientation.signs 6 0x823032103254312043a85397)) = box36647_12_gram345_run48 := by decide +kernel

private theorem box36647_12_gram345_run : box36647_12_gram344_left.bind (run row36647Orientation.signs 54 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a4654265a165216595649854915461544251) = box36647_12_gram345_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a4654265a165216595649854915461544251 box36647_12_gram345_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a465 box36647_12_gram345_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a9927698549154 box36647_12_gram345_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154 box36647_12_gram345_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854 box36647_12_gram345_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x823032103254312043a85397935432544382a3428210539793544382 box36647_12_gram345_run40_eq (box36647_12_gram345_run48_eq))))))

def box36647_12_gram345 : Tree 11 := .close 54 0x823032103254312043a85397935432544382a342821053979354438280418120821082a943a8a49853979854815493828041821085a982a998548154a96140518041502185a992769854915481542154a96176514051502185a9a4654265a165216595649854915461544251
private theorem box36647_12_gram345_checked : box36647_12_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram344_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram345_run (by decide +kernel)

private def box36647_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram344_right.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a4654265a165216595646354915461544251))).map Grid.toRows)
private def box36647_12_gram346_run0 : Option (Grid 11) := box36647_12_gram346_run0Rows.map Grid.ofRows
private theorem box36647_12_gram346_run0_eq : (box36647_12_gram344_right.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a4654265a165216595646354915461544251)) = box36647_12_gram346_run0 := by decide +kernel

private def box36647_12_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram346_run0.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a465))).map Grid.toRows)
private def box36647_12_gram346_run8 : Option (Grid 11) := box36647_12_gram346_run8Rows.map Grid.ofRows
private theorem box36647_12_gram346_run8_eq : (box36647_12_gram346_run0.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a465)) = box36647_12_gram346_run8 := by decide +kernel

private def box36647_12_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram346_run8.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a9))).map Grid.toRows)
private def box36647_12_gram346_run16 : Option (Grid 11) := box36647_12_gram346_run16Rows.map Grid.ofRows
private theorem box36647_12_gram346_run16_eq : (box36647_12_gram346_run8.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a9)) = box36647_12_gram346_run16 := by decide +kernel

private def box36647_12_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram346_run16.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8))).map Grid.toRows)
private def box36647_12_gram346_run24 : Option (Grid 11) := box36647_12_gram346_run24Rows.map Grid.ofRows
private theorem box36647_12_gram346_run24_eq : (box36647_12_gram346_run16.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8)) = box36647_12_gram346_run24 := by decide +kernel

private def box36647_12_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram346_run24.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a85397))).map Grid.toRows)
private def box36647_12_gram346_run32 : Option (Grid 11) := box36647_12_gram346_run32Rows.map Grid.ofRows
private theorem box36647_12_gram346_run32_eq : (box36647_12_gram346_run24.bind (run row36647Orientation.signs 8 0x40a8a06550834053504350626052534260a14081506143a85397)) = box36647_12_gram346_run32 := by decide +kernel

private def box36647_12_gram346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram346_run32.bind (run row36647Orientation.signs 5 0x40a8a065508340535043))).map Grid.toRows)
private def box36647_12_gram346_run40 : Option (Grid 11) := box36647_12_gram346_run40Rows.map Grid.ofRows
private theorem box36647_12_gram346_run40_eq : (box36647_12_gram346_run32.bind (run row36647Orientation.signs 5 0x40a8a065508340535043)) = box36647_12_gram346_run40 := by decide +kernel

private theorem box36647_12_gram346_run : box36647_12_gram344_right.bind (run row36647Orientation.signs 45 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a4654265a165216595646354915461544251) = box36647_12_gram346_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a4654265a165216595646354915461544251 box36647_12_gram346_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a465 box36647_12_gram346_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a9 box36647_12_gram346_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8 box36647_12_gram346_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a06550834053504350626052534260a14081506143a85397 box36647_12_gram346_run32_eq (box36647_12_gram346_run40_eq)))))

def box36647_12_gram346 : Tree 11 := .close 45 0x40a8a06550834053504350626052534260a14081506143a853978154a0836052a342804185a993a843a8a49898548154a342a9614051502185a943a898549154a961a361312085a9a4654265a165216595646354915461544251
private theorem box36647_12_gram346_checked : box36647_12_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram344_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram346_run (by decide +kernel)

def box36647_12_gram344 : Tree 11 := .split 15 0xa96181a9a165985461546194a9649154615285a6a465a265216595646152 4 5 (44466694524758) box36647_12_gram345 box36647_12_gram346
private theorem box36647_12_gram344_checked : box36647_12_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram343_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram344_run box36647_12_gram344_left_eq box36647_12_gram344_right_eq box36647_12_gram345_checked box36647_12_gram346_checked

private def box36647_12_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram343_right.bind (run row36647Orientation.signs 8 0x81a985a642969254a9614251429621656194925491546152425121a99276a265426595647652))).map Grid.toRows)
private def box36647_12_gram347_run0 : Option (Grid 11) := box36647_12_gram347_run0Rows.map Grid.ofRows
private theorem box36647_12_gram347_run0_eq : (box36647_12_gram343_right.bind (run row36647Orientation.signs 8 0x81a985a642969254a9614251429621656194925491546152425121a99276a265426595647652)) = box36647_12_gram347_run0 := by decide +kernel

private def box36647_12_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram347_run0.bind (run row36647Orientation.signs 8 0x81a985a642969254a961425142962165619492549154))).map Grid.toRows)
private def box36647_12_gram347_run8 : Option (Grid 11) := box36647_12_gram347_run8Rows.map Grid.ofRows
private theorem box36647_12_gram347_run8_eq : (box36647_12_gram347_run0.bind (run row36647Orientation.signs 8 0x81a985a642969254a961425142962165619492549154)) = box36647_12_gram347_run8 := by decide +kernel

private def box36647_12_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram347_run8.bind (run row36647Orientation.signs 3 0x81a985a64296))).map Grid.toRows)
private def box36647_12_gram347_run16 : Option (Grid 11) := box36647_12_gram347_run16Rows.map Grid.ofRows
private theorem box36647_12_gram347_run16_eq : (box36647_12_gram347_run8.bind (run row36647Orientation.signs 3 0x81a985a64296)) = box36647_12_gram347_run16 := by decide +kernel

private theorem box36647_12_gram347_run : box36647_12_gram343_right.bind (run row36647Orientation.signs 19 0x81a985a642969254a9614251429621656194925491546152425121a99276a265426595647652) = box36647_12_gram347_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x81a985a642969254a9614251429621656194925491546152425121a99276a265426595647652 box36647_12_gram347_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x81a985a642969254a961425142962165619492549154 box36647_12_gram347_run8_eq (box36647_12_gram347_run16_eq))

private def box36647_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram347_run16 0 0 4 5 (44466694524758) false).map Grid.toRows)
private def box36647_12_gram347_left : Option (Grid 11) := box36647_12_gram347_leftRows.map Grid.ofRows
private theorem box36647_12_gram347_left_eq : splitChild? row36647Orientation.signs box36647_12_gram347_run16 0 0 4 5 (44466694524758) false = box36647_12_gram347_left := by decide +kernel

private def box36647_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram347_run16 0 0 4 5 (44466694524758) true).map Grid.toRows)
private def box36647_12_gram347_right : Option (Grid 11) := box36647_12_gram347_rightRows.map Grid.ofRows
private theorem box36647_12_gram347_right_eq : splitChild? row36647Orientation.signs box36647_12_gram347_run16 0 0 4 5 (44466694524758) true = box36647_12_gram347_right := by decide +kernel

private def box36647_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram347_left.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a46542656194956463549154215461524251))).map Grid.toRows)
private def box36647_12_gram348_run0 : Option (Grid 11) := box36647_12_gram348_run0Rows.map Grid.ofRows
private theorem box36647_12_gram348_run0_eq : (box36647_12_gram347_left.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a46542656194956463549154215461524251)) = box36647_12_gram348_run0 := by decide +kernel

private def box36647_12_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run0.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a465))).map Grid.toRows)
private def box36647_12_gram348_run8 : Option (Grid 11) := box36647_12_gram348_run8Rows.map Grid.ofRows
private theorem box36647_12_gram348_run8_eq : (box36647_12_gram348_run0.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a465)) = box36647_12_gram348_run8 := by decide +kernel

private def box36647_12_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run8.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a1659854925491548154))).map Grid.toRows)
private def box36647_12_gram348_run16 : Option (Grid 11) := box36647_12_gram348_run16Rows.map Grid.ofRows
private theorem box36647_12_gram348_run16_eq : (box36647_12_gram348_run8.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a1659854925491548154)) = box36647_12_gram348_run16 := by decide +kernel

private def box36647_12_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run16.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061))).map Grid.toRows)
private def box36647_12_gram348_run24 : Option (Grid 11) := box36647_12_gram348_run24Rows.map Grid.ofRows
private theorem box36647_12_gram348_run24_eq : (box36647_12_gram348_run16.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061)) = box36647_12_gram348_run24 := by decide +kernel

private def box36647_12_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run24.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a49842969854))).map Grid.toRows)
private def box36647_12_gram348_run32 : Option (Grid 11) := box36647_12_gram348_run32Rows.map Grid.ofRows
private theorem box36647_12_gram348_run32_eq : (box36647_12_gram348_run24.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a49842969854)) = box36647_12_gram348_run32 := by decide +kernel

private def box36647_12_gram348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run32.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a342408150614051))).map Grid.toRows)
private def box36647_12_gram348_run40 : Option (Grid 11) := box36647_12_gram348_run40Rows.map Grid.ofRows
private theorem box36647_12_gram348_run40_eq : (box36647_12_gram348_run32.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a342408150614051)) = box36647_12_gram348_run40 := by decide +kernel

private def box36647_12_gram348_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run40.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a831845084))).map Grid.toRows)
private def box36647_12_gram348_run48 : Option (Grid 11) := box36647_12_gram348_run48Rows.map Grid.ofRows
private theorem box36647_12_gram348_run48_eq : (box36647_12_gram348_run40.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a831845084)) = box36647_12_gram348_run48 := by decide +kernel

private def box36647_12_gram348_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run48.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342))).map Grid.toRows)
private def box36647_12_gram348_run56 : Option (Grid 11) := box36647_12_gram348_run56Rows.map Grid.ofRows
private theorem box36647_12_gram348_run56_eq : (box36647_12_gram348_run48.bind (run row36647Orientation.signs 8 0xa460a420a21040a840a6a06550848054a0836052a342)) = box36647_12_gram348_run56 := by decide +kernel

private def box36647_12_gram348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram348_run56.bind (run row36647Orientation.signs 3 0xa460a420a210))).map Grid.toRows)
private def box36647_12_gram348_run64 : Option (Grid 11) := box36647_12_gram348_run64Rows.map Grid.ofRows
private theorem box36647_12_gram348_run64_eq : (box36647_12_gram348_run56.bind (run row36647Orientation.signs 3 0xa460a420a210)) = box36647_12_gram348_run64 := by decide +kernel

private theorem box36647_12_gram348_run : box36647_12_gram347_left.bind (run row36647Orientation.signs 67 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a46542656194956463549154215461524251) = box36647_12_gram348_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a46542656194956463549154215461524251 box36647_12_gram348_run0_eq (run_from_eq row36647Orientation.signs 8 51 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a465 box36647_12_gram348_run8_eq (run_from_eq row36647Orientation.signs 8 43 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a1659854925491548154 box36647_12_gram348_run16_eq (run_from_eq row36647Orientation.signs 8 35 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061 box36647_12_gram348_run24_eq (run_from_eq row36647Orientation.signs 8 27 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a49842969854 box36647_12_gram348_run32_eq (run_from_eq row36647Orientation.signs 8 19 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a342408150614051 box36647_12_gram348_run40_eq (run_from_eq row36647Orientation.signs 8 11 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a831845084 box36647_12_gram348_run48_eq (run_from_eq row36647Orientation.signs 8 3 0xa460a420a21040a840a6a06550848054a0836052a342 box36647_12_gram348_run56_eq (box36647_12_gram348_run64_eq))))))))

def box36647_12_gram348 : Tree 11 := .close 67 0xa460a420a21040a840a6a06550848054a0836052a342504240814051321085a943a8318450849854815480544382a3424081506140515021821085a982a943a8a4984296985492548154215495626052a961a3615061804185a94296a165985492549154815461546152a96140515021312085a9a46542656194956463549154215461524251
private theorem box36647_12_gram348_checked : box36647_12_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram347_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram348_run (by decide +kernel)

private def box36647_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram347_right.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a46561949564635492549154215461524251))).map Grid.toRows)
private def box36647_12_gram349_run0 : Option (Grid 11) := box36647_12_gram349_run0Rows.map Grid.ofRows
private theorem box36647_12_gram349_run0_eq : (box36647_12_gram347_right.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a46561949564635492549154215461524251)) = box36647_12_gram349_run0 := by decide +kernel

private def box36647_12_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run0.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a465))).map Grid.toRows)
private def box36647_12_gram349_run8 : Option (Grid 11) := box36647_12_gram349_run8Rows.map Grid.ofRows
private theorem box36647_12_gram349_run8_eq : (box36647_12_gram349_run0.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a465)) = box36647_12_gram349_run8 := by decide +kernel

private def box36647_12_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run8.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a165985492549154))).map Grid.toRows)
private def box36647_12_gram349_run16 : Option (Grid 11) := box36647_12_gram349_run16Rows.map Grid.ofRows
private theorem box36647_12_gram349_run16_eq : (box36647_12_gram349_run8.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a165985492549154)) = box36647_12_gram349_run16 := by decide +kernel

private def box36647_12_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run16.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a361))).map Grid.toRows)
private def box36647_12_gram349_run24 : Option (Grid 11) := box36647_12_gram349_run24Rows.map Grid.ofRows
private theorem box36647_12_gram349_run24_eq : (box36647_12_gram349_run16.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a361)) = box36647_12_gram349_run24 := by decide +kernel

private def box36647_12_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run24.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a3424081405180415021))).map Grid.toRows)
private def box36647_12_gram349_run32 : Option (Grid 11) := box36647_12_gram349_run32Rows.map Grid.ofRows
private theorem box36647_12_gram349_run32_eq : (box36647_12_gram349_run24.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a3424081405180415021)) = box36647_12_gram349_run32 := by decide +kernel

private def box36647_12_gram349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run32.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054))).map Grid.toRows)
private def box36647_12_gram349_run40 : Option (Grid 11) := box36647_12_gram349_run40Rows.map Grid.ofRows
private theorem box36647_12_gram349_run40_eq : (box36647_12_gram349_run32.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054)) = box36647_12_gram349_run40 := by decide +kernel

private def box36647_12_gram349_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run40.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a8))).map Grid.toRows)
private def box36647_12_gram349_run48 : Option (Grid 11) := box36647_12_gram349_run48Rows.map Grid.ofRows
private theorem box36647_12_gram349_run48_eq : (box36647_12_gram349_run40.bind (run row36647Orientation.signs 8 0xa083a382a052a342504232a1504131603240821063a843a8)) = box36647_12_gram349_run48 := by decide +kernel

private def box36647_12_gram349_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram349_run48.bind (run row36647Orientation.signs 4 0xa083a382a052a342))).map Grid.toRows)
private def box36647_12_gram349_run56 : Option (Grid 11) := box36647_12_gram349_run56Rows.map Grid.ofRows
private theorem box36647_12_gram349_run56_eq : (box36647_12_gram349_run48.bind (run row36647Orientation.signs 4 0xa083a382a052a342)) = box36647_12_gram349_run56 := by decide +kernel

private theorem box36647_12_gram349_run : box36647_12_gram347_right.bind (run row36647Orientation.signs 60 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a46561949564635492549154215461524251) = box36647_12_gram349_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a46561949564635492549154215461524251 box36647_12_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a465 box36647_12_gram349_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a165985492549154 box36647_12_gram349_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a361 box36647_12_gram349_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a3424081405180415021 box36647_12_gram349_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054 box36647_12_gram349_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa083a382a052a342504232a1504131603240821063a843a8 box36647_12_gram349_run48_eq (box36647_12_gram349_run56_eq)))))))

def box36647_12_gram349 : Tree 11 := .close 60 0xa083a382a052a342504232a1504131603240821063a843a842964085a16531848654925481548054865261526052a342408140518041502185a982a943a8985481542154a961a3615061405185a94296a16598549254915461546152a9615021312085a94296a46561949564635492549154215461524251
private theorem box36647_12_gram349_checked : box36647_12_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram347_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram349_run (by decide +kernel)

def box36647_12_gram347 : Tree 11 := .split 19 0x81a985a642969254a9614251429621656194925491546152425121a99276a265426595647652 4 5 (44466694524758) box36647_12_gram348 box36647_12_gram349
private theorem box36647_12_gram347_checked : box36647_12_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram343_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram347_run box36647_12_gram347_left_eq box36647_12_gram347_right_eq box36647_12_gram348_checked box36647_12_gram349_checked

def box36647_12_gram343 : Tree 11 := .split 14 0x21a9a961615221a9a961615242a621a66194a9649154a49698649564 5 6 (137670265682877) box36647_12_gram344 box36647_12_gram347
private theorem box36647_12_gram343_checked : box36647_12_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram342_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram343_run box36647_12_gram343_left_eq box36647_12_gram343_right_eq box36647_12_gram344_checked box36647_12_gram347_checked

private def box36647_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram342_right.bind (run row36647Orientation.signs 8 0x9072a052502131202154425121a642656194915442a698649564))).map Grid.toRows)
private def box36647_12_gram350_run0 : Option (Grid 11) := box36647_12_gram350_run0Rows.map Grid.ofRows
private theorem box36647_12_gram350_run0_eq : (box36647_12_gram342_right.bind (run row36647Orientation.signs 8 0x9072a052502131202154425121a642656194915442a698649564)) = box36647_12_gram350_run0 := by decide +kernel

private def box36647_12_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram350_run0.bind (run row36647Orientation.signs 5 0x9072a052502131202154))).map Grid.toRows)
private def box36647_12_gram350_run8 : Option (Grid 11) := box36647_12_gram350_run8Rows.map Grid.ofRows
private theorem box36647_12_gram350_run8_eq : (box36647_12_gram350_run0.bind (run row36647Orientation.signs 5 0x9072a052502131202154)) = box36647_12_gram350_run8 := by decide +kernel

private theorem box36647_12_gram350_run : box36647_12_gram342_right.bind (run row36647Orientation.signs 13 0x9072a052502131202154425121a642656194915442a698649564) = box36647_12_gram350_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x9072a052502131202154425121a642656194915442a698649564 box36647_12_gram350_run0_eq (box36647_12_gram350_run8_eq)

private def box36647_12_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram350_run8 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram350_left : Option (Grid 11) := box36647_12_gram350_leftRows.map Grid.ofRows
private theorem box36647_12_gram350_left_eq : splitChild? row36647Orientation.signs box36647_12_gram350_run8 0 0 5 6 (137670265682877) false = box36647_12_gram350_left := by decide +kernel

private def box36647_12_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram350_run8 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram350_right : Option (Grid 11) := box36647_12_gram350_rightRows.map Grid.ofRows
private theorem box36647_12_gram350_right_eq : splitChild? row36647Orientation.signs box36647_12_gram350_run8 0 0 5 6 (137670265682877) true = box36647_12_gram350_right := by decide +kernel

private def box36647_12_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram350_left.bind (run row36647Orientation.signs 8 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram351_run0 : Option (Grid 11) := box36647_12_gram351_run0Rows.map Grid.ofRows
private theorem box36647_12_gram351_run0_eq : (box36647_12_gram350_left.bind (run row36647Orientation.signs 8 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021a465a2654265a1652165956461546152)) = box36647_12_gram351_run0 := by decide +kernel

private def box36647_12_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram351_run0.bind (run row36647Orientation.signs 8 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021))).map Grid.toRows)
private def box36647_12_gram351_run8 : Option (Grid 11) := box36647_12_gram351_run8Rows.map Grid.ofRows
private theorem box36647_12_gram351_run8_eq : (box36647_12_gram351_run0.bind (run row36647Orientation.signs 8 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021)) = box36647_12_gram351_run8 := by decide +kernel

private def box36647_12_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram351_run8.bind (run row36647Orientation.signs 8 0x914090a840a84051804181a99854a061506160525061))).map Grid.toRows)
private def box36647_12_gram351_run16 : Option (Grid 11) := box36647_12_gram351_run16Rows.map Grid.ofRows
private theorem box36647_12_gram351_run16_eq : (box36647_12_gram351_run8.bind (run row36647Orientation.signs 8 0x914090a840a84051804181a99854a061506160525061)) = box36647_12_gram351_run16 := by decide +kernel

private def box36647_12_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram351_run16.bind (run row36647Orientation.signs 3 0x914090a840a8))).map Grid.toRows)
private def box36647_12_gram351_run24 : Option (Grid 11) := box36647_12_gram351_run24Rows.map Grid.ofRows
private theorem box36647_12_gram351_run24_eq : (box36647_12_gram351_run16.bind (run row36647Orientation.signs 3 0x914090a840a8)) = box36647_12_gram351_run24 := by decide +kernel

private theorem box36647_12_gram351_run : box36647_12_gram350_left.bind (run row36647Orientation.signs 27 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021a465a2654265a1652165956461546152) = box36647_12_gram351_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021a465a2654265a1652165956461546152 box36647_12_gram351_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021 box36647_12_gram351_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x914090a840a84051804181a99854a061506160525061 box36647_12_gram351_run16_eq (box36647_12_gram351_run24_eq)))

def box36647_12_gram351 : Tree 11 := .close 27 0x914090a840a84051804181a99854a06150616052506185a985a69054a4526052a96140515021a465a2654265a1652165956461546152
private theorem box36647_12_gram351_checked : box36647_12_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram350_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram351_run (by decide +kernel)

private def box36647_12_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram350_right.bind (run row36647Orientation.signs 8 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465a2654265a16521659564635461546152))).map Grid.toRows)
private def box36647_12_gram352_run0 : Option (Grid 11) := box36647_12_gram352_run0Rows.map Grid.ofRows
private theorem box36647_12_gram352_run0_eq : (box36647_12_gram350_right.bind (run row36647Orientation.signs 8 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465a2654265a16521659564635461546152)) = box36647_12_gram352_run0 := by decide +kernel

private def box36647_12_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram352_run0.bind (run row36647Orientation.signs 8 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465))).map Grid.toRows)
private def box36647_12_gram352_run8 : Option (Grid 11) := box36647_12_gram352_run8Rows.map Grid.ofRows
private theorem box36647_12_gram352_run8_eq : (box36647_12_gram352_run0.bind (run row36647Orientation.signs 8 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465)) = box36647_12_gram352_run8 := by decide +kernel

private def box36647_12_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram352_run8.bind (run row36647Orientation.signs 8 0xa120a210a083a342a061804181a943a86052a342a9615061))).map Grid.toRows)
private def box36647_12_gram352_run16 : Option (Grid 11) := box36647_12_gram352_run16Rows.map Grid.ofRows
private theorem box36647_12_gram352_run16_eq : (box36647_12_gram352_run8.bind (run row36647Orientation.signs 8 0xa120a210a083a342a061804181a943a86052a342a9615061)) = box36647_12_gram352_run16 := by decide +kernel

private def box36647_12_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram352_run16.bind (run row36647Orientation.signs 4 0xa120a210a083a342))).map Grid.toRows)
private def box36647_12_gram352_run24 : Option (Grid 11) := box36647_12_gram352_run24Rows.map Grid.ofRows
private theorem box36647_12_gram352_run24_eq : (box36647_12_gram352_run16.bind (run row36647Orientation.signs 4 0xa120a210a083a342)) = box36647_12_gram352_run24 := by decide +kernel

private theorem box36647_12_gram352_run : box36647_12_gram350_right.bind (run row36647Orientation.signs 28 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465a2654265a16521659564635461546152) = box36647_12_gram352_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465a2654265a16521659564635461546152 box36647_12_gram352_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465 box36647_12_gram352_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a210a083a342a061804181a943a86052a342a9615061 box36647_12_gram352_run16_eq (box36647_12_gram352_run24_eq)))

def box36647_12_gram352 : Tree 11 := .close 28 0xa120a210a083a342a061804181a943a86052a342a9615061405143a8a1659154a4526152a361a465a2654265a16521659564635461546152
private theorem box36647_12_gram352_checked : box36647_12_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram350_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram352_run (by decide +kernel)

def box36647_12_gram350 : Tree 11 := .split 13 0x9072a052502131202154425121a642656194915442a698649564 5 6 (137670265682877) box36647_12_gram351 box36647_12_gram352
private theorem box36647_12_gram350_checked : box36647_12_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram342_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram350_run box36647_12_gram350_left_eq box36647_12_gram350_right_eq box36647_12_gram351_checked box36647_12_gram352_checked

def box36647_12_gram342 : Tree 11 := .split 0 0x0 4 6 (-187378836967209) box36647_12_gram343 box36647_12_gram350
private theorem box36647_12_gram342_checked : box36647_12_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram330_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram342_run box36647_12_gram342_left_eq box36647_12_gram342_right_eq box36647_12_gram343_checked box36647_12_gram350_checked

def box36647_12_gram330 : Tree 11 := .split 4 0x82a642a69276a265 4 5 (38253123114217) box36647_12_gram331 box36647_12_gram342
theorem box36647_12_gram330_checked : box36647_12_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram308_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram330_run box36647_12_gram330_left_eq box36647_12_gram330_right_eq box36647_12_gram331_checked box36647_12_gram342_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
