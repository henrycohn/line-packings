module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram652_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram653_run0 : Option (Grid 11) := box17503_1_gram653_run0Rows.map Grid.ofRows
private theorem box17503_1_gram653_run0_eq : (box17503_1_gram652_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram653_run0 := by decide +kernel

private theorem box17503_1_gram653_run : box17503_1_gram652_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram653_run0 :=
  box17503_1_gram653_run0_eq

private def box17503_1_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram653_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram653_left : Option (Grid 11) := box17503_1_gram653_leftRows.map Grid.ofRows
private theorem box17503_1_gram653_left_eq : splitChild? row17503Orientation.signs box17503_1_gram653_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram653_left := by decide +kernel

private def box17503_1_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram653_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram653_right : Option (Grid 11) := box17503_1_gram653_rightRows.map Grid.ofRows
private theorem box17503_1_gram653_right_eq : splitChild? row17503Orientation.signs box17503_1_gram653_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram653_right := by decide +kernel

private theorem box17503_1_gram654_run : box17503_1_gram653_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram653_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram653_left

private def box17503_1_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram653_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram654_left : Option (Grid 11) := box17503_1_gram654_leftRows.map Grid.ofRows
private theorem box17503_1_gram654_left_eq : splitChild? row17503Orientation.signs box17503_1_gram653_left 0 0 1 8 (170019590148610) false = box17503_1_gram654_left := by decide +kernel

private def box17503_1_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram653_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram654_right : Option (Grid 11) := box17503_1_gram654_rightRows.map Grid.ofRows
private theorem box17503_1_gram654_right_eq : splitChild? row17503Orientation.signs box17503_1_gram653_left 0 0 1 8 (170019590148610) true = box17503_1_gram654_right := by decide +kernel

private def box17503_1_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram654_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_1_gram655_run0 : Option (Grid 11) := box17503_1_gram655_run0Rows.map Grid.ofRows
private theorem box17503_1_gram655_run0_eq : (box17503_1_gram654_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_1_gram655_run0 := by decide +kernel

private theorem box17503_1_gram655_run : box17503_1_gram654_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_1_gram655_run0 :=
  box17503_1_gram655_run0_eq

private def box17503_1_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram655_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram655_left : Option (Grid 11) := box17503_1_gram655_leftRows.map Grid.ofRows
private theorem box17503_1_gram655_left_eq : splitChild? row17503Orientation.signs box17503_1_gram655_run0 0 0 1 10 (104364364575780) false = box17503_1_gram655_left := by decide +kernel

private def box17503_1_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram655_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram655_right : Option (Grid 11) := box17503_1_gram655_rightRows.map Grid.ofRows
private theorem box17503_1_gram655_right_eq : splitChild? row17503Orientation.signs box17503_1_gram655_run0 0 0 1 10 (104364364575780) true = box17503_1_gram655_right := by decide +kernel

private def box17503_1_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram655_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram656_run0 : Option (Grid 11) := box17503_1_gram656_run0Rows.map Grid.ofRows
private theorem box17503_1_gram656_run0_eq : (box17503_1_gram655_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a19381a25151a8918487a384a1a381a081)) = box17503_1_gram656_run0 := by decide +kernel

private def box17503_1_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram656_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a1))).map Grid.toRows)
private def box17503_1_gram656_run8 : Option (Grid 11) := box17503_1_gram656_run8Rows.map Grid.ofRows
private theorem box17503_1_gram656_run8_eq : (box17503_1_gram656_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a1)) = box17503_1_gram656_run8 := by decide +kernel

private def box17503_1_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram656_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97474a1))).map Grid.toRows)
private def box17503_1_gram656_run16 : Option (Grid 11) := box17503_1_gram656_run16Rows.map Grid.ofRows
private theorem box17503_1_gram656_run16_eq : (box17503_1_gram656_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97474a1)) = box17503_1_gram656_run16 := by decide +kernel

private theorem box17503_1_gram656_run : box17503_1_gram655_left.bind (run row17503Orientation.signs 23 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a19381a25151a8918487a384a1a381a081) = box17503_1_gram656_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a19381a25151a8918487a384a1a381a081 box17503_1_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a1 box17503_1_gram656_run8_eq (box17503_1_gram656_run16_eq))

def box17503_1_gram656 : Tree 11 := .close 23 0xa21021a99276a2857285a97474a19781745182a0a087918387a175a154a19381a25151a8918487a384a1a381a081
private theorem box17503_1_gram656_checked : box17503_1_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram656_run (by decide +kernel)

private def box17503_1_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram655_right.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a575a154a1438151a891a451a484a1a081))).map Grid.toRows)
private def box17503_1_gram657_run0 : Option (Grid 11) := box17503_1_gram657_run0Rows.map Grid.ofRows
private theorem box17503_1_gram657_run0_eq : (box17503_1_gram655_right.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a575a154a1438151a891a451a484a1a081)) = box17503_1_gram657_run0 := by decide +kernel

private def box17503_1_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram657_run0.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a5))).map Grid.toRows)
private def box17503_1_gram657_run8 : Option (Grid 11) := box17503_1_gram657_run8Rows.map Grid.ofRows
private theorem box17503_1_gram657_run8_eq : (box17503_1_gram657_run0.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a5)) = box17503_1_gram657_run8 := by decide +kernel

private def box17503_1_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram657_run8.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251))).map Grid.toRows)
private def box17503_1_gram657_run16 : Option (Grid 11) := box17503_1_gram657_run16Rows.map Grid.ofRows
private theorem box17503_1_gram657_run16_eq : (box17503_1_gram657_run8.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251)) = box17503_1_gram657_run16 := by decide +kernel

private def box17503_1_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram657_run16.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285))).map Grid.toRows)
private def box17503_1_gram657_run24 : Option (Grid 11) := box17503_1_gram657_run24Rows.map Grid.ofRows
private theorem box17503_1_gram657_run24_eq : (box17503_1_gram657_run16.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285)) = box17503_1_gram657_run24 := by decide +kernel

private def box17503_1_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram657_run24.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1))).map Grid.toRows)
private def box17503_1_gram657_run32 : Option (Grid 11) := box17503_1_gram657_run32Rows.map Grid.ofRows
private theorem box17503_1_gram657_run32_eq : (box17503_1_gram657_run24.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0321021a942969276a285728592a1)) = box17503_1_gram657_run32 := by decide +kernel

private def box17503_1_gram657_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram657_run32.bind (run row17503Orientation.signs 5 0x918484939183934242a1))).map Grid.toRows)
private def box17503_1_gram657_run40 : Option (Grid 11) := box17503_1_gram657_run40Rows.map Grid.ofRows
private theorem box17503_1_gram657_run40_eq : (box17503_1_gram657_run32.bind (run row17503Orientation.signs 5 0x918484939183934242a1)) = box17503_1_gram657_run40 := by decide +kernel

private theorem box17503_1_gram657_run : box17503_1_gram655_right.bind (run row17503Orientation.signs 45 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a575a154a1438151a891a451a484a1a081) = box17503_1_gram657_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a575a154a1438151a891a451a484a1a081 box17503_1_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a5 box17503_1_gram657_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251 box17503_1_gram657_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285 box17503_1_gram657_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x918484939183934242a121a0321021a942969276a285728592a1 box17503_1_gram657_run32_eq (box17503_1_gram657_run40_eq)))))

def box17503_1_gram657 : Tree 11 := .close 45 0x918484939183934242a121a0321021a942969276a285728592a1938182a021a0a2859183425182a0a285a97482a0a08782a597a475a174a1a251873164a7518771a487a174a1745187a575a154a1438151a891a451a484a1a081
private theorem box17503_1_gram657_checked : box17503_1_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram657_run (by decide +kernel)

def box17503_1_gram655 : Tree 11 := .split 3 0xa083a3818031 1 10 (104364364575780) box17503_1_gram656 box17503_1_gram657
private theorem box17503_1_gram655_checked : box17503_1_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram654_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram655_run box17503_1_gram655_left_eq box17503_1_gram655_right_eq box17503_1_gram656_checked box17503_1_gram657_checked

private def box17503_1_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram654_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_1_gram658_run0 : Option (Grid 11) := box17503_1_gram658_run0Rows.map Grid.ofRows
private theorem box17503_1_gram658_run0_eq : (box17503_1_gram654_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_1_gram658_run0 := by decide +kernel

private theorem box17503_1_gram658_run : box17503_1_gram654_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_1_gram658_run0 :=
  box17503_1_gram658_run0_eq

private def box17503_1_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram658_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram658_left : Option (Grid 11) := box17503_1_gram658_leftRows.map Grid.ofRows
private theorem box17503_1_gram658_left_eq : splitChild? row17503Orientation.signs box17503_1_gram658_run0 0 0 1 10 (104364364575780) false = box17503_1_gram658_left := by decide +kernel

private def box17503_1_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram658_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram658_right : Option (Grid 11) := box17503_1_gram658_rightRows.map Grid.ofRows
private theorem box17503_1_gram658_right_eq : splitChild? row17503Orientation.signs box17503_1_gram658_run0 0 0 1 10 (104364364575780) true = box17503_1_gram658_right := by decide +kernel

private def box17503_1_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram658_left.bind (run row17503Orientation.signs 3 0x54a151a89183))).map Grid.toRows)
private def box17503_1_gram659_run0 : Option (Grid 11) := box17503_1_gram659_run0Rows.map Grid.ofRows
private theorem box17503_1_gram659_run0_eq : (box17503_1_gram658_left.bind (run row17503Orientation.signs 3 0x54a151a89183)) = box17503_1_gram659_run0 := by decide +kernel

private theorem box17503_1_gram659_run : box17503_1_gram658_left.bind (run row17503Orientation.signs 3 0x54a151a89183) = box17503_1_gram659_run0 :=
  box17503_1_gram659_run0_eq

private def box17503_1_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram659_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram659_left : Option (Grid 11) := box17503_1_gram659_leftRows.map Grid.ofRows
private theorem box17503_1_gram659_left_eq : splitChild? row17503Orientation.signs box17503_1_gram659_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram659_left := by decide +kernel

private def box17503_1_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram659_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram659_right : Option (Grid 11) := box17503_1_gram659_rightRows.map Grid.ofRows
private theorem box17503_1_gram659_right_eq : splitChild? row17503Orientation.signs box17503_1_gram659_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram659_right := by decide +kernel

private def box17503_1_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram659_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a143817451503175a853a891a851a884a1a081))).map Grid.toRows)
private def box17503_1_gram660_run0 : Option (Grid 11) := box17503_1_gram660_run0Rows.map Grid.ofRows
private theorem box17503_1_gram660_run0_eq : (box17503_1_gram659_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a143817451503175a853a891a851a884a1a081)) = box17503_1_gram660_run0 := by decide +kernel

private def box17503_1_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram660_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a14381))).map Grid.toRows)
private def box17503_1_gram660_run8 : Option (Grid 11) := box17503_1_gram660_run8Rows.map Grid.ofRows
private theorem box17503_1_gram660_run8_eq : (box17503_1_gram660_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a14381)) = box17503_1_gram660_run8 := by decide +kernel

private def box17503_1_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram660_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a17251))).map Grid.toRows)
private def box17503_1_gram660_run16 : Option (Grid 11) := box17503_1_gram660_run16Rows.map Grid.ofRows
private theorem box17503_1_gram660_run16_eq : (box17503_1_gram660_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a17251)) = box17503_1_gram660_run16 := by decide +kernel

private def box17503_1_gram660_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram660_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194))).map Grid.toRows)
private def box17503_1_gram660_run24 : Option (Grid 11) := box17503_1_gram660_run24Rows.map Grid.ofRows
private theorem box17503_1_gram660_run24_eq : (box17503_1_gram660_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194)) = box17503_1_gram660_run24 := by decide +kernel

private def box17503_1_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram660_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a071))).map Grid.toRows)
private def box17503_1_gram660_run32 : Option (Grid 11) := box17503_1_gram660_run32Rows.map Grid.ofRows
private theorem box17503_1_gram660_run32_eq : (box17503_1_gram660_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a071)) = box17503_1_gram660_run32 := by decide +kernel

private def box17503_1_gram660_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram660_run32.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a49062))).map Grid.toRows)
private def box17503_1_gram660_run40 : Option (Grid 11) := box17503_1_gram660_run40Rows.map Grid.ofRows
private theorem box17503_1_gram660_run40_eq : (box17503_1_gram660_run32.bind (run row17503Orientation.signs 8 0x421021a940989276a28597a491a49062)) = box17503_1_gram660_run40 := by decide +kernel

private theorem box17503_1_gram660_run : box17503_1_gram659_left.bind (run row17503Orientation.signs 48 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a143817451503175a853a891a851a884a1a081) = box17503_1_gram660_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a143817451503175a853a891a851a884a1a081 box17503_1_gram660_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a14381 box17503_1_gram660_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a17251 box17503_1_gram660_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194 box17503_1_gram660_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x421021a940989276a28597a491a490626052a980827050a8906260526571a071 box17503_1_gram660_run32_eq (box17503_1_gram660_run40_eq)))))

def box17503_1_gram660 : Tree 11 := .close 48 0x421021a940989276a28597a491a490626052a980827050a8906260526571a0714251703175a850a85187a08792766194a9747083873164a797a487a174a172519041403187a571a475a174a154a143817451503175a853a891a851a884a1a081
private theorem box17503_1_gram660_checked : box17503_1_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram659_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram660_run (by decide +kernel)

private def box17503_1_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram659_right.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a475a174a1745175a851a887a384a1a381))).map Grid.toRows)
private def box17503_1_gram661_run0 : Option (Grid 11) := box17503_1_gram661_run0Rows.map Grid.ofRows
private theorem box17503_1_gram661_run0_eq : (box17503_1_gram659_right.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a475a174a1745175a851a887a384a1a381)) = box17503_1_gram661_run0 := by decide +kernel

private def box17503_1_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram661_run0.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a4))).map Grid.toRows)
private def box17503_1_gram661_run8 : Option (Grid 11) := box17503_1_gram661_run8Rows.map Grid.ofRows
private theorem box17503_1_gram661_run8_eq : (box17503_1_gram661_run0.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a4)) = box17503_1_gram661_run8 := by decide +kernel

private def box17503_1_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram661_run8.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974))).map Grid.toRows)
private def box17503_1_gram661_run16 : Option (Grid 11) := box17503_1_gram661_run16Rows.map Grid.ofRows
private theorem box17503_1_gram661_run16_eq : (box17503_1_gram661_run8.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974)) = box17503_1_gram661_run16 := by decide +kernel

private def box17503_1_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram661_run16.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071))).map Grid.toRows)
private def box17503_1_gram661_run24 : Option (Grid 11) := box17503_1_gram661_run24Rows.map Grid.ofRows
private theorem box17503_1_gram661_run24_eq : (box17503_1_gram661_run16.bind (run row17503Orientation.signs 8 0x40988094906260526571904150a8619491a240a1a071)) = box17503_1_gram661_run24 := by decide +kernel

private def box17503_1_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram661_run24.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_1_gram661_run32 : Option (Grid 11) := box17503_1_gram661_run32Rows.map Grid.ofRows
private theorem box17503_1_gram661_run32_eq : (box17503_1_gram661_run24.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_1_gram661_run32 := by decide +kernel

private theorem box17503_1_gram661_run : box17503_1_gram659_right.bind (run row17503Orientation.signs 35 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a475a174a1745175a851a887a384a1a381) = box17503_1_gram661_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a475a174a1745175a851a887a384a1a381 box17503_1_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a4 box17503_1_gram661_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974 box17503_1_gram661_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906260526571904150a8619491a240a1a071 box17503_1_gram661_run24_eq (box17503_1_gram661_run32_eq))))

def box17503_1_gram661 : Tree 11 := .close 35 0x40988094906260526571904150a8619491a240a1a071a251703164a75187a087927697a4a974708375a174a17251873187a597a471a475a174a1745175a851a887a384a1a381
private theorem box17503_1_gram661_checked : box17503_1_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram659_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram661_run (by decide +kernel)

def box17503_1_gram659 : Tree 11 := .split 3 0x54a151a89183 8 10 (-78446336151048) box17503_1_gram660 box17503_1_gram661
private theorem box17503_1_gram659_checked : box17503_1_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram658_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram659_run box17503_1_gram659_left_eq box17503_1_gram659_right_eq box17503_1_gram660_checked box17503_1_gram661_checked

private def box17503_1_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram658_right.bind (run row17503Orientation.signs 8 0x91839381918393814031918354a19381438151a891a451a49183a081))).map Grid.toRows)
private def box17503_1_gram662_run0 : Option (Grid 11) := box17503_1_gram662_run0Rows.map Grid.ofRows
private theorem box17503_1_gram662_run0_eq : (box17503_1_gram658_right.bind (run row17503Orientation.signs 8 0x91839381918393814031918354a19381438151a891a451a49183a081)) = box17503_1_gram662_run0 := by decide +kernel

private def box17503_1_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram662_run0.bind (run row17503Orientation.signs 6 0x918393819183938140319183))).map Grid.toRows)
private def box17503_1_gram662_run8 : Option (Grid 11) := box17503_1_gram662_run8Rows.map Grid.ofRows
private theorem box17503_1_gram662_run8_eq : (box17503_1_gram662_run0.bind (run row17503Orientation.signs 6 0x918393819183938140319183)) = box17503_1_gram662_run8 := by decide +kernel

private theorem box17503_1_gram662_run : box17503_1_gram658_right.bind (run row17503Orientation.signs 14 0x91839381918393814031918354a19381438151a891a451a49183a081) = box17503_1_gram662_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91839381918393814031918354a19381438151a891a451a49183a081 box17503_1_gram662_run0_eq (box17503_1_gram662_run8_eq)

private def box17503_1_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram662_run8 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram662_left : Option (Grid 11) := box17503_1_gram662_leftRows.map Grid.ofRows
private theorem box17503_1_gram662_left_eq : splitChild? row17503Orientation.signs box17503_1_gram662_run8 0 0 8 10 (-78446336151048) false = box17503_1_gram662_left := by decide +kernel

private def box17503_1_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram662_run8 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram662_right : Option (Grid 11) := box17503_1_gram662_rightRows.map Grid.ofRows
private theorem box17503_1_gram662_right_eq : splitChild? row17503Orientation.signs box17503_1_gram662_run8 0 0 8 10 (-78446336151048) true = box17503_1_gram662_right := by decide +kernel

private def box17503_1_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram662_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a17451504375a154a1438175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram663_run0 : Option (Grid 11) := box17503_1_gram663_run0Rows.map Grid.ofRows
private theorem box17503_1_gram663_run0_eq : (box17503_1_gram662_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a17451504375a154a1438175a853a891a851a884a1a381)) = box17503_1_gram663_run0 := by decide +kernel

private def box17503_1_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram663_run0.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a17451504375a1))).map Grid.toRows)
private def box17503_1_gram663_run8 : Option (Grid 11) := box17503_1_gram663_run8Rows.map Grid.ofRows
private theorem box17503_1_gram663_run8_eq : (box17503_1_gram663_run0.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a17451504375a1)) = box17503_1_gram663_run8 := by decide +kernel

private theorem box17503_1_gram663_run : box17503_1_gram662_left.bind (run row17503Orientation.signs 16 0x53a874a1a37171a474a17451504375a154a1438175a853a891a851a884a1a381) = box17503_1_gram663_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x53a874a1a37171a474a17451504375a154a1438175a853a891a851a884a1a381 box17503_1_gram663_run0_eq (box17503_1_gram663_run8_eq)

private def box17503_1_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram663_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram663_left : Option (Grid 11) := box17503_1_gram663_leftRows.map Grid.ofRows
private theorem box17503_1_gram663_left_eq : splitChild? row17503Orientation.signs box17503_1_gram663_run8 0 0 1 8 (182548527105476) false = box17503_1_gram663_left := by decide +kernel

private def box17503_1_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram663_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram663_right : Option (Grid 11) := box17503_1_gram663_rightRows.map Grid.ofRows
private theorem box17503_1_gram663_right_eq : splitChild? row17503Orientation.signs box17503_1_gram663_run8 0 0 1 8 (182548527105476) true = box17503_1_gram663_right := by decide +kernel

private def box17503_1_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram663_left.bind (run row17503Orientation.signs 8 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a985918487a3954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram664_run0 : Option (Grid 11) := box17503_1_gram664_run0Rows.map Grid.ofRows
private theorem box17503_1_gram664_run0_eq : (box17503_1_gram663_left.bind (run row17503Orientation.signs 8 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a985918487a3954384a1a38193814381a0818031)) = box17503_1_gram664_run0 := by decide +kernel

private def box17503_1_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram664_run0.bind (run row17503Orientation.signs 8 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a9859184))).map Grid.toRows)
private def box17503_1_gram664_run8 : Option (Grid 11) := box17503_1_gram664_run8Rows.map Grid.ofRows
private theorem box17503_1_gram664_run8_eq : (box17503_1_gram664_run0.bind (run row17503Orientation.signs 8 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a9859184)) = box17503_1_gram664_run8 := by decide +kernel

private def box17503_1_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram664_run8.bind (run row17503Orientation.signs 8 0x429882a742a7a2877296927697a492a1a25172514251a941))).map Grid.toRows)
private def box17503_1_gram664_run16 : Option (Grid 11) := box17503_1_gram664_run16Rows.map Grid.ofRows
private theorem box17503_1_gram664_run16_eq : (box17503_1_gram664_run8.bind (run row17503Orientation.signs 8 0x429882a742a7a2877296927697a492a1a25172514251a941)) = box17503_1_gram664_run16 := by decide +kernel

private def box17503_1_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram664_run16.bind (run row17503Orientation.signs 4 0x429882a742a7a287))).map Grid.toRows)
private def box17503_1_gram664_run24 : Option (Grid 11) := box17503_1_gram664_run24Rows.map Grid.ofRows
private theorem box17503_1_gram664_run24_eq : (box17503_1_gram664_run16.bind (run row17503Orientation.signs 4 0x429882a742a7a287)) = box17503_1_gram664_run24 := by decide +kernel

private theorem box17503_1_gram664_run : box17503_1_gram663_left.bind (run row17503Orientation.signs 28 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a985918487a3954384a1a38193814381a0818031) = box17503_1_gram664_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a985918487a3954384a1a38193814381a0818031 box17503_1_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a9859184 box17503_1_gram664_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x429882a742a7a2877296927697a492a1a25172514251a941 box17503_1_gram664_run16_eq (box17503_1_gram664_run24_eq)))

def box17503_1_gram664 : Tree 11 := .close 28 0x429882a742a7a2877296927697a492a1a25172514251a9418731215075a891a851a850a8a985918487a3954384a1a38193814381a0818031
private theorem box17503_1_gram664_checked : box17503_1_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram663_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram664_run (by decide +kernel)

private def box17503_1_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram663_right.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8a985a0839543a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram665_run0 : Option (Grid 11) := box17503_1_gram665_run0Rows.map Grid.ofRows
private theorem box17503_1_gram665_run0_eq : (box17503_1_gram663_right.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8a985a0839543a38193814381a0818031)) = box17503_1_gram665_run0 := by decide +kernel

private def box17503_1_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram665_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8))).map Grid.toRows)
private def box17503_1_gram665_run8 : Option (Grid 11) := box17503_1_gram665_run8Rows.map Grid.ofRows
private theorem box17503_1_gram665_run8_eq : (box17503_1_gram665_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8)) = box17503_1_gram665_run8 := by decide +kernel

private def box17503_1_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram665_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a1))).map Grid.toRows)
private def box17503_1_gram665_run16 : Option (Grid 11) := box17503_1_gram665_run16Rows.map Grid.ofRows
private theorem box17503_1_gram665_run16_eq : (box17503_1_gram665_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a1)) = box17503_1_gram665_run16 := by decide +kernel

private def box17503_1_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram665_run16.bind (run row17503Orientation.signs 7 0xa291a251a94121305120a2103210))).map Grid.toRows)
private def box17503_1_gram665_run24 : Option (Grid 11) := box17503_1_gram665_run24Rows.map Grid.ofRows
private theorem box17503_1_gram665_run24_eq : (box17503_1_gram665_run16.bind (run row17503Orientation.signs 7 0xa291a251a94121305120a2103210)) = box17503_1_gram665_run24 := by decide +kernel

private theorem box17503_1_gram665_run : box17503_1_gram663_right.bind (run row17503Orientation.signs 31 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8a985a0839543a38193814381a0818031) = box17503_1_gram665_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8a985a0839543a38193814381a0818031 box17503_1_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8 box17503_1_gram665_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a1 box17503_1_gram665_run16_eq (box17503_1_gram665_run24_eq)))

def box17503_1_gram665 : Tree 11 := .close 31 0xa291a251a94121305120a210321021a991a89276a98597a491a4954354a192a1a2517251a941215091a851a850a8a985a0839543a38193814381a0818031
private theorem box17503_1_gram665_checked : box17503_1_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram665_run (by decide +kernel)

def box17503_1_gram663 : Tree 11 := .split 16 0x53a874a1a37171a474a17451504375a154a1438175a853a891a851a884a1a381 1 8 (182548527105476) box17503_1_gram664 box17503_1_gram665
private theorem box17503_1_gram663_checked : box17503_1_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram662_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram663_run box17503_1_gram663_left_eq box17503_1_gram663_right_eq box17503_1_gram664_checked box17503_1_gram665_checked

private def box17503_1_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram662_right.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a571a475a174a17451a25175a851a884a1))).map Grid.toRows)
private def box17503_1_gram666_run0 : Option (Grid 11) := box17503_1_gram666_run0Rows.map Grid.ofRows
private theorem box17503_1_gram666_run0_eq : (box17503_1_gram662_right.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a571a475a174a17451a25175a851a884a1)) = box17503_1_gram666_run0 := by decide +kernel

private def box17503_1_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram666_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a5))).map Grid.toRows)
private def box17503_1_gram666_run8 : Option (Grid 11) := box17503_1_gram666_run8Rows.map Grid.ofRows
private theorem box17503_1_gram666_run8_eq : (box17503_1_gram666_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a5)) = box17503_1_gram666_run8 := by decide +kernel

private def box17503_1_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram666_run8.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083))).map Grid.toRows)
private def box17503_1_gram666_run16 : Option (Grid 11) := box17503_1_gram666_run16Rows.map Grid.ofRows
private theorem box17503_1_gram666_run16_eq : (box17503_1_gram666_run8.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083)) = box17503_1_gram666_run16 := by decide +kernel

private def box17503_1_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram666_run16.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a0879276))).map Grid.toRows)
private def box17503_1_gram666_run24 : Option (Grid 11) := box17503_1_gram666_run24Rows.map Grid.ofRows
private theorem box17503_1_gram666_run24_eq : (box17503_1_gram666_run16.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a0879276)) = box17503_1_gram666_run24 := by decide +kernel

private def box17503_1_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram666_run24.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098))).map Grid.toRows)
private def box17503_1_gram666_run32 : Option (Grid 11) := box17503_1_gram666_run32Rows.map Grid.ofRows
private theorem box17503_1_gram666_run32_eq : (box17503_1_gram666_run24.bind (run row17503Orientation.signs 8 0x9276928597a4954354a1725182a021a0a98043104098)) = box17503_1_gram666_run32 := by decide +kernel

private def box17503_1_gram666_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram666_run32.bind (run row17503Orientation.signs 3 0x9276928597a4))).map Grid.toRows)
private def box17503_1_gram666_run40 : Option (Grid 11) := box17503_1_gram666_run40Rows.map Grid.ofRows
private theorem box17503_1_gram666_run40_eq : (box17503_1_gram666_run32.bind (run row17503Orientation.signs 3 0x9276928597a4)) = box17503_1_gram666_run40 := by decide +kernel

private theorem box17503_1_gram666_run : box17503_1_gram662_right.bind (run row17503Orientation.signs 43 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a571a475a174a17451a25175a851a884a1) = box17503_1_gram666_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a571a475a174a17451a25175a851a884a1 box17503_1_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a5 box17503_1_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083 box17503_1_gram666_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a0879276 box17503_1_gram666_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928597a4954354a1725182a021a0a98043104098 box17503_1_gram666_run32_eq (box17503_1_gram666_run40_eq)))))

def box17503_1_gram666 : Tree 11 := .close 43 0x9276928597a4954354a1725182a021a0a98043104098a28590626052904182a050a8a087927640a16571a0717251703175a861947083873153a864a797a487a174a1a37187a571a475a174a17451a25175a851a884a1
private theorem box17503_1_gram666_checked : box17503_1_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram662_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram666_run (by decide +kernel)

def box17503_1_gram662 : Tree 11 := .split 14 0x91839381918393814031918354a19381438151a891a451a49183a081 8 10 (-78446336151048) box17503_1_gram663 box17503_1_gram666
private theorem box17503_1_gram662_checked : box17503_1_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram662_run box17503_1_gram662_left_eq box17503_1_gram662_right_eq box17503_1_gram663_checked box17503_1_gram666_checked

def box17503_1_gram658 : Tree 11 := .split 2 0x84318031 1 10 (104364364575780) box17503_1_gram659 box17503_1_gram662
private theorem box17503_1_gram658_checked : box17503_1_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram654_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram658_run box17503_1_gram658_left_eq box17503_1_gram658_right_eq box17503_1_gram659_checked box17503_1_gram662_checked

def box17503_1_gram654 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram655 box17503_1_gram658
private theorem box17503_1_gram654_checked : box17503_1_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram653_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram654_run box17503_1_gram654_left_eq box17503_1_gram654_right_eq box17503_1_gram655_checked box17503_1_gram658_checked

private theorem box17503_1_gram667_run : box17503_1_gram653_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram653_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram653_right

private def box17503_1_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram653_right 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram667_left : Option (Grid 11) := box17503_1_gram667_leftRows.map Grid.ofRows
private theorem box17503_1_gram667_left_eq : splitChild? row17503Orientation.signs box17503_1_gram653_right 0 0 1 8 (170019590148610) false = box17503_1_gram667_left := by decide +kernel

private def box17503_1_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram653_right 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram667_right : Option (Grid 11) := box17503_1_gram667_rightRows.map Grid.ofRows
private theorem box17503_1_gram667_right_eq : splitChild? row17503Orientation.signs box17503_1_gram653_right 0 0 1 8 (170019590148610) true = box17503_1_gram667_right := by decide +kernel

private def box17503_1_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram667_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a08175a853a887a3a08384a1a38193818031))).map Grid.toRows)
private def box17503_1_gram668_run0 : Option (Grid 11) := box17503_1_gram668_run0Rows.map Grid.ofRows
private theorem box17503_1_gram668_run0_eq : (box17503_1_gram667_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a08175a853a887a3a08384a1a38193818031)) = box17503_1_gram668_run0 := by decide +kernel

private def box17503_1_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram668_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a081))).map Grid.toRows)
private def box17503_1_gram668_run8 : Option (Grid 11) := box17503_1_gram668_run8Rows.map Grid.ofRows
private theorem box17503_1_gram668_run8_eq : (box17503_1_gram668_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a081)) = box17503_1_gram668_run8 := by decide +kernel

private def box17503_1_gram668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram668_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a17451))).map Grid.toRows)
private def box17503_1_gram668_run16 : Option (Grid 11) := box17503_1_gram668_run16Rows.map Grid.ofRows
private theorem box17503_1_gram668_run16_eq : (box17503_1_gram668_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a17451)) = box17503_1_gram668_run16 := by decide +kernel

private def box17503_1_gram668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram668_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_1_gram668_run24 : Option (Grid 11) := box17503_1_gram668_run24Rows.map Grid.ofRows
private theorem box17503_1_gram668_run24_eq : (box17503_1_gram668_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1)) = box17503_1_gram668_run24 := by decide +kernel

private theorem box17503_1_gram668_run : box17503_1_gram667_left.bind (run row17503Orientation.signs 32 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a08175a853a887a3a08384a1a38193818031) = box17503_1_gram668_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a08175a853a887a3a08384a1a38193818031 box17503_1_gram668_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a081 box17503_1_gram668_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a17451 box17503_1_gram668_run16_eq (box17503_1_gram668_run24_eq)))

def box17503_1_gram668 : Tree 11 := .close 32 0xa21021a99276a28572859184a97475a174a1978182a075a85187a08787a1745187a575a154a1a25151a891835183a08175a853a887a3a08384a1a38193818031
private theorem box17503_1_gram668_checked : box17503_1_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram667_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram668_run (by decide +kernel)

private def box17503_1_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram667_right.bind (run row17503Orientation.signs 3 0x51a884318031))).map Grid.toRows)
private def box17503_1_gram669_run0 : Option (Grid 11) := box17503_1_gram669_run0Rows.map Grid.ofRows
private theorem box17503_1_gram669_run0_eq : (box17503_1_gram667_right.bind (run row17503Orientation.signs 3 0x51a884318031)) = box17503_1_gram669_run0 := by decide +kernel

private theorem box17503_1_gram669_run : box17503_1_gram667_right.bind (run row17503Orientation.signs 3 0x51a884318031) = box17503_1_gram669_run0 :=
  box17503_1_gram669_run0_eq

private def box17503_1_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram669_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram669_left : Option (Grid 11) := box17503_1_gram669_leftRows.map Grid.ofRows
private theorem box17503_1_gram669_left_eq : splitChild? row17503Orientation.signs box17503_1_gram669_run0 0 0 1 10 (104364364575780) false = box17503_1_gram669_left := by decide +kernel

private def box17503_1_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram669_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram669_right : Option (Grid 11) := box17503_1_gram669_rightRows.map Grid.ofRows
private theorem box17503_1_gram669_right_eq : splitChild? row17503Orientation.signs box17503_1_gram669_run0 0 0 1 10 (104364364575780) true = box17503_1_gram669_right := by decide +kernel

private def box17503_1_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram669_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a851a8918487a39183a08384a154a1a381))).map Grid.toRows)
private def box17503_1_gram670_run0 : Option (Grid 11) := box17503_1_gram670_run0Rows.map Grid.ofRows
private theorem box17503_1_gram670_run0_eq : (box17503_1_gram669_left.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a851a8918487a39183a08384a154a1a381)) = box17503_1_gram670_run0 := by decide +kernel

private def box17503_1_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a8))).map Grid.toRows)
private def box17503_1_gram670_run8 : Option (Grid 11) := box17503_1_gram670_run8Rows.map Grid.ofRows
private theorem box17503_1_gram670_run8_eq : (box17503_1_gram670_run0.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a8)) = box17503_1_gram670_run8 := by decide +kernel

private def box17503_1_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4))).map Grid.toRows)
private def box17503_1_gram670_run16 : Option (Grid 11) := box17503_1_gram670_run16Rows.map Grid.ofRows
private theorem box17503_1_gram670_run16_eq : (box17503_1_gram670_run8.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4)) = box17503_1_gram670_run16 := by decide +kernel

private def box17503_1_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a1))).map Grid.toRows)
private def box17503_1_gram670_run24 : Option (Grid 11) := box17503_1_gram670_run24Rows.map Grid.ofRows
private theorem box17503_1_gram670_run24_eq : (box17503_1_gram670_run16.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a1)) = box17503_1_gram670_run24 := by decide +kernel

private def box17503_1_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run24.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a0))).map Grid.toRows)
private def box17503_1_gram670_run32 : Option (Grid 11) := box17503_1_gram670_run32Rows.map Grid.ofRows
private theorem box17503_1_gram670_run32_eq : (box17503_1_gram670_run24.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a0)) = box17503_1_gram670_run32 := by decide +kernel

private def box17503_1_gram670_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run32.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a0))).map Grid.toRows)
private def box17503_1_gram670_run40 : Option (Grid 11) := box17503_1_gram670_run40Rows.map Grid.ofRows
private theorem box17503_1_gram670_run40_eq : (box17503_1_gram670_run32.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a0)) = box17503_1_gram670_run40 := by decide +kernel

private def box17503_1_gram670_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run40.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285))).map Grid.toRows)
private def box17503_1_gram670_run48 : Option (Grid 11) := box17503_1_gram670_run48Rows.map Grid.ofRows
private theorem box17503_1_gram670_run48_eq : (box17503_1_gram670_run40.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285)) = box17503_1_gram670_run48 := by decide +kernel

private def box17503_1_gram670_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run48.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a92121305120))).map Grid.toRows)
private def box17503_1_gram670_run56 : Option (Grid 11) := box17503_1_gram670_run56Rows.map Grid.ofRows
private theorem box17503_1_gram670_run56_eq : (box17503_1_gram670_run48.bind (run row17503Orientation.signs 8 0x943292a142a19381a2514251a92121305120)) = box17503_1_gram670_run56 := by decide +kernel

private def box17503_1_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram670_run56.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_1_gram670_run64 : Option (Grid 11) := box17503_1_gram670_run64Rows.map Grid.ofRows
private theorem box17503_1_gram670_run64_eq : (box17503_1_gram670_run56.bind (run row17503Orientation.signs 1 0x9432)) = box17503_1_gram670_run64 := by decide +kernel

private theorem box17503_1_gram670_run : box17503_1_gram669_left.bind (run row17503Orientation.signs 65 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a851a8918487a39183a08384a154a1a381) = box17503_1_gram670_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a851a8918487a39183a08384a154a1a381 box17503_1_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a8 box17503_1_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4 box17503_1_gram670_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a1 box17503_1_gram670_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a0 box17503_1_gram670_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a0 box17503_1_gram670_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285 box17503_1_gram670_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x943292a142a19381a2514251a92121305120 box17503_1_gram670_run56_eq (box17503_1_gram670_run64_eq))))))))

def box17503_1_gram670 : Tree 11 := .close 65 0x943292a142a19381a2514251a921213051204310a210321021a9409842969276a285728591a29062605292a1657182a021a051879276a28572856194a974904182a075a850a864a7a08797a4918387a174a140a19381a071703170a8a08787a571a4918375a174a19381a0817451a25175a851a8918487a39183a08384a154a1a381
private theorem box17503_1_gram670_checked : box17503_1_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram669_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram670_run (by decide +kernel)

private def box17503_1_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram669_right.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1745187a575a151a891a451a484a154a1))).map Grid.toRows)
private def box17503_1_gram671_run0 : Option (Grid 11) := box17503_1_gram671_run0Rows.map Grid.ofRows
private theorem box17503_1_gram671_run0_eq : (box17503_1_gram669_right.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1745187a575a151a891a451a484a154a1)) = box17503_1_gram671_run0 := by decide +kernel

private def box17503_1_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run0.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1))).map Grid.toRows)
private def box17503_1_gram671_run8 : Option (Grid 11) := box17503_1_gram671_run8Rows.map Grid.ofRows
private theorem box17503_1_gram671_run8_eq : (box17503_1_gram671_run0.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1)) = box17503_1_gram671_run8 := by decide +kernel

private def box17503_1_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run8.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a4))).map Grid.toRows)
private def box17503_1_gram671_run16 : Option (Grid 11) := box17503_1_gram671_run16Rows.map Grid.ofRows
private theorem box17503_1_gram671_run16_eq : (box17503_1_gram671_run8.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a4)) = box17503_1_gram671_run16 := by decide +kernel

private def box17503_1_gram671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run16.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a2859183))).map Grid.toRows)
private def box17503_1_gram671_run24 : Option (Grid 11) := box17503_1_gram671_run24Rows.map Grid.ofRows
private theorem box17503_1_gram671_run24_eq : (box17503_1_gram671_run16.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a2859183)) = box17503_1_gram671_run24 := by decide +kernel

private def box17503_1_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run24.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a285))).map Grid.toRows)
private def box17503_1_gram671_run32 : Option (Grid 11) := box17503_1_gram671_run32Rows.map Grid.ofRows
private theorem box17503_1_gram671_run32_eq : (box17503_1_gram671_run24.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a285)) = box17503_1_gram671_run32 := by decide +kernel

private def box17503_1_gram671_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run32.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276))).map Grid.toRows)
private def box17503_1_gram671_run40 : Option (Grid 11) := box17503_1_gram671_run40Rows.map Grid.ofRows
private theorem box17503_1_gram671_run40_eq : (box17503_1_gram671_run32.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276)) = box17503_1_gram671_run40 := by decide +kernel

private def box17503_1_gram671_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run40.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276))).map Grid.toRows)
private def box17503_1_gram671_run48 : Option (Grid 11) := box17503_1_gram671_run48Rows.map Grid.ofRows
private theorem box17503_1_gram671_run48_eq : (box17503_1_gram671_run40.bind (run row17503Orientation.signs 8 0x21a77296a2858294219491a292a142a19781a94121a042969276)) = box17503_1_gram671_run48 := by decide +kernel

private def box17503_1_gram671_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram671_run48.bind (run row17503Orientation.signs 5 0x21a77296a28582942194))).map Grid.toRows)
private def box17503_1_gram671_run56 : Option (Grid 11) := box17503_1_gram671_run56Rows.map Grid.ofRows
private theorem box17503_1_gram671_run56_eq : (box17503_1_gram671_run48.bind (run row17503Orientation.signs 5 0x21a77296a28582942194)) = box17503_1_gram671_run56 := by decide +kernel

private theorem box17503_1_gram671_run : box17503_1_gram669_right.bind (run row17503Orientation.signs 61 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1745187a575a151a891a451a484a154a1) = box17503_1_gram671_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1745187a575a151a891a451a484a154a1 box17503_1_gram671_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1 box17503_1_gram671_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a4 box17503_1_gram671_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a2859183 box17503_1_gram671_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a285 box17503_1_gram671_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276 box17503_1_gram671_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a2858294219491a292a142a19781a94121a042969276 box17503_1_gram671_run48_eq (box17503_1_gram671_run56_eq)))))))

def box17503_1_gram671 : Tree 11 := .close 61 0x21a77296a2858294219491a292a142a19781a94121a042969276a285728591a292a1a94182a021a09276a28572859183938182a0a28582a0a28582a0a28591839381425182a0a285918382a0a28554a1827075a864a7a08797a475a174a172518731703171a4708387a1745187a575a151a891a451a484a154a1
private theorem box17503_1_gram671_checked : box17503_1_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram669_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram671_run (by decide +kernel)

def box17503_1_gram669 : Tree 11 := .split 3 0x51a884318031 1 10 (104364364575780) box17503_1_gram670 box17503_1_gram671
private theorem box17503_1_gram669_checked : box17503_1_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram667_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram669_run box17503_1_gram669_left_eq box17503_1_gram669_right_eq box17503_1_gram670_checked box17503_1_gram671_checked

def box17503_1_gram667 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram668 box17503_1_gram669
private theorem box17503_1_gram667_checked : box17503_1_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram653_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram667_run box17503_1_gram667_left_eq box17503_1_gram667_right_eq box17503_1_gram668_checked box17503_1_gram669_checked

def box17503_1_gram653 : Tree 11 := .split 1 0xa371 8 10 (-65487321938682) box17503_1_gram654 box17503_1_gram667
theorem box17503_1_gram653_checked : box17503_1_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram652_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram653_run box17503_1_gram653_left_eq box17503_1_gram653_right_eq box17503_1_gram654_checked box17503_1_gram667_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
