module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram270_run : box36647_4_gram208_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram208_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram208_right

private def box36647_4_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram208_right 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram270_left : Option (Grid 11) := box36647_4_gram270_leftRows.map Grid.ofRows
private theorem box36647_4_gram270_left_eq : splitChild? row36647Orientation.signs box36647_4_gram208_right 0 0 5 6 (145103347932143) false = box36647_4_gram270_left := by decide +kernel

private def box36647_4_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram208_right 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram270_right : Option (Grid 11) := box36647_4_gram270_rightRows.map Grid.ofRows
private theorem box36647_4_gram270_right_eq : splitChild? row36647Orientation.signs box36647_4_gram208_right 0 0 5 6 (145103347932143) true = box36647_4_gram270_right := by decide +kernel

private def box36647_4_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram270_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_4_gram271_run0 : Option (Grid 11) := box36647_4_gram271_run0Rows.map Grid.ofRows
private theorem box36647_4_gram271_run0_eq : (box36647_4_gram270_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_4_gram271_run0 := by decide +kernel

private theorem box36647_4_gram271_run : box36647_4_gram270_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_4_gram271_run0 :=
  box36647_4_gram271_run0_eq

private def box36647_4_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram271_run0 0 0 4 5 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram271_left : Option (Grid 11) := box36647_4_gram271_leftRows.map Grid.ofRows
private theorem box36647_4_gram271_left_eq : splitChild? row36647Orientation.signs box36647_4_gram271_run0 0 0 4 5 (68207780939866) false = box36647_4_gram271_left := by decide +kernel

private def box36647_4_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram271_run0 0 0 4 5 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram271_right : Option (Grid 11) := box36647_4_gram271_rightRows.map Grid.ofRows
private theorem box36647_4_gram271_right_eq : splitChild? row36647Orientation.signs box36647_4_gram271_run0 0 0 4 5 (68207780939866) true = box36647_4_gram271_right := by decide +kernel

private def box36647_4_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram271_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram272_run0 : Option (Grid 11) := box36647_4_gram272_run0Rows.map Grid.ofRows
private theorem box36647_4_gram272_run0_eq : (box36647_4_gram271_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram272_run0 := by decide +kernel

private theorem box36647_4_gram272_run : box36647_4_gram271_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram272_run0 :=
  box36647_4_gram272_run0_eq

private def box36647_4_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram272_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram272_left : Option (Grid 11) := box36647_4_gram272_leftRows.map Grid.ofRows
private theorem box36647_4_gram272_left_eq : splitChild? row36647Orientation.signs box36647_4_gram272_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram272_left := by decide +kernel

private def box36647_4_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram272_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram272_right : Option (Grid 11) := box36647_4_gram272_rightRows.map Grid.ofRows
private theorem box36647_4_gram272_right_eq : splitChild? row36647Orientation.signs box36647_4_gram272_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram272_right := by decide +kernel

private def box36647_4_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram272_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_4_gram273_run0 : Option (Grid 11) := box36647_4_gram273_run0Rows.map Grid.ofRows
private theorem box36647_4_gram273_run0_eq : (box36647_4_gram272_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_4_gram273_run0 := by decide +kernel

private theorem box36647_4_gram273_run : box36647_4_gram272_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_4_gram273_run0 :=
  box36647_4_gram273_run0_eq

def box36647_4_gram273 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_4_gram273_checked : box36647_4_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram272_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram273_run (by decide +kernel)

private def box36647_4_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram272_right.bind (run row36647Orientation.signs 5 0x425121a5a26542656542))).map Grid.toRows)
private def box36647_4_gram274_run0 : Option (Grid 11) := box36647_4_gram274_run0Rows.map Grid.ofRows
private theorem box36647_4_gram274_run0_eq : (box36647_4_gram272_right.bind (run row36647Orientation.signs 5 0x425121a5a26542656542)) = box36647_4_gram274_run0 := by decide +kernel

private theorem box36647_4_gram274_run : box36647_4_gram272_right.bind (run row36647Orientation.signs 5 0x425121a5a26542656542) = box36647_4_gram274_run0 :=
  box36647_4_gram274_run0_eq

def box36647_4_gram274 : Tree 11 := .close 5 0x425121a5a26542656542
private theorem box36647_4_gram274_checked : box36647_4_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram272_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram274_run (by decide +kernel)

def box36647_4_gram272 : Tree 11 := .split 1 0x4251 4 6 (-119471492268052) box36647_4_gram273 box36647_4_gram274
private theorem box36647_4_gram272_checked : box36647_4_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram271_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram272_run box36647_4_gram272_left_eq box36647_4_gram272_right_eq box36647_4_gram273_checked box36647_4_gram274_checked

private def box36647_4_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram271_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram275_run0 : Option (Grid 11) := box36647_4_gram275_run0Rows.map Grid.ofRows
private theorem box36647_4_gram275_run0_eq : (box36647_4_gram271_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram275_run0 := by decide +kernel

private theorem box36647_4_gram275_run : box36647_4_gram271_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram275_run0 :=
  box36647_4_gram275_run0_eq

private def box36647_4_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram275_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram275_left : Option (Grid 11) := box36647_4_gram275_leftRows.map Grid.ofRows
private theorem box36647_4_gram275_left_eq : splitChild? row36647Orientation.signs box36647_4_gram275_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram275_left := by decide +kernel

private def box36647_4_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram275_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram275_right : Option (Grid 11) := box36647_4_gram275_rightRows.map Grid.ofRows
private theorem box36647_4_gram275_right_eq : splitChild? row36647Orientation.signs box36647_4_gram275_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram275_right := by decide +kernel

private def box36647_4_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram275_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_4_gram276_run0 : Option (Grid 11) := box36647_4_gram276_run0Rows.map Grid.ofRows
private theorem box36647_4_gram276_run0_eq : (box36647_4_gram275_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_4_gram276_run0 := by decide +kernel

private theorem box36647_4_gram276_run : box36647_4_gram275_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_4_gram276_run0 :=
  box36647_4_gram276_run0_eq

private def box36647_4_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram276_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram276_left : Option (Grid 11) := box36647_4_gram276_leftRows.map Grid.ofRows
private theorem box36647_4_gram276_left_eq : splitChild? row36647Orientation.signs box36647_4_gram276_run0 0 0 5 6 (119471492268051) false = box36647_4_gram276_left := by decide +kernel

private def box36647_4_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram276_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram276_right : Option (Grid 11) := box36647_4_gram276_rightRows.map Grid.ofRows
private theorem box36647_4_gram276_right_eq : splitChild? row36647Orientation.signs box36647_4_gram276_run0 0 0 5 6 (119471492268051) true = box36647_4_gram276_right := by decide +kernel

private def box36647_4_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram276_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265))).map Grid.toRows)
private def box36647_4_gram277_run0 : Option (Grid 11) := box36647_4_gram277_run0Rows.map Grid.ofRows
private theorem box36647_4_gram277_run0_eq : (box36647_4_gram276_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265)) = box36647_4_gram277_run0 := by decide +kernel

private theorem box36647_4_gram277_run : box36647_4_gram276_left.bind (run row36647Orientation.signs 4 0x425121a6a2654265) = box36647_4_gram277_run0 :=
  box36647_4_gram277_run0_eq

def box36647_4_gram277 : Tree 11 := .close 4 0x425121a6a2654265
private theorem box36647_4_gram277_checked : box36647_4_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram276_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram277_run (by decide +kernel)

private def box36647_4_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram276_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265))).map Grid.toRows)
private def box36647_4_gram278_run0 : Option (Grid 11) := box36647_4_gram278_run0Rows.map Grid.ofRows
private theorem box36647_4_gram278_run0_eq : (box36647_4_gram276_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265)) = box36647_4_gram278_run0 := by decide +kernel

private theorem box36647_4_gram278_run : box36647_4_gram276_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265) = box36647_4_gram278_run0 :=
  box36647_4_gram278_run0_eq

def box36647_4_gram278 : Tree 11 := .close 6 0x6542425142a621a5a465a265
private theorem box36647_4_gram278_checked : box36647_4_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram276_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram278_run (by decide +kernel)

def box36647_4_gram276 : Tree 11 := .split 4 0x6194915442a69564 5 6 (119471492268051) box36647_4_gram277 box36647_4_gram278
private theorem box36647_4_gram276_checked : box36647_4_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram275_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram276_run box36647_4_gram276_left_eq box36647_4_gram276_right_eq box36647_4_gram277_checked box36647_4_gram278_checked

private def box36647_4_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram275_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465))).map Grid.toRows)
private def box36647_4_gram279_run0 : Option (Grid 11) := box36647_4_gram279_run0Rows.map Grid.ofRows
private theorem box36647_4_gram279_run0_eq : (box36647_4_gram275_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465)) = box36647_4_gram279_run0 := by decide +kernel

private theorem box36647_4_gram279_run : box36647_4_gram275_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465) = box36647_4_gram279_run0 :=
  box36647_4_gram279_run0_eq

def box36647_4_gram279 : Tree 11 := .close 4 0x6452654242a6a465
private theorem box36647_4_gram279_checked : box36647_4_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram275_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram279_run (by decide +kernel)

def box36647_4_gram275 : Tree 11 := .split 1 0x4251 4 6 (-119471492268052) box36647_4_gram276 box36647_4_gram279
private theorem box36647_4_gram275_checked : box36647_4_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram271_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram275_run box36647_4_gram275_left_eq box36647_4_gram275_right_eq box36647_4_gram276_checked box36647_4_gram279_checked

def box36647_4_gram271 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (68207780939866) box36647_4_gram272 box36647_4_gram275
private theorem box36647_4_gram271_checked : box36647_4_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram270_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram271_run box36647_4_gram271_left_eq box36647_4_gram271_right_eq box36647_4_gram272_checked box36647_4_gram275_checked

private def box36647_4_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram270_right.bind (run row36647Orientation.signs 8 0x2150506260525062605250624296a2657652))).map Grid.toRows)
private def box36647_4_gram280_run0 : Option (Grid 11) := box36647_4_gram280_run0Rows.map Grid.ofRows
private theorem box36647_4_gram280_run0_eq : (box36647_4_gram270_right.bind (run row36647Orientation.signs 8 0x2150506260525062605250624296a2657652)) = box36647_4_gram280_run0 := by decide +kernel

private def box36647_4_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram280_run0.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_4_gram280_run8 : Option (Grid 11) := box36647_4_gram280_run8Rows.map Grid.ofRows
private theorem box36647_4_gram280_run8_eq : (box36647_4_gram280_run0.bind (run row36647Orientation.signs 1 0x2150)) = box36647_4_gram280_run8 := by decide +kernel

private theorem box36647_4_gram280_run : box36647_4_gram270_right.bind (run row36647Orientation.signs 9 0x2150506260525062605250624296a2657652) = box36647_4_gram280_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2150506260525062605250624296a2657652 box36647_4_gram280_run0_eq (box36647_4_gram280_run8_eq)

private def box36647_4_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram280_run8 0 0 4 5 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram280_left : Option (Grid 11) := box36647_4_gram280_leftRows.map Grid.ofRows
private theorem box36647_4_gram280_left_eq : splitChild? row36647Orientation.signs box36647_4_gram280_run8 0 0 4 5 (68207780939866) false = box36647_4_gram280_left := by decide +kernel

private def box36647_4_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram280_run8 0 0 4 5 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram280_right : Option (Grid 11) := box36647_4_gram280_rightRows.map Grid.ofRows
private theorem box36647_4_gram280_right_eq : splitChild? row36647Orientation.signs box36647_4_gram280_run8 0 0 4 5 (68207780939866) true = box36647_4_gram280_right := by decide +kernel

private def box36647_4_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram280_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram281_run0 : Option (Grid 11) := box36647_4_gram281_run0Rows.map Grid.ofRows
private theorem box36647_4_gram281_run0_eq : (box36647_4_gram280_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram281_run0 := by decide +kernel

private theorem box36647_4_gram281_run : box36647_4_gram280_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram281_run0 :=
  box36647_4_gram281_run0_eq

private def box36647_4_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram281_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram281_left : Option (Grid 11) := box36647_4_gram281_leftRows.map Grid.ofRows
private theorem box36647_4_gram281_left_eq : splitChild? row36647Orientation.signs box36647_4_gram281_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram281_left := by decide +kernel

private def box36647_4_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram281_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram281_right : Option (Grid 11) := box36647_4_gram281_rightRows.map Grid.ofRows
private theorem box36647_4_gram281_right_eq : splitChild? row36647Orientation.signs box36647_4_gram281_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram281_right := by decide +kernel

private def box36647_4_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram281_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_4_gram282_run0 : Option (Grid 11) := box36647_4_gram282_run0Rows.map Grid.ofRows
private theorem box36647_4_gram282_run0_eq : (box36647_4_gram281_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_4_gram282_run0 := by decide +kernel

private theorem box36647_4_gram282_run : box36647_4_gram281_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_4_gram282_run0 :=
  box36647_4_gram282_run0_eq

private def box36647_4_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram282_run0 0 0 5 6 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram282_left : Option (Grid 11) := box36647_4_gram282_leftRows.map Grid.ofRows
private theorem box36647_4_gram282_left_eq : splitChild? row36647Orientation.signs box36647_4_gram282_run0 0 0 5 6 (170735203596235) false = box36647_4_gram282_left := by decide +kernel

private def box36647_4_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram282_run0 0 0 5 6 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram282_right : Option (Grid 11) := box36647_4_gram282_rightRows.map Grid.ofRows
private theorem box36647_4_gram282_right_eq : splitChild? row36647Orientation.signs box36647_4_gram282_run0 0 0 5 6 (170735203596235) true = box36647_4_gram282_right := by decide +kernel

private def box36647_4_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram282_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265))).map Grid.toRows)
private def box36647_4_gram283_run0 : Option (Grid 11) := box36647_4_gram283_run0Rows.map Grid.ofRows
private theorem box36647_4_gram283_run0_eq : (box36647_4_gram282_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265)) = box36647_4_gram283_run0 := by decide +kernel

private theorem box36647_4_gram283_run : box36647_4_gram282_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265) = box36647_4_gram283_run0 :=
  box36647_4_gram283_run0_eq

def box36647_4_gram283 : Tree 11 := .close 8 0x625454626542425142a621a5a465a265
private theorem box36647_4_gram283_checked : box36647_4_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram282_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram283_run (by decide +kernel)

private def box36647_4_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram282_right.bind (run row36647Orientation.signs 8 0x926464524296925492a142514297927621a5a265956474627652))).map Grid.toRows)
private def box36647_4_gram284_run0 : Option (Grid 11) := box36647_4_gram284_run0Rows.map Grid.ofRows
private theorem box36647_4_gram284_run0_eq : (box36647_4_gram282_right.bind (run row36647Orientation.signs 8 0x926464524296925492a142514297927621a5a265956474627652)) = box36647_4_gram284_run0 := by decide +kernel

private def box36647_4_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram284_run0.bind (run row36647Orientation.signs 5 0x926464524296925492a1))).map Grid.toRows)
private def box36647_4_gram284_run8 : Option (Grid 11) := box36647_4_gram284_run8Rows.map Grid.ofRows
private theorem box36647_4_gram284_run8_eq : (box36647_4_gram284_run0.bind (run row36647Orientation.signs 5 0x926464524296925492a1)) = box36647_4_gram284_run8 := by decide +kernel

private theorem box36647_4_gram284_run : box36647_4_gram282_right.bind (run row36647Orientation.signs 13 0x926464524296925492a142514297927621a5a265956474627652) = box36647_4_gram284_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x926464524296925492a142514297927621a5a265956474627652 box36647_4_gram284_run0_eq (box36647_4_gram284_run8_eq)

def box36647_4_gram284 : Tree 11 := .close 13 0x926464524296925492a142514297927621a5a265956474627652
private theorem box36647_4_gram284_checked : box36647_4_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram282_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram284_run (by decide +kernel)

def box36647_4_gram282 : Tree 11 := .split 3 0x9154a9649564 5 6 (170735203596235) box36647_4_gram283 box36647_4_gram284
private theorem box36647_4_gram282_checked : box36647_4_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram281_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram282_run box36647_4_gram282_left_eq box36647_4_gram282_right_eq box36647_4_gram283_checked box36647_4_gram284_checked

private def box36647_4_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram281_right.bind (run row36647Orientation.signs 8 0x427642757264746276424297927676947462))).map Grid.toRows)
private def box36647_4_gram285_run0 : Option (Grid 11) := box36647_4_gram285_run0Rows.map Grid.ofRows
private theorem box36647_4_gram285_run0_eq : (box36647_4_gram281_right.bind (run row36647Orientation.signs 8 0x427642757264746276424297927676947462)) = box36647_4_gram285_run0 := by decide +kernel

private def box36647_4_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram285_run0.bind (run row36647Orientation.signs 1 0x4276))).map Grid.toRows)
private def box36647_4_gram285_run8 : Option (Grid 11) := box36647_4_gram285_run8Rows.map Grid.ofRows
private theorem box36647_4_gram285_run8_eq : (box36647_4_gram285_run0.bind (run row36647Orientation.signs 1 0x4276)) = box36647_4_gram285_run8 := by decide +kernel

private theorem box36647_4_gram285_run : box36647_4_gram281_right.bind (run row36647Orientation.signs 9 0x427642757264746276424297927676947462) = box36647_4_gram285_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x427642757264746276424297927676947462 box36647_4_gram285_run0_eq (box36647_4_gram285_run8_eq)

def box36647_4_gram285 : Tree 11 := .close 9 0x427642757264746276424297927676947462
private theorem box36647_4_gram285_checked : box36647_4_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram281_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram285_run (by decide +kernel)

def box36647_4_gram281 : Tree 11 := .split 1 0x4251 4 6 (-119471492268052) box36647_4_gram282 box36647_4_gram285
private theorem box36647_4_gram281_checked : box36647_4_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram280_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram281_run box36647_4_gram281_left_eq box36647_4_gram281_right_eq box36647_4_gram282_checked box36647_4_gram285_checked

private def box36647_4_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram280_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_4_gram286_run0 : Option (Grid 11) := box36647_4_gram286_run0Rows.map Grid.ofRows
private theorem box36647_4_gram286_run0_eq : (box36647_4_gram280_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_4_gram286_run0 := by decide +kernel

private theorem box36647_4_gram286_run : box36647_4_gram280_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_4_gram286_run0 :=
  box36647_4_gram286_run0_eq

private def box36647_4_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram286_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram286_left : Option (Grid 11) := box36647_4_gram286_leftRows.map Grid.ofRows
private theorem box36647_4_gram286_left_eq : splitChild? row36647Orientation.signs box36647_4_gram286_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram286_left := by decide +kernel

private def box36647_4_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram286_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram286_right : Option (Grid 11) := box36647_4_gram286_rightRows.map Grid.ofRows
private theorem box36647_4_gram286_right_eq : splitChild? row36647Orientation.signs box36647_4_gram286_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram286_right := by decide +kernel

private def box36647_4_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram286_left.bind (run row36647Orientation.signs 8 0x42969264925495626542425121a942969276a9649254a45242969254429692a19154a9649564))).map Grid.toRows)
private def box36647_4_gram287_run0 : Option (Grid 11) := box36647_4_gram287_run0Rows.map Grid.ofRows
private theorem box36647_4_gram287_run0_eq : (box36647_4_gram286_left.bind (run row36647Orientation.signs 8 0x42969264925495626542425121a942969276a9649254a45242969254429692a19154a9649564)) = box36647_4_gram287_run0 := by decide +kernel

private def box36647_4_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram287_run0.bind (run row36647Orientation.signs 8 0x42969264925495626542425121a942969276a9649254))).map Grid.toRows)
private def box36647_4_gram287_run8 : Option (Grid 11) := box36647_4_gram287_run8Rows.map Grid.ofRows
private theorem box36647_4_gram287_run8_eq : (box36647_4_gram287_run0.bind (run row36647Orientation.signs 8 0x42969264925495626542425121a942969276a9649254)) = box36647_4_gram287_run8 := by decide +kernel

private def box36647_4_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram287_run8.bind (run row36647Orientation.signs 3 0x429692649254))).map Grid.toRows)
private def box36647_4_gram287_run16 : Option (Grid 11) := box36647_4_gram287_run16Rows.map Grid.ofRows
private theorem box36647_4_gram287_run16_eq : (box36647_4_gram287_run8.bind (run row36647Orientation.signs 3 0x429692649254)) = box36647_4_gram287_run16 := by decide +kernel

private theorem box36647_4_gram287_run : box36647_4_gram286_left.bind (run row36647Orientation.signs 19 0x42969264925495626542425121a942969276a9649254a45242969254429692a19154a9649564) = box36647_4_gram287_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x42969264925495626542425121a942969276a9649254a45242969254429692a19154a9649564 box36647_4_gram287_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x42969264925495626542425121a942969276a9649254 box36647_4_gram287_run8_eq (box36647_4_gram287_run16_eq))

def box36647_4_gram287 : Tree 11 := .close 19 0x42969264925495626542425121a942969276a9649254a45242969254429692a19154a9649564
private theorem box36647_4_gram287_checked : box36647_4_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram286_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram287_run (by decide +kernel)

private def box36647_4_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram286_right.bind (run row36647Orientation.signs 8 0x429692747264746276424297927676947462))).map Grid.toRows)
private def box36647_4_gram288_run0 : Option (Grid 11) := box36647_4_gram288_run0Rows.map Grid.ofRows
private theorem box36647_4_gram288_run0_eq : (box36647_4_gram286_right.bind (run row36647Orientation.signs 8 0x429692747264746276424297927676947462)) = box36647_4_gram288_run0 := by decide +kernel

private def box36647_4_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram288_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_4_gram288_run8 : Option (Grid 11) := box36647_4_gram288_run8Rows.map Grid.ofRows
private theorem box36647_4_gram288_run8_eq : (box36647_4_gram288_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_4_gram288_run8 := by decide +kernel

private theorem box36647_4_gram288_run : box36647_4_gram286_right.bind (run row36647Orientation.signs 9 0x429692747264746276424297927676947462) = box36647_4_gram288_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x429692747264746276424297927676947462 box36647_4_gram288_run0_eq (box36647_4_gram288_run8_eq)

def box36647_4_gram288 : Tree 11 := .close 9 0x429692747264746276424297927676947462
private theorem box36647_4_gram288_checked : box36647_4_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram286_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram288_run (by decide +kernel)

def box36647_4_gram286 : Tree 11 := .split 1 0x4251 4 6 (-119471492268052) box36647_4_gram287 box36647_4_gram288
private theorem box36647_4_gram286_checked : box36647_4_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram280_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram286_run box36647_4_gram286_left_eq box36647_4_gram286_right_eq box36647_4_gram287_checked box36647_4_gram288_checked

def box36647_4_gram280 : Tree 11 := .split 9 0x2150506260525062605250624296a2657652 4 5 (68207780939866) box36647_4_gram281 box36647_4_gram286
private theorem box36647_4_gram280_checked : box36647_4_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram280_run box36647_4_gram280_left_eq box36647_4_gram280_right_eq box36647_4_gram281_checked box36647_4_gram286_checked

def box36647_4_gram270 : Tree 11 := .split 0 0x0 5 6 (145103347932143) box36647_4_gram271 box36647_4_gram280
theorem box36647_4_gram270_checked : box36647_4_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram208_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram270_run box36647_4_gram270_left_eq box36647_4_gram270_right_eq box36647_4_gram271_checked box36647_4_gram280_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
