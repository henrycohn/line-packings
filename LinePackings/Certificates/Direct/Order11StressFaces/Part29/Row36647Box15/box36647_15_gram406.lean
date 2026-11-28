module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram324_right.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_15_gram406_run0 : Option (Grid 11) := box36647_15_gram406_run0Rows.map Grid.ofRows
private theorem box36647_15_gram406_run0_eq : (box36647_15_gram324_right.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_15_gram406_run0 := by decide +kernel

private theorem box36647_15_gram406_run : box36647_15_gram324_right.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_15_gram406_run0 :=
  box36647_15_gram406_run0_eq

private def box36647_15_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram406_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram406_left : Option (Grid 11) := box36647_15_gram406_leftRows.map Grid.ofRows
private theorem box36647_15_gram406_left_eq : splitChild? row36647Orientation.signs box36647_15_gram406_run0 0 0 5 6 (78309170554478) false = box36647_15_gram406_left := by decide +kernel

private def box36647_15_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram406_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram406_right : Option (Grid 11) := box36647_15_gram406_rightRows.map Grid.ofRows
private theorem box36647_15_gram406_right_eq : splitChild? row36647Orientation.signs box36647_15_gram406_run0 0 0 5 6 (78309170554478) true = box36647_15_gram406_right := by decide +kernel

private def box36647_15_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram406_left.bind (run row36647Orientation.signs 8 0x425142655461425121656154615221a661949154615221a6a26595646152))).map Grid.toRows)
private def box36647_15_gram407_run0 : Option (Grid 11) := box36647_15_gram407_run0Rows.map Grid.ofRows
private theorem box36647_15_gram407_run0_eq : (box36647_15_gram406_left.bind (run row36647Orientation.signs 8 0x425142655461425121656154615221a661949154615221a6a26595646152)) = box36647_15_gram407_run0 := by decide +kernel

private def box36647_15_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram407_run0.bind (run row36647Orientation.signs 7 0x4251426554614251216561546152))).map Grid.toRows)
private def box36647_15_gram407_run8 : Option (Grid 11) := box36647_15_gram407_run8Rows.map Grid.ofRows
private theorem box36647_15_gram407_run8_eq : (box36647_15_gram407_run0.bind (run row36647Orientation.signs 7 0x4251426554614251216561546152)) = box36647_15_gram407_run8 := by decide +kernel

private theorem box36647_15_gram407_run : box36647_15_gram406_left.bind (run row36647Orientation.signs 15 0x425142655461425121656154615221a661949154615221a6a26595646152) = box36647_15_gram407_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x425142655461425121656154615221a661949154615221a6a26595646152 box36647_15_gram407_run0_eq (box36647_15_gram407_run8_eq)

private def box36647_15_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram407_run8 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram407_left : Option (Grid 11) := box36647_15_gram407_leftRows.map Grid.ofRows
private theorem box36647_15_gram407_left_eq : splitChild? row36647Orientation.signs box36647_15_gram407_run8 0 0 4 6 (-164259653656738) false = box36647_15_gram407_left := by decide +kernel

private def box36647_15_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram407_run8 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram407_right : Option (Grid 11) := box36647_15_gram407_rightRows.map Grid.ofRows
private theorem box36647_15_gram407_right_eq : splitChild? row36647Orientation.signs box36647_15_gram407_run8 0 0 4 6 (-164259653656738) true = box36647_15_gram407_right := by decide +kernel

private def box36647_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram407_left.bind (run row36647Orientation.signs 7 0x5462425154624251546265425461))).map Grid.toRows)
private def box36647_15_gram408_run0 : Option (Grid 11) := box36647_15_gram408_run0Rows.map Grid.ofRows
private theorem box36647_15_gram408_run0_eq : (box36647_15_gram407_left.bind (run row36647Orientation.signs 7 0x5462425154624251546265425461)) = box36647_15_gram408_run0 := by decide +kernel

private theorem box36647_15_gram408_run : box36647_15_gram407_left.bind (run row36647Orientation.signs 7 0x5462425154624251546265425461) = box36647_15_gram408_run0 :=
  box36647_15_gram408_run0_eq

def box36647_15_gram408 : Tree 11 := .close 7 0x5462425154624251546265425461
private theorem box36647_15_gram408_checked : box36647_15_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram407_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram408_run (by decide +kernel)

private def box36647_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram407_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_15_gram409_run0 : Option (Grid 11) := box36647_15_gram409_run0Rows.map Grid.ofRows
private theorem box36647_15_gram409_run0_eq : (box36647_15_gram407_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_15_gram409_run0 := by decide +kernel

private theorem box36647_15_gram409_run : box36647_15_gram407_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_15_gram409_run0 :=
  box36647_15_gram409_run0_eq

def box36647_15_gram409 : Tree 11 := .close 1 0x6541
private theorem box36647_15_gram409_checked : box36647_15_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram407_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram409_run (by decide +kernel)

def box36647_15_gram407 : Tree 11 := .split 15 0x425142655461425121656154615221a661949154615221a6a26595646152 4 6 (-164259653656738) box36647_15_gram408 box36647_15_gram409
private theorem box36647_15_gram407_checked : box36647_15_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram406_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram407_run box36647_15_gram407_left_eq box36647_15_gram407_right_eq box36647_15_gram408_checked box36647_15_gram409_checked

private def box36647_15_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram406_right.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a4652154a452425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_15_gram410_run0 : Option (Grid 11) := box36647_15_gram410_run0Rows.map Grid.ofRows
private theorem box36647_15_gram410_run0_eq : (box36647_15_gram406_right.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a4652154a452425121a6426561949154615242a6a2659564)) = box36647_15_gram410_run0 := by decide +kernel

private def box36647_15_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram410_run0.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a4652154a4524251))).map Grid.toRows)
private def box36647_15_gram410_run8 : Option (Grid 11) := box36647_15_gram410_run8Rows.map Grid.ofRows
private theorem box36647_15_gram410_run8_eq : (box36647_15_gram410_run0.bind (run row36647Orientation.signs 8 0x516461545462645261526542425142a6a4652154a4524251)) = box36647_15_gram410_run8 := by decide +kernel

private def box36647_15_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram410_run8.bind (run row36647Orientation.signs 4 0x5164615454626452))).map Grid.toRows)
private def box36647_15_gram410_run16 : Option (Grid 11) := box36647_15_gram410_run16Rows.map Grid.ofRows
private theorem box36647_15_gram410_run16_eq : (box36647_15_gram410_run8.bind (run row36647Orientation.signs 4 0x5164615454626452)) = box36647_15_gram410_run16 := by decide +kernel

private theorem box36647_15_gram410_run : box36647_15_gram406_right.bind (run row36647Orientation.signs 20 0x516461545462645261526542425142a6a4652154a452425121a6426561949154615242a6a2659564) = box36647_15_gram410_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x516461545462645261526542425142a6a4652154a452425121a6426561949154615242a6a2659564 box36647_15_gram410_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x516461545462645261526542425142a6a4652154a4524251 box36647_15_gram410_run8_eq (box36647_15_gram410_run16_eq))

def box36647_15_gram410 : Tree 11 := .close 20 0x516461545462645261526542425142a6a4652154a452425121a6426561949154615242a6a2659564
private theorem box36647_15_gram410_checked : box36647_15_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram406_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram410_run (by decide +kernel)

def box36647_15_gram406 : Tree 11 := .split 4 0x21a6619491549564 5 6 (78309170554478) box36647_15_gram407 box36647_15_gram410
theorem box36647_15_gram406_checked : box36647_15_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram324_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram406_run box36647_15_gram406_left_eq box36647_15_gram406_right_eq box36647_15_gram407_checked box36647_15_gram410_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
