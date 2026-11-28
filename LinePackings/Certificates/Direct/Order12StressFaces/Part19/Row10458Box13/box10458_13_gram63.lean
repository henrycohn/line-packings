module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram11_right.bind (run row10458Orientation.signs 3 0x329770939031))).map Grid.toRows)
private def box10458_13_gram63_run0 : Option (Grid 12) := box10458_13_gram63_run0Rows.map Grid.ofRows
private theorem box10458_13_gram63_run0_eq : (box10458_13_gram11_right.bind (run row10458Orientation.signs 3 0x329770939031)) = box10458_13_gram63_run0 := by decide +kernel

private theorem box10458_13_gram63_run : box10458_13_gram11_right.bind (run row10458Orientation.signs 3 0x329770939031) = box10458_13_gram63_run0 :=
  box10458_13_gram63_run0_eq

private def box10458_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram63_run0 0 0 3 4 (77154862751901) false).map Grid.toRows)
private def box10458_13_gram63_left : Option (Grid 12) := box10458_13_gram63_leftRows.map Grid.ofRows
private theorem box10458_13_gram63_left_eq : splitChild? row10458Orientation.signs box10458_13_gram63_run0 0 0 3 4 (77154862751901) false = box10458_13_gram63_left := by decide +kernel

private def box10458_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram63_run0 0 0 3 4 (77154862751901) true).map Grid.toRows)
private def box10458_13_gram63_right : Option (Grid 12) := box10458_13_gram63_rightRows.map Grid.ofRows
private theorem box10458_13_gram63_right_eq : splitChild? row10458Orientation.signs box10458_13_gram63_run0 0 0 3 4 (77154862751901) true = box10458_13_gram63_right := by decide +kernel

private def box10458_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram63_left.bind (run row10458Orientation.signs 4 0x9073904370434031))).map Grid.toRows)
private def box10458_13_gram64_run0 : Option (Grid 12) := box10458_13_gram64_run0Rows.map Grid.ofRows
private theorem box10458_13_gram64_run0_eq : (box10458_13_gram63_left.bind (run row10458Orientation.signs 4 0x9073904370434031)) = box10458_13_gram64_run0 := by decide +kernel

private theorem box10458_13_gram64_run : box10458_13_gram63_left.bind (run row10458Orientation.signs 4 0x9073904370434031) = box10458_13_gram64_run0 :=
  box10458_13_gram64_run0_eq

def box10458_13_gram64 : Tree 12 := .close 4 0x9073904370434031
private theorem box10458_13_gram64_checked : box10458_13_gram64.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram64_run (by decide +kernel)

private def box10458_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram63_right.bind (run row10458Orientation.signs 17 0xa341a098a04242319840213042109874219332908740213092739073804370434031))).map Grid.toRows)
private def box10458_13_gram65_run0 : Option (Grid 12) := box10458_13_gram65_run0Rows.map Grid.ofRows
private theorem box10458_13_gram65_run0_eq : (box10458_13_gram63_right.bind (run row10458Orientation.signs 17 0xa341a098a04242319840213042109874219332908740213092739073804370434031)) = box10458_13_gram65_run0 := by decide +kernel

private theorem box10458_13_gram65_run : box10458_13_gram63_right.bind (run row10458Orientation.signs 17 0xa341a098a04242319840213042109874219332908740213092739073804370434031) = box10458_13_gram65_run0 :=
  box10458_13_gram65_run0_eq

private def box10458_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram65_run0 0 0 3 9 (-69419402399063) false).map Grid.toRows)
private def box10458_13_gram65_left : Option (Grid 12) := box10458_13_gram65_leftRows.map Grid.ofRows
private theorem box10458_13_gram65_left_eq : splitChild? row10458Orientation.signs box10458_13_gram65_run0 0 0 3 9 (-69419402399063) false = box10458_13_gram65_left := by decide +kernel

private def box10458_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram65_run0 0 0 3 9 (-69419402399063) true).map Grid.toRows)
private def box10458_13_gram65_right : Option (Grid 12) := box10458_13_gram65_rightRows.map Grid.ofRows
private theorem box10458_13_gram65_right_eq : splitChild? row10458Orientation.signs box10458_13_gram65_run0 0 0 3 9 (-69419402399063) true = box10458_13_gram65_right := by decide +kernel

private def box10458_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram65_left.bind (run row10458Orientation.signs 32 0x423142808240213082b6329486a3b2a34293a2639263924363924231639032902130b3a863a8a39742969273609264324231639032904270a740a340743092302130a09470939273904390313290))).map Grid.toRows)
private def box10458_13_gram66_run0 : Option (Grid 12) := box10458_13_gram66_run0Rows.map Grid.ofRows
private theorem box10458_13_gram66_run0_eq : (box10458_13_gram65_left.bind (run row10458Orientation.signs 32 0x423142808240213082b6329486a3b2a34293a2639263924363924231639032902130b3a863a8a39742969273609264324231639032904270a740a340743092302130a09470939273904390313290)) = box10458_13_gram66_run0 := by decide +kernel

private def box10458_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram66_run0.bind (run row10458Orientation.signs 7 0x423142808240213082b6329486a3))).map Grid.toRows)
private def box10458_13_gram66_run32 : Option (Grid 12) := box10458_13_gram66_run32Rows.map Grid.ofRows
private theorem box10458_13_gram66_run32_eq : (box10458_13_gram66_run0.bind (run row10458Orientation.signs 7 0x423142808240213082b6329486a3)) = box10458_13_gram66_run32 := by decide +kernel

private theorem box10458_13_gram66_run : box10458_13_gram65_left.bind (run row10458Orientation.signs 39 0x423142808240213082b6329486a3b2a34293a2639263924363924231639032902130b3a863a8a39742969273609264324231639032904270a740a340743092302130a09470939273904390313290) = box10458_13_gram66_run32 :=
  run_from_eq row10458Orientation.signs 32 7 0x423142808240213082b6329486a3b2a34293a2639263924363924231639032902130b3a863a8a39742969273609264324231639032904270a740a340743092302130a09470939273904390313290 box10458_13_gram66_run0_eq (box10458_13_gram66_run32_eq)

def box10458_13_gram66 : Tree 12 := .close 39 0x423142808240213082b6329486a3b2a34293a2639263924363924231639032902130b3a863a8a39742969273609264324231639032904270a740a340743092302130a09470939273904390313290
private theorem box10458_13_gram66_checked : box10458_13_gram66.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram66_run (by decide +kernel)

private def box10458_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram65_right.bind (run row10458Orientation.signs 2 0x90739043))).map Grid.toRows)
private def box10458_13_gram67_run0 : Option (Grid 12) := box10458_13_gram67_run0Rows.map Grid.ofRows
private theorem box10458_13_gram67_run0_eq : (box10458_13_gram65_right.bind (run row10458Orientation.signs 2 0x90739043)) = box10458_13_gram67_run0 := by decide +kernel

private theorem box10458_13_gram67_run : box10458_13_gram65_right.bind (run row10458Orientation.signs 2 0x90739043) = box10458_13_gram67_run0 :=
  box10458_13_gram67_run0_eq

def box10458_13_gram67 : Tree 12 := .close 2 0x90739043
private theorem box10458_13_gram67_checked : box10458_13_gram67.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram67_run (by decide +kernel)

def box10458_13_gram65 : Tree 12 := .split 17 0xa341a098a04242319840213042109874219332908740213092739073804370434031 3 9 (-69419402399063) box10458_13_gram66 box10458_13_gram67
private theorem box10458_13_gram65_checked : box10458_13_gram65.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram65_run box10458_13_gram65_left_eq box10458_13_gram65_right_eq box10458_13_gram66_checked box10458_13_gram67_checked

def box10458_13_gram63 : Tree 12 := .split 3 0x329770939031 3 4 (77154862751901) box10458_13_gram64 box10458_13_gram65
theorem box10458_13_gram63_checked : box10458_13_gram63.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram63_run box10458_13_gram63_left_eq box10458_13_gram63_right_eq box10458_13_gram64_checked box10458_13_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
