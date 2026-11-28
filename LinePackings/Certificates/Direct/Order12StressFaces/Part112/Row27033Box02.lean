module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27033_2_start : Option (Grid 12) := box27033_2_startRows.map Grid.ofRows
private theorem box27033_2_start_eq : (some (angleStart row27033Pattern row27033Cuts (204526754952379, 204896190859312))) = box27033_2_start := by decide +kernel

private def box27033_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_start.bind (run row27033Orientation.signs 10 0x21303210549193412130321092b7915476b25491))).map Grid.toRows)
private def box27033_2_gram0_run0 : Option (Grid 12) := box27033_2_gram0_run0Rows.map Grid.ofRows
private theorem box27033_2_gram0_run0_eq : (box27033_2_start.bind (run row27033Orientation.signs 10 0x21303210549193412130321092b7915476b25491)) = box27033_2_gram0_run0 := by decide +kernel

private theorem box27033_2_gram0_run : box27033_2_start.bind (run row27033Orientation.signs 10 0x21303210549193412130321092b7915476b25491) = box27033_2_gram0_run0 :=
  box27033_2_gram0_run0_eq

private def box27033_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box27033_2_gram0_left : Option (Grid 12) := box27033_2_gram0_leftRows.map Grid.ofRows
private theorem box27033_2_gram0_left_eq : splitChild? row27033Orientation.signs box27033_2_gram0_run0 0 0 0 7 (110324860391599) false = box27033_2_gram0_left := by decide +kernel

private def box27033_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box27033_2_gram0_right : Option (Grid 12) := box27033_2_gram0_rightRows.map Grid.ofRows
private theorem box27033_2_gram0_right_eq : splitChild? row27033Orientation.signs box27033_2_gram0_run0 0 0 0 7 (110324860391599) true = box27033_2_gram0_right := by decide +kernel

private theorem box27033_2_gram1_run : box27033_2_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_2_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_2_gram0_left

private def box27033_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram0_left 0 0 4 7 (-113440809084477) false).map Grid.toRows)
private def box27033_2_gram1_left : Option (Grid 12) := box27033_2_gram1_leftRows.map Grid.ofRows
private theorem box27033_2_gram1_left_eq : splitChild? row27033Orientation.signs box27033_2_gram0_left 0 0 4 7 (-113440809084477) false = box27033_2_gram1_left := by decide +kernel

private def box27033_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram0_left 0 0 4 7 (-113440809084477) true).map Grid.toRows)
private def box27033_2_gram1_right : Option (Grid 12) := box27033_2_gram1_rightRows.map Grid.ofRows
private theorem box27033_2_gram1_right_eq : splitChild? row27033Orientation.signs box27033_2_gram0_left 0 0 4 7 (-113440809084477) true = box27033_2_gram1_right := by decide +kernel

private theorem box27033_2_gram2_run : box27033_2_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_2_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_2_gram1_left

private def box27033_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram1_left 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27033_2_gram2_left : Option (Grid 12) := box27033_2_gram2_leftRows.map Grid.ofRows
private theorem box27033_2_gram2_left_eq : splitChild? row27033Orientation.signs box27033_2_gram1_left 0 0 0 7 (63039195157742) false = box27033_2_gram2_left := by decide +kernel

private def box27033_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram1_left 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27033_2_gram2_right : Option (Grid 12) := box27033_2_gram2_rightRows.map Grid.ofRows
private theorem box27033_2_gram2_right_eq : splitChild? row27033Orientation.signs box27033_2_gram1_left 0 0 0 7 (63039195157742) true = box27033_2_gram2_right := by decide +kernel

private def box27033_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram2_left.bind (run row27033Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27033_2_gram3_run0 : Option (Grid 12) := box27033_2_gram3_run0Rows.map Grid.ofRows
private theorem box27033_2_gram3_run0_eq : (box27033_2_gram2_left.bind (run row27033Orientation.signs 1 0x4270)) = box27033_2_gram3_run0 := by decide +kernel

private theorem box27033_2_gram3_run : box27033_2_gram2_left.bind (run row27033Orientation.signs 1 0x4270) = box27033_2_gram3_run0 :=
  box27033_2_gram3_run0_eq

private def box27033_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram3_run0 0 0 4 7 (-159168499971895) false).map Grid.toRows)
private def box27033_2_gram3_left : Option (Grid 12) := box27033_2_gram3_leftRows.map Grid.ofRows
private theorem box27033_2_gram3_left_eq : splitChild? row27033Orientation.signs box27033_2_gram3_run0 0 0 4 7 (-159168499971895) false = box27033_2_gram3_left := by decide +kernel

private def box27033_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram3_run0 0 0 4 7 (-159168499971895) true).map Grid.toRows)
private def box27033_2_gram3_right : Option (Grid 12) := box27033_2_gram3_rightRows.map Grid.ofRows
private theorem box27033_2_gram3_right_eq : splitChild? row27033Orientation.signs box27033_2_gram3_run0 0 0 4 7 (-159168499971895) true = box27033_2_gram3_right := by decide +kernel

private def box27033_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram3_left.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_2_gram4_run0 : Option (Grid 12) := box27033_2_gram4_run0Rows.map Grid.ofRows
private theorem box27033_2_gram4_run0_eq : (box27033_2_gram3_left.bind (run row27033Orientation.signs 1 0x4297)) = box27033_2_gram4_run0 := by decide +kernel

private theorem box27033_2_gram4_run : box27033_2_gram3_left.bind (run row27033Orientation.signs 1 0x4297) = box27033_2_gram4_run0 :=
  box27033_2_gram4_run0_eq

private def box27033_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram4_run0 0 0 0 7 (39396362540814) false).map Grid.toRows)
private def box27033_2_gram4_left : Option (Grid 12) := box27033_2_gram4_leftRows.map Grid.ofRows
private theorem box27033_2_gram4_left_eq : splitChild? row27033Orientation.signs box27033_2_gram4_run0 0 0 0 7 (39396362540814) false = box27033_2_gram4_left := by decide +kernel

private def box27033_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram4_run0 0 0 0 7 (39396362540814) true).map Grid.toRows)
private def box27033_2_gram4_right : Option (Grid 12) := box27033_2_gram4_rightRows.map Grid.ofRows
private theorem box27033_2_gram4_right_eq : splitChild? row27033Orientation.signs box27033_2_gram4_run0 0 0 0 7 (39396362540814) true = box27033_2_gram4_right := by decide +kernel

private def box27033_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram4_left.bind (run row27033Orientation.signs 25 0x7540542042b975965296927652765074b4707640754075965074b0626042764060727640759660727640b072607242707640))).map Grid.toRows)
private def box27033_2_gram5_run0 : Option (Grid 12) := box27033_2_gram5_run0Rows.map Grid.ofRows
private theorem box27033_2_gram5_run0_eq : (box27033_2_gram4_left.bind (run row27033Orientation.signs 25 0x7540542042b975965296927652765074b4707640754075965074b0626042764060727640759660727640b072607242707640)) = box27033_2_gram5_run0 := by decide +kernel

private theorem box27033_2_gram5_run : box27033_2_gram4_left.bind (run row27033Orientation.signs 25 0x7540542042b975965296927652765074b4707640754075965074b0626042764060727640759660727640b072607242707640) = box27033_2_gram5_run0 :=
  box27033_2_gram5_run0_eq

def box27033_2_gram5 : Tree 12 := .close 25 0x7540542042b975965296927652765074b4707640754075965074b0626042764060727640759660727640b072607242707640
private theorem box27033_2_gram5_checked : box27033_2_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27033_2_gram5_run (by decide +kernel)

private def box27033_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram4_right.bind (run row27033Orientation.signs 31 0x5043504254715261506142314270327061702170716021607640734071406140713054974297759652969276735460727562764060727640607273407320))).map Grid.toRows)
private def box27033_2_gram6_run0 : Option (Grid 12) := box27033_2_gram6_run0Rows.map Grid.ofRows
private theorem box27033_2_gram6_run0_eq : (box27033_2_gram4_right.bind (run row27033Orientation.signs 31 0x5043504254715261506142314270327061702170716021607640734071406140713054974297759652969276735460727562764060727640607273407320)) = box27033_2_gram6_run0 := by decide +kernel

private theorem box27033_2_gram6_run : box27033_2_gram4_right.bind (run row27033Orientation.signs 31 0x5043504254715261506142314270327061702170716021607640734071406140713054974297759652969276735460727562764060727640607273407320) = box27033_2_gram6_run0 :=
  box27033_2_gram6_run0_eq

def box27033_2_gram6 : Tree 12 := .close 31 0x5043504254715261506142314270327061702170716021607640734071406140713054974297759652969276735460727562764060727640607273407320
private theorem box27033_2_gram6_checked : box27033_2_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram6_run (by decide +kernel)

def box27033_2_gram4 : Tree 12 := .split 1 0x4297 0 7 (39396362540814) box27033_2_gram5 box27033_2_gram6
private theorem box27033_2_gram4_checked : box27033_2_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_2_gram4_run box27033_2_gram4_left_eq box27033_2_gram4_right_eq box27033_2_gram5_checked box27033_2_gram6_checked

private def box27033_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640))).map Grid.toRows)
private def box27033_2_gram7_run0 : Option (Grid 12) := box27033_2_gram7_run0Rows.map Grid.ofRows
private theorem box27033_2_gram7_run0_eq : (box27033_2_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640)) = box27033_2_gram7_run0 := by decide +kernel

private theorem box27033_2_gram7_run : box27033_2_gram3_right.bind (run row27033Orientation.signs 7 0x6470764064204297607460727640) = box27033_2_gram7_run0 :=
  box27033_2_gram7_run0_eq

def box27033_2_gram7 : Tree 12 := .close 7 0x6470764064204297607460727640
private theorem box27033_2_gram7_checked : box27033_2_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram7_run (by decide +kernel)

def box27033_2_gram3 : Tree 12 := .split 1 0x4270 4 7 (-159168499971895) box27033_2_gram4 box27033_2_gram7
private theorem box27033_2_gram3_checked : box27033_2_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_2_gram3_run box27033_2_gram3_left_eq box27033_2_gram3_right_eq box27033_2_gram4_checked box27033_2_gram7_checked

private def box27033_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320))).map Grid.toRows)
private def box27033_2_gram8_run0 : Option (Grid 12) := box27033_2_gram8_run0Rows.map Grid.ofRows
private theorem box27033_2_gram8_run0_eq : (box27033_2_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320)) = box27033_2_gram8_run0 := by decide +kernel

private theorem box27033_2_gram8_run : box27033_2_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320) = box27033_2_gram8_run0 :=
  box27033_2_gram8_run0_eq

private def box27033_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram8_run0 0 0 4 7 (-159168499971895) false).map Grid.toRows)
private def box27033_2_gram8_left : Option (Grid 12) := box27033_2_gram8_leftRows.map Grid.ofRows
private theorem box27033_2_gram8_left_eq : splitChild? row27033Orientation.signs box27033_2_gram8_run0 0 0 4 7 (-159168499971895) false = box27033_2_gram8_left := by decide +kernel

private def box27033_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram8_run0 0 0 4 7 (-159168499971895) true).map Grid.toRows)
private def box27033_2_gram8_right : Option (Grid 12) := box27033_2_gram8_rightRows.map Grid.ofRows
private theorem box27033_2_gram8_right_eq : splitChild? row27033Orientation.signs box27033_2_gram8_run0 0 0 4 7 (-159168499971895) true = box27033_2_gram8_right := by decide +kernel

private def box27033_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram8_left.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_2_gram9_run0 : Option (Grid 12) := box27033_2_gram9_run0Rows.map Grid.ofRows
private theorem box27033_2_gram9_run0_eq : (box27033_2_gram8_left.bind (run row27033Orientation.signs 1 0x4297)) = box27033_2_gram9_run0 := by decide +kernel

private theorem box27033_2_gram9_run : box27033_2_gram8_left.bind (run row27033Orientation.signs 1 0x4297) = box27033_2_gram9_run0 :=
  box27033_2_gram9_run0_eq

private def box27033_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram9_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27033_2_gram9_left : Option (Grid 12) := box27033_2_gram9_leftRows.map Grid.ofRows
private theorem box27033_2_gram9_left_eq : splitChild? row27033Orientation.signs box27033_2_gram9_run0 0 0 0 7 (86682027774670) false = box27033_2_gram9_left := by decide +kernel

private def box27033_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram9_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27033_2_gram9_right : Option (Grid 12) := box27033_2_gram9_rightRows.map Grid.ofRows
private theorem box27033_2_gram9_right_eq : splitChild? row27033Orientation.signs box27033_2_gram9_run0 0 0 0 7 (86682027774670) true = box27033_2_gram9_right := by decide +kernel

private def box27033_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram9_left.bind (run row27033Orientation.signs 22 0x7632637173617631617071607340714071303210739493642160764063406140213063206072327076407340))).map Grid.toRows)
private def box27033_2_gram10_run0 : Option (Grid 12) := box27033_2_gram10_run0Rows.map Grid.ofRows
private theorem box27033_2_gram10_run0_eq : (box27033_2_gram9_left.bind (run row27033Orientation.signs 22 0x7632637173617631617071607340714071303210739493642160764063406140213063206072327076407340)) = box27033_2_gram10_run0 := by decide +kernel

private theorem box27033_2_gram10_run : box27033_2_gram9_left.bind (run row27033Orientation.signs 22 0x7632637173617631617071607340714071303210739493642160764063406140213063206072327076407340) = box27033_2_gram10_run0 :=
  box27033_2_gram10_run0_eq

def box27033_2_gram10 : Tree 12 := .close 22 0x7632637173617631617071607340714071303210739493642160764063406140213063206072327076407340
private theorem box27033_2_gram10_checked : box27033_2_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27033_2_gram10_run (by decide +kernel)

private def box27033_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram9_right.bind (run row27033Orientation.signs 12 0x706276427042604242312130321021606140607276406072))).map Grid.toRows)
private def box27033_2_gram11_run0 : Option (Grid 12) := box27033_2_gram11_run0Rows.map Grid.ofRows
private theorem box27033_2_gram11_run0_eq : (box27033_2_gram9_right.bind (run row27033Orientation.signs 12 0x706276427042604242312130321021606140607276406072)) = box27033_2_gram11_run0 := by decide +kernel

private theorem box27033_2_gram11_run : box27033_2_gram9_right.bind (run row27033Orientation.signs 12 0x706276427042604242312130321021606140607276406072) = box27033_2_gram11_run0 :=
  box27033_2_gram11_run0_eq

def box27033_2_gram11 : Tree 12 := .close 12 0x706276427042604242312130321021606140607276406072
private theorem box27033_2_gram11_checked : box27033_2_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram11_run (by decide +kernel)

def box27033_2_gram9 : Tree 12 := .split 1 0x4297 0 7 (86682027774670) box27033_2_gram10 box27033_2_gram11
private theorem box27033_2_gram9_checked : box27033_2_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27033_2_gram9_run box27033_2_gram9_left_eq box27033_2_gram9_right_eq box27033_2_gram10_checked box27033_2_gram11_checked

private def box27033_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram8_right.bind (run row27033Orientation.signs 12 0x716076407140614071306074706473546072756264707640))).map Grid.toRows)
private def box27033_2_gram12_run0 : Option (Grid 12) := box27033_2_gram12_run0Rows.map Grid.ofRows
private theorem box27033_2_gram12_run0_eq : (box27033_2_gram8_right.bind (run row27033Orientation.signs 12 0x716076407140614071306074706473546072756264707640)) = box27033_2_gram12_run0 := by decide +kernel

private theorem box27033_2_gram12_run : box27033_2_gram8_right.bind (run row27033Orientation.signs 12 0x716076407140614071306074706473546072756264707640) = box27033_2_gram12_run0 :=
  box27033_2_gram12_run0_eq

def box27033_2_gram12 : Tree 12 := .close 12 0x716076407140614071306074706473546072756264707640
private theorem box27033_2_gram12_checked : box27033_2_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram12_run (by decide +kernel)

def box27033_2_gram8 : Tree 12 := .split 3 0x607273407320 4 7 (-159168499971895) box27033_2_gram9 box27033_2_gram12
private theorem box27033_2_gram8_checked : box27033_2_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_2_gram8_run box27033_2_gram8_left_eq box27033_2_gram8_right_eq box27033_2_gram9_checked box27033_2_gram12_checked

def box27033_2_gram2 : Tree 12 := .split 0 0x0 0 7 (63039195157742) box27033_2_gram3 box27033_2_gram8
private theorem box27033_2_gram2_checked : box27033_2_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_2_gram2_run box27033_2_gram2_left_eq box27033_2_gram2_right_eq box27033_2_gram3_checked box27033_2_gram8_checked

private def box27033_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_2_gram13_run0 : Option (Grid 12) := box27033_2_gram13_run0Rows.map Grid.ofRows
private theorem box27033_2_gram13_run0_eq : (box27033_2_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_2_gram13_run0 := by decide +kernel

private theorem box27033_2_gram13_run : box27033_2_gram1_right.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_2_gram13_run0 :=
  box27033_2_gram13_run0_eq

def box27033_2_gram13 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_2_gram13_checked : box27033_2_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram13_run (by decide +kernel)

def box27033_2_gram1 : Tree 12 := .split 0 0x0 4 7 (-113440809084477) box27033_2_gram2 box27033_2_gram13
private theorem box27033_2_gram1_checked : box27033_2_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_2_gram1_run box27033_2_gram1_left_eq box27033_2_gram1_right_eq box27033_2_gram2_checked box27033_2_gram13_checked

private def box27033_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram0_right.bind (run row27033Orientation.signs 20 0xb49091439341903191439341914393419041914393419143936463406310b072b062614060727320))).map Grid.toRows)
private def box27033_2_gram14_run0 : Option (Grid 12) := box27033_2_gram14_run0Rows.map Grid.ofRows
private theorem box27033_2_gram14_run0_eq : (box27033_2_gram0_right.bind (run row27033Orientation.signs 20 0xb49091439341903191439341914393419041914393419143936463406310b072b062614060727320)) = box27033_2_gram14_run0 := by decide +kernel

private theorem box27033_2_gram14_run : box27033_2_gram0_right.bind (run row27033Orientation.signs 20 0xb49091439341903191439341914393419041914393419143936463406310b072b062614060727320) = box27033_2_gram14_run0 :=
  box27033_2_gram14_run0_eq

private def box27033_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram14_run0 0 0 4 7 (-113440809084477) false).map Grid.toRows)
private def box27033_2_gram14_left : Option (Grid 12) := box27033_2_gram14_leftRows.map Grid.ofRows
private theorem box27033_2_gram14_left_eq : splitChild? row27033Orientation.signs box27033_2_gram14_run0 0 0 4 7 (-113440809084477) false = box27033_2_gram14_left := by decide +kernel

private def box27033_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram14_run0 0 0 4 7 (-113440809084477) true).map Grid.toRows)
private def box27033_2_gram14_right : Option (Grid 12) := box27033_2_gram14_rightRows.map Grid.ofRows
private theorem box27033_2_gram14_right_eq : splitChild? row27033Orientation.signs box27033_2_gram14_run0 0 0 4 7 (-113440809084477) true = box27033_2_gram14_right := by decide +kernel

private def box27033_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram14_left.bind (run row27033Orientation.signs 13 0x9341914393419143934191439341914393417194736491439341))).map Grid.toRows)
private def box27033_2_gram15_run0 : Option (Grid 12) := box27033_2_gram15_run0Rows.map Grid.ofRows
private theorem box27033_2_gram15_run0_eq : (box27033_2_gram14_left.bind (run row27033Orientation.signs 13 0x9341914393419143934191439341914393417194736491439341)) = box27033_2_gram15_run0 := by decide +kernel

private theorem box27033_2_gram15_run : box27033_2_gram14_left.bind (run row27033Orientation.signs 13 0x9341914393419143934191439341914393417194736491439341) = box27033_2_gram15_run0 :=
  box27033_2_gram15_run0_eq

private def box27033_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram15_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27033_2_gram15_left : Option (Grid 12) := box27033_2_gram15_leftRows.map Grid.ofRows
private theorem box27033_2_gram15_left_eq : splitChild? row27033Orientation.signs box27033_2_gram15_run0 0 0 0 7 (157610525625455) false = box27033_2_gram15_left := by decide +kernel

private def box27033_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_2_gram15_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27033_2_gram15_right : Option (Grid 12) := box27033_2_gram15_rightRows.map Grid.ofRows
private theorem box27033_2_gram15_right_eq : splitChild? row27033Orientation.signs box27033_2_gram15_run0 0 0 0 7 (157610525625455) true = box27033_2_gram15_right := by decide +kernel

private def box27033_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram15_left.bind (run row27033Orientation.signs 32 0x30b880948493b083907298b192b19341b1409140b1309310b396b083907292b193419031b490b1409140b1302130321063b9b396b194b083b37293419031b4909140213032109364934190312160634091406140b0729072607290317340))).map Grid.toRows)
private def box27033_2_gram16_run0 : Option (Grid 12) := box27033_2_gram16_run0Rows.map Grid.ofRows
private theorem box27033_2_gram16_run0_eq : (box27033_2_gram15_left.bind (run row27033Orientation.signs 32 0x30b880948493b083907298b192b19341b1409140b1309310b396b083907292b193419031b490b1409140b1302130321063b9b396b194b083b37293419031b4909140213032109364934190312160634091406140b0729072607290317340)) = box27033_2_gram16_run0 := by decide +kernel

private def box27033_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram16_run0.bind (run row27033Orientation.signs 15 0x30b880948493b083907298b192b19341b1409140b1309310b396b0839072))).map Grid.toRows)
private def box27033_2_gram16_run32 : Option (Grid 12) := box27033_2_gram16_run32Rows.map Grid.ofRows
private theorem box27033_2_gram16_run32_eq : (box27033_2_gram16_run0.bind (run row27033Orientation.signs 15 0x30b880948493b083907298b192b19341b1409140b1309310b396b0839072)) = box27033_2_gram16_run32 := by decide +kernel

private theorem box27033_2_gram16_run : box27033_2_gram15_left.bind (run row27033Orientation.signs 47 0x30b880948493b083907298b192b19341b1409140b1309310b396b083907292b193419031b490b1409140b1302130321063b9b396b194b083b37293419031b4909140213032109364934190312160634091406140b0729072607290317340) = box27033_2_gram16_run32 :=
  run_from_eq row27033Orientation.signs 32 15 0x30b880948493b083907298b192b19341b1409140b1309310b396b083907292b193419031b490b1409140b1302130321063b9b396b194b083b37293419031b4909140213032109364934190312160634091406140b0729072607290317340 box27033_2_gram16_run0_eq (box27033_2_gram16_run32_eq)

def box27033_2_gram16 : Tree 12 := .close 47 0x30b880948493b083907298b192b19341b1409140b1309310b396b083907292b193419031b490b1409140b1302130321063b9b396b194b083b37293419031b4909140213032109364934190312160634091406140b0729072607290317340
private theorem box27033_2_gram16_checked : box27033_2_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box27033_2_gram16_run (by decide +kernel)

private def box27033_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram15_right.bind (run row27033Orientation.signs 16 0x3194917373b271b2b132b1302130321021b7b194b083b3723270b14071307320))).map Grid.toRows)
private def box27033_2_gram17_run0 : Option (Grid 12) := box27033_2_gram17_run0Rows.map Grid.ofRows
private theorem box27033_2_gram17_run0_eq : (box27033_2_gram15_right.bind (run row27033Orientation.signs 16 0x3194917373b271b2b132b1302130321021b7b194b083b3723270b14071307320)) = box27033_2_gram17_run0 := by decide +kernel

private theorem box27033_2_gram17_run : box27033_2_gram15_right.bind (run row27033Orientation.signs 16 0x3194917373b271b2b132b1302130321021b7b194b083b3723270b14071307320) = box27033_2_gram17_run0 :=
  box27033_2_gram17_run0_eq

def box27033_2_gram17 : Tree 12 := .close 16 0x3194917373b271b2b132b1302130321021b7b194b083b3723270b14071307320
private theorem box27033_2_gram17_checked : box27033_2_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram17_run (by decide +kernel)

def box27033_2_gram15 : Tree 12 := .split 13 0x9341914393419143934191439341914393417194736491439341 0 7 (157610525625455) box27033_2_gram16 box27033_2_gram17
private theorem box27033_2_gram15_checked : box27033_2_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27033_2_gram15_run box27033_2_gram15_left_eq box27033_2_gram15_right_eq box27033_2_gram16_checked box27033_2_gram17_checked

private def box27033_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_2_gram14_right.bind (run row27033Orientation.signs 17 0x764242314260216061402130321021b7b194914360727162706293417640b1407140))).map Grid.toRows)
private def box27033_2_gram18_run0 : Option (Grid 12) := box27033_2_gram18_run0Rows.map Grid.ofRows
private theorem box27033_2_gram18_run0_eq : (box27033_2_gram14_right.bind (run row27033Orientation.signs 17 0x764242314260216061402130321021b7b194914360727162706293417640b1407140)) = box27033_2_gram18_run0 := by decide +kernel

private theorem box27033_2_gram18_run : box27033_2_gram14_right.bind (run row27033Orientation.signs 17 0x764242314260216061402130321021b7b194914360727162706293417640b1407140) = box27033_2_gram18_run0 :=
  box27033_2_gram18_run0_eq

def box27033_2_gram18 : Tree 12 := .close 17 0x764242314260216061402130321021b7b194914360727162706293417640b1407140
private theorem box27033_2_gram18_checked : box27033_2_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_2_gram18_run (by decide +kernel)

def box27033_2_gram14 : Tree 12 := .split 20 0xb49091439341903191439341914393419041914393419143936463406310b072b062614060727320 4 7 (-113440809084477) box27033_2_gram15 box27033_2_gram18
private theorem box27033_2_gram14_checked : box27033_2_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_2_gram14_run box27033_2_gram14_left_eq box27033_2_gram14_right_eq box27033_2_gram15_checked box27033_2_gram18_checked

def box27033_2_gram0 : Tree 12 := .split 10 0x21303210549193412130321092b7915476b25491 0 7 (110324860391599) box27033_2_gram1 box27033_2_gram14
private theorem box27033_2_gram0_checked : box27033_2_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_2_start = true :=
  Tree.checkToFrom_split_eq box27033_2_gram0_run box27033_2_gram0_left_eq box27033_2_gram0_right_eq box27033_2_gram1_checked box27033_2_gram14_checked

def box27033_2 : CoherenceTree 12 := .box box27033_2_gram0

theorem box27033_2_checked : box27033_2.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27033_2_gram0)
    box27033_2_start_eq box27033_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
