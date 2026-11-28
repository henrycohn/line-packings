module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27784_12_start : Option (Grid 12) := box27784_12_startRows.map Grid.ofRows
private theorem box27784_12_start_eq : (some (angleStart row27784Pattern row27784Cuts (208221114021707, 208590549928640))) = box27784_12_start := by decide +kernel

private def box27784_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_start.bind (run row27784Orientation.signs 5 0x76b254a1a184a187b276))).map Grid.toRows)
private def box27784_12_gram0_run0 : Option (Grid 12) := box27784_12_gram0_run0Rows.map Grid.ofRows
private theorem box27784_12_gram0_run0_eq : (box27784_12_start.bind (run row27784Orientation.signs 5 0x76b254a1a184a187b276)) = box27784_12_gram0_run0 := by decide +kernel

private theorem box27784_12_gram0_run : box27784_12_start.bind (run row27784Orientation.signs 5 0x76b254a1a184a187b276) = box27784_12_gram0_run0 :=
  box27784_12_gram0_run0_eq

private def box27784_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram0_run0 0 0 3 4 (109425364686766) false).map Grid.toRows)
private def box27784_12_gram0_left : Option (Grid 12) := box27784_12_gram0_leftRows.map Grid.ofRows
private theorem box27784_12_gram0_left_eq : splitChild? row27784Orientation.signs box27784_12_gram0_run0 0 0 3 4 (109425364686766) false = box27784_12_gram0_left := by decide +kernel

private def box27784_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram0_run0 0 0 3 4 (109425364686766) true).map Grid.toRows)
private def box27784_12_gram0_right : Option (Grid 12) := box27784_12_gram0_rightRows.map Grid.ofRows
private theorem box27784_12_gram0_right_eq : splitChild? row27784Orientation.signs box27784_12_gram0_run0 0 0 3 4 (109425364686766) true = box27784_12_gram0_right := by decide +kernel

private def box27784_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043))).map Grid.toRows)
private def box27784_12_gram1_run0 : Option (Grid 12) := box27784_12_gram1_run0Rows.map Grid.ofRows
private theorem box27784_12_gram1_run0_eq : (box27784_12_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043)) = box27784_12_gram1_run0 := by decide +kernel

private theorem box27784_12_gram1_run : box27784_12_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043) = box27784_12_gram1_run0 :=
  box27784_12_gram1_run0_eq

private def box27784_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram1_run0 0 0 3 4 (79834870301566) false).map Grid.toRows)
private def box27784_12_gram1_left : Option (Grid 12) := box27784_12_gram1_leftRows.map Grid.ofRows
private theorem box27784_12_gram1_left_eq : splitChild? row27784Orientation.signs box27784_12_gram1_run0 0 0 3 4 (79834870301566) false = box27784_12_gram1_left := by decide +kernel

private def box27784_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram1_run0 0 0 3 4 (79834870301566) true).map Grid.toRows)
private def box27784_12_gram1_right : Option (Grid 12) := box27784_12_gram1_rightRows.map Grid.ofRows
private theorem box27784_12_gram1_right_eq : splitChild? row27784Orientation.signs box27784_12_gram1_run0 0 0 3 4 (79834870301566) true = box27784_12_gram1_right := by decide +kernel

private def box27784_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram1_left.bind (run row27784Orientation.signs 13 0x108585a450a4a08454a380934093984385438143804354314031))).map Grid.toRows)
private def box27784_12_gram2_run0 : Option (Grid 12) := box27784_12_gram2_run0Rows.map Grid.ofRows
private theorem box27784_12_gram2_run0_eq : (box27784_12_gram1_left.bind (run row27784Orientation.signs 13 0x108585a450a4a08454a380934093984385438143804354314031)) = box27784_12_gram2_run0 := by decide +kernel

private theorem box27784_12_gram2_run : box27784_12_gram1_left.bind (run row27784Orientation.signs 13 0x108585a450a4a08454a380934093984385438143804354314031) = box27784_12_gram2_run0 :=
  box27784_12_gram2_run0_eq

def box27784_12_gram2 : Tree 12 := .close 13 0x108585a450a4a08454a380934093984385438143804354314031
private theorem box27784_12_gram2_checked : box27784_12_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_12_gram2_run (by decide +kernel)

private def box27784_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram1_right.bind (run row27784Orientation.signs 31 0x6175762161757621218075a480a454a154718271a051218061a571a4a18481939843827121808270984071a480a470a4b384a384a0849143814380434031))).map Grid.toRows)
private def box27784_12_gram3_run0 : Option (Grid 12) := box27784_12_gram3_run0Rows.map Grid.ofRows
private theorem box27784_12_gram3_run0_eq : (box27784_12_gram1_right.bind (run row27784Orientation.signs 31 0x6175762161757621218075a480a454a154718271a051218061a571a4a18481939843827121808270984071a480a470a4b384a384a0849143814380434031)) = box27784_12_gram3_run0 := by decide +kernel

private theorem box27784_12_gram3_run : box27784_12_gram1_right.bind (run row27784Orientation.signs 31 0x6175762161757621218075a480a454a154718271a051218061a571a4a18481939843827121808270984071a480a470a4b384a384a0849143814380434031) = box27784_12_gram3_run0 :=
  box27784_12_gram3_run0_eq

private def box27784_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram3_run0 0 0 3 4 (94630117494166) false).map Grid.toRows)
private def box27784_12_gram3_left : Option (Grid 12) := box27784_12_gram3_leftRows.map Grid.ofRows
private theorem box27784_12_gram3_left_eq : splitChild? row27784Orientation.signs box27784_12_gram3_run0 0 0 3 4 (94630117494166) false = box27784_12_gram3_left := by decide +kernel

private def box27784_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram3_run0 0 0 3 4 (94630117494166) true).map Grid.toRows)
private def box27784_12_gram3_right : Option (Grid 12) := box27784_12_gram3_rightRows.map Grid.ofRows
private theorem box27784_12_gram3_right_eq : splitChild? row27784Orientation.signs box27784_12_gram3_run0 0 0 3 4 (94630117494166) true = box27784_12_gram3_right := by decide +kernel

private def box27784_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram3_left.bind (run row27784Orientation.signs 20 0xb2818271b2612180b198b176617575a471a480a4a18454a3b1939843914381438043543140317621))).map Grid.toRows)
private def box27784_12_gram4_run0 : Option (Grid 12) := box27784_12_gram4_run0Rows.map Grid.ofRows
private theorem box27784_12_gram4_run0_eq : (box27784_12_gram3_left.bind (run row27784Orientation.signs 20 0xb2818271b2612180b198b176617575a471a480a4a18454a3b1939843914381438043543140317621)) = box27784_12_gram4_run0 := by decide +kernel

private theorem box27784_12_gram4_run : box27784_12_gram3_left.bind (run row27784Orientation.signs 20 0xb2818271b2612180b198b176617575a471a480a4a18454a3b1939843914381438043543140317621) = box27784_12_gram4_run0 :=
  box27784_12_gram4_run0_eq

def box27784_12_gram4 : Tree 12 := .close 20 0xb2818271b2612180b198b176617575a471a480a4a18454a3b1939843914381438043543140317621
private theorem box27784_12_gram4_checked : box27784_12_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27784_12_gram4_run (by decide +kernel)

private def box27784_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram3_right.bind (run row27784Orientation.signs 18 0xb76276b1b781b28182712180b198b176617571a4a184b193819398439143804340317621))).map Grid.toRows)
private def box27784_12_gram5_run0 : Option (Grid 12) := box27784_12_gram5_run0Rows.map Grid.ofRows
private theorem box27784_12_gram5_run0_eq : (box27784_12_gram3_right.bind (run row27784Orientation.signs 18 0xb76276b1b781b28182712180b198b176617571a4a184b193819398439143804340317621)) = box27784_12_gram5_run0 := by decide +kernel

private theorem box27784_12_gram5_run : box27784_12_gram3_right.bind (run row27784Orientation.signs 18 0xb76276b1b781b28182712180b198b176617571a4a184b193819398439143804340317621) = box27784_12_gram5_run0 :=
  box27784_12_gram5_run0_eq

def box27784_12_gram5 : Tree 12 := .close 18 0xb76276b1b781b28182712180b198b176617571a4a184b193819398439143804340317621
private theorem box27784_12_gram5_checked : box27784_12_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27784_12_gram5_run (by decide +kernel)

def box27784_12_gram3 : Tree 12 := .split 31 0x6175762161757621218075a480a454a154718271a051218061a571a4a18481939843827121808270984071a480a470a4b384a384a0849143814380434031 3 4 (94630117494166) box27784_12_gram4 box27784_12_gram5
private theorem box27784_12_gram3_checked : box27784_12_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27784_12_gram3_run box27784_12_gram3_left_eq box27784_12_gram3_right_eq box27784_12_gram4_checked box27784_12_gram5_checked

def box27784_12_gram1 : Tree 12 := .split 4 0xa051439021305043 3 4 (79834870301566) box27784_12_gram2 box27784_12_gram3
private theorem box27784_12_gram1_checked : box27784_12_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_12_gram1_run box27784_12_gram1_left_eq box27784_12_gram1_right_eq box27784_12_gram2_checked box27784_12_gram3_checked

private def box27784_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384))).map Grid.toRows)
private def box27784_12_gram6_run0 : Option (Grid 12) := box27784_12_gram6_run0Rows.map Grid.ofRows
private theorem box27784_12_gram6_run0_eq : (box27784_12_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384)) = box27784_12_gram6_run0 := by decide +kernel

private theorem box27784_12_gram6_run : box27784_12_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384) = box27784_12_gram6_run0 :=
  box27784_12_gram6_run0_eq

private def box27784_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram6_run0 0 0 3 4 (133231211643013) false).map Grid.toRows)
private def box27784_12_gram6_left : Option (Grid 12) := box27784_12_gram6_leftRows.map Grid.ofRows
private theorem box27784_12_gram6_left_eq : splitChild? row27784Orientation.signs box27784_12_gram6_run0 0 0 3 4 (133231211643013) false = box27784_12_gram6_left := by decide +kernel

private def box27784_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram6_run0 0 0 3 4 (133231211643013) true).map Grid.toRows)
private def box27784_12_gram6_right : Option (Grid 12) := box27784_12_gram6_rightRows.map Grid.ofRows
private theorem box27784_12_gram6_right_eq : splitChild? row27784Orientation.signs box27784_12_gram6_run0 0 0 3 4 (133231211643013) true = box27784_12_gram6_right := by decide +kernel

private def box27784_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram6_left.bind (run row27784Orientation.signs 9 0x64b795a3a3b8b7a897b4ba84b493b083a041))).map Grid.toRows)
private def box27784_12_gram7_run0 : Option (Grid 12) := box27784_12_gram7_run0Rows.map Grid.ofRows
private theorem box27784_12_gram7_run0_eq : (box27784_12_gram6_left.bind (run row27784Orientation.signs 9 0x64b795a3a3b8b7a897b4ba84b493b083a041)) = box27784_12_gram7_run0 := by decide +kernel

private theorem box27784_12_gram7_run : box27784_12_gram6_left.bind (run row27784Orientation.signs 9 0x64b795a3a3b8b7a897b4ba84b493b083a041) = box27784_12_gram7_run0 :=
  box27784_12_gram7_run0_eq

private def box27784_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram7_run0 0 0 3 4 (121328288164889) false).map Grid.toRows)
private def box27784_12_gram7_left : Option (Grid 12) := box27784_12_gram7_leftRows.map Grid.ofRows
private theorem box27784_12_gram7_left_eq : splitChild? row27784Orientation.signs box27784_12_gram7_run0 0 0 3 4 (121328288164889) false = box27784_12_gram7_left := by decide +kernel

private def box27784_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_12_gram7_run0 0 0 3 4 (121328288164889) true).map Grid.toRows)
private def box27784_12_gram7_right : Option (Grid 12) := box27784_12_gram7_rightRows.map Grid.ofRows
private theorem box27784_12_gram7_right_eq : splitChild? row27784Orientation.signs box27784_12_gram7_run0 0 0 3 4 (121328288164889) true = box27784_12_gram7_right := by decide +kernel

private def box27784_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram7_left.bind (run row27784Orientation.signs 26 0x52b652a3b273a273b57132a0b7a871a4ba84b3847384a27332a0b49073a4a3847384a184a084b193b08391438143904380434031))).map Grid.toRows)
private def box27784_12_gram8_run0 : Option (Grid 12) := box27784_12_gram8_run0Rows.map Grid.ofRows
private theorem box27784_12_gram8_run0_eq : (box27784_12_gram7_left.bind (run row27784Orientation.signs 26 0x52b652a3b273a273b57132a0b7a871a4ba84b3847384a27332a0b49073a4a3847384a184a084b193b08391438143904380434031)) = box27784_12_gram8_run0 := by decide +kernel

private theorem box27784_12_gram8_run : box27784_12_gram7_left.bind (run row27784Orientation.signs 26 0x52b652a3b273a273b57132a0b7a871a4ba84b3847384a27332a0b49073a4a3847384a184a084b193b08391438143904380434031) = box27784_12_gram8_run0 :=
  box27784_12_gram8_run0_eq

def box27784_12_gram8 : Tree 12 := .close 26 0x52b652a3b273a273b57132a0b7a871a4ba84b3847384a27332a0b49073a4a3847384a184a084b193b08391438143904380434031
private theorem box27784_12_gram8_checked : box27784_12_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27784_12_gram8_run (by decide +kernel)

private def box27784_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram7_right.bind (run row27784Orientation.signs 32 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b485a4b394b194ba84b784987497a375a3a27354a16481867195718571534132a0b490a94071a4b3847384a184b084a08454a3819398439143b043904380434031))).map Grid.toRows)
private def box27784_12_gram9_run0 : Option (Grid 12) := box27784_12_gram9_run0Rows.map Grid.ofRows
private theorem box27784_12_gram9_run0_eq : (box27784_12_gram7_right.bind (run row27784Orientation.signs 32 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b485a4b394b194ba84b784987497a375a3a27354a16481867195718571534132a0b490a94071a4b3847384a184b084a08454a3819398439143b043904380434031)) = box27784_12_gram9_run0 := by decide +kernel

private def box27784_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram9_run0.bind (run row27784Orientation.signs 24 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b4))).map Grid.toRows)
private def box27784_12_gram9_run32 : Option (Grid 12) := box27784_12_gram9_run32Rows.map Grid.ofRows
private theorem box27784_12_gram9_run32_eq : (box27784_12_gram9_run0.bind (run row27784Orientation.signs 24 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b4)) = box27784_12_gram9_run32 := by decide +kernel

private theorem box27784_12_gram9_run : box27784_12_gram7_right.bind (run row27784Orientation.signs 56 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b485a4b394b194ba84b784987497a375a3a27354a16481867195718571534132a0b490a94071a4b3847384a184b084a08454a3819398439143b043904380434031) = box27784_12_gram9_run32 :=
  run_from_eq row27784Orientation.signs 32 24 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b485a4b394b194ba84b784987497a375a3a27354a16481867195718571534132a0b490a94071a4b3847384a184b084a08454a3819398439143b043904380434031 box27784_12_gram9_run0_eq (box27784_12_gram9_run32_eq)

def box27784_12_gram9 : Tree 12 := .close 56 0x21b6b1766175b265719475a352a3b193b273a27321737632b571537132a0213063b9a3b873b8b7a863b7968597b486b485a4b394b194ba84b784987497a375a3a27354a16481867195718571534132a0b490a94071a4b3847384a184b084a08454a3819398439143b043904380434031
private theorem box27784_12_gram9_checked : box27784_12_gram9.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27784_12_gram9_run (by decide +kernel)

def box27784_12_gram7 : Tree 12 := .split 9 0x64b795a3a3b8b7a897b4ba84b493b083a041 3 4 (121328288164889) box27784_12_gram8 box27784_12_gram9
private theorem box27784_12_gram7_checked : box27784_12_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27784_12_gram7_run box27784_12_gram7_left_eq box27784_12_gram7_right_eq box27784_12_gram8_checked box27784_12_gram9_checked

private def box27784_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_12_gram6_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_12_gram10_run0 : Option (Grid 12) := box27784_12_gram10_run0Rows.map Grid.ofRows
private theorem box27784_12_gram10_run0_eq : (box27784_12_gram6_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_12_gram10_run0 := by decide +kernel

private theorem box27784_12_gram10_run : box27784_12_gram6_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_12_gram10_run0 :=
  box27784_12_gram10_run0_eq

def box27784_12_gram10 : Tree 12 := .close 1 0x8043
private theorem box27784_12_gram10_checked : box27784_12_gram10.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27784_12_gram10_run (by decide +kernel)

def box27784_12_gram6 : Tree 12 := .split 3 0xba73b3847384 3 4 (133231211643013) box27784_12_gram7 box27784_12_gram10
private theorem box27784_12_gram6_checked : box27784_12_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_12_gram6_run box27784_12_gram6_left_eq box27784_12_gram6_right_eq box27784_12_gram7_checked box27784_12_gram10_checked

def box27784_12_gram0 : Tree 12 := .split 5 0x76b254a1a184a187b276 3 4 (109425364686766) box27784_12_gram1 box27784_12_gram6
private theorem box27784_12_gram0_checked : box27784_12_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_12_start = true :=
  Tree.checkToFrom_split_eq box27784_12_gram0_run box27784_12_gram0_left_eq box27784_12_gram0_right_eq box27784_12_gram1_checked box27784_12_gram6_checked

def box27784_12 : CoherenceTree 12 := .box box27784_12_gram0

theorem box27784_12_checked : box27784_12.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27784_12_gram0)
    box27784_12_start_eq box27784_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
