module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10661_12_start : Option (Grid 12) := box10661_12_startRows.map Grid.ofRows
private theorem box10661_12_start_eq : (some (angleStart row10661Pattern row10661Cuts (209329421742506, 209698857649439))) = box10661_12_start := by decide +kernel

private def box10661_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_start.bind (run row10661Orientation.signs 2 0x98a69063))).map Grid.toRows)
private def box10661_12_gram0_run0 : Option (Grid 12) := box10661_12_gram0_run0Rows.map Grid.ofRows
private theorem box10661_12_gram0_run0_eq : (box10661_12_start.bind (run row10661Orientation.signs 2 0x98a69063)) = box10661_12_gram0_run0 := by decide +kernel

private theorem box10661_12_gram0_run : box10661_12_start.bind (run row10661Orientation.signs 2 0x98a69063) = box10661_12_gram0_run0 :=
  box10661_12_gram0_run0_eq

private def box10661_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram0_run0 0 0 3 9 (-119787614801521) false).map Grid.toRows)
private def box10661_12_gram0_left : Option (Grid 12) := box10661_12_gram0_leftRows.map Grid.ofRows
private theorem box10661_12_gram0_left_eq : splitChild? row10661Orientation.signs box10661_12_gram0_run0 0 0 3 9 (-119787614801521) false = box10661_12_gram0_left := by decide +kernel

private def box10661_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram0_run0 0 0 3 9 (-119787614801521) true).map Grid.toRows)
private def box10661_12_gram0_right : Option (Grid 12) := box10661_12_gram0_rightRows.map Grid.ofRows
private theorem box10661_12_gram0_right_eq : splitChild? row10661Orientation.signs box10661_12_gram0_run0 0 0 3 9 (-119787614801521) true = box10661_12_gram0_right := by decide +kernel

private def box10661_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_12_gram1_run0 : Option (Grid 12) := box10661_12_gram1_run0Rows.map Grid.ofRows
private theorem box10661_12_gram1_run0_eq : (box10661_12_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_12_gram1_run0 := by decide +kernel

private theorem box10661_12_gram1_run : box10661_12_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_12_gram1_run0 :=
  box10661_12_gram1_run0_eq

def box10661_12_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_12_gram1_checked : box10661_12_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_12_gram1_run (by decide +kernel)

private def box10661_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031))).map Grid.toRows)
private def box10661_12_gram2_run0 : Option (Grid 12) := box10661_12_gram2_run0Rows.map Grid.ofRows
private theorem box10661_12_gram2_run0_eq : (box10661_12_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031)) = box10661_12_gram2_run0 := by decide +kernel

private theorem box10661_12_gram2_run : box10661_12_gram0_right.bind (run row10661Orientation.signs 9 0x403143804310403143804310403143804031) = box10661_12_gram2_run0 :=
  box10661_12_gram2_run0_eq

private def box10661_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram2_run0 0 0 3 4 (101006904872563) false).map Grid.toRows)
private def box10661_12_gram2_left : Option (Grid 12) := box10661_12_gram2_leftRows.map Grid.ofRows
private theorem box10661_12_gram2_left_eq : splitChild? row10661Orientation.signs box10661_12_gram2_run0 0 0 3 4 (101006904872563) false = box10661_12_gram2_left := by decide +kernel

private def box10661_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram2_run0 0 0 3 4 (101006904872563) true).map Grid.toRows)
private def box10661_12_gram2_right : Option (Grid 12) := box10661_12_gram2_rightRows.map Grid.ofRows
private theorem box10661_12_gram2_right_eq : splitChild? row10661Orientation.signs box10661_12_gram2_run0 0 0 3 4 (101006904872563) true = box10661_12_gram2_right := by decide +kernel

private def box10661_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram2_left.bind (run row10661Orientation.signs 3 0x438081434031))).map Grid.toRows)
private def box10661_12_gram3_run0 : Option (Grid 12) := box10661_12_gram3_run0Rows.map Grid.ofRows
private theorem box10661_12_gram3_run0_eq : (box10661_12_gram2_left.bind (run row10661Orientation.signs 3 0x438081434031)) = box10661_12_gram3_run0 := by decide +kernel

private theorem box10661_12_gram3_run : box10661_12_gram2_left.bind (run row10661Orientation.signs 3 0x438081434031) = box10661_12_gram3_run0 :=
  box10661_12_gram3_run0_eq

private def box10661_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram3_run0 0 0 3 9 (-74831993377562) false).map Grid.toRows)
private def box10661_12_gram3_left : Option (Grid 12) := box10661_12_gram3_leftRows.map Grid.ofRows
private theorem box10661_12_gram3_left_eq : splitChild? row10661Orientation.signs box10661_12_gram3_run0 0 0 3 9 (-74831993377562) false = box10661_12_gram3_left := by decide +kernel

private def box10661_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram3_run0 0 0 3 9 (-74831993377562) true).map Grid.toRows)
private def box10661_12_gram3_right : Option (Grid 12) := box10661_12_gram3_rightRows.map Grid.ofRows
private theorem box10661_12_gram3_right_eq : splitChild? row10661Orientation.signs box10661_12_gram3_run0 0 0 3 9 (-74831993377562) true = box10661_12_gram3_right := by decide +kernel

private def box10661_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram3_left.bind (run row10661Orientation.signs 14 0x603232602130a3967263603276913260639761847693649361939263))).map Grid.toRows)
private def box10661_12_gram4_run0 : Option (Grid 12) := box10661_12_gram4_run0Rows.map Grid.ofRows
private theorem box10661_12_gram4_run0_eq : (box10661_12_gram3_left.bind (run row10661Orientation.signs 14 0x603232602130a3967263603276913260639761847693649361939263)) = box10661_12_gram4_run0 := by decide +kernel

private theorem box10661_12_gram4_run : box10661_12_gram3_left.bind (run row10661Orientation.signs 14 0x603232602130a3967263603276913260639761847693649361939263) = box10661_12_gram4_run0 :=
  box10661_12_gram4_run0_eq

private def box10661_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram4_run0 0 0 3 4 (77154861407511) false).map Grid.toRows)
private def box10661_12_gram4_left : Option (Grid 12) := box10661_12_gram4_leftRows.map Grid.ofRows
private theorem box10661_12_gram4_left_eq : splitChild? row10661Orientation.signs box10661_12_gram4_run0 0 0 3 4 (77154861407511) false = box10661_12_gram4_left := by decide +kernel

private def box10661_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram4_run0 0 0 3 4 (77154861407511) true).map Grid.toRows)
private def box10661_12_gram4_right : Option (Grid 12) := box10661_12_gram4_rightRows.map Grid.ofRows
private theorem box10661_12_gram4_right_eq : splitChild? row10661Orientation.signs box10661_12_gram4_run0 0 0 3 4 (77154861407511) true = box10661_12_gram4_right := by decide +kernel

private def box10661_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram4_left.bind (run row10661Orientation.signs 7 0x6074648340836073764370434031))).map Grid.toRows)
private def box10661_12_gram5_run0 : Option (Grid 12) := box10661_12_gram5_run0Rows.map Grid.ofRows
private theorem box10661_12_gram5_run0_eq : (box10661_12_gram4_left.bind (run row10661Orientation.signs 7 0x6074648340836073764370434031)) = box10661_12_gram5_run0 := by decide +kernel

private theorem box10661_12_gram5_run : box10661_12_gram4_left.bind (run row10661Orientation.signs 7 0x6074648340836073764370434031) = box10661_12_gram5_run0 :=
  box10661_12_gram5_run0_eq

def box10661_12_gram5 : Tree 12 := .close 7 0x6074648340836073764370434031
private theorem box10661_12_gram5_checked : box10661_12_gram5.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10661_12_gram5_run (by decide +kernel)

private def box10661_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram4_right.bind (run row10661Orientation.signs 32 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470617087403240213087a9a397a7964296617460749873706365436032769164706170874053403240421042965384618450846074649370638043704360434031))).map Grid.toRows)
private def box10661_12_gram6_run0 : Option (Grid 12) := box10661_12_gram6_run0Rows.map Grid.ofRows
private theorem box10661_12_gram6_run0_eq : (box10661_12_gram4_right.bind (run row10661Orientation.signs 32 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470617087403240213087a9a397a7964296617460749873706365436032769164706170874053403240421042965384618450846074649370638043704360434031)) = box10661_12_gram6_run0 := by decide +kernel

private def box10661_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram6_run0.bind (run row10661Orientation.signs 32 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470))).map Grid.toRows)
private def box10661_12_gram6_run32 : Option (Grid 12) := box10661_12_gram6_run32Rows.map Grid.ofRows
private theorem box10661_12_gram6_run32_eq : (box10661_12_gram6_run0.bind (run row10661Orientation.signs 32 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470)) = box10661_12_gram6_run32 := by decide +kernel

private def box10661_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram6_run32.bind (run row10661Orientation.signs 32 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540))).map Grid.toRows)
private def box10661_12_gram6_run64 : Option (Grid 12) := box10661_12_gram6_run64Rows.map Grid.ofRows
private theorem box10661_12_gram6_run64_eq : (box10661_12_gram6_run32.bind (run row10661Orientation.signs 32 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540)) = box10661_12_gram6_run64 := by decide +kernel

private def box10661_12_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram6_run64.bind (run row10661Orientation.signs 8 0xa976a7b5a794a6947463764364707460))).map Grid.toRows)
private def box10661_12_gram6_run96 : Option (Grid 12) := box10661_12_gram6_run96Rows.map Grid.ofRows
private theorem box10661_12_gram6_run96_eq : (box10661_12_gram6_run64.bind (run row10661Orientation.signs 8 0xa976a7b5a794a6947463764364707460)) = box10661_12_gram6_run96 := by decide +kernel

private theorem box10661_12_gram6_run : box10661_12_gram4_right.bind (run row10661Orientation.signs 104 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470617087403240213087a9a397a7964296617460749873706365436032769164706170874053403240421042965384618450846074649370638043704360434031) = box10661_12_gram6_run96 :=
  run_from_eq row10661Orientation.signs 32 72 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470617087403240213087a9a397a7964296617460749873706365436032769164706170874053403240421042965384618450846074649370638043704360434031 box10661_12_gram6_run0_eq (run_from_eq row10661Orientation.signs 32 40 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470 box10661_12_gram6_run32_eq (run_from_eq row10661Orientation.signs 32 8 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540 box10661_12_gram6_run64_eq (box10661_12_gram6_run96_eq)))

def box10661_12_gram6 : Tree 12 := .close 104 0xa976a7b5a794a69474637643647074607640a5407540632075ba74a9a5b7a796a076a7b5607470635062603274607640a540754065403240a5b7a7964276a0766074a763506260326470427076407540724032404276607472546543506260327691a041423164706170754053403240213042104296a09490846174607471839873a163706387435062603276916470617087403240213087a9a397a7964296617460749873706365436032769164706170874053403240421042965384618450846074649370638043704360434031
private theorem box10661_12_gram6_checked : box10661_12_gram6.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box10661_12_gram6_run (by decide +kernel)

def box10661_12_gram4 : Tree 12 := .split 14 0x603232602130a3967263603276913260639761847693649361939263 3 4 (77154861407511) box10661_12_gram5 box10661_12_gram6
private theorem box10661_12_gram4_checked : box10661_12_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10661_12_gram4_run box10661_12_gram4_left_eq box10661_12_gram4_right_eq box10661_12_gram5_checked box10661_12_gram6_checked

private def box10661_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram3_right.bind (run row10661Orientation.signs 2 0x70939031))).map Grid.toRows)
private def box10661_12_gram7_run0 : Option (Grid 12) := box10661_12_gram7_run0Rows.map Grid.ofRows
private theorem box10661_12_gram7_run0_eq : (box10661_12_gram3_right.bind (run row10661Orientation.signs 2 0x70939031)) = box10661_12_gram7_run0 := by decide +kernel

private theorem box10661_12_gram7_run : box10661_12_gram3_right.bind (run row10661Orientation.signs 2 0x70939031) = box10661_12_gram7_run0 :=
  box10661_12_gram7_run0_eq

private def box10661_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram7_run0 0 0 3 4 (77154861407511) false).map Grid.toRows)
private def box10661_12_gram7_left : Option (Grid 12) := box10661_12_gram7_leftRows.map Grid.ofRows
private theorem box10661_12_gram7_left_eq : splitChild? row10661Orientation.signs box10661_12_gram7_run0 0 0 3 4 (77154861407511) false = box10661_12_gram7_left := by decide +kernel

private def box10661_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_12_gram7_run0 0 0 3 4 (77154861407511) true).map Grid.toRows)
private def box10661_12_gram7_right : Option (Grid 12) := box10661_12_gram7_rightRows.map Grid.ofRows
private theorem box10661_12_gram7_right_eq : splitChild? row10661Orientation.signs box10661_12_gram7_run0 0 0 3 4 (77154861407511) true = box10661_12_gram7_right := by decide +kernel

private def box10661_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram7_left.bind (run row10661Orientation.signs 2 0x70434031))).map Grid.toRows)
private def box10661_12_gram8_run0 : Option (Grid 12) := box10661_12_gram8_run0Rows.map Grid.ofRows
private theorem box10661_12_gram8_run0_eq : (box10661_12_gram7_left.bind (run row10661Orientation.signs 2 0x70434031)) = box10661_12_gram8_run0 := by decide +kernel

private theorem box10661_12_gram8_run : box10661_12_gram7_left.bind (run row10661Orientation.signs 2 0x70434031) = box10661_12_gram8_run0 :=
  box10661_12_gram8_run0_eq

def box10661_12_gram8 : Tree 12 := .close 2 0x70434031
private theorem box10661_12_gram8_checked : box10661_12_gram8.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box10661_12_gram8_run (by decide +kernel)

private def box10661_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram7_right.bind (run row10661Orientation.signs 7 0x9341439091309073904370434031))).map Grid.toRows)
private def box10661_12_gram9_run0 : Option (Grid 12) := box10661_12_gram9_run0Rows.map Grid.ofRows
private theorem box10661_12_gram9_run0_eq : (box10661_12_gram7_right.bind (run row10661Orientation.signs 7 0x9341439091309073904370434031)) = box10661_12_gram9_run0 := by decide +kernel

private theorem box10661_12_gram9_run : box10661_12_gram7_right.bind (run row10661Orientation.signs 7 0x9341439091309073904370434031) = box10661_12_gram9_run0 :=
  box10661_12_gram9_run0_eq

def box10661_12_gram9 : Tree 12 := .close 7 0x9341439091309073904370434031
private theorem box10661_12_gram9_checked : box10661_12_gram9.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box10661_12_gram9_run (by decide +kernel)

def box10661_12_gram7 : Tree 12 := .split 2 0x70939031 3 4 (77154861407511) box10661_12_gram8 box10661_12_gram9
private theorem box10661_12_gram7_checked : box10661_12_gram7.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box10661_12_gram7_run box10661_12_gram7_left_eq box10661_12_gram7_right_eq box10661_12_gram8_checked box10661_12_gram9_checked

def box10661_12_gram3 : Tree 12 := .split 3 0x438081434031 3 9 (-74831993377562) box10661_12_gram4 box10661_12_gram7
private theorem box10661_12_gram3_checked : box10661_12_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box10661_12_gram3_run box10661_12_gram3_left_eq box10661_12_gram3_right_eq box10661_12_gram4_checked box10661_12_gram7_checked

private def box10661_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram2_right.bind (run row10661Orientation.signs 32 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a198618460849874718387436543814380437043603276914031647061703260874053407630431053846184608450848143714380437043603240313260431060846032403132604310649340314310))).map Grid.toRows)
private def box10661_12_gram10_run0 : Option (Grid 12) := box10661_12_gram10_run0Rows.map Grid.ofRows
private theorem box10661_12_gram10_run0_eq : (box10661_12_gram2_right.bind (run row10661Orientation.signs 32 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a198618460849874718387436543814380437043603276914031647061703260874053407630431053846184608450848143714380437043603240313260431060846032403132604310649340314310)) = box10661_12_gram10_run0 := by decide +kernel

private def box10661_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram10_run0.bind (run row10661Orientation.signs 32 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a1986184608498747183874365438143))).map Grid.toRows)
private def box10661_12_gram10_run32 : Option (Grid 12) := box10661_12_gram10_run32Rows.map Grid.ofRows
private theorem box10661_12_gram10_run32_eq : (box10661_12_gram10_run0.bind (run row10661Orientation.signs 32 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a1986184608498747183874365438143)) = box10661_12_gram10_run32 := by decide +kernel

private def box10661_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_12_gram10_run32.bind (run row10661Orientation.signs 6 0x75baa5b7a796a7b5a6947643))).map Grid.toRows)
private def box10661_12_gram10_run64 : Option (Grid 12) := box10661_12_gram10_run64Rows.map Grid.ofRows
private theorem box10661_12_gram10_run64_eq : (box10661_12_gram10_run32.bind (run row10661Orientation.signs 6 0x75baa5b7a796a7b5a6947643)) = box10661_12_gram10_run64 := by decide +kernel

private theorem box10661_12_gram10_run : box10661_12_gram2_right.bind (run row10661Orientation.signs 70 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a198618460849874718387436543814380437043603276914031647061703260874053407630431053846184608450848143714380437043603240313260431060846032403132604310649340314310) = box10661_12_gram10_run64 :=
  run_from_eq row10661Orientation.signs 32 38 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a198618460849874718387436543814380437043603276914031647061703260874053407630431053846184608450848143714380437043603240313260431060846032403132604310649340314310 box10661_12_gram10_run0_eq (run_from_eq row10661Orientation.signs 32 6 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a1986184608498747183874365438143 box10661_12_gram10_run32_eq (box10661_12_gram10_run64_eq))

def box10661_12_gram10 : Tree 12 := .close 70 0x75baa5b7a796a7b5a6947643648064707640a540754063204310a076a09490846084804370435062603276919871a761a04140316470617032604310a198618460849874718387436543814380437043603276914031647061703260874053407630431053846184608450848143714380437043603240313260431060846032403132604310649340314310
private theorem box10661_12_gram10_checked : box10661_12_gram10.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_12_gram10_run (by decide +kernel)

def box10661_12_gram2 : Tree 12 := .split 9 0x403143804310403143804310403143804031 3 4 (101006904872563) box10661_12_gram3 box10661_12_gram10
private theorem box10661_12_gram2_checked : box10661_12_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_12_gram2_run box10661_12_gram2_left_eq box10661_12_gram2_right_eq box10661_12_gram3_checked box10661_12_gram10_checked

def box10661_12_gram0 : Tree 12 := .split 2 0x98a69063 3 9 (-119787614801521) box10661_12_gram1 box10661_12_gram2
private theorem box10661_12_gram0_checked : box10661_12_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_12_start = true :=
  Tree.checkToFrom_split_eq box10661_12_gram0_run box10661_12_gram0_left_eq box10661_12_gram0_right_eq box10661_12_gram1_checked box10661_12_gram2_checked

def box10661_12 : CoherenceTree 12 := .box box10661_12_gram0

theorem box10661_12_checked : box10661_12.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10661_12_gram0)
    box10661_12_start_eq box10661_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
