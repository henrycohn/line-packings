module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10661Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10661 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10661_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10661Pattern row10661Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10661_11_start : Option (Grid 12) := box10661_11_startRows.map Grid.ofRows
private theorem box10661_11_start_eq : (some (angleStart row10661Pattern row10661Cuts (208959985835573, 209329421742506))) = box10661_11_start := by decide +kernel

private def box10661_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_start.bind (run row10661Orientation.signs 3 0x98a672639063))).map Grid.toRows)
private def box10661_11_gram0_run0 : Option (Grid 12) := box10661_11_gram0_run0Rows.map Grid.ofRows
private theorem box10661_11_gram0_run0_eq : (box10661_11_start.bind (run row10661Orientation.signs 3 0x98a672639063)) = box10661_11_gram0_run0 := by decide +kernel

private theorem box10661_11_gram0_run : box10661_11_start.bind (run row10661Orientation.signs 3 0x98a672639063) = box10661_11_gram0_run0 :=
  box10661_11_gram0_run0_eq

private def box10661_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram0_run0 0 0 3 9 (-119053892000608) false).map Grid.toRows)
private def box10661_11_gram0_left : Option (Grid 12) := box10661_11_gram0_leftRows.map Grid.ofRows
private theorem box10661_11_gram0_left_eq : splitChild? row10661Orientation.signs box10661_11_gram0_run0 0 0 3 9 (-119053892000608) false = box10661_11_gram0_left := by decide +kernel

private def box10661_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram0_run0 0 0 3 9 (-119053892000608) true).map Grid.toRows)
private def box10661_11_gram0_right : Option (Grid 12) := box10661_11_gram0_rightRows.map Grid.ofRows
private theorem box10661_11_gram0_right_eq : splitChild? row10661Orientation.signs box10661_11_gram0_run0 0 0 3 9 (-119053892000608) true = box10661_11_gram0_right := by decide +kernel

private def box10661_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram0_left.bind (run row10661Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10661_11_gram1_run0 : Option (Grid 12) := box10661_11_gram1_run0Rows.map Grid.ofRows
private theorem box10661_11_gram1_run0_eq : (box10661_11_gram0_left.bind (run row10661Orientation.signs 1 0x6397)) = box10661_11_gram1_run0 := by decide +kernel

private theorem box10661_11_gram1_run : box10661_11_gram0_left.bind (run row10661Orientation.signs 1 0x6397) = box10661_11_gram1_run0 :=
  box10661_11_gram1_run0_eq

def box10661_11_gram1 : Tree 12 := .close 1 0x6397
private theorem box10661_11_gram1_checked : box10661_11_gram1.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box10661_11_gram1_run (by decide +kernel)

private def box10661_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram0_right.bind (run row10661Orientation.signs 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031))).map Grid.toRows)
private def box10661_11_gram2_run0 : Option (Grid 12) := box10661_11_gram2_run0Rows.map Grid.ofRows
private theorem box10661_11_gram2_run0_eq : (box10661_11_gram0_right.bind (run row10661Orientation.signs 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031)) = box10661_11_gram2_run0 := by decide +kernel

private theorem box10661_11_gram2_run : box10661_11_gram0_right.bind (run row10661Orientation.signs 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031) = box10661_11_gram2_run0 :=
  box10661_11_gram2_run0_eq

private def box10661_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram2_run0 0 0 3 4 (100065293295793) false).map Grid.toRows)
private def box10661_11_gram2_left : Option (Grid 12) := box10661_11_gram2_leftRows.map Grid.ofRows
private theorem box10661_11_gram2_left_eq : splitChild? row10661Orientation.signs box10661_11_gram2_run0 0 0 3 4 (100065293295793) false = box10661_11_gram2_left := by decide +kernel

private def box10661_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram2_run0 0 0 3 4 (100065293295793) true).map Grid.toRows)
private def box10661_11_gram2_right : Option (Grid 12) := box10661_11_gram2_rightRows.map Grid.ofRows
private theorem box10661_11_gram2_right_eq : splitChild? row10661Orientation.signs box10661_11_gram2_run0 0 0 3 4 (100065293295793) true = box10661_11_gram2_right := by decide +kernel

private def box10661_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram2_left.bind (run row10661Orientation.signs 3 0x438081434031))).map Grid.toRows)
private def box10661_11_gram3_run0 : Option (Grid 12) := box10661_11_gram3_run0Rows.map Grid.ofRows
private theorem box10661_11_gram3_run0_eq : (box10661_11_gram2_left.bind (run row10661Orientation.signs 3 0x438081434031)) = box10661_11_gram3_run0 := by decide +kernel

private theorem box10661_11_gram3_run : box10661_11_gram2_left.bind (run row10661Orientation.signs 3 0x438081434031) = box10661_11_gram3_run0 :=
  box10661_11_gram3_run0_eq

private def box10661_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram3_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
private def box10661_11_gram3_left : Option (Grid 12) := box10661_11_gram3_leftRows.map Grid.ofRows
private theorem box10661_11_gram3_left_eq : splitChild? row10661Orientation.signs box10661_11_gram3_run0 0 0 3 9 (-73916127129659) false = box10661_11_gram3_left := by decide +kernel

private def box10661_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram3_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
private def box10661_11_gram3_right : Option (Grid 12) := box10661_11_gram3_rightRows.map Grid.ofRows
private theorem box10661_11_gram3_right_eq : splitChild? row10661Orientation.signs box10661_11_gram3_run0 0 0 3 9 (-73916127129659) true = box10661_11_gram3_right := by decide +kernel

private def box10661_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram3_left.bind (run row10661Orientation.signs 16 0x213060323260a397a796603276913260a3966184608487937693649361939263))).map Grid.toRows)
private def box10661_11_gram4_run0 : Option (Grid 12) := box10661_11_gram4_run0Rows.map Grid.ofRows
private theorem box10661_11_gram4_run0_eq : (box10661_11_gram3_left.bind (run row10661Orientation.signs 16 0x213060323260a397a796603276913260a3966184608487937693649361939263)) = box10661_11_gram4_run0 := by decide +kernel

private theorem box10661_11_gram4_run : box10661_11_gram3_left.bind (run row10661Orientation.signs 16 0x213060323260a397a796603276913260a3966184608487937693649361939263) = box10661_11_gram4_run0 :=
  box10661_11_gram4_run0_eq

private def box10661_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram4_run0 0 0 3 4 (76313237813578) false).map Grid.toRows)
private def box10661_11_gram4_left : Option (Grid 12) := box10661_11_gram4_leftRows.map Grid.ofRows
private theorem box10661_11_gram4_left_eq : splitChild? row10661Orientation.signs box10661_11_gram4_run0 0 0 3 4 (76313237813578) false = box10661_11_gram4_left := by decide +kernel

private def box10661_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram4_run0 0 0 3 4 (76313237813578) true).map Grid.toRows)
private def box10661_11_gram4_right : Option (Grid 12) := box10661_11_gram4_rightRows.map Grid.ofRows
private theorem box10661_11_gram4_right_eq : splitChild? row10661Orientation.signs box10661_11_gram4_run0 0 0 3 4 (76313237813578) true = box10661_11_gram4_right := by decide +kernel

private def box10661_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram4_left.bind (run row10661Orientation.signs 5 0x60744083607376437043))).map Grid.toRows)
private def box10661_11_gram5_run0 : Option (Grid 12) := box10661_11_gram5_run0Rows.map Grid.ofRows
private theorem box10661_11_gram5_run0_eq : (box10661_11_gram4_left.bind (run row10661Orientation.signs 5 0x60744083607376437043)) = box10661_11_gram5_run0 := by decide +kernel

private theorem box10661_11_gram5_run : box10661_11_gram4_left.bind (run row10661Orientation.signs 5 0x60744083607376437043) = box10661_11_gram5_run0 :=
  box10661_11_gram5_run0_eq

def box10661_11_gram5 : Tree 12 := .close 5 0x60744083607376437043
private theorem box10661_11_gram5_checked : box10661_11_gram5.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10661_11_gram5_run (by decide +kernel)

private def box10661_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram4_right.bind (run row10661Orientation.signs 32 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a09490846174607471839873a16370638743654350626032769164706170217087405340324072304210429653846184508460746493706365438043704360434031))).map Grid.toRows)
private def box10661_11_gram6_run0 : Option (Grid 12) := box10661_11_gram6_run0Rows.map Grid.ofRows
private theorem box10661_11_gram6_run0_eq : (box10661_11_gram4_right.bind (run row10661Orientation.signs 32 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a09490846174607471839873a16370638743654350626032769164706170217087405340324072304210429653846184508460746493706365438043704360434031)) = box10661_11_gram6_run0 := by decide +kernel

private def box10661_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram6_run0.bind (run row10661Orientation.signs 32 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a094))).map Grid.toRows)
private def box10661_11_gram6_run32 : Option (Grid 12) := box10661_11_gram6_run32Rows.map Grid.ofRows
private theorem box10661_11_gram6_run32_eq : (box10661_11_gram6_run0.bind (run row10661Orientation.signs 32 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a094)) = box10661_11_gram6_run32 := by decide +kernel

private def box10661_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram6_run32.bind (run row10661Orientation.signs 14 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a076))).map Grid.toRows)
private def box10661_11_gram6_run64 : Option (Grid 12) := box10661_11_gram6_run64Rows.map Grid.ofRows
private theorem box10661_11_gram6_run64_eq : (box10661_11_gram6_run32.bind (run row10661Orientation.signs 14 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a076)) = box10661_11_gram6_run64 := by decide +kernel

private theorem box10661_11_gram6_run : box10661_11_gram4_right.bind (run row10661Orientation.signs 78 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a09490846174607471839873a16370638743654350626032769164706170217087405340324072304210429653846184508460746493706365438043704360434031) = box10661_11_gram6_run64 :=
  run_from_eq row10661Orientation.signs 32 46 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a09490846174607471839873a16370638743654350626032769164706170217087405340324072304210429653846184508460746493706365438043704360434031 box10661_11_gram6_run0_eq (run_from_eq row10661Orientation.signs 32 14 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a094 box10661_11_gram6_run32_eq (box10661_11_gram6_run64_eq))

def box10661_11_gram6 : Tree 12 := .close 78 0xa7b5a79474637643647074607640a5407540632075baa5b7a796a0766074a763706350626032647074607640a5407540654032404210a3974276a076607472547063506260327691a041647061707540324021304210a7964296a09490846174607471839873a16370638743654350626032769164706170217087405340324072304210429653846184508460746493706365438043704360434031
private theorem box10661_11_gram6_checked : box10661_11_gram6.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box10661_11_gram6_run (by decide +kernel)

def box10661_11_gram4 : Tree 12 := .split 16 0x213060323260a397a796603276913260a3966184608487937693649361939263 3 4 (76313237813578) box10661_11_gram5 box10661_11_gram6
private theorem box10661_11_gram4_checked : box10661_11_gram4.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10661_11_gram4_run box10661_11_gram4_left_eq box10661_11_gram4_right_eq box10661_11_gram5_checked box10661_11_gram6_checked

private def box10661_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram3_right.bind (run row10661Orientation.signs 3 0x649370939031))).map Grid.toRows)
private def box10661_11_gram7_run0 : Option (Grid 12) := box10661_11_gram7_run0Rows.map Grid.ofRows
private theorem box10661_11_gram7_run0_eq : (box10661_11_gram3_right.bind (run row10661Orientation.signs 3 0x649370939031)) = box10661_11_gram7_run0 := by decide +kernel

private theorem box10661_11_gram7_run : box10661_11_gram3_right.bind (run row10661Orientation.signs 3 0x649370939031) = box10661_11_gram7_run0 :=
  box10661_11_gram7_run0_eq

private def box10661_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram7_run0 0 0 3 4 (76313237813578) false).map Grid.toRows)
private def box10661_11_gram7_left : Option (Grid 12) := box10661_11_gram7_leftRows.map Grid.ofRows
private theorem box10661_11_gram7_left_eq : splitChild? row10661Orientation.signs box10661_11_gram7_run0 0 0 3 4 (76313237813578) false = box10661_11_gram7_left := by decide +kernel

private def box10661_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10661Orientation.signs box10661_11_gram7_run0 0 0 3 4 (76313237813578) true).map Grid.toRows)
private def box10661_11_gram7_right : Option (Grid 12) := box10661_11_gram7_rightRows.map Grid.ofRows
private theorem box10661_11_gram7_right_eq : splitChild? row10661Orientation.signs box10661_11_gram7_run0 0 0 3 4 (76313237813578) true = box10661_11_gram7_right := by decide +kernel

private def box10661_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram7_left.bind (run row10661Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10661_11_gram8_run0 : Option (Grid 12) := box10661_11_gram8_run0Rows.map Grid.ofRows
private theorem box10661_11_gram8_run0_eq : (box10661_11_gram7_left.bind (run row10661Orientation.signs 1 0x7043)) = box10661_11_gram8_run0 := by decide +kernel

private theorem box10661_11_gram8_run : box10661_11_gram7_left.bind (run row10661Orientation.signs 1 0x7043) = box10661_11_gram8_run0 :=
  box10661_11_gram8_run0_eq

def box10661_11_gram8 : Tree 12 := .close 1 0x7043
private theorem box10661_11_gram8_checked : box10661_11_gram8.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box10661_11_gram8_run (by decide +kernel)

private def box10661_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram7_right.bind (run row10661Orientation.signs 8 0x63206094648390739043704360434031))).map Grid.toRows)
private def box10661_11_gram9_run0 : Option (Grid 12) := box10661_11_gram9_run0Rows.map Grid.ofRows
private theorem box10661_11_gram9_run0_eq : (box10661_11_gram7_right.bind (run row10661Orientation.signs 8 0x63206094648390739043704360434031)) = box10661_11_gram9_run0 := by decide +kernel

private theorem box10661_11_gram9_run : box10661_11_gram7_right.bind (run row10661Orientation.signs 8 0x63206094648390739043704360434031) = box10661_11_gram9_run0 :=
  box10661_11_gram9_run0_eq

def box10661_11_gram9 : Tree 12 := .close 8 0x63206094648390739043704360434031
private theorem box10661_11_gram9_checked : box10661_11_gram9.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box10661_11_gram9_run (by decide +kernel)

def box10661_11_gram7 : Tree 12 := .split 3 0x649370939031 3 4 (76313237813578) box10661_11_gram8 box10661_11_gram9
private theorem box10661_11_gram7_checked : box10661_11_gram7.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box10661_11_gram7_run box10661_11_gram7_left_eq box10661_11_gram7_right_eq box10661_11_gram8_checked box10661_11_gram9_checked

def box10661_11_gram3 : Tree 12 := .split 3 0x438081434031 3 9 (-73916127129659) box10661_11_gram4 box10661_11_gram7
private theorem box10661_11_gram3_checked : box10661_11_gram3.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box10661_11_gram3_run box10661_11_gram3_left_eq box10661_11_gram3_right_eq box10661_11_gram4_checked box10661_11_gram7_checked

private def box10661_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram2_right.bind (run row10661Orientation.signs 32 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a6946184608471835183726387437643654381438043704350626032403164806470746032607640754065405340213063204310648753846084874380437043506260327691403164706170326087407630431061846084654381437143804370436032403132605340431053846084508480436032403132604310649340314310))).map Grid.toRows)
private def box10661_11_gram10_run0 : Option (Grid 12) := box10661_11_gram10_run0Rows.map Grid.ofRows
private theorem box10661_11_gram10_run0_eq : (box10661_11_gram2_right.bind (run row10661Orientation.signs 32 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a6946184608471835183726387437643654381438043704350626032403164806470746032607640754065405340213063204310648753846084874380437043506260327691403164706170326087407630431061846084654381437143804370436032403132605340431053846084508480436032403132604310649340314310)) = box10661_11_gram10_run0 := by decide +kernel

private def box10661_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram10_run0.bind (run row10661Orientation.signs 32 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a69461846084718351837263874376436543814380437043506260324031648064707460326076407540654053402130632043106487538460848743804370435062))).map Grid.toRows)
private def box10661_11_gram10_run32 : Option (Grid 12) := box10661_11_gram10_run32Rows.map Grid.ofRows
private theorem box10661_11_gram10_run32_eq : (box10661_11_gram10_run0.bind (run row10661Orientation.signs 32 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a69461846084718351837263874376436543814380437043506260324031648064707460326076407540654053402130632043106487538460848743804370435062)) = box10661_11_gram10_run32 := by decide +kernel

private def box10661_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10661_11_gram10_run32.bind (run row10661Orientation.signs 19 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a694))).map Grid.toRows)
private def box10661_11_gram10_run64 : Option (Grid 12) := box10661_11_gram10_run64Rows.map Grid.ofRows
private theorem box10661_11_gram10_run64_eq : (box10661_11_gram10_run32.bind (run row10661Orientation.signs 19 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a694)) = box10661_11_gram10_run64 := by decide +kernel

private theorem box10661_11_gram10_run : box10661_11_gram2_right.bind (run row10661Orientation.signs 83 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a6946184608471835183726387437643654381438043704350626032403164806470746032607640754065405340213063204310648753846084874380437043506260327691403164706170326087407630431061846084654381437143804370436032403132605340431053846084508480436032403132604310649340314310) = box10661_11_gram10_run64 :=
  run_from_eq row10661Orientation.signs 32 51 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a6946184608471835183726387437643654381438043704350626032403164806470746032607640754065405340213063204310648753846084874380437043506260327691403164706170326087407630431061846084654381437143804370436032403132605340431053846084508480436032403132604310649340314310 box10661_11_gram10_run0_eq (run_from_eq row10661Orientation.signs 32 19 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a69461846084718351837263874376436543814380437043506260324031648064707460326076407540654053402130632043106487538460848743804370435062 box10661_11_gram10_run32_eq (box10661_11_gram10_run64_eq))

def box10661_11_gram10 : Tree 12 := .close 83 0x74527261725142315480518051704260613021306320321075baa5b7a796a58642762176a6946184608471835183726387437643654381438043704350626032403164806470746032607640754065405340213063204310648753846084874380437043506260327691403164706170326087407630431061846084654381437143804370436032403132605340431053846084508480436032403132604310649340314310
private theorem box10661_11_gram10_checked : box10661_11_gram10.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box10661_11_gram10_run (by decide +kernel)

def box10661_11_gram2 : Tree 12 := .split 21 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804031 3 4 (100065293295793) box10661_11_gram3 box10661_11_gram10
private theorem box10661_11_gram2_checked : box10661_11_gram2.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10661_11_gram2_run box10661_11_gram2_left_eq box10661_11_gram2_right_eq box10661_11_gram3_checked box10661_11_gram10_checked

def box10661_11_gram0 : Tree 12 := .split 3 0x98a672639063 3 9 (-119053892000608) box10661_11_gram1 box10661_11_gram2
private theorem box10661_11_gram0_checked : box10661_11_gram0.checkToFrom row10661Orientation.signs (fun _ => false) box10661_11_start = true :=
  Tree.checkToFrom_split_eq box10661_11_gram0_run box10661_11_gram0_left_eq box10661_11_gram0_right_eq box10661_11_gram1_checked box10661_11_gram2_checked

def box10661_11 : CoherenceTree 12 := .box box10661_11_gram0

theorem box10661_11_checked : box10661_11.withAngles row10661Pattern row10661Orientation.signs row10661Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10661Pattern) (s := row10661Orientation.signs) (cuts := row10661Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10661_11_gram0)
    box10661_11_start_eq box10661_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
