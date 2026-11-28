module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram364_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram370_run0 : Option (Grid 12) := box27686_25_gram370_run0Rows.map Grid.ofRows
private theorem box27686_25_gram370_run0_eq : (box27686_25_gram364_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram370_run0 := by decide +kernel

private theorem box27686_25_gram370_run : box27686_25_gram364_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram370_run0 :=
  box27686_25_gram370_run0_eq

private def box27686_25_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram370_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram370_left : Option (Grid 12) := box27686_25_gram370_leftRows.map Grid.ofRows
private theorem box27686_25_gram370_left_eq : splitChild? row27686Orientation.signs box27686_25_gram370_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram370_left := by decide +kernel

private def box27686_25_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram370_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram370_right : Option (Grid 12) := box27686_25_gram370_rightRows.map Grid.ofRows
private theorem box27686_25_gram370_right_eq : splitChild? row27686Orientation.signs box27686_25_gram370_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram370_right := by decide +kernel

private def box27686_25_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram370_left.bind (run row27686Orientation.signs 3 0x9143a4714371))).map Grid.toRows)
private def box27686_25_gram371_run0 : Option (Grid 12) := box27686_25_gram371_run0Rows.map Grid.ofRows
private theorem box27686_25_gram371_run0_eq : (box27686_25_gram370_left.bind (run row27686Orientation.signs 3 0x9143a4714371)) = box27686_25_gram371_run0 := by decide +kernel

private theorem box27686_25_gram371_run : box27686_25_gram370_left.bind (run row27686Orientation.signs 3 0x9143a4714371) = box27686_25_gram371_run0 :=
  box27686_25_gram371_run0_eq

private def box27686_25_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram371_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram371_left : Option (Grid 12) := box27686_25_gram371_leftRows.map Grid.ofRows
private theorem box27686_25_gram371_left_eq : splitChild? row27686Orientation.signs box27686_25_gram371_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram371_left := by decide +kernel

private def box27686_25_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram371_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram371_right : Option (Grid 12) := box27686_25_gram371_rightRows.map Grid.ofRows
private theorem box27686_25_gram371_right_eq : splitChild? row27686Orientation.signs box27686_25_gram371_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram371_right := by decide +kernel

private def box27686_25_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram371_left.bind (run row27686Orientation.signs 9 0x974198319140403187a39143a37143717031))).map Grid.toRows)
private def box27686_25_gram372_run0 : Option (Grid 12) := box27686_25_gram372_run0Rows.map Grid.ofRows
private theorem box27686_25_gram372_run0_eq : (box27686_25_gram371_left.bind (run row27686Orientation.signs 9 0x974198319140403187a39143a37143717031)) = box27686_25_gram372_run0 := by decide +kernel

private theorem box27686_25_gram372_run : box27686_25_gram371_left.bind (run row27686Orientation.signs 9 0x974198319140403187a39143a37143717031) = box27686_25_gram372_run0 :=
  box27686_25_gram372_run0_eq

private def box27686_25_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram372_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram372_left : Option (Grid 12) := box27686_25_gram372_leftRows.map Grid.ofRows
private theorem box27686_25_gram372_left_eq : splitChild? row27686Orientation.signs box27686_25_gram372_run0 0 0 1 10 (106521794291261) false = box27686_25_gram372_left := by decide +kernel

private def box27686_25_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram372_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram372_right : Option (Grid 12) := box27686_25_gram372_rightRows.map Grid.ofRows
private theorem box27686_25_gram372_right_eq : splitChild? row27686Orientation.signs box27686_25_gram372_run0 0 0 1 10 (106521794291261) true = box27686_25_gram372_right := by decide +kernel

private def box27686_25_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram372_left.bind (run row27686Orientation.signs 15 0x8174849387a143919174817484939783987387a1981097838173807387a1))).map Grid.toRows)
private def box27686_25_gram373_run0 : Option (Grid 12) := box27686_25_gram373_run0Rows.map Grid.ofRows
private theorem box27686_25_gram373_run0_eq : (box27686_25_gram372_left.bind (run row27686Orientation.signs 15 0x8174849387a143919174817484939783987387a1981097838173807387a1)) = box27686_25_gram373_run0 := by decide +kernel

private theorem box27686_25_gram373_run : box27686_25_gram372_left.bind (run row27686Orientation.signs 15 0x8174849387a143919174817484939783987387a1981097838173807387a1) = box27686_25_gram373_run0 :=
  box27686_25_gram373_run0_eq

def box27686_25_gram373 : Tree 12 := .close 15 0x8174849387a143919174817484939783987387a1981097838173807387a1
private theorem box27686_25_gram373_checked : box27686_25_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram373_run (by decide +kernel)

private def box27686_25_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram372_right.bind (run row27686Orientation.signs 10 0x849398408493984084938473807387a187a3a371))).map Grid.toRows)
private def box27686_25_gram374_run0 : Option (Grid 12) := box27686_25_gram374_run0Rows.map Grid.ofRows
private theorem box27686_25_gram374_run0_eq : (box27686_25_gram372_right.bind (run row27686Orientation.signs 10 0x849398408493984084938473807387a187a3a371)) = box27686_25_gram374_run0 := by decide +kernel

private theorem box27686_25_gram374_run : box27686_25_gram372_right.bind (run row27686Orientation.signs 10 0x849398408493984084938473807387a187a3a371) = box27686_25_gram374_run0 :=
  box27686_25_gram374_run0_eq

private def box27686_25_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram374_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram374_left : Option (Grid 12) := box27686_25_gram374_leftRows.map Grid.ofRows
private theorem box27686_25_gram374_left_eq : splitChild? row27686Orientation.signs box27686_25_gram374_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram374_left := by decide +kernel

private def box27686_25_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram374_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram374_right : Option (Grid 12) := box27686_25_gram374_rightRows.map Grid.ofRows
private theorem box27686_25_gram374_right_eq : splitChild? row27686Orientation.signs box27686_25_gram374_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram374_right := by decide +kernel

private def box27686_25_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram374_left.bind (run row27686Orientation.signs 20 0xa08480a3849380918471a341a04140319810a09487a380a3a983a0739143a471a371437170319840))).map Grid.toRows)
private def box27686_25_gram375_run0 : Option (Grid 12) := box27686_25_gram375_run0Rows.map Grid.ofRows
private theorem box27686_25_gram375_run0_eq : (box27686_25_gram374_left.bind (run row27686Orientation.signs 20 0xa08480a3849380918471a341a04140319810a09487a380a3a983a0739143a471a371437170319840)) = box27686_25_gram375_run0 := by decide +kernel

private theorem box27686_25_gram375_run : box27686_25_gram374_left.bind (run row27686Orientation.signs 20 0xa08480a3849380918471a341a04140319810a09487a380a3a983a0739143a471a371437170319840) = box27686_25_gram375_run0 :=
  box27686_25_gram375_run0_eq

def box27686_25_gram375 : Tree 12 := .close 20 0xa08480a3849380918471a341a04140319810a09487a380a3a983a0739143a471a371437170319840
private theorem box27686_25_gram375_checked : box27686_25_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram375_run (by decide +kernel)

private def box27686_25_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram374_right.bind (run row27686Orientation.signs 26 0xa08480a38493a083a341a041431040a880a4a0948493a9838073809198718471a0414031974087a39143a072a471a37143717031))).map Grid.toRows)
private def box27686_25_gram376_run0 : Option (Grid 12) := box27686_25_gram376_run0Rows.map Grid.ofRows
private theorem box27686_25_gram376_run0_eq : (box27686_25_gram374_right.bind (run row27686Orientation.signs 26 0xa08480a38493a083a341a041431040a880a4a0948493a9838073809198718471a0414031974087a39143a072a471a37143717031)) = box27686_25_gram376_run0 := by decide +kernel

private theorem box27686_25_gram376_run : box27686_25_gram374_right.bind (run row27686Orientation.signs 26 0xa08480a38493a083a341a041431040a880a4a0948493a9838073809198718471a0414031974087a39143a072a471a37143717031) = box27686_25_gram376_run0 :=
  box27686_25_gram376_run0_eq

def box27686_25_gram376 : Tree 12 := .close 26 0xa08480a38493a083a341a041431040a880a4a0948493a9838073809198718471a0414031974087a39143a072a471a37143717031
private theorem box27686_25_gram376_checked : box27686_25_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram374_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram376_run (by decide +kernel)

def box27686_25_gram374 : Tree 12 := .split 10 0x849398408493984084938473807387a187a3a371 1 7 (-106521794291262) box27686_25_gram375 box27686_25_gram376
private theorem box27686_25_gram374_checked : box27686_25_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram372_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram374_run box27686_25_gram374_left_eq box27686_25_gram374_right_eq box27686_25_gram375_checked box27686_25_gram376_checked

def box27686_25_gram372 : Tree 12 := .split 9 0x974198319140403187a39143a37143717031 1 10 (106521794291261) box27686_25_gram373 box27686_25_gram374
private theorem box27686_25_gram372_checked : box27686_25_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram372_run box27686_25_gram372_left_eq box27686_25_gram372_right_eq box27686_25_gram373_checked box27686_25_gram374_checked

private def box27686_25_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram371_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_25_gram377_run0 : Option (Grid 12) := box27686_25_gram377_run0Rows.map Grid.ofRows
private theorem box27686_25_gram377_run0_eq : (box27686_25_gram371_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_25_gram377_run0 := by decide +kernel

private theorem box27686_25_gram377_run : box27686_25_gram371_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_25_gram377_run0 :=
  box27686_25_gram377_run0_eq

private def box27686_25_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram377_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram377_left : Option (Grid 12) := box27686_25_gram377_leftRows.map Grid.ofRows
private theorem box27686_25_gram377_left_eq : splitChild? row27686Orientation.signs box27686_25_gram377_run0 0 0 1 10 (106521794291261) false = box27686_25_gram377_left := by decide +kernel

private def box27686_25_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram377_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram377_right : Option (Grid 12) := box27686_25_gram377_rightRows.map Grid.ofRows
private theorem box27686_25_gram377_right_eq : splitChild? row27686Orientation.signs box27686_25_gram377_run0 0 0 1 10 (106521794291261) true = box27686_25_gram377_right := by decide +kernel

private def box27686_25_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram377_left.bind (run row27686Orientation.signs 14 0x807387a1809181909180981091749783807387a198108173807387a1))).map Grid.toRows)
private def box27686_25_gram378_run0 : Option (Grid 12) := box27686_25_gram378_run0Rows.map Grid.ofRows
private theorem box27686_25_gram378_run0_eq : (box27686_25_gram377_left.bind (run row27686Orientation.signs 14 0x807387a1809181909180981091749783807387a198108173807387a1)) = box27686_25_gram378_run0 := by decide +kernel

private theorem box27686_25_gram378_run : box27686_25_gram377_left.bind (run row27686Orientation.signs 14 0x807387a1809181909180981091749783807387a198108173807387a1) = box27686_25_gram378_run0 :=
  box27686_25_gram378_run0_eq

def box27686_25_gram378 : Tree 12 := .close 14 0x807387a1809181909180981091749783807387a198108173807387a1
private theorem box27686_25_gram378_checked : box27686_25_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram377_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram378_run (by decide +kernel)

private def box27686_25_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram377_right.bind (run row27686Orientation.signs 32 0x71a881a771948793819397839873917387a1973181307194917497839173807387a1809191749783817387a18741817387a184718741817387a1874191738173874184939783984084938471981084a58573807387a1537187a385a175a154a1a471a341))).map Grid.toRows)
private def box27686_25_gram379_run0 : Option (Grid 12) := box27686_25_gram379_run0Rows.map Grid.ofRows
private theorem box27686_25_gram379_run0_eq : (box27686_25_gram377_right.bind (run row27686Orientation.signs 32 0x71a881a771948793819397839873917387a1973181307194917497839173807387a1809191749783817387a18741817387a184718741817387a1874191738173874184939783984084938471981084a58573807387a1537187a385a175a154a1a471a341)) = box27686_25_gram379_run0 := by decide +kernel

private def box27686_25_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram379_run0.bind (run row27686Orientation.signs 18 0x71a881a771948793819397839873917387a1973181307194917497839173807387a18091))).map Grid.toRows)
private def box27686_25_gram379_run32 : Option (Grid 12) := box27686_25_gram379_run32Rows.map Grid.ofRows
private theorem box27686_25_gram379_run32_eq : (box27686_25_gram379_run0.bind (run row27686Orientation.signs 18 0x71a881a771948793819397839873917387a1973181307194917497839173807387a18091)) = box27686_25_gram379_run32 := by decide +kernel

private theorem box27686_25_gram379_run : box27686_25_gram377_right.bind (run row27686Orientation.signs 50 0x71a881a771948793819397839873917387a1973181307194917497839173807387a1809191749783817387a18741817387a184718741817387a1874191738173874184939783984084938471981084a58573807387a1537187a385a175a154a1a471a341) = box27686_25_gram379_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x71a881a771948793819397839873917387a1973181307194917497839173807387a1809191749783817387a18741817387a184718741817387a1874191738173874184939783984084938471981084a58573807387a1537187a385a175a154a1a471a341 box27686_25_gram379_run0_eq (box27686_25_gram379_run32_eq)

def box27686_25_gram379 : Tree 12 := .close 50 0x71a881a771948793819397839873917387a1973181307194917497839173807387a1809191749783817387a18741817387a184718741817387a1874191738173874184939783984084938471981084a58573807387a1537187a385a175a154a1a471a341
private theorem box27686_25_gram379_checked : box27686_25_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram377_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram379_run (by decide +kernel)

def box27686_25_gram377 : Tree 12 := .split 3 0x87a3a3717031 1 10 (106521794291261) box27686_25_gram378 box27686_25_gram379
private theorem box27686_25_gram377_checked : box27686_25_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram377_run box27686_25_gram377_left_eq box27686_25_gram377_right_eq box27686_25_gram378_checked box27686_25_gram379_checked

def box27686_25_gram371 : Tree 12 := .split 3 0x9143a4714371 3 7 (-15735491598025) box27686_25_gram372 box27686_25_gram377
private theorem box27686_25_gram371_checked : box27686_25_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram371_run box27686_25_gram371_left_eq box27686_25_gram371_right_eq box27686_25_gram372_checked box27686_25_gram377_checked

private def box27686_25_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram370_right.bind (run row27686Orientation.signs 7 0x9230a94195414031327054714371))).map Grid.toRows)
private def box27686_25_gram380_run0 : Option (Grid 12) := box27686_25_gram380_run0Rows.map Grid.ofRows
private theorem box27686_25_gram380_run0_eq : (box27686_25_gram370_right.bind (run row27686Orientation.signs 7 0x9230a94195414031327054714371)) = box27686_25_gram380_run0 := by decide +kernel

private theorem box27686_25_gram380_run : box27686_25_gram370_right.bind (run row27686Orientation.signs 7 0x9230a94195414031327054714371) = box27686_25_gram380_run0 :=
  box27686_25_gram380_run0_eq

private def box27686_25_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram380_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram380_left : Option (Grid 12) := box27686_25_gram380_leftRows.map Grid.ofRows
private theorem box27686_25_gram380_left_eq : splitChild? row27686Orientation.signs box27686_25_gram380_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram380_left := by decide +kernel

private def box27686_25_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram380_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram380_right : Option (Grid 12) := box27686_25_gram380_rightRows.map Grid.ofRows
private theorem box27686_25_gram380_right_eq : splitChild? row27686Orientation.signs box27686_25_gram380_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram380_right := by decide +kernel

private def box27686_25_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram380_left.bind (run row27686Orientation.signs 7 0x4031327087a3a073a37143717031))).map Grid.toRows)
private def box27686_25_gram381_run0 : Option (Grid 12) := box27686_25_gram381_run0Rows.map Grid.ofRows
private theorem box27686_25_gram381_run0_eq : (box27686_25_gram380_left.bind (run row27686Orientation.signs 7 0x4031327087a3a073a37143717031)) = box27686_25_gram381_run0 := by decide +kernel

private theorem box27686_25_gram381_run : box27686_25_gram380_left.bind (run row27686Orientation.signs 7 0x4031327087a3a073a37143717031) = box27686_25_gram381_run0 :=
  box27686_25_gram381_run0_eq

private def box27686_25_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram381_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram381_left : Option (Grid 12) := box27686_25_gram381_leftRows.map Grid.ofRows
private theorem box27686_25_gram381_left_eq : splitChild? row27686Orientation.signs box27686_25_gram381_run0 0 0 1 10 (106521794291261) false = box27686_25_gram381_left := by decide +kernel

private def box27686_25_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram381_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram381_right : Option (Grid 12) := box27686_25_gram381_rightRows.map Grid.ofRows
private theorem box27686_25_gram381_right_eq : splitChild? row27686Orientation.signs box27686_25_gram381_run0 0 0 1 10 (106521794291261) true = box27686_25_gram381_right := by decide +kernel

private def box27686_25_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram381_left.bind (run row27686Orientation.signs 32 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173217387a187412130321084938173217387a184a198402130321084938173217380739853954387a1847121303210857384738173217387a175a154a1a4712130))).map Grid.toRows)
private def box27686_25_gram382_run0 : Option (Grid 12) := box27686_25_gram382_run0Rows.map Grid.ofRows
private theorem box27686_25_gram382_run0_eq : (box27686_25_gram381_left.bind (run row27686Orientation.signs 32 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173217387a187412130321084938173217387a184a198402130321084938173217380739853954387a1847121303210857384738173217387a175a154a1a4712130)) = box27686_25_gram382_run0 := by decide +kernel

private def box27686_25_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram382_run0.bind (run row27686Orientation.signs 32 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173))).map Grid.toRows)
private def box27686_25_gram382_run32 : Option (Grid 12) := box27686_25_gram382_run32Rows.map Grid.ofRows
private theorem box27686_25_gram382_run32_eq : (box27686_25_gram382_run0.bind (run row27686Orientation.signs 32 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173)) = box27686_25_gram382_run32 := by decide +kernel

private def box27686_25_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram382_run32.bind (run row27686Orientation.signs 32 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a1))).map Grid.toRows)
private def box27686_25_gram382_run64 : Option (Grid 12) := box27686_25_gram382_run64Rows.map Grid.ofRows
private theorem box27686_25_gram382_run64_eq : (box27686_25_gram382_run32.bind (run row27686Orientation.signs 32 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a1)) = box27686_25_gram382_run64 := by decide +kernel

private def box27686_25_gram382_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram382_run64.bind (run row27686Orientation.signs 1 0xb5a8))).map Grid.toRows)
private def box27686_25_gram382_run96 : Option (Grid 12) := box27686_25_gram382_run96Rows.map Grid.ofRows
private theorem box27686_25_gram382_run96_eq : (box27686_25_gram382_run64.bind (run row27686Orientation.signs 1 0xb5a8)) = box27686_25_gram382_run96 := by decide +kernel

private theorem box27686_25_gram382_run : box27686_25_gram381_left.bind (run row27686Orientation.signs 97 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173217387a187412130321084938173217387a184a198402130321084938173217380739853954387a1847121303210857384738173217387a175a154a1a4712130) = box27686_25_gram382_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173217387a187412130321084938173217387a184a198402130321084938173217380739853954387a1847121303210857384738173217387a175a154a1a4712130 box27686_25_gram382_run0_eq (run_from_eq row27686Orientation.signs 32 33 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173 box27686_25_gram382_run32_eq (run_from_eq row27686Orientation.signs 32 1 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a1 box27686_25_gram382_run64_eq (box27686_25_gram382_run96_eq)))

private def box27686_25_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram382_run96 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram382_left : Option (Grid 12) := box27686_25_gram382_leftRows.map Grid.ofRows
private theorem box27686_25_gram382_left_eq : splitChild? row27686Orientation.signs box27686_25_gram382_run96 0 0 1 7 (-83839848594067) false = box27686_25_gram382_left := by decide +kernel

private def box27686_25_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram382_run96 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram382_right : Option (Grid 12) := box27686_25_gram382_rightRows.map Grid.ofRows
private theorem box27686_25_gram382_right_eq : splitChild? row27686Orientation.signs box27686_25_gram382_run96 0 0 1 7 (-83839848594067) true = box27686_25_gram382_right := by decide +kernel

private def box27686_25_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram382_left.bind (run row27686Orientation.signs 8 0x81a48174849387a184a1a481a4714371))).map Grid.toRows)
private def box27686_25_gram383_run0 : Option (Grid 12) := box27686_25_gram383_run0Rows.map Grid.ofRows
private theorem box27686_25_gram383_run0_eq : (box27686_25_gram382_left.bind (run row27686Orientation.signs 8 0x81a48174849387a184a1a481a4714371)) = box27686_25_gram383_run0 := by decide +kernel

private theorem box27686_25_gram383_run : box27686_25_gram382_left.bind (run row27686Orientation.signs 8 0x81a48174849387a184a1a481a4714371) = box27686_25_gram383_run0 :=
  box27686_25_gram383_run0_eq

def box27686_25_gram383 : Tree 12 := .close 8 0x81a48174849387a184a1a481a4714371
private theorem box27686_25_gram383_checked : box27686_25_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram383_run (by decide +kernel)

private def box27686_25_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram382_right.bind (run row27686Orientation.signs 30 0xb763b7537653b562b3526352b732b5327532b781537163203210b398b19852b6b2659873b573b27352732173b75387a175a1b7815371874197313210))).map Grid.toRows)
private def box27686_25_gram384_run0 : Option (Grid 12) := box27686_25_gram384_run0Rows.map Grid.ofRows
private theorem box27686_25_gram384_run0_eq : (box27686_25_gram382_right.bind (run row27686Orientation.signs 30 0xb763b7537653b562b3526352b732b5327532b781537163203210b398b19852b6b2659873b573b27352732173b75387a175a1b7815371874197313210)) = box27686_25_gram384_run0 := by decide +kernel

private theorem box27686_25_gram384_run : box27686_25_gram382_right.bind (run row27686Orientation.signs 30 0xb763b7537653b562b3526352b732b5327532b781537163203210b398b19852b6b2659873b573b27352732173b75387a175a1b7815371874197313210) = box27686_25_gram384_run0 :=
  box27686_25_gram384_run0_eq

def box27686_25_gram384 : Tree 12 := .close 30 0xb763b7537653b562b3526352b732b5327532b781537163203210b398b19852b6b2659873b573b27352732173b75387a175a1b7815371874197313210
private theorem box27686_25_gram384_checked : box27686_25_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram384_run (by decide +kernel)

def box27686_25_gram382 : Tree 12 := .split 97 0xb5a8b398b1989174978398738173217387a185a1ba81973121303210b19891749783987391738173217387a1817387a18741973121303210917497838173217387a18741213032108173217387a1817387a1874121303210b794b1938173217387a1874121303210b398978398738173217387a18741973121303210917497838173217387a187412130321084938173217387a184a198402130321084938173217380739853954387a1847121303210857384738173217387a175a154a1a4712130 1 7 (-83839848594067) box27686_25_gram383 box27686_25_gram384
private theorem box27686_25_gram382_checked : box27686_25_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram382_run box27686_25_gram382_left_eq box27686_25_gram382_right_eq box27686_25_gram383_checked box27686_25_gram384_checked

private def box27686_25_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram381_right.bind (run row27686Orientation.signs 13 0x2173213032102173a94021303210a0412130217387a175a1a471))).map Grid.toRows)
private def box27686_25_gram385_run0 : Option (Grid 12) := box27686_25_gram385_run0Rows.map Grid.ofRows
private theorem box27686_25_gram385_run0_eq : (box27686_25_gram381_right.bind (run row27686Orientation.signs 13 0x2173213032102173a94021303210a0412130217387a175a1a471)) = box27686_25_gram385_run0 := by decide +kernel

private theorem box27686_25_gram385_run : box27686_25_gram381_right.bind (run row27686Orientation.signs 13 0x2173213032102173a94021303210a0412130217387a175a1a471) = box27686_25_gram385_run0 :=
  box27686_25_gram385_run0_eq

private def box27686_25_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram385_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram385_left : Option (Grid 12) := box27686_25_gram385_leftRows.map Grid.ofRows
private theorem box27686_25_gram385_left_eq : splitChild? row27686Orientation.signs box27686_25_gram385_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram385_left := by decide +kernel

private def box27686_25_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram385_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram385_right : Option (Grid 12) := box27686_25_gram385_rightRows.map Grid.ofRows
private theorem box27686_25_gram385_right_eq : splitChild? row27686Orientation.signs box27686_25_gram385_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram385_right := by decide +kernel

private def box27686_25_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram385_left.bind (run row27686Orientation.signs 32 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740b79490a38493a9839873527381739871847153719741a04140313270914097a387a390a38493a983a07398539543914375a154a18571a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram386_run0 : Option (Grid 12) := box27686_25_gram386_run0Rows.map Grid.ofRows
private theorem box27686_25_gram386_run0_eq : (box27686_25_gram385_left.bind (run row27686Orientation.signs 32 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740b79490a38493a9839873527381739871847153719741a04140313270914097a387a390a38493a983a07398539543914375a154a18571a471a371537143717031)) = box27686_25_gram386_run0 := by decide +kernel

private def box27686_25_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram386_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740))).map Grid.toRows)
private def box27686_25_gram386_run32 : Option (Grid 12) := box27686_25_gram386_run32Rows.map Grid.ofRows
private theorem box27686_25_gram386_run32_eq : (box27686_25_gram386_run0.bind (run row27686Orientation.signs 32 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740)) = box27686_25_gram386_run32 := by decide +kernel

private def box27686_25_gram386_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram386_run32.bind (run row27686Orientation.signs 8 0xb253b382b562b352b532b281b398b198))).map Grid.toRows)
private def box27686_25_gram386_run64 : Option (Grid 12) := box27686_25_gram386_run64Rows.map Grid.ofRows
private theorem box27686_25_gram386_run64_eq : (box27686_25_gram386_run32.bind (run row27686Orientation.signs 8 0xb253b382b562b352b532b281b398b198)) = box27686_25_gram386_run64 := by decide +kernel

private theorem box27686_25_gram386_run : box27686_25_gram385_left.bind (run row27686Orientation.signs 72 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740b79490a38493a9839873527381739871847153719741a04140313270914097a387a390a38493a983a07398539543914375a154a18571a471a371537143717031) = box27686_25_gram386_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740b79490a38493a9839873527381739871847153719741a04140313270914097a387a390a38493a983a07398539543914375a154a18571a471a371537143717031 box27686_25_gram386_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740 box27686_25_gram386_run32_eq (box27686_25_gram386_run64_eq))

def box27686_25_gram386 : Tree 12 := .close 72 0xb253b382b562b352b532b281b398b19852b6b1a5b2659873b573b2738273817387a1ba81b7818741b198b785b7949174b1939783b5738573817387a185718741b39898a3b783987381738741a9409740b79490a38493a9839873527381739871847153719741a04140313270914097a387a390a38493a983a07398539543914375a154a18571a471a371537143717031
private theorem box27686_25_gram386_checked : box27686_25_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram385_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram386_run (by decide +kernel)

private def box27686_25_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram385_right.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a041504140312130321087a390a38493a9835273217398539543914375a154a18571a471a37153714371703121303210))).map Grid.toRows)
private def box27686_25_gram387_run0 : Option (Grid 12) := box27686_25_gram387_run0Rows.map Grid.ofRows
private theorem box27686_25_gram387_run0_eq : (box27686_25_gram385_right.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a041504140312130321087a390a38493a9835273217398539543914375a154a18571a471a37153714371703121303210)) = box27686_25_gram387_run0 := by decide +kernel

private def box27686_25_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram387_run0.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a9409840213063203210))).map Grid.toRows)
private def box27686_25_gram387_run32 : Option (Grid 12) := box27686_25_gram387_run32Rows.map Grid.ofRows
private theorem box27686_25_gram387_run32_eq : (box27686_25_gram387_run0.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a9409840213063203210)) = box27686_25_gram387_run32 := by decide +kernel

private def box27686_25_gram387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram387_run32.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a18471874180418621))).map Grid.toRows)
private def box27686_25_gram387_run64 : Option (Grid 12) := box27686_25_gram387_run64Rows.map Grid.ofRows
private theorem box27686_25_gram387_run64_eq : (box27686_25_gram387_run32.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a18471874180418621)) = box27686_25_gram387_run64 := by decide +kernel

private def box27686_25_gram387_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram387_run64.bind (run row27686Orientation.signs 11 0xa9659574a693968397539562635296a1637186b996b8))).map Grid.toRows)
private def box27686_25_gram387_run96 : Option (Grid 12) := box27686_25_gram387_run96Rows.map Grid.ofRows
private theorem box27686_25_gram387_run96_eq : (box27686_25_gram387_run64.bind (run row27686Orientation.signs 11 0xa9659574a693968397539562635296a1637186b996b8)) = box27686_25_gram387_run96 := by decide +kernel

private theorem box27686_25_gram387_run : box27686_25_gram385_right.bind (run row27686Orientation.signs 107 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a041504140312130321087a390a38493a9835273217398539543914375a154a18571a471a37153714371703121303210) = box27686_25_gram387_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a041504140312130321087a390a38493a9835273217398539543914375a154a18571a471a37153714371703121303210 box27686_25_gram387_run0_eq (run_from_eq row27686Orientation.signs 32 43 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a9409840213063203210 box27686_25_gram387_run32_eq (run_from_eq row27686Orientation.signs 32 11 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a18471874180418621 box27686_25_gram387_run64_eq (box27686_25_gram387_run96_eq)))

def box27686_25_gram387 : Tree 12 := .close 107 0xa9659574a693968397539562635296a1637186b996b861a5a67592a3a693a27352736352763296a16371862198402130321086b996b861a5a67582a3a2738273527381732173a6536352763296a1847187418041862198402130321061a5a67582a3a2738273527381732173a653635276328471874180412130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a041504140312130321087a390a38493a9835273217398539543914375a154a18571a471a37153714371703121303210
private theorem box27686_25_gram387_checked : box27686_25_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram385_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram387_run (by decide +kernel)

def box27686_25_gram385 : Tree 12 := .split 13 0x2173213032102173a94021303210a0412130217387a175a1a471 1 7 (-83839848594067) box27686_25_gram386 box27686_25_gram387
private theorem box27686_25_gram385_checked : box27686_25_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram385_run box27686_25_gram385_left_eq box27686_25_gram385_right_eq box27686_25_gram386_checked box27686_25_gram387_checked

def box27686_25_gram381 : Tree 12 := .split 7 0x4031327087a3a073a37143717031 1 10 (106521794291261) box27686_25_gram382 box27686_25_gram385
private theorem box27686_25_gram381_checked : box27686_25_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram380_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram381_run box27686_25_gram381_left_eq box27686_25_gram381_right_eq box27686_25_gram382_checked box27686_25_gram385_checked

private def box27686_25_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram380_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_25_gram388_run0 : Option (Grid 12) := box27686_25_gram388_run0Rows.map Grid.ofRows
private theorem box27686_25_gram388_run0_eq : (box27686_25_gram380_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_25_gram388_run0 := by decide +kernel

private theorem box27686_25_gram388_run : box27686_25_gram380_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_25_gram388_run0 :=
  box27686_25_gram388_run0_eq

private def box27686_25_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram388_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram388_left : Option (Grid 12) := box27686_25_gram388_leftRows.map Grid.ofRows
private theorem box27686_25_gram388_left_eq : splitChild? row27686Orientation.signs box27686_25_gram388_run0 0 0 1 10 (106521794291261) false = box27686_25_gram388_left := by decide +kernel

private def box27686_25_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram388_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram388_right : Option (Grid 12) := box27686_25_gram388_rightRows.map Grid.ofRows
private theorem box27686_25_gram388_right_eq : splitChild? row27686Orientation.signs box27686_25_gram388_run0 0 0 1 10 (106521794291261) true = box27686_25_gram388_right := by decide +kernel

private def box27686_25_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram388_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1a48187419731b398917497839873817387a187419731917484939783817387a19840817380739853954387a184a18471537185738473817387a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram389_run0 : Option (Grid 12) := box27686_25_gram389_run0Rows.map Grid.ofRows
private theorem box27686_25_gram389_run0_eq : (box27686_25_gram388_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1a48187419731b398917497839873817387a187419731917484939783817387a19840817380739853954387a184a18471537185738473817387a175a154a1a471)) = box27686_25_gram389_run0 := by decide +kernel

private def box27686_25_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram389_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1))).map Grid.toRows)
private def box27686_25_gram389_run32 : Option (Grid 12) := box27686_25_gram389_run32Rows.map Grid.ofRows
private theorem box27686_25_gram389_run32_eq : (box27686_25_gram389_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1)) = box27686_25_gram389_run32 := by decide +kernel

private def box27686_25_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram389_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753))).map Grid.toRows)
private def box27686_25_gram389_run64 : Option (Grid 12) := box27686_25_gram389_run64Rows.map Grid.ofRows
private theorem box27686_25_gram389_run64_eq : (box27686_25_gram389_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753)) = box27686_25_gram389_run64 := by decide +kernel

private theorem box27686_25_gram389_run : box27686_25_gram388_left.bind (run row27686Orientation.signs 78 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1a48187419731b398917497839873817387a187419731917484939783817387a19840817380739853954387a184a18471537185738473817387a175a154a1a471) = box27686_25_gram389_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1a48187419731b398917497839873817387a187419731917484939783817387a19840817380739853954387a184a18471537185738473817387a175a154a1a471 box27686_25_gram389_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1 box27686_25_gram389_run32_eq (box27686_25_gram389_run64_eq))

def box27686_25_gram389 : Tree 12 := .close 78 0xb753b562b732b7818741b398b19852b6b2659873b27352738173b753b78197313270b598b398b1987094957491748493978390839873b57387a185a154a143918091b7819731b398b198b7949174b1939783987395739173817387a1a48187419731b398917497839873817387a187419731917484939783817387a19840817380739853954387a184a18471537185738473817387a175a154a1a471
private theorem box27686_25_gram389_checked : box27686_25_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram389_run (by decide +kernel)

private def box27686_25_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram388_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_25_gram390_run0 : Option (Grid 12) := box27686_25_gram390_run0Rows.map Grid.ofRows
private theorem box27686_25_gram390_run0_eq : (box27686_25_gram388_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_25_gram390_run0 := by decide +kernel

private theorem box27686_25_gram390_run : box27686_25_gram388_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_25_gram390_run0 :=
  box27686_25_gram390_run0_eq

private def box27686_25_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram390_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram390_left : Option (Grid 12) := box27686_25_gram390_leftRows.map Grid.ofRows
private theorem box27686_25_gram390_left_eq : splitChild? row27686Orientation.signs box27686_25_gram390_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram390_left := by decide +kernel

private def box27686_25_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram390_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram390_right : Option (Grid 12) := box27686_25_gram390_rightRows.map Grid.ofRows
private theorem box27686_25_gram390_right_eq : splitChild? row27686Orientation.signs box27686_25_gram390_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram390_right := by decide +kernel

private def box27686_25_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram390_left.bind (run row27686Orientation.signs 32 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173605287a1874198408493527381732173847153713270984084a5a67587a380a384938573a073807350739853954387a175a154a18571a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram391_run0 : Option (Grid 12) := box27686_25_gram391_run0Rows.map Grid.ofRows
private theorem box27686_25_gram391_run0_eq : (box27686_25_gram390_left.bind (run row27686Orientation.signs 32 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173605287a1874198408493527381732173847153713270984084a5a67587a380a384938573a073807350739853954387a175a154a18571a471a371537143717031)) = box27686_25_gram391_run0 := by decide +kernel

private def box27686_25_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram391_run0.bind (run row27686Orientation.signs 32 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173))).map Grid.toRows)
private def box27686_25_gram391_run32 : Option (Grid 12) := box27686_25_gram391_run32Rows.map Grid.ofRows
private theorem box27686_25_gram391_run32_eq : (box27686_25_gram391_run0.bind (run row27686Orientation.signs 32 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173)) = box27686_25_gram391_run32 := by decide +kernel

private def box27686_25_gram391_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram391_run32.bind (run row27686Orientation.signs 5 0x869196818621981086b9))).map Grid.toRows)
private def box27686_25_gram391_run64 : Option (Grid 12) := box27686_25_gram391_run64Rows.map Grid.ofRows
private theorem box27686_25_gram391_run64_eq : (box27686_25_gram391_run32.bind (run row27686Orientation.signs 5 0x869196818621981086b9)) = box27686_25_gram391_run64 := by decide +kernel

private theorem box27686_25_gram391_run : box27686_25_gram390_left.bind (run row27686Orientation.signs 69 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173605287a1874198408493527381732173847153713270984084a5a67587a380a384938573a073807350739853954387a175a154a18571a471a371537143717031) = box27686_25_gram391_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173605287a1874198408493527381732173847153713270984084a5a67587a380a384938573a073807350739853954387a175a154a18571a471a371537143717031 box27686_25_gram391_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173 box27686_25_gram391_run32_eq (box27686_25_gram391_run64_eq))

def box27686_25_gram391 : Tree 12 := .close 69 0x869196818621981086b961a996b8a6859174978398738573827391738173807387a196a180918571874197318621a94061a59174978382738173a653635287a1874163208493a9838173605287a1874198408493527381732173847153713270984084a5a67587a380a384938573a073807350739853954387a175a154a18571a471a371537143717031
private theorem box27686_25_gram391_checked : box27686_25_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram390_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram391_run (by decide +kernel)

private def box27686_25_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram390_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a0415031403132702130321084a787a352732173a07387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram392_run0 : Option (Grid 12) := box27686_25_gram392_run0Rows.map Grid.ofRows
private theorem box27686_25_gram392_run0_eq : (box27686_25_gram390_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a0415031403132702130321084a787a352732173a07387a175a1a471a371537143717031)) = box27686_25_gram392_run0 := by decide +kernel

private def box27686_25_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram392_run0.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a9835273817321736352))).map Grid.toRows)
private def box27686_25_gram392_run32 : Option (Grid 12) := box27686_25_gram392_run32Rows.map Grid.ofRows
private theorem box27686_25_gram392_run32_eq : (box27686_25_gram392_run0.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a9835273817321736352)) = box27686_25_gram392_run32 := by decide +kernel

private def box27686_25_gram392_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram392_run32.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a65363527632))).map Grid.toRows)
private def box27686_25_gram392_run64 : Option (Grid 12) := box27686_25_gram392_run64Rows.map Grid.ofRows
private theorem box27686_25_gram392_run64_eq : (box27686_25_gram392_run32.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a65363527632)) = box27686_25_gram392_run64 := by decide +kernel

private def box27686_25_gram392_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram392_run64.bind (run row27686Orientation.signs 6 0xa9659574a693975395629681))).map Grid.toRows)
private def box27686_25_gram392_run96 : Option (Grid 12) := box27686_25_gram392_run96Rows.map Grid.ofRows
private theorem box27686_25_gram392_run96_eq : (box27686_25_gram392_run64.bind (run row27686Orientation.signs 6 0xa9659574a693975395629681)) = box27686_25_gram392_run96 := by decide +kernel

private theorem box27686_25_gram392_run : box27686_25_gram390_right.bind (run row27686Orientation.signs 102 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a0415031403132702130321084a787a352732173a07387a175a1a471a371537143717031) = box27686_25_gram392_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a0415031403132702130321084a787a352732173a07387a175a1a471a371537143717031 box27686_25_gram392_run0_eq (run_from_eq row27686Orientation.signs 32 38 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a9835273817321736352 box27686_25_gram392_run32_eq (run_from_eq row27686Orientation.signs 32 6 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a65363527632 box27686_25_gram392_run64_eq (box27686_25_gram392_run96_eq)))

def box27686_25_gram392 : Tree 12 := .close 102 0xa9659574a6939753956296816371862186b996b861a5917492a3a6939783a2738273635287a196a1862198402130321086b996b861a5a6759174978382735273817321738073a6536352763287a196a1847163718741862198402130321061a5a6759174978382735273817321738073a6536352763287a184a12130321090a38493a983527381732173635287a1a940984021306320321052738173217380736052847154715371a0415031403132702130321084a787a352732173a07387a175a1a471a371537143717031
private theorem box27686_25_gram392_checked : box27686_25_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram392_run (by decide +kernel)

def box27686_25_gram390 : Tree 12 := .split 2 0x87a175a1 1 7 (-83839848594067) box27686_25_gram391 box27686_25_gram392
private theorem box27686_25_gram390_checked : box27686_25_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram388_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram390_run box27686_25_gram390_left_eq box27686_25_gram390_right_eq box27686_25_gram391_checked box27686_25_gram392_checked

def box27686_25_gram388 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (106521794291261) box27686_25_gram389 box27686_25_gram390
private theorem box27686_25_gram388_checked : box27686_25_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram380_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram388_run box27686_25_gram388_left_eq box27686_25_gram388_right_eq box27686_25_gram389_checked box27686_25_gram390_checked

def box27686_25_gram380 : Tree 12 := .split 7 0x9230a94195414031327054714371 3 7 (-15735491598025) box27686_25_gram381 box27686_25_gram388
private theorem box27686_25_gram380_checked : box27686_25_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram380_run box27686_25_gram380_left_eq box27686_25_gram380_right_eq box27686_25_gram381_checked box27686_25_gram388_checked

def box27686_25_gram370 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-95180821442664) box27686_25_gram371 box27686_25_gram380
theorem box27686_25_gram370_checked : box27686_25_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram370_run box27686_25_gram370_left_eq box27686_25_gram370_right_eq box27686_25_gram371_checked box27686_25_gram380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
