module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram342_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram343_run0 : Option (Grid 12) := box27686_24_gram343_run0Rows.map Grid.ofRows
private theorem box27686_24_gram343_run0_eq : (box27686_24_gram342_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram343_run0 := by decide +kernel

private theorem box27686_24_gram343_run : box27686_24_gram342_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram343_run0 :=
  box27686_24_gram343_run0_eq

private def box27686_24_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram343_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram343_left : Option (Grid 12) := box27686_24_gram343_leftRows.map Grid.ofRows
private theorem box27686_24_gram343_left_eq : splitChild? row27686Orientation.signs box27686_24_gram343_run0 0 0 1 10 (94769787918475) false = box27686_24_gram343_left := by decide +kernel

private def box27686_24_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram343_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram343_right : Option (Grid 12) := box27686_24_gram343_rightRows.map Grid.ofRows
private theorem box27686_24_gram343_right_eq : splitChild? row27686Orientation.signs box27686_24_gram343_run0 0 0 1 10 (94769787918475) true = box27686_24_gram343_right := by decide +kernel

private def box27686_24_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram343_left.bind (run row27686Orientation.signs 29 0x81a481748493987387a184a14391a481847197319140917484939783817387a14031981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram344_run0 : Option (Grid 12) := box27686_24_gram344_run0Rows.map Grid.ofRows
private theorem box27686_24_gram344_run0_eq : (box27686_24_gram343_left.bind (run row27686Orientation.signs 29 0x81a481748493987387a184a14391a481847197319140917484939783817387a14031981081738073914387a14371437587a375a154a1a471a371)) = box27686_24_gram344_run0 := by decide +kernel

private theorem box27686_24_gram344_run : box27686_24_gram343_left.bind (run row27686Orientation.signs 29 0x81a481748493987387a184a14391a481847197319140917484939783817387a14031981081738073914387a14371437587a375a154a1a471a371) = box27686_24_gram344_run0 :=
  box27686_24_gram344_run0_eq

def box27686_24_gram344 : Tree 12 := .close 29 0x81a481748493987387a184a14391a481847197319140917484939783817387a14031981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_24_gram344_checked : box27686_24_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram344_run (by decide +kernel)

private def box27686_24_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram343_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram345_run0 : Option (Grid 12) := box27686_24_gram345_run0Rows.map Grid.ofRows
private theorem box27686_24_gram345_run0_eq : (box27686_24_gram343_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471)) = box27686_24_gram345_run0 := by decide +kernel

private theorem box27686_24_gram345_run : box27686_24_gram343_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471) = box27686_24_gram345_run0 :=
  box27686_24_gram345_run0_eq

private def box27686_24_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram345_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram345_left : Option (Grid 12) := box27686_24_gram345_leftRows.map Grid.ofRows
private theorem box27686_24_gram345_left_eq : splitChild? row27686Orientation.signs box27686_24_gram345_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram345_left := by decide +kernel

private def box27686_24_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram345_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram345_right : Option (Grid 12) := box27686_24_gram345_rightRows.map Grid.ofRows
private theorem box27686_24_gram345_right_eq : splitChild? row27686Orientation.signs box27686_24_gram345_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram345_right := by decide +kernel

private def box27686_24_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram345_left.bind (run row27686Orientation.signs 8 0x80919140403187a39143a37143717031))).map Grid.toRows)
private def box27686_24_gram346_run0 : Option (Grid 12) := box27686_24_gram346_run0Rows.map Grid.ofRows
private theorem box27686_24_gram346_run0_eq : (box27686_24_gram345_left.bind (run row27686Orientation.signs 8 0x80919140403187a39143a37143717031)) = box27686_24_gram346_run0 := by decide +kernel

private theorem box27686_24_gram346_run : box27686_24_gram345_left.bind (run row27686Orientation.signs 8 0x80919140403187a39143a37143717031) = box27686_24_gram346_run0 :=
  box27686_24_gram346_run0_eq

private def box27686_24_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram346_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram346_left : Option (Grid 12) := box27686_24_gram346_leftRows.map Grid.ofRows
private theorem box27686_24_gram346_left_eq : splitChild? row27686Orientation.signs box27686_24_gram346_run0 0 0 1 10 (106133392324145) false = box27686_24_gram346_left := by decide +kernel

private def box27686_24_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram346_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram346_right : Option (Grid 12) := box27686_24_gram346_rightRows.map Grid.ofRows
private theorem box27686_24_gram346_right_eq : splitChild? row27686Orientation.signs box27686_24_gram346_run0 0 0 1 10 (106133392324145) true = box27686_24_gram346_right := by decide +kernel

private def box27686_24_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram346_left.bind (run row27686Orientation.signs 15 0x987387a197317184917481748493978387a18471981084738173807387a1))).map Grid.toRows)
private def box27686_24_gram347_run0 : Option (Grid 12) := box27686_24_gram347_run0Rows.map Grid.ofRows
private theorem box27686_24_gram347_run0_eq : (box27686_24_gram346_left.bind (run row27686Orientation.signs 15 0x987387a197317184917481748493978387a18471981084738173807387a1)) = box27686_24_gram347_run0 := by decide +kernel

private theorem box27686_24_gram347_run : box27686_24_gram346_left.bind (run row27686Orientation.signs 15 0x987387a197317184917481748493978387a18471981084738173807387a1) = box27686_24_gram347_run0 :=
  box27686_24_gram347_run0_eq

def box27686_24_gram347 : Tree 12 := .close 15 0x987387a197317184917481748493978387a18471981084738173807387a1
private theorem box27686_24_gram347_checked : box27686_24_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram346_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram347_run (by decide +kernel)

private def box27686_24_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram346_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a184a1809187419174b1938173807387a184718741b39897839873817387a187419740817397418741917484939783984084938471537198108473807387a175a1))).map Grid.toRows)
private def box27686_24_gram348_run0 : Option (Grid 12) := box27686_24_gram348_run0Rows.map Grid.ofRows
private theorem box27686_24_gram348_run0_eq : (box27686_24_gram346_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a184a1809187419174b1938173807387a184718741b39897839873817387a187419740817397418741917484939783984084938471537198108473807387a175a1)) = box27686_24_gram348_run0 := by decide +kernel

private def box27686_24_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram348_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a1))).map Grid.toRows)
private def box27686_24_gram348_run32 : Option (Grid 12) := box27686_24_gram348_run32Rows.map Grid.ofRows
private theorem box27686_24_gram348_run32_eq : (box27686_24_gram348_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a1)) = box27686_24_gram348_run32 := by decide +kernel

private def box27686_24_gram348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram348_run32.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_24_gram348_run64 : Option (Grid 12) := box27686_24_gram348_run64Rows.map Grid.ofRows
private theorem box27686_24_gram348_run64_eq : (box27686_24_gram348_run32.bind (run row27686Orientation.signs 1 0xb265)) = box27686_24_gram348_run64 := by decide +kernel

private theorem box27686_24_gram348_run : box27686_24_gram346_right.bind (run row27686Orientation.signs 65 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a184a1809187419174b1938173807387a184718741b39897839873817387a187419740817397418741917484939783984084938471537198108473807387a175a1) = box27686_24_gram348_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a184a1809187419174b1938173807387a184718741b39897839873817387a187419740817397418741917484939783984084938471537198108473807387a175a1 box27686_24_gram348_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a1 box27686_24_gram348_run32_eq (box27686_24_gram348_run64_eq))

def box27686_24_gram348 : Tree 12 := .close 65 0xb265b573b2735273b753b73275a153713270b398b2657094718497839873b573527387a184a1b781874132709740b398b198b79470949174978390839873817387a184a1809187419174b1938173807387a184718741b39897839873817387a187419740817397418741917484939783984084938471537198108473807387a175a1
private theorem box27686_24_gram348_checked : box27686_24_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram346_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram348_run (by decide +kernel)

def box27686_24_gram346 : Tree 12 := .split 8 0x80919140403187a39143a37143717031 1 10 (106133392324145) box27686_24_gram347 box27686_24_gram348
private theorem box27686_24_gram346_checked : box27686_24_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram345_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram346_run box27686_24_gram346_left_eq box27686_24_gram346_right_eq box27686_24_gram347_checked box27686_24_gram348_checked

private def box27686_24_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram345_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_24_gram349_run0 : Option (Grid 12) := box27686_24_gram349_run0Rows.map Grid.ofRows
private theorem box27686_24_gram349_run0_eq : (box27686_24_gram345_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_24_gram349_run0 := by decide +kernel

private theorem box27686_24_gram349_run : box27686_24_gram345_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_24_gram349_run0 :=
  box27686_24_gram349_run0_eq

private def box27686_24_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram349_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram349_left : Option (Grid 12) := box27686_24_gram349_leftRows.map Grid.ofRows
private theorem box27686_24_gram349_left_eq : splitChild? row27686Orientation.signs box27686_24_gram349_run0 0 0 1 10 (106133392324145) false = box27686_24_gram349_left := by decide +kernel

private def box27686_24_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram349_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram349_right : Option (Grid 12) := box27686_24_gram349_rightRows.map Grid.ofRows
private theorem box27686_24_gram349_right_eq : splitChild? row27686Orientation.signs box27686_24_gram349_run0 0 0 1 10 (106133392324145) true = box27686_24_gram349_right := by decide +kernel

private def box27686_24_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram349_left.bind (run row27686Orientation.signs 14 0xa981a971973181909180981091749783807387a198108173807387a1))).map Grid.toRows)
private def box27686_24_gram350_run0 : Option (Grid 12) := box27686_24_gram350_run0Rows.map Grid.ofRows
private theorem box27686_24_gram350_run0_eq : (box27686_24_gram349_left.bind (run row27686Orientation.signs 14 0xa981a971973181909180981091749783807387a198108173807387a1)) = box27686_24_gram350_run0 := by decide +kernel

private theorem box27686_24_gram350_run : box27686_24_gram349_left.bind (run row27686Orientation.signs 14 0xa981a971973181909180981091749783807387a198108173807387a1) = box27686_24_gram350_run0 :=
  box27686_24_gram350_run0_eq

def box27686_24_gram350 : Tree 12 := .close 14 0xa981a971973181909180981091749783807387a198108173807387a1
private theorem box27686_24_gram350_checked : box27686_24_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram349_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram350_run (by decide +kernel)

private def box27686_24_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram349_right.bind (run row27686Orientation.signs 32 0x91749783917387a197318130719497839173807387a1809191749783817387a18741817387a18741817387418493984084938471981084a58573807387a1537187a375a154a1a471a341))).map Grid.toRows)
private def box27686_24_gram351_run0 : Option (Grid 12) := box27686_24_gram351_run0Rows.map Grid.ofRows
private theorem box27686_24_gram351_run0_eq : (box27686_24_gram349_right.bind (run row27686Orientation.signs 32 0x91749783917387a197318130719497839173807387a1809191749783817387a18741817387a18741817387418493984084938471981084a58573807387a1537187a375a154a1a471a341)) = box27686_24_gram351_run0 := by decide +kernel

private def box27686_24_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram351_run0.bind (run row27686Orientation.signs 5 0x91749783917387a19731))).map Grid.toRows)
private def box27686_24_gram351_run32 : Option (Grid 12) := box27686_24_gram351_run32Rows.map Grid.ofRows
private theorem box27686_24_gram351_run32_eq : (box27686_24_gram351_run0.bind (run row27686Orientation.signs 5 0x91749783917387a19731)) = box27686_24_gram351_run32 := by decide +kernel

private theorem box27686_24_gram351_run : box27686_24_gram349_right.bind (run row27686Orientation.signs 37 0x91749783917387a197318130719497839173807387a1809191749783817387a18741817387a18741817387418493984084938471981084a58573807387a1537187a375a154a1a471a341) = box27686_24_gram351_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x91749783917387a197318130719497839173807387a1809191749783817387a18741817387a18741817387418493984084938471981084a58573807387a1537187a375a154a1a471a341 box27686_24_gram351_run0_eq (box27686_24_gram351_run32_eq)

def box27686_24_gram351 : Tree 12 := .close 37 0x91749783917387a197318130719497839173807387a1809191749783817387a18741817387a18741817387418493984084938471981084a58573807387a1537187a375a154a1a471a341
private theorem box27686_24_gram351_checked : box27686_24_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram349_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram351_run (by decide +kernel)

def box27686_24_gram349 : Tree 12 := .split 3 0x87a3a3717031 1 10 (106133392324145) box27686_24_gram350 box27686_24_gram351
private theorem box27686_24_gram349_checked : box27686_24_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram345_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram349_run box27686_24_gram349_left_eq box27686_24_gram349_right_eq box27686_24_gram350_checked box27686_24_gram351_checked

def box27686_24_gram345 : Tree 12 := .split 6 0x91434371437575a154a1a471 3 7 (-16201502563272) box27686_24_gram346 box27686_24_gram349
private theorem box27686_24_gram345_checked : box27686_24_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram343_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram345_run box27686_24_gram345_left_eq box27686_24_gram345_right_eq box27686_24_gram346_checked box27686_24_gram349_checked

def box27686_24_gram343 : Tree 12 := .split 1 0x7031 1 10 (94769787918475) box27686_24_gram344 box27686_24_gram345
theorem box27686_24_gram343_checked : box27686_24_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram343_run box27686_24_gram343_left_eq box27686_24_gram343_right_eq box27686_24_gram344_checked box27686_24_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
