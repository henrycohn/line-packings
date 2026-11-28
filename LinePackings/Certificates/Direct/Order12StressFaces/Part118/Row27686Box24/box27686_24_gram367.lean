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
private theorem box27686_24_gram367_run : box27686_24_gram341_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram341_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram341_right

private def box27686_24_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram341_right 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram367_left : Option (Grid 12) := box27686_24_gram367_leftRows.map Grid.ofRows
private theorem box27686_24_gram367_left_eq : splitChild? row27686Orientation.signs box27686_24_gram341_right 0 0 1 7 (-94769787918477) false = box27686_24_gram367_left := by decide +kernel

private def box27686_24_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram341_right 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram367_right : Option (Grid 12) := box27686_24_gram367_rightRows.map Grid.ofRows
private theorem box27686_24_gram367_right_eq : splitChild? row27686Orientation.signs box27686_24_gram341_right 0 0 1 7 (-94769787918477) true = box27686_24_gram367_right := by decide +kernel

private def box27686_24_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram367_left.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_24_gram368_run0 : Option (Grid 12) := box27686_24_gram368_run0Rows.map Grid.ofRows
private theorem box27686_24_gram368_run0_eq : (box27686_24_gram367_left.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_24_gram368_run0 := by decide +kernel

private theorem box27686_24_gram368_run : box27686_24_gram367_left.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_24_gram368_run0 :=
  box27686_24_gram368_run0_eq

private def box27686_24_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram368_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram368_left : Option (Grid 12) := box27686_24_gram368_leftRows.map Grid.ofRows
private theorem box27686_24_gram368_left_eq : splitChild? row27686Orientation.signs box27686_24_gram368_run0 0 0 1 10 (94769787918475) false = box27686_24_gram368_left := by decide +kernel

private def box27686_24_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram368_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram368_right : Option (Grid 12) := box27686_24_gram368_rightRows.map Grid.ofRows
private theorem box27686_24_gram368_right_eq : splitChild? row27686Orientation.signs box27686_24_gram368_run0 0 0 1 10 (94769787918475) true = box27686_24_gram368_right := by decide +kernel

private def box27686_24_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram368_left.bind (run row27686Orientation.signs 22 0x7193978387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram369_run0 : Option (Grid 12) := box27686_24_gram369_run0Rows.map Grid.ofRows
private theorem box27686_24_gram369_run0_eq : (box27686_24_gram368_left.bind (run row27686Orientation.signs 22 0x7193978387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471)) = box27686_24_gram369_run0 := by decide +kernel

private theorem box27686_24_gram369_run : box27686_24_gram368_left.bind (run row27686Orientation.signs 22 0x7193978387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471) = box27686_24_gram369_run0 :=
  box27686_24_gram369_run0_eq

def box27686_24_gram369 : Tree 12 := .close 22 0x7193978387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471
private theorem box27686_24_gram369_checked : box27686_24_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram368_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram369_run (by decide +kernel)

private def box27686_24_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram368_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941))).map Grid.toRows)
private def box27686_24_gram370_run0 : Option (Grid 12) := box27686_24_gram370_run0Rows.map Grid.ofRows
private theorem box27686_24_gram370_run0_eq : (box27686_24_gram368_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941)) = box27686_24_gram370_run0 := by decide +kernel

private theorem box27686_24_gram370_run : box27686_24_gram368_right.bind (run row27686Orientation.signs 5 0x437575a154a1a471a941) = box27686_24_gram370_run0 :=
  box27686_24_gram370_run0_eq

private def box27686_24_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram370_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram370_left : Option (Grid 12) := box27686_24_gram370_leftRows.map Grid.ofRows
private theorem box27686_24_gram370_left_eq : splitChild? row27686Orientation.signs box27686_24_gram370_run0 0 0 3 7 (7441374756564) false = box27686_24_gram370_left := by decide +kernel

private def box27686_24_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram370_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram370_right : Option (Grid 12) := box27686_24_gram370_rightRows.map Grid.ofRows
private theorem box27686_24_gram370_right_eq : splitChild? row27686Orientation.signs box27686_24_gram370_run0 0 0 3 7 (7441374756564) true = box27686_24_gram370_right := by decide +kernel

private def box27686_24_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram370_left.bind (run row27686Orientation.signs 4 0x87a39143a3714371))).map Grid.toRows)
private def box27686_24_gram371_run0 : Option (Grid 12) := box27686_24_gram371_run0Rows.map Grid.ofRows
private theorem box27686_24_gram371_run0_eq : (box27686_24_gram370_left.bind (run row27686Orientation.signs 4 0x87a39143a3714371)) = box27686_24_gram371_run0 := by decide +kernel

private theorem box27686_24_gram371_run : box27686_24_gram370_left.bind (run row27686Orientation.signs 4 0x87a39143a3714371) = box27686_24_gram371_run0 :=
  box27686_24_gram371_run0_eq

private def box27686_24_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram371_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram371_left : Option (Grid 12) := box27686_24_gram371_leftRows.map Grid.ofRows
private theorem box27686_24_gram371_left_eq : splitChild? row27686Orientation.signs box27686_24_gram371_run0 0 0 1 10 (106133392324145) false = box27686_24_gram371_left := by decide +kernel

private def box27686_24_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram371_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram371_right : Option (Grid 12) := box27686_24_gram371_rightRows.map Grid.ofRows
private theorem box27686_24_gram371_right_eq : splitChild? row27686Orientation.signs box27686_24_gram371_run0 0 0 1 10 (106133392324145) true = box27686_24_gram371_right := by decide +kernel

private def box27686_24_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram371_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1))).map Grid.toRows)
private def box27686_24_gram372_run0 : Option (Grid 12) := box27686_24_gram372_run0Rows.map Grid.ofRows
private theorem box27686_24_gram372_run0_eq : (box27686_24_gram371_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1)) = box27686_24_gram372_run0 := by decide +kernel

private theorem box27686_24_gram372_run : box27686_24_gram371_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1) = box27686_24_gram372_run0 :=
  box27686_24_gram372_run0_eq

def box27686_24_gram372 : Tree 12 := .close 8 0x97319174978387a198108173807387a1
private theorem box27686_24_gram372_checked : box27686_24_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram372_run (by decide +kernel)

private def box27686_24_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram371_right.bind (run row27686Orientation.signs 32 0x71a881a771948793819397839873917387a197319174819397839873917387a1917481939783987387a19741917381738741917484939783984084938471981084a58573807387a1537187a375a154a1a471a341))).map Grid.toRows)
private def box27686_24_gram373_run0 : Option (Grid 12) := box27686_24_gram373_run0Rows.map Grid.ofRows
private theorem box27686_24_gram373_run0_eq : (box27686_24_gram371_right.bind (run row27686Orientation.signs 32 0x71a881a771948793819397839873917387a197319174819397839873917387a1917481939783987387a19741917381738741917484939783984084938471981084a58573807387a1537187a375a154a1a471a341)) = box27686_24_gram373_run0 := by decide +kernel

private def box27686_24_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram373_run0.bind (run row27686Orientation.signs 10 0x71a881a771948793819397839873917387a19731))).map Grid.toRows)
private def box27686_24_gram373_run32 : Option (Grid 12) := box27686_24_gram373_run32Rows.map Grid.ofRows
private theorem box27686_24_gram373_run32_eq : (box27686_24_gram373_run0.bind (run row27686Orientation.signs 10 0x71a881a771948793819397839873917387a19731)) = box27686_24_gram373_run32 := by decide +kernel

private theorem box27686_24_gram373_run : box27686_24_gram371_right.bind (run row27686Orientation.signs 42 0x71a881a771948793819397839873917387a197319174819397839873917387a1917481939783987387a19741917381738741917484939783984084938471981084a58573807387a1537187a375a154a1a471a341) = box27686_24_gram373_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x71a881a771948793819397839873917387a197319174819397839873917387a1917481939783987387a19741917381738741917484939783984084938471981084a58573807387a1537187a375a154a1a471a341 box27686_24_gram373_run0_eq (box27686_24_gram373_run32_eq)

def box27686_24_gram373 : Tree 12 := .close 42 0x71a881a771948793819397839873917387a197319174819397839873917387a1917481939783987387a19741917381738741917484939783984084938471981084a58573807387a1537187a375a154a1a471a341
private theorem box27686_24_gram373_checked : box27686_24_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram373_run (by decide +kernel)

def box27686_24_gram371 : Tree 12 := .split 4 0x87a39143a3714371 1 10 (106133392324145) box27686_24_gram372 box27686_24_gram373
private theorem box27686_24_gram371_checked : box27686_24_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram371_run box27686_24_gram371_left_eq box27686_24_gram371_right_eq box27686_24_gram372_checked box27686_24_gram373_checked

private def box27686_24_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram370_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031))).map Grid.toRows)
private def box27686_24_gram374_run0 : Option (Grid 12) := box27686_24_gram374_run0Rows.map Grid.ofRows
private theorem box27686_24_gram374_run0_eq : (box27686_24_gram370_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031)) = box27686_24_gram374_run0 := by decide +kernel

private theorem box27686_24_gram374_run : box27686_24_gram370_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031) = box27686_24_gram374_run0 :=
  box27686_24_gram374_run0_eq

private def box27686_24_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram374_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram374_left : Option (Grid 12) := box27686_24_gram374_leftRows.map Grid.ofRows
private theorem box27686_24_gram374_left_eq : splitChild? row27686Orientation.signs box27686_24_gram374_run0 0 0 1 10 (106133392324145) false = box27686_24_gram374_left := by decide +kernel

private def box27686_24_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram374_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram374_right : Option (Grid 12) := box27686_24_gram374_rightRows.map Grid.ofRows
private theorem box27686_24_gram374_right_eq : splitChild? row27686Orientation.signs box27686_24_gram374_run0 0 0 1 10 (106133392324145) true = box27686_24_gram374_right := by decide +kernel

private def box27686_24_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram374_left.bind (run row27686Orientation.signs 18 0x9810809491749783807387a184a18471984084a585738173807387a185a175a154a1a471))).map Grid.toRows)
private def box27686_24_gram375_run0 : Option (Grid 12) := box27686_24_gram375_run0Rows.map Grid.ofRows
private theorem box27686_24_gram375_run0_eq : (box27686_24_gram374_left.bind (run row27686Orientation.signs 18 0x9810809491749783807387a184a18471984084a585738173807387a185a175a154a1a471)) = box27686_24_gram375_run0 := by decide +kernel

private theorem box27686_24_gram375_run : box27686_24_gram374_left.bind (run row27686Orientation.signs 18 0x9810809491749783807387a184a18471984084a585738173807387a185a175a154a1a471) = box27686_24_gram375_run0 :=
  box27686_24_gram375_run0_eq

def box27686_24_gram375 : Tree 12 := .close 18 0x9810809491749783807387a184a18471984084a585738173807387a185a175a154a1a471
private theorem box27686_24_gram375_checked : box27686_24_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram375_run (by decide +kernel)

private def box27686_24_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram374_right.bind (run row27686Orientation.signs 32 0xa981a971973181909810719491749783807387a1819398739173973198109174978398a0a9409840981084a5a9838573a073807387a1a051a34187a3507385a175a154a1a471a341))).map Grid.toRows)
private def box27686_24_gram376_run0 : Option (Grid 12) := box27686_24_gram376_run0Rows.map Grid.ofRows
private theorem box27686_24_gram376_run0_eq : (box27686_24_gram374_right.bind (run row27686Orientation.signs 32 0xa981a971973181909810719491749783807387a1819398739173973198109174978398a0a9409840981084a5a9838573a073807387a1a051a34187a3507385a175a154a1a471a341)) = box27686_24_gram376_run0 := by decide +kernel

private def box27686_24_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram376_run0.bind (run row27686Orientation.signs 4 0xa981a97197318190))).map Grid.toRows)
private def box27686_24_gram376_run32 : Option (Grid 12) := box27686_24_gram376_run32Rows.map Grid.ofRows
private theorem box27686_24_gram376_run32_eq : (box27686_24_gram376_run0.bind (run row27686Orientation.signs 4 0xa981a97197318190)) = box27686_24_gram376_run32 := by decide +kernel

private theorem box27686_24_gram376_run : box27686_24_gram374_right.bind (run row27686Orientation.signs 36 0xa981a971973181909810719491749783807387a1819398739173973198109174978398a0a9409840981084a5a9838573a073807387a1a051a34187a3507385a175a154a1a471a341) = box27686_24_gram376_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa981a971973181909810719491749783807387a1819398739173973198109174978398a0a9409840981084a5a9838573a073807387a1a051a34187a3507385a175a154a1a471a341 box27686_24_gram376_run0_eq (box27686_24_gram376_run32_eq)

def box27686_24_gram376 : Tree 12 := .close 36 0xa981a971973181909810719491749783807387a1819398739173973198109174978398a0a9409840981084a5a9838573a073807387a1a051a34187a3507385a175a154a1a471a341
private theorem box27686_24_gram376_checked : box27686_24_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram374_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram376_run (by decide +kernel)

def box27686_24_gram374 : Tree 12 := .split 8 0x87a3a341403184939143a37143717031 1 10 (106133392324145) box27686_24_gram375 box27686_24_gram376
private theorem box27686_24_gram374_checked : box27686_24_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram374_run box27686_24_gram374_left_eq box27686_24_gram374_right_eq box27686_24_gram375_checked box27686_24_gram376_checked

def box27686_24_gram370 : Tree 12 := .split 5 0x437575a154a1a471a941 3 7 (7441374756564) box27686_24_gram371 box27686_24_gram374
private theorem box27686_24_gram370_checked : box27686_24_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram368_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram370_run box27686_24_gram370_left_eq box27686_24_gram370_right_eq box27686_24_gram371_checked box27686_24_gram374_checked

def box27686_24_gram368 : Tree 12 := .split 2 0xa4717031 1 10 (94769787918475) box27686_24_gram369 box27686_24_gram370
private theorem box27686_24_gram368_checked : box27686_24_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram368_run box27686_24_gram368_left_eq box27686_24_gram368_right_eq box27686_24_gram369_checked box27686_24_gram370_checked

private def box27686_24_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram367_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram377_run0 : Option (Grid 12) := box27686_24_gram377_run0Rows.map Grid.ofRows
private theorem box27686_24_gram377_run0_eq : (box27686_24_gram367_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram377_run0 := by decide +kernel

private theorem box27686_24_gram377_run : box27686_24_gram367_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram377_run0 :=
  box27686_24_gram377_run0_eq

private def box27686_24_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram377_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram377_left : Option (Grid 12) := box27686_24_gram377_leftRows.map Grid.ofRows
private theorem box27686_24_gram377_left_eq : splitChild? row27686Orientation.signs box27686_24_gram377_run0 0 0 1 10 (94769787918475) false = box27686_24_gram377_left := by decide +kernel

private def box27686_24_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram377_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram377_right : Option (Grid 12) := box27686_24_gram377_rightRows.map Grid.ofRows
private theorem box27686_24_gram377_right_eq : splitChild? row27686Orientation.signs box27686_24_gram377_run0 0 0 1 10 (94769787918475) true = box27686_24_gram377_right := by decide +kernel

private def box27686_24_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram377_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b39891749783b0839173807387a180919810917497838173807387a1984091408173807387a184719731403184738173914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram378_run0 : Option (Grid 12) := box27686_24_gram378_run0Rows.map Grid.ofRows
private theorem box27686_24_gram378_run0_eq : (box27686_24_gram377_left.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b39891749783b0839173807387a180919810917497838173807387a1984091408173807387a184719731403184738173914387a14371437587a375a154a1a471a371)) = box27686_24_gram378_run0 := by decide +kernel

private def box27686_24_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram378_run0.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b398))).map Grid.toRows)
private def box27686_24_gram378_run32 : Option (Grid 12) := box27686_24_gram378_run32Rows.map Grid.ofRows
private theorem box27686_24_gram378_run32_eq : (box27686_24_gram378_run0.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b398)) = box27686_24_gram378_run32 := by decide +kernel

private def box27686_24_gram378_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram378_run32.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031))).map Grid.toRows)
private def box27686_24_gram378_run64 : Option (Grid 12) := box27686_24_gram378_run64Rows.map Grid.ofRows
private theorem box27686_24_gram378_run64_eq : (box27686_24_gram378_run32.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031)) = box27686_24_gram378_run64 := by decide +kernel

private def box27686_24_gram378_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram378_run64.bind (run row27686Orientation.signs 8 0x52b6b265b284b5738273527387a175a1))).map Grid.toRows)
private def box27686_24_gram378_run96 : Option (Grid 12) := box27686_24_gram378_run96Rows.map Grid.ofRows
private theorem box27686_24_gram378_run96_eq : (box27686_24_gram378_run64.bind (run row27686Orientation.signs 8 0x52b6b265b284b5738273527387a175a1)) = box27686_24_gram378_run96 := by decide +kernel

private theorem box27686_24_gram378_run : box27686_24_gram377_left.bind (run row27686Orientation.signs 104 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b39891749783b0839173807387a180919810917497838173807387a1984091408173807387a184719731403184738173914387a14371437587a375a154a1a471a371) = box27686_24_gram378_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b39891749783b0839173807387a180919810917497838173807387a1984091408173807387a184719731403184738173914387a14371437587a375a154a1a471a371 box27686_24_gram378_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b398 box27686_24_gram378_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031 box27686_24_gram378_run64_eq (box27686_24_gram378_run96_eq)))

def box27686_24_gram378 : Tree 12 := .close 104 0x52b6b265b284b5738273527387a175a17391b781978184715371b4908490327082308130b398b198b0984287b7947194b0849174978390837083987382739173807387a18091b4818471874197317031849081309810b1987194b1849174978398739173807387a1809197319031403184903270823081309783b1839173807387a1439180918471903181309810b39891749783b0839173807387a180919810917497838173807387a1984091408173807387a184719731403184738173914387a14371437587a375a154a1a471a371
private theorem box27686_24_gram378_checked : box27686_24_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram377_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram378_run (by decide +kernel)

private def box27686_24_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram377_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_24_gram379_run0 : Option (Grid 12) := box27686_24_gram379_run0Rows.map Grid.ofRows
private theorem box27686_24_gram379_run0_eq : (box27686_24_gram377_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_24_gram379_run0 := by decide +kernel

private theorem box27686_24_gram379_run : box27686_24_gram377_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_24_gram379_run0 :=
  box27686_24_gram379_run0_eq

private def box27686_24_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram379_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram379_left : Option (Grid 12) := box27686_24_gram379_leftRows.map Grid.ofRows
private theorem box27686_24_gram379_left_eq : splitChild? row27686Orientation.signs box27686_24_gram379_run0 0 0 3 7 (7441374756564) false = box27686_24_gram379_left := by decide +kernel

private def box27686_24_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram379_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram379_right : Option (Grid 12) := box27686_24_gram379_rightRows.map Grid.ofRows
private theorem box27686_24_gram379_right_eq : splitChild? row27686Orientation.signs box27686_24_gram379_run0 0 0 3 7 (7441374756564) true = box27686_24_gram379_right := by decide +kernel

private def box27686_24_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram379_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_24_gram380_run0 : Option (Grid 12) := box27686_24_gram380_run0Rows.map Grid.ofRows
private theorem box27686_24_gram380_run0_eq : (box27686_24_gram379_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_24_gram380_run0 := by decide +kernel

private theorem box27686_24_gram380_run : box27686_24_gram379_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_24_gram380_run0 :=
  box27686_24_gram380_run0_eq

private def box27686_24_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram380_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram380_left : Option (Grid 12) := box27686_24_gram380_leftRows.map Grid.ofRows
private theorem box27686_24_gram380_left_eq : splitChild? row27686Orientation.signs box27686_24_gram380_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram380_left := by decide +kernel

private def box27686_24_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram380_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram380_right : Option (Grid 12) := box27686_24_gram380_rightRows.map Grid.ofRows
private theorem box27686_24_gram380_right_eq : splitChild? row27686Orientation.signs box27686_24_gram380_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram380_right := by decide +kernel

private def box27686_24_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram380_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b7813270b398b198b7949174b19397839873917387a1973191749783817387a187418493817387a1874198408493817384715371981087a384738073914387a1a37143717031))).map Grid.toRows)
private def box27686_24_gram381_run0 : Option (Grid 12) := box27686_24_gram381_run0Rows.map Grid.ofRows
private theorem box27686_24_gram381_run0_eq : (box27686_24_gram380_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b7813270b398b198b7949174b19397839873917387a1973191749783817387a187418493817387a1874198408493817384715371981087a384738073914387a1a37143717031)) = box27686_24_gram381_run0 := by decide +kernel

private def box27686_24_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram381_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b753b7813270b398))).map Grid.toRows)
private def box27686_24_gram381_run32 : Option (Grid 12) := box27686_24_gram381_run32Rows.map Grid.ofRows
private theorem box27686_24_gram381_run32_eq : (box27686_24_gram381_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b753b7813270b398)) = box27686_24_gram381_run32 := by decide +kernel

private theorem box27686_24_gram381_run : box27686_24_gram380_left.bind (run row27686Orientation.signs 41 0x52b6b265b573b2735273b753b7813270b398b198b7949174b19397839873917387a1973191749783817387a187418493817387a1874198408493817384715371981087a384738073914387a1a37143717031) = box27686_24_gram381_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b2735273b753b7813270b398b198b7949174b19397839873917387a1973191749783817387a187418493817387a1874198408493817384715371981087a384738073914387a1a37143717031 box27686_24_gram381_run0_eq (box27686_24_gram381_run32_eq)

def box27686_24_gram381 : Tree 12 := .close 41 0x52b6b265b573b2735273b753b7813270b398b198b7949174b19397839873917387a1973191749783817387a187418493817387a1874198408493817384715371981087a384738073914387a1a37143717031
private theorem box27686_24_gram381_checked : box27686_24_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram380_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram381_run (by decide +kernel)

private def box27686_24_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram380_right.bind (run row27686Orientation.signs 32 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a1847187419840321091749783817321738073765387a184718741817387a184718741817387a18741321084938173217387a15031984081738073847153714031327087a3847387a175a1a37143717031))).map Grid.toRows)
private def box27686_24_gram382_run0 : Option (Grid 12) := box27686_24_gram382_run0Rows.map Grid.ofRows
private theorem box27686_24_gram382_run0_eq : (box27686_24_gram380_right.bind (run row27686Orientation.signs 32 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a1847187419840321091749783817321738073765387a184718741817387a184718741817387a18741321084938173217387a15031984081738073847153714031327087a3847387a175a1a37143717031)) = box27686_24_gram382_run0 := by decide +kernel

private def box27686_24_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram382_run0.bind (run row27686Orientation.signs 32 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a184718741984032109174978381732173))).map Grid.toRows)
private def box27686_24_gram382_run32 : Option (Grid 12) := box27686_24_gram382_run32Rows.map Grid.ofRows
private theorem box27686_24_gram382_run32_eq : (box27686_24_gram382_run0.bind (run row27686Orientation.signs 32 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a184718741984032109174978381732173)) = box27686_24_gram382_run32 := by decide +kernel

private def box27686_24_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram382_run32.bind (run row27686Orientation.signs 32 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731))).map Grid.toRows)
private def box27686_24_gram382_run64 : Option (Grid 12) := box27686_24_gram382_run64Rows.map Grid.ofRows
private theorem box27686_24_gram382_run64_eq : (box27686_24_gram382_run32.bind (run row27686Orientation.signs 32 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731)) = box27686_24_gram382_run64 := by decide +kernel

private def box27686_24_gram382_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram382_run64.bind (run row27686Orientation.signs 7 0xb763b753b382b562b3526352b732))).map Grid.toRows)
private def box27686_24_gram382_run96 : Option (Grid 12) := box27686_24_gram382_run96Rows.map Grid.ofRows
private theorem box27686_24_gram382_run96_eq : (box27686_24_gram382_run64.bind (run row27686Orientation.signs 7 0xb763b753b382b562b3526352b732)) = box27686_24_gram382_run96 := by decide +kernel

private theorem box27686_24_gram382_run : box27686_24_gram380_right.bind (run row27686Orientation.signs 103 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a1847187419840321091749783817321738073765387a184718741817387a184718741817387a18741321084938173217387a15031984081738073847153714031327087a3847387a175a1a37143717031) = box27686_24_gram382_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a1847187419840321091749783817321738073765387a184718741817387a184718741817387a18741321084938173217387a15031984081738073847153714031327087a3847387a175a1a37143717031 box27686_24_gram382_run0_eq (run_from_eq row27686Orientation.signs 32 39 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a184718741984032109174978381732173 box27686_24_gram382_run32_eq (run_from_eq row27686Orientation.signs 32 7 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731 box27686_24_gram382_run64_eq (box27686_24_gram382_run96_eq)))

def box27686_24_gram382 : Tree 12 := .close 103 0xb763b753b382b562b3526352b732763263b996b8b39852b6b2659873b573b273b78187419731862163203210b398b19852b6b794917497839873b573b273827381736152605287a1b78187419731b398b198b79491749783987352739173817387a1874197319174b19397838173217387a187413210b3988173217387a1847187419840321091749783817321738073765387a184718741817387a184718741817387a18741321084938173217387a15031984081738073847153714031327087a3847387a175a1a37143717031
private theorem box27686_24_gram382_checked : box27686_24_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram380_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram382_run (by decide +kernel)

def box27686_24_gram380 : Tree 12 := .split 2 0x87a3a371 1 7 (-83406183512807) box27686_24_gram381 box27686_24_gram382
private theorem box27686_24_gram380_checked : box27686_24_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram379_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram380_run box27686_24_gram380_left_eq box27686_24_gram380_right_eq box27686_24_gram381_checked box27686_24_gram382_checked

private def box27686_24_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram379_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_24_gram383_run0 : Option (Grid 12) := box27686_24_gram383_run0Rows.map Grid.ofRows
private theorem box27686_24_gram383_run0_eq : (box27686_24_gram379_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_24_gram383_run0 := by decide +kernel

private theorem box27686_24_gram383_run : box27686_24_gram379_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_24_gram383_run0 :=
  box27686_24_gram383_run0_eq

private def box27686_24_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram383_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram383_left : Option (Grid 12) := box27686_24_gram383_leftRows.map Grid.ofRows
private theorem box27686_24_gram383_left_eq : splitChild? row27686Orientation.signs box27686_24_gram383_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram383_left := by decide +kernel

private def box27686_24_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram383_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram383_right : Option (Grid 12) := box27686_24_gram383_rightRows.map Grid.ofRows
private theorem box27686_24_gram383_right_eq : splitChild? row27686Orientation.signs box27686_24_gram383_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram383_right := by decide +kernel

private def box27686_24_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram383_left.bind (run row27686Orientation.signs 32 0xa0848493a083a073807387a143918091a4818471a387917497839173817387a18741978381738471874187a3849381738471a3414031981087a384738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram384_run0 : Option (Grid 12) := box27686_24_gram384_run0Rows.map Grid.ofRows
private theorem box27686_24_gram384_run0_eq : (box27686_24_gram383_left.bind (run row27686Orientation.signs 32 0xa0848493a083a073807387a143918091a4818471a387917497839173817387a18741978381738471874187a3849381738471a3414031981087a384738073914387a1a471a37143717031)) = box27686_24_gram384_run0 := by decide +kernel

private def box27686_24_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram384_run0.bind (run row27686Orientation.signs 5 0xa0848493a083a0738073))).map Grid.toRows)
private def box27686_24_gram384_run32 : Option (Grid 12) := box27686_24_gram384_run32Rows.map Grid.ofRows
private theorem box27686_24_gram384_run32_eq : (box27686_24_gram384_run0.bind (run row27686Orientation.signs 5 0xa0848493a083a0738073)) = box27686_24_gram384_run32 := by decide +kernel

private theorem box27686_24_gram384_run : box27686_24_gram383_left.bind (run row27686Orientation.signs 37 0xa0848493a083a073807387a143918091a4818471a387917497839173817387a18741978381738471874187a3849381738471a3414031981087a384738073914387a1a471a37143717031) = box27686_24_gram384_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa0848493a083a073807387a143918091a4818471a387917497839173817387a18741978381738471874187a3849381738471a3414031981087a384738073914387a1a471a37143717031 box27686_24_gram384_run0_eq (box27686_24_gram384_run32_eq)

def box27686_24_gram384 : Tree 12 := .close 37 0xa0848493a083a073807387a143918091a4818471a387917497839173817387a18741978381738471874187a3849381738471a3414031981087a384738073914387a1a471a37143717031
private theorem box27686_24_gram384_checked : box27686_24_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram384_run (by decide +kernel)

private def box27686_24_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram383_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a18741817387a18471874198408173807387a187418493817384718741984087a384938473527381735371a34140313270981087a38073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram385_run0 : Option (Grid 12) := box27686_24_gram385_run0Rows.map Grid.ofRows
private theorem box27686_24_gram385_run0_eq : (box27686_24_gram383_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a18741817387a18471874198408173807387a187418493817384718741984087a384938473527381735371a34140313270981087a38073914387a175a1a471a37143717031)) = box27686_24_gram385_run0 := by decide +kernel

private def box27686_24_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram385_run0.bind (run row27686Orientation.signs 20 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a187418173))).map Grid.toRows)
private def box27686_24_gram385_run32 : Option (Grid 12) := box27686_24_gram385_run32Rows.map Grid.ofRows
private theorem box27686_24_gram385_run32_eq : (box27686_24_gram385_run0.bind (run row27686Orientation.signs 20 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a187418173)) = box27686_24_gram385_run32 := by decide +kernel

private theorem box27686_24_gram385_run : box27686_24_gram383_right.bind (run row27686Orientation.signs 52 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a18741817387a18471874198408173807387a187418493817384718741984087a384938473527381735371a34140313270981087a38073914387a175a1a471a37143717031) = box27686_24_gram385_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a18741817387a18471874198408173807387a187418493817384718741984087a384938473527381735371a34140313270981087a38073914387a175a1a471a37143717031 box27686_24_gram385_run0_eq (box27686_24_gram385_run32_eq)

def box27686_24_gram385 : Tree 12 := .close 52 0x52b6b573b273b753b781b398b198b794b1939783987387a19731b39891749783817387a18741817387a18471874198408173807387a187418493817384718741984087a384938473527381735371a34140313270981087a38073914387a175a1a471a37143717031
private theorem box27686_24_gram385_checked : box27686_24_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram383_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram385_run (by decide +kernel)

def box27686_24_gram383 : Tree 12 := .split 2 0x87a3a371 1 7 (-83406183512807) box27686_24_gram384 box27686_24_gram385
private theorem box27686_24_gram383_checked : box27686_24_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram379_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram383_run box27686_24_gram383_left_eq box27686_24_gram383_right_eq box27686_24_gram384_checked box27686_24_gram385_checked

def box27686_24_gram379 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (7441374756564) box27686_24_gram380 box27686_24_gram383
private theorem box27686_24_gram379_checked : box27686_24_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram377_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram379_run box27686_24_gram379_left_eq box27686_24_gram379_right_eq box27686_24_gram380_checked box27686_24_gram383_checked

def box27686_24_gram377 : Tree 12 := .split 1 0x7031 1 10 (94769787918475) box27686_24_gram378 box27686_24_gram379
private theorem box27686_24_gram377_checked : box27686_24_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram367_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram377_run box27686_24_gram377_left_eq box27686_24_gram377_right_eq box27686_24_gram378_checked box27686_24_gram379_checked

def box27686_24_gram367 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram368 box27686_24_gram377
theorem box27686_24_gram367_checked : box27686_24_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram341_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram367_run box27686_24_gram367_left_eq box27686_24_gram367_right_eq box27686_24_gram368_checked box27686_24_gram377_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
