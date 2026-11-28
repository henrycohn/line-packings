module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram334_run : box27686_23_gram333_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram333_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram333_left

private def box27686_23_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram333_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram334_left : Option (Grid 12) := box27686_23_gram334_leftRows.map Grid.ofRows
private theorem box27686_23_gram334_left_eq : splitChild? row27686Orientation.signs box27686_23_gram333_left 0 0 1 7 (-94359057447180) false = box27686_23_gram334_left := by decide +kernel

private def box27686_23_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram333_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram334_right : Option (Grid 12) := box27686_23_gram334_rightRows.map Grid.ofRows
private theorem box27686_23_gram334_right_eq : splitChild? row27686Orientation.signs box27686_23_gram333_left 0 0 1 7 (-94359057447180) true = box27686_23_gram334_right := by decide +kernel

private def box27686_23_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram334_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram335_run0 : Option (Grid 12) := box27686_23_gram335_run0Rows.map Grid.ofRows
private theorem box27686_23_gram335_run0_eq : (box27686_23_gram334_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram335_run0 := by decide +kernel

private theorem box27686_23_gram335_run : box27686_23_gram334_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram335_run0 :=
  box27686_23_gram335_run0_eq

private def box27686_23_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram335_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram335_left : Option (Grid 12) := box27686_23_gram335_leftRows.map Grid.ofRows
private theorem box27686_23_gram335_left_eq : splitChild? row27686Orientation.signs box27686_23_gram335_run0 0 0 1 10 (94359057447178) false = box27686_23_gram335_left := by decide +kernel

private def box27686_23_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram335_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram335_right : Option (Grid 12) := box27686_23_gram335_rightRows.map Grid.ofRows
private theorem box27686_23_gram335_right_eq : splitChild? row27686Orientation.signs box27686_23_gram335_run0 0 0 1 10 (94359057447178) true = box27686_23_gram335_right := by decide +kernel

private def box27686_23_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram335_left.bind (run row27686Orientation.signs 21 0x8174849387a1981081748493807387a1981084a781738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram336_run0 : Option (Grid 12) := box27686_23_gram336_run0Rows.map Grid.ofRows
private theorem box27686_23_gram336_run0_eq : (box27686_23_gram335_left.bind (run row27686Orientation.signs 21 0x8174849387a1981081748493807387a1981084a781738073914387a14371437587a375a154a1a471a371)) = box27686_23_gram336_run0 := by decide +kernel

private theorem box27686_23_gram336_run : box27686_23_gram335_left.bind (run row27686Orientation.signs 21 0x8174849387a1981081748493807387a1981084a781738073914387a14371437587a375a154a1a471a371) = box27686_23_gram336_run0 :=
  box27686_23_gram336_run0_eq

def box27686_23_gram336 : Tree 12 := .close 21 0x8174849387a1981081748493807387a1981084a781738073914387a14371437587a375a154a1a471a371
private theorem box27686_23_gram336_checked : box27686_23_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram336_run (by decide +kernel)

private def box27686_23_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram335_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram337_run0 : Option (Grid 12) := box27686_23_gram337_run0Rows.map Grid.ofRows
private theorem box27686_23_gram337_run0_eq : (box27686_23_gram335_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471)) = box27686_23_gram337_run0 := by decide +kernel

private theorem box27686_23_gram337_run : box27686_23_gram335_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471) = box27686_23_gram337_run0 :=
  box27686_23_gram337_run0_eq

private def box27686_23_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram337_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram337_left : Option (Grid 12) := box27686_23_gram337_leftRows.map Grid.ofRows
private theorem box27686_23_gram337_left_eq : splitChild? row27686Orientation.signs box27686_23_gram337_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram337_left := by decide +kernel

private def box27686_23_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram337_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram337_right : Option (Grid 12) := box27686_23_gram337_rightRows.map Grid.ofRows
private theorem box27686_23_gram337_right_eq : splitChild? row27686Orientation.signs box27686_23_gram337_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram337_right := by decide +kernel

private def box27686_23_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram337_left.bind (run row27686Orientation.signs 10 0x9173974097419140403187a39143a37143717031))).map Grid.toRows)
private def box27686_23_gram338_run0 : Option (Grid 12) := box27686_23_gram338_run0Rows.map Grid.ofRows
private theorem box27686_23_gram338_run0_eq : (box27686_23_gram337_left.bind (run row27686Orientation.signs 10 0x9173974097419140403187a39143a37143717031)) = box27686_23_gram338_run0 := by decide +kernel

private theorem box27686_23_gram338_run : box27686_23_gram337_left.bind (run row27686Orientation.signs 10 0x9173974097419140403187a39143a37143717031) = box27686_23_gram338_run0 :=
  box27686_23_gram338_run0_eq

private def box27686_23_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram338_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram338_left : Option (Grid 12) := box27686_23_gram338_leftRows.map Grid.ofRows
private theorem box27686_23_gram338_left_eq : splitChild? row27686Orientation.signs box27686_23_gram338_run0 0 0 1 10 (105745263104631) false = box27686_23_gram338_left := by decide +kernel

private def box27686_23_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram338_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram338_right : Option (Grid 12) := box27686_23_gram338_rightRows.map Grid.ofRows
private theorem box27686_23_gram338_right_eq : splitChild? row27686Orientation.signs box27686_23_gram338_run0 0 0 1 10 (105745263104631) true = box27686_23_gram338_right := by decide +kernel

private def box27686_23_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram338_left.bind (run row27686Orientation.signs 8 0x71a881748793849387a19871817387a1))).map Grid.toRows)
private def box27686_23_gram339_run0 : Option (Grid 12) := box27686_23_gram339_run0Rows.map Grid.ofRows
private theorem box27686_23_gram339_run0_eq : (box27686_23_gram338_left.bind (run row27686Orientation.signs 8 0x71a881748793849387a19871817387a1)) = box27686_23_gram339_run0 := by decide +kernel

private theorem box27686_23_gram339_run : box27686_23_gram338_left.bind (run row27686Orientation.signs 8 0x71a881748793849387a19871817387a1) = box27686_23_gram339_run0 :=
  box27686_23_gram339_run0_eq

def box27686_23_gram339 : Tree 12 := .close 8 0x71a881748793849387a19871817387a1
private theorem box27686_23_gram339_checked : box27686_23_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram338_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram339_run (by decide +kernel)

private def box27686_23_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram338_right.bind (run row27686Orientation.signs 32 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b78187419740b398b198b7947094917497839873817387a18741817387a184a18471b1938173a490a940b39887938493a9839873a07398715371a341a04187a175a1a471))).map Grid.toRows)
private def box27686_23_gram340_run0 : Option (Grid 12) := box27686_23_gram340_run0Rows.map Grid.ofRows
private theorem box27686_23_gram340_run0_eq : (box27686_23_gram338_right.bind (run row27686Orientation.signs 32 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b78187419740b398b198b7947094917497839873817387a18741817387a184a18471b1938173a490a940b39887938493a9839873a07398715371a341a04187a175a1a471)) = box27686_23_gram340_run0 := by decide +kernel

private def box27686_23_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram340_run0.bind (run row27686Orientation.signs 17 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b7818741))).map Grid.toRows)
private def box27686_23_gram340_run32 : Option (Grid 12) := box27686_23_gram340_run32Rows.map Grid.ofRows
private theorem box27686_23_gram340_run32_eq : (box27686_23_gram340_run0.bind (run row27686Orientation.signs 17 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b7818741)) = box27686_23_gram340_run32 := by decide +kernel

private theorem box27686_23_gram340_run : box27686_23_gram338_right.bind (run row27686Orientation.signs 49 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b78187419740b398b198b7947094917497839873817387a18741817387a184a18471b1938173a490a940b39887938493a9839873a07398715371a341a04187a175a1a471) = box27686_23_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b78187419740b398b198b7947094917497839873817387a18741817387a184a18471b1938173a490a940b39887938493a9839873a07398715371a341a04187a175a1a471 box27686_23_gram340_run0_eq (box27686_23_gram340_run32_eq)

def box27686_23_gram340 : Tree 12 := .close 49 0xb791b781b7518741973171a8b198b1a59174817497839873b57387a1ba81b78187419740b398b198b7947094917497839873817387a18741817387a184a18471b1938173a490a940b39887938493a9839873a07398715371a341a04187a175a1a471
private theorem box27686_23_gram340_checked : box27686_23_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram340_run (by decide +kernel)

def box27686_23_gram338 : Tree 12 := .split 10 0x9173974097419140403187a39143a37143717031 1 10 (105745263104631) box27686_23_gram339 box27686_23_gram340
private theorem box27686_23_gram338_checked : box27686_23_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram337_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram338_run box27686_23_gram338_left_eq box27686_23_gram338_right_eq box27686_23_gram339_checked box27686_23_gram340_checked

private def box27686_23_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram337_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_23_gram341_run0 : Option (Grid 12) := box27686_23_gram341_run0Rows.map Grid.ofRows
private theorem box27686_23_gram341_run0_eq : (box27686_23_gram337_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_23_gram341_run0 := by decide +kernel

private theorem box27686_23_gram341_run : box27686_23_gram337_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_23_gram341_run0 :=
  box27686_23_gram341_run0_eq

private def box27686_23_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram341_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram341_left : Option (Grid 12) := box27686_23_gram341_leftRows.map Grid.ofRows
private theorem box27686_23_gram341_left_eq : splitChild? row27686Orientation.signs box27686_23_gram341_run0 0 0 1 10 (105745263104631) false = box27686_23_gram341_left := by decide +kernel

private def box27686_23_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram341_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram341_right : Option (Grid 12) := box27686_23_gram341_rightRows.map Grid.ofRows
private theorem box27686_23_gram341_right_eq : splitChild? row27686Orientation.signs box27686_23_gram341_run0 0 0 1 10 (105745263104631) true = box27686_23_gram341_right := by decide +kernel

private def box27686_23_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram341_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1))).map Grid.toRows)
private def box27686_23_gram342_run0 : Option (Grid 12) := box27686_23_gram342_run0Rows.map Grid.ofRows
private theorem box27686_23_gram342_run0_eq : (box27686_23_gram341_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1)) = box27686_23_gram342_run0 := by decide +kernel

private theorem box27686_23_gram342_run : box27686_23_gram341_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1) = box27686_23_gram342_run0 :=
  box27686_23_gram342_run0_eq

def box27686_23_gram342 : Tree 12 := .close 8 0x97319174978387a198108173807387a1
private theorem box27686_23_gram342_checked : box27686_23_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram341_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram342_run (by decide +kernel)

private def box27686_23_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram341_right.bind (run row27686Orientation.signs 32 0x91749783917387a181909810719491749783908398739173807387a18091973191749783817387a18741817387a1874184938173874198408493847198108473807387a187a3a341))).map Grid.toRows)
private def box27686_23_gram343_run0 : Option (Grid 12) := box27686_23_gram343_run0Rows.map Grid.ofRows
private theorem box27686_23_gram343_run0_eq : (box27686_23_gram341_right.bind (run row27686Orientation.signs 32 0x91749783917387a181909810719491749783908398739173807387a18091973191749783817387a18741817387a1874184938173874198408493847198108473807387a187a3a341)) = box27686_23_gram343_run0 := by decide +kernel

private def box27686_23_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram343_run0.bind (run row27686Orientation.signs 4 0x91749783917387a1))).map Grid.toRows)
private def box27686_23_gram343_run32 : Option (Grid 12) := box27686_23_gram343_run32Rows.map Grid.ofRows
private theorem box27686_23_gram343_run32_eq : (box27686_23_gram343_run0.bind (run row27686Orientation.signs 4 0x91749783917387a1)) = box27686_23_gram343_run32 := by decide +kernel

private theorem box27686_23_gram343_run : box27686_23_gram341_right.bind (run row27686Orientation.signs 36 0x91749783917387a181909810719491749783908398739173807387a18091973191749783817387a18741817387a1874184938173874198408493847198108473807387a187a3a341) = box27686_23_gram343_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x91749783917387a181909810719491749783908398739173807387a18091973191749783817387a18741817387a1874184938173874198408493847198108473807387a187a3a341 box27686_23_gram343_run0_eq (box27686_23_gram343_run32_eq)

def box27686_23_gram343 : Tree 12 := .close 36 0x91749783917387a181909810719491749783908398739173807387a18091973191749783817387a18741817387a1874184938173874198408493847198108473807387a187a3a341
private theorem box27686_23_gram343_checked : box27686_23_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram341_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram343_run (by decide +kernel)

def box27686_23_gram341 : Tree 12 := .split 3 0x87a3a3717031 1 10 (105745263104631) box27686_23_gram342 box27686_23_gram343
private theorem box27686_23_gram341_checked : box27686_23_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram337_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram341_run box27686_23_gram341_left_eq box27686_23_gram341_right_eq box27686_23_gram342_checked box27686_23_gram343_checked

def box27686_23_gram337 : Tree 12 := .split 6 0x91434371437575a154a1a471 3 7 (-16666236474296) box27686_23_gram338 box27686_23_gram341
private theorem box27686_23_gram337_checked : box27686_23_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram337_run box27686_23_gram337_left_eq box27686_23_gram337_right_eq box27686_23_gram338_checked box27686_23_gram341_checked

def box27686_23_gram335 : Tree 12 := .split 1 0x7031 1 10 (94359057447178) box27686_23_gram336 box27686_23_gram337
private theorem box27686_23_gram335_checked : box27686_23_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram335_run box27686_23_gram335_left_eq box27686_23_gram335_right_eq box27686_23_gram336_checked box27686_23_gram337_checked

private def box27686_23_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram334_right.bind (run row27686Orientation.signs 6 0x9230327087a3a471a3717031))).map Grid.toRows)
private def box27686_23_gram344_run0 : Option (Grid 12) := box27686_23_gram344_run0Rows.map Grid.ofRows
private theorem box27686_23_gram344_run0_eq : (box27686_23_gram334_right.bind (run row27686Orientation.signs 6 0x9230327087a3a471a3717031)) = box27686_23_gram344_run0 := by decide +kernel

private theorem box27686_23_gram344_run : box27686_23_gram334_right.bind (run row27686Orientation.signs 6 0x9230327087a3a471a3717031) = box27686_23_gram344_run0 :=
  box27686_23_gram344_run0_eq

private def box27686_23_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram344_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram344_left : Option (Grid 12) := box27686_23_gram344_leftRows.map Grid.ofRows
private theorem box27686_23_gram344_left_eq : splitChild? row27686Orientation.signs box27686_23_gram344_run0 0 0 1 10 (94359057447178) false = box27686_23_gram344_left := by decide +kernel

private def box27686_23_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram344_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram344_right : Option (Grid 12) := box27686_23_gram344_rightRows.map Grid.ofRows
private theorem box27686_23_gram344_right_eq : splitChild? row27686Orientation.signs box27686_23_gram344_run0 0 0 1 10 (94359057447178) true = box27686_23_gram344_right := by decide +kernel

private def box27686_23_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram344_left.bind (run row27686Orientation.signs 32 0x817387a191749783817387a18091874170949174b19397839173817387a187419731b398817387a187419840917484939783817387a18471403198408493817380739853954387a18571847153714371954184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_23_gram345_run0 : Option (Grid 12) := box27686_23_gram345_run0Rows.map Grid.ofRows
private theorem box27686_23_gram345_run0_eq : (box27686_23_gram344_left.bind (run row27686Orientation.signs 32 0x817387a191749783817387a18091874170949174b19397839173817387a187419731b398817387a187419840917484939783817387a18471403198408493817380739853954387a18571847153714371954184a74375817387a175a154a1a471)) = box27686_23_gram345_run0 := by decide +kernel

private def box27686_23_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram345_run0.bind (run row27686Orientation.signs 16 0x817387a191749783817387a18091874170949174b19397839173817387a18741))).map Grid.toRows)
private def box27686_23_gram345_run32 : Option (Grid 12) := box27686_23_gram345_run32Rows.map Grid.ofRows
private theorem box27686_23_gram345_run32_eq : (box27686_23_gram345_run0.bind (run row27686Orientation.signs 16 0x817387a191749783817387a18091874170949174b19397839173817387a18741)) = box27686_23_gram345_run32 := by decide +kernel

private theorem box27686_23_gram345_run : box27686_23_gram344_left.bind (run row27686Orientation.signs 48 0x817387a191749783817387a18091874170949174b19397839173817387a187419731b398817387a187419840917484939783817387a18471403198408493817380739853954387a18571847153714371954184a74375817387a175a154a1a471) = box27686_23_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x817387a191749783817387a18091874170949174b19397839173817387a187419731b398817387a187419840917484939783817387a18471403198408493817380739853954387a18571847153714371954184a74375817387a175a154a1a471 box27686_23_gram345_run0_eq (box27686_23_gram345_run32_eq)

private def box27686_23_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram345_run32 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram345_left : Option (Grid 12) := box27686_23_gram345_leftRows.map Grid.ofRows
private theorem box27686_23_gram345_left_eq : splitChild? row27686Orientation.signs box27686_23_gram345_run32 0 0 3 7 (-16666236474296) false = box27686_23_gram345_left := by decide +kernel

private def box27686_23_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram345_run32 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram345_right : Option (Grid 12) := box27686_23_gram345_rightRows.map Grid.ofRows
private theorem box27686_23_gram345_right_eq : splitChild? row27686Orientation.signs box27686_23_gram345_run32 0 0 3 7 (-16666236474296) true = box27686_23_gram345_right := by decide +kernel

private def box27686_23_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram345_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371874197318270327021303210b398b1984287b7947094b18471849174849397839083987382739173817321738073703287a18471437187419731327082302130))).map Grid.toRows)
private def box27686_23_gram346_run0 : Option (Grid 12) := box27686_23_gram346_run0Rows.map Grid.ofRows
private theorem box27686_23_gram346_run0_eq : (box27686_23_gram345_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371874197318270327021303210b398b1984287b7947094b18471849174849397839083987382739173817321738073703287a18471437187419731327082302130)) = box27686_23_gram346_run0 := by decide +kernel

private def box27686_23_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram346_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371))).map Grid.toRows)
private def box27686_23_gram346_run32 : Option (Grid 12) := box27686_23_gram346_run32Rows.map Grid.ofRows
private theorem box27686_23_gram346_run32_eq : (box27686_23_gram346_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371)) = box27686_23_gram346_run32 := by decide +kernel

private def box27686_23_gram346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram346_run32.bind (run row27686Orientation.signs 6 0xb265b573b2735273b753b562))).map Grid.toRows)
private def box27686_23_gram346_run64 : Option (Grid 12) := box27686_23_gram346_run64Rows.map Grid.ofRows
private theorem box27686_23_gram346_run64_eq : (box27686_23_gram346_run32.bind (run row27686Orientation.signs 6 0xb265b573b2735273b753b562)) = box27686_23_gram346_run64 := by decide +kernel

private theorem box27686_23_gram346_run : box27686_23_gram345_left.bind (run row27686Orientation.signs 70 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371874197318270327021303210b398b1984287b7947094b18471849174849397839083987382739173817321738073703287a18471437187419731327082302130) = box27686_23_gram346_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371874197318270327021303210b398b1984287b7947094b18471849174849397839083987382739173817321738073703287a18471437187419731327082302130 box27686_23_gram346_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371 box27686_23_gram346_run32_eq (box27686_23_gram346_run64_eq))

def box27686_23_gram346 : Tree 12 := .close 70 0xb265b573b2735273b753b562753275a1b7815371b251874132702130b398b19852b67094b28471849174849397839873b5738273527381732173703287a175a14391b781b481428184715371874197318270327021303210b398b1984287b7947094b18471849174849397839083987382739173817321738073703287a18471437187419731327082302130
private theorem box27686_23_gram346_checked : box27686_23_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram345_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram346_run (by decide +kernel)

private def box27686_23_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram345_right.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b75375a1b781537187413270b398b198b79471947094978390839873917381739731))).map Grid.toRows)
private def box27686_23_gram347_run0 : Option (Grid 12) := box27686_23_gram347_run0Rows.map Grid.ofRows
private theorem box27686_23_gram347_run0_eq : (box27686_23_gram345_right.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b75375a1b781537187413270b398b198b79471947094978390839873917381739731)) = box27686_23_gram347_run0 := by decide +kernel

private theorem box27686_23_gram347_run : box27686_23_gram345_right.bind (run row27686Orientation.signs 22 0x52b6b265b573b2735273b75375a1b781537187413270b398b198b79471947094978390839873917381739731) = box27686_23_gram347_run0 :=
  box27686_23_gram347_run0_eq

def box27686_23_gram347 : Tree 12 := .close 22 0x52b6b265b573b2735273b75375a1b781537187413270b398b198b79471947094978390839873917381739731
private theorem box27686_23_gram347_checked : box27686_23_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram345_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram347_run (by decide +kernel)

def box27686_23_gram345 : Tree 12 := .split 48 0x817387a191749783817387a18091874170949174b19397839173817387a187419731b398817387a187419840917484939783817387a18471403198408493817380739853954387a18571847153714371954184a74375817387a175a154a1a471 3 7 (-16666236474296) box27686_23_gram346 box27686_23_gram347
private theorem box27686_23_gram345_checked : box27686_23_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram344_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram345_run box27686_23_gram345_left_eq box27686_23_gram345_right_eq box27686_23_gram346_checked box27686_23_gram347_checked

private def box27686_23_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram344_right.bind (run row27686Orientation.signs 7 0x9541437587a375a154a1a371a941))).map Grid.toRows)
private def box27686_23_gram348_run0 : Option (Grid 12) := box27686_23_gram348_run0Rows.map Grid.ofRows
private theorem box27686_23_gram348_run0_eq : (box27686_23_gram344_right.bind (run row27686Orientation.signs 7 0x9541437587a375a154a1a371a941)) = box27686_23_gram348_run0 := by decide +kernel

private theorem box27686_23_gram348_run : box27686_23_gram344_right.bind (run row27686Orientation.signs 7 0x9541437587a375a154a1a371a941) = box27686_23_gram348_run0 :=
  box27686_23_gram348_run0_eq

private def box27686_23_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram348_run0 0 0 3 7 (-16666236474296) false).map Grid.toRows)
private def box27686_23_gram348_left : Option (Grid 12) := box27686_23_gram348_leftRows.map Grid.ofRows
private theorem box27686_23_gram348_left_eq : splitChild? row27686Orientation.signs box27686_23_gram348_run0 0 0 3 7 (-16666236474296) false = box27686_23_gram348_left := by decide +kernel

private def box27686_23_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram348_run0 0 0 3 7 (-16666236474296) true).map Grid.toRows)
private def box27686_23_gram348_right : Option (Grid 12) := box27686_23_gram348_rightRows.map Grid.ofRows
private theorem box27686_23_gram348_right_eq : splitChild? row27686Orientation.signs box27686_23_gram348_run0 0 0 3 7 (-16666236474296) true = box27686_23_gram348_right := by decide +kernel

private def box27686_23_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram348_left.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_23_gram349_run0 : Option (Grid 12) := box27686_23_gram349_run0Rows.map Grid.ofRows
private theorem box27686_23_gram349_run0_eq : (box27686_23_gram348_left.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_23_gram349_run0 := by decide +kernel

private theorem box27686_23_gram349_run : box27686_23_gram348_left.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_23_gram349_run0 :=
  box27686_23_gram349_run0_eq

private def box27686_23_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram349_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram349_left : Option (Grid 12) := box27686_23_gram349_leftRows.map Grid.ofRows
private theorem box27686_23_gram349_left_eq : splitChild? row27686Orientation.signs box27686_23_gram349_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram349_left := by decide +kernel

private def box27686_23_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram349_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram349_right : Option (Grid 12) := box27686_23_gram349_rightRows.map Grid.ofRows
private theorem box27686_23_gram349_right_eq : splitChild? row27686Orientation.signs box27686_23_gram349_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram349_right := by decide +kernel

private def box27686_23_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram349_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b39898738173217387a1847187419740213032108493987381732173974187419840914021308493978381739871847153719741403187a38493914375a1a37143717031))).map Grid.toRows)
private def box27686_23_gram350_run0 : Option (Grid 12) := box27686_23_gram350_run0Rows.map Grid.ofRows
private theorem box27686_23_gram350_run0_eq : (box27686_23_gram349_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b39898738173217387a1847187419740213032108493987381732173974187419840914021308493978381739871847153719741403187a38493914375a1a37143717031)) = box27686_23_gram350_run0 := by decide +kernel

private def box27686_23_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram350_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b3989873))).map Grid.toRows)
private def box27686_23_gram350_run32 : Option (Grid 12) := box27686_23_gram350_run32Rows.map Grid.ofRows
private theorem box27686_23_gram350_run32_eq : (box27686_23_gram350_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b3989873)) = box27686_23_gram350_run32 := by decide +kernel

private def box27686_23_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram350_run32.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_23_gram350_run64 : Option (Grid 12) := box27686_23_gram350_run64Rows.map Grid.ofRows
private theorem box27686_23_gram350_run64_eq : (box27686_23_gram350_run32.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_23_gram350_run64 := by decide +kernel

private theorem box27686_23_gram350_run : box27686_23_gram349_left.bind (run row27686Orientation.signs 66 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b39898738173217387a1847187419740213032108493987381732173974187419840914021308493978381739871847153719741403187a38493914375a1a37143717031) = box27686_23_gram350_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b39898738173217387a1847187419740213032108493987381732173974187419840914021308493978381739871847153719741403187a38493914375a1a37143717031 box27686_23_gram350_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b3989873 box27686_23_gram350_run32_eq (box27686_23_gram350_run64_eq))

def box27686_23_gram350 : Tree 12 := .close 66 0x52b6b265b573b2735273b753b78187413210b398b198b794917497839873b5738173217387a1b7813210b398b198b794b19398738173217387a1874121303210b39898738173217387a1847187419740213032108493987381732173974187419840914021308493978381739871847153719741403187a38493914375a1a37143717031
private theorem box27686_23_gram350_checked : box27686_23_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram349_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram350_run (by decide +kernel)

private def box27686_23_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram349_right.bind (run row27686Orientation.signs 32 0x527381732173874121303210817321738741213063203210849321736052a9409840213032108493527321738073507384715371a041983140312130321087a375a3847321739143a07287a175a1a471a371437170312130))).map Grid.toRows)
private def box27686_23_gram351_run0 : Option (Grid 12) := box27686_23_gram351_run0Rows.map Grid.ofRows
private theorem box27686_23_gram351_run0_eq : (box27686_23_gram349_right.bind (run row27686Orientation.signs 32 0x527381732173874121303210817321738741213063203210849321736052a9409840213032108493527321738073507384715371a041983140312130321087a375a3847321739143a07287a175a1a471a371437170312130)) = box27686_23_gram351_run0 := by decide +kernel

private def box27686_23_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram351_run0.bind (run row27686Orientation.signs 12 0x527381732173874121303210817321738741213063203210))).map Grid.toRows)
private def box27686_23_gram351_run32 : Option (Grid 12) := box27686_23_gram351_run32Rows.map Grid.ofRows
private theorem box27686_23_gram351_run32_eq : (box27686_23_gram351_run0.bind (run row27686Orientation.signs 12 0x527381732173874121303210817321738741213063203210)) = box27686_23_gram351_run32 := by decide +kernel

private theorem box27686_23_gram351_run : box27686_23_gram349_right.bind (run row27686Orientation.signs 44 0x527381732173874121303210817321738741213063203210849321736052a9409840213032108493527321738073507384715371a041983140312130321087a375a3847321739143a07287a175a1a471a371437170312130) = box27686_23_gram351_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x527381732173874121303210817321738741213063203210849321736052a9409840213032108493527321738073507384715371a041983140312130321087a375a3847321739143a07287a175a1a471a371437170312130 box27686_23_gram351_run0_eq (box27686_23_gram351_run32_eq)

private def box27686_23_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram351_run32 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram351_left : Option (Grid 12) := box27686_23_gram351_leftRows.map Grid.ofRows
private theorem box27686_23_gram351_left_eq : splitChild? row27686Orientation.signs box27686_23_gram351_run32 0 0 1 10 (105745263104631) false = box27686_23_gram351_left := by decide +kernel

private def box27686_23_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram351_run32 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram351_right : Option (Grid 12) := box27686_23_gram351_rightRows.map Grid.ofRows
private theorem box27686_23_gram351_right_eq : splitChild? row27686Orientation.signs box27686_23_gram351_run32 0 0 1 10 (105745263104631) true = box27686_23_gram351_right := by decide +kernel

private def box27686_23_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram351_left.bind (run row27686Orientation.signs 32 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352605287a18571547153719741874180418621a94091402130321061a582a390a3a983a2738273527381732173a0735073a653635287a175a184a1a471a3713210))).map Grid.toRows)
private def box27686_23_gram352_run0 : Option (Grid 12) := box27686_23_gram352_run0Rows.map Grid.ofRows
private theorem box27686_23_gram352_run0_eq : (box27686_23_gram351_left.bind (run row27686Orientation.signs 32 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352605287a18571547153719741874180418621a94091402130321061a582a390a3a983a2738273527381732173a0735073a653635287a175a184a1a471a3713210)) = box27686_23_gram352_run0 := by decide +kernel

private def box27686_23_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram352_run0.bind (run row27686Orientation.signs 17 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352))).map Grid.toRows)
private def box27686_23_gram352_run32 : Option (Grid 12) := box27686_23_gram352_run32Rows.map Grid.ofRows
private theorem box27686_23_gram352_run32_eq : (box27686_23_gram352_run0.bind (run row27686Orientation.signs 17 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352)) = box27686_23_gram352_run32 := by decide +kernel

private theorem box27686_23_gram352_run : box27686_23_gram351_left.bind (run row27686Orientation.signs 49 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352605287a18571547153719741874180418621a94091402130321061a582a390a3a983a2738273527381732173a0735073a653635287a175a184a1a471a3713210) = box27686_23_gram352_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352605287a18571547153719741874180418621a94091402130321061a582a390a3a983a2738273527381732173a0735073a653635287a175a184a1a471a3713210 box27686_23_gram352_run0_eq (box27686_23_gram352_run32_eq)

def box27686_23_gram352 : Tree 12 := .close 49 0x906160515041914061a996b861a5a685917498a397839083987385738073a6536352605287a18571547153719741874180418621a94091402130321061a582a390a3a983a2738273527381732173a0735073a653635287a175a184a1a471a3713210
private theorem box27686_23_gram352_checked : box27686_23_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram352_run (by decide +kernel)

private def box27686_23_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram351_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873a27352732173a65395436352547153719741a0418621a94091402130321061a587a382a390a3a983a273827352732173a653635275a1a471a371a04121303210))).map Grid.toRows)
private def box27686_23_gram353_run0 : Option (Grid 12) := box27686_23_gram353_run0Rows.map Grid.ofRows
private theorem box27686_23_gram353_run0_eq : (box27686_23_gram351_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873a27352732173a65395436352547153719741a0418621a94091402130321061a587a382a390a3a983a273827352732173a653635275a1a471a371a04121303210)) = box27686_23_gram353_run0 := by decide +kernel

private def box27686_23_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram353_run0.bind (run row27686Orientation.signs 15 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873))).map Grid.toRows)
private def box27686_23_gram353_run32 : Option (Grid 12) := box27686_23_gram353_run32Rows.map Grid.ofRows
private theorem box27686_23_gram353_run32_eq : (box27686_23_gram353_run0.bind (run row27686Orientation.signs 15 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873)) = box27686_23_gram353_run32 := by decide +kernel

private theorem box27686_23_gram353_run : box27686_23_gram351_right.bind (run row27686Orientation.signs 47 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873a27352732173a65395436352547153719741a0418621a94091402130321061a587a382a390a3a983a273827352732173a653635275a1a471a371a04121303210) = box27686_23_gram353_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873a27352732173a65395436352547153719741a0418621a94091402130321061a587a382a390a3a983a273827352732173a653635275a1a471a371a04121303210 box27686_23_gram353_run0_eq (box27686_23_gram353_run32_eq)

def box27686_23_gram353 : Tree 12 := .close 47 0x529696a592a3a6939562635296a1a6216321a940321096b861a592a39873a27352732173a65395436352547153719741a0418621a94091402130321061a587a382a390a3a983a273827352732173a653635275a1a471a371a04121303210
private theorem box27686_23_gram353_checked : box27686_23_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram351_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram353_run (by decide +kernel)

def box27686_23_gram351 : Tree 12 := .split 44 0x527381732173874121303210817321738741213063203210849321736052a9409840213032108493527321738073507384715371a041983140312130321087a375a3847321739143a07287a175a1a471a371437170312130 1 10 (105745263104631) box27686_23_gram352 box27686_23_gram353
private theorem box27686_23_gram351_checked : box27686_23_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram351_run box27686_23_gram351_left_eq box27686_23_gram351_right_eq box27686_23_gram352_checked box27686_23_gram353_checked

def box27686_23_gram349 : Tree 12 := .split 3 0x914040314371 1 7 (-82972851789727) box27686_23_gram350 box27686_23_gram351
private theorem box27686_23_gram349_checked : box27686_23_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram348_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram349_run box27686_23_gram349_left_eq box27686_23_gram349_right_eq box27686_23_gram350_checked box27686_23_gram351_checked

private def box27686_23_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram348_right.bind (run row27686Orientation.signs 5 0x21732130321021732130))).map Grid.toRows)
private def box27686_23_gram354_run0 : Option (Grid 12) := box27686_23_gram354_run0Rows.map Grid.ofRows
private theorem box27686_23_gram354_run0_eq : (box27686_23_gram348_right.bind (run row27686Orientation.signs 5 0x21732130321021732130)) = box27686_23_gram354_run0 := by decide +kernel

private theorem box27686_23_gram354_run : box27686_23_gram348_right.bind (run row27686Orientation.signs 5 0x21732130321021732130) = box27686_23_gram354_run0 :=
  box27686_23_gram354_run0_eq

private def box27686_23_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram354_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram354_left : Option (Grid 12) := box27686_23_gram354_leftRows.map Grid.ofRows
private theorem box27686_23_gram354_left_eq : splitChild? row27686Orientation.signs box27686_23_gram354_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram354_left := by decide +kernel

private def box27686_23_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram354_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram354_right : Option (Grid 12) := box27686_23_gram354_rightRows.map Grid.ofRows
private theorem box27686_23_gram354_right_eq : splitChild? row27686Orientation.signs box27686_23_gram354_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram354_right := by decide +kernel

private def box27686_23_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram354_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b398917497839873817387a18741817387a187418493817387a1847197419140981084938173807353714031327087a398539543914375a185715471a371537143717031))).map Grid.toRows)
private def box27686_23_gram355_run0 : Option (Grid 12) := box27686_23_gram355_run0Rows.map Grid.ofRows
private theorem box27686_23_gram355_run0_eq : (box27686_23_gram354_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b398917497839873817387a18741817387a187418493817387a1847197419140981084938173807353714031327087a398539543914375a185715471a371537143717031)) = box27686_23_gram355_run0 := by decide +kernel

private def box27686_23_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram355_run0.bind (run row27686Orientation.signs 18 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b3989174))).map Grid.toRows)
private def box27686_23_gram355_run32 : Option (Grid 12) := box27686_23_gram355_run32Rows.map Grid.ofRows
private theorem box27686_23_gram355_run32_eq : (box27686_23_gram355_run0.bind (run row27686Orientation.signs 18 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b3989174)) = box27686_23_gram355_run32 := by decide +kernel

private theorem box27686_23_gram355_run : box27686_23_gram354_left.bind (run row27686Orientation.signs 50 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b398917497839873817387a18741817387a187418493817387a1847197419140981084938173807353714031327087a398539543914375a185715471a371537143717031) = box27686_23_gram355_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b398917497839873817387a18741817387a187418493817387a1847197419140981084938173807353714031327087a398539543914375a185715471a371537143717031 box27686_23_gram355_run0_eq (box27686_23_gram355_run32_eq)

def box27686_23_gram355 : Tree 12 := .close 50 0x52b6b573b2735273b753b781b398b198b7949174b19397839873917387a19731b398917497839873817387a18741817387a187418493817387a1847197419140981084938173807353714031327087a398539543914375a185715471a371537143717031
private theorem box27686_23_gram355_checked : box27686_23_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram355_run (by decide +kernel)

private def box27686_23_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram354_right.bind (run row27686Orientation.signs 32 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a18173874121306320321084932173605284715031a940984021303210849352738173217380738471537140312130321087a375a384732173a0739853954387a175a15471a37153714371703121303210))).map Grid.toRows)
private def box27686_23_gram356_run0 : Option (Grid 12) := box27686_23_gram356_run0Rows.map Grid.ofRows
private theorem box27686_23_gram356_run0_eq : (box27686_23_gram354_right.bind (run row27686Orientation.signs 32 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a18173874121306320321084932173605284715031a940984021303210849352738173217380738471537140312130321087a375a384732173a0739853954387a175a15471a37153714371703121303210)) = box27686_23_gram356_run0 := by decide +kernel

private def box27686_23_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram356_run0.bind (run row27686Orientation.signs 32 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a181738741213063203210849321736052))).map Grid.toRows)
private def box27686_23_gram356_run32 : Option (Grid 12) := box27686_23_gram356_run32Rows.map Grid.ofRows
private theorem box27686_23_gram356_run32_eq : (box27686_23_gram356_run0.bind (run row27686Orientation.signs 32 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a181738741213063203210849321736052)) = box27686_23_gram356_run32 := by decide +kernel

private def box27686_23_gram356_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram356_run32.bind (run row27686Orientation.signs 19 0x61a5917497838273817321738073a653635287a184718741321052738173217387a187412130))).map Grid.toRows)
private def box27686_23_gram356_run64 : Option (Grid 12) := box27686_23_gram356_run64Rows.map Grid.ofRows
private theorem box27686_23_gram356_run64_eq : (box27686_23_gram356_run32.bind (run row27686Orientation.signs 19 0x61a5917497838273817321738073a653635287a184718741321052738173217387a187412130)) = box27686_23_gram356_run64 := by decide +kernel

private theorem box27686_23_gram356_run : box27686_23_gram354_right.bind (run row27686Orientation.signs 83 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a18173874121306320321084932173605284715031a940984021303210849352738173217380738471537140312130321087a375a384732173a0739853954387a175a15471a37153714371703121303210) = box27686_23_gram356_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a18173874121306320321084932173605284715031a940984021303210849352738173217380738471537140312130321087a375a384732173a0739853954387a175a15471a37153714371703121303210 box27686_23_gram356_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a181738741213063203210849321736052 box27686_23_gram356_run32_eq (box27686_23_gram356_run64_eq))

private def box27686_23_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram356_run64 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram356_left : Option (Grid 12) := box27686_23_gram356_leftRows.map Grid.ofRows
private theorem box27686_23_gram356_left_eq : splitChild? row27686Orientation.signs box27686_23_gram356_run64 0 0 1 10 (105745263104631) false = box27686_23_gram356_left := by decide +kernel

private def box27686_23_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram356_run64 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram356_right : Option (Grid 12) := box27686_23_gram356_rightRows.map Grid.ofRows
private theorem box27686_23_gram356_right_eq : splitChild? row27686Orientation.signs box27686_23_gram356_run64 0 0 1 10 (105745263104631) true = box27686_23_gram356_right := by decide +kernel

private def box27686_23_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram356_left.bind (run row27686Orientation.signs 32 0x956296a1a691928196719571a961a65176519731a940921061a996b861a5a685a9749174a98397839083987385738273527391738173a073a653635287a185a175a1a481a471a37187419731862121303210))).map Grid.toRows)
private def box27686_23_gram357_run0 : Option (Grid 12) := box27686_23_gram357_run0Rows.map Grid.ofRows
private theorem box27686_23_gram357_run0_eq : (box27686_23_gram356_left.bind (run row27686Orientation.signs 32 0x956296a1a691928196719571a961a65176519731a940921061a996b861a5a685a9749174a98397839083987385738273527391738173a073a653635287a185a175a1a481a471a37187419731862121303210)) = box27686_23_gram357_run0 := by decide +kernel

private def box27686_23_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram357_run0.bind (run row27686Orientation.signs 9 0x956296a1a691928196719571a961a6517651))).map Grid.toRows)
private def box27686_23_gram357_run32 : Option (Grid 12) := box27686_23_gram357_run32Rows.map Grid.ofRows
private theorem box27686_23_gram357_run32_eq : (box27686_23_gram357_run0.bind (run row27686Orientation.signs 9 0x956296a1a691928196719571a961a6517651)) = box27686_23_gram357_run32 := by decide +kernel

private theorem box27686_23_gram357_run : box27686_23_gram356_left.bind (run row27686Orientation.signs 41 0x956296a1a691928196719571a961a65176519731a940921061a996b861a5a685a9749174a98397839083987385738273527391738173a073a653635287a185a175a1a481a471a37187419731862121303210) = box27686_23_gram357_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x956296a1a691928196719571a961a65176519731a940921061a996b861a5a685a9749174a98397839083987385738273527391738173a073a653635287a185a175a1a481a471a37187419731862121303210 box27686_23_gram357_run0_eq (box27686_23_gram357_run32_eq)

def box27686_23_gram357 : Tree 12 := .close 41 0x956296a1a691928196719571a961a65176519731a940921061a996b861a5a685a9749174a98397839083987385738273527391738173a073a653635287a185a175a1a481a471a37187419731862121303210
private theorem box27686_23_gram357_checked : box27686_23_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram356_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram357_run (by decide +kernel)

private def box27686_23_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram356_right.bind (run row27686Orientation.signs 30 0xa965957496a3a6939562635296a154715371a94063b996b8b39861a5a675917492a3a98397839083a2735273763287a175a1a471a371a03186219840))).map Grid.toRows)
private def box27686_23_gram358_run0 : Option (Grid 12) := box27686_23_gram358_run0Rows.map Grid.ofRows
private theorem box27686_23_gram358_run0_eq : (box27686_23_gram356_right.bind (run row27686Orientation.signs 30 0xa965957496a3a6939562635296a154715371a94063b996b8b39861a5a675917492a3a98397839083a2735273763287a175a1a471a371a03186219840)) = box27686_23_gram358_run0 := by decide +kernel

private theorem box27686_23_gram358_run : box27686_23_gram356_right.bind (run row27686Orientation.signs 30 0xa965957496a3a6939562635296a154715371a94063b996b8b39861a5a675917492a3a98397839083a2735273763287a175a1a471a371a03186219840) = box27686_23_gram358_run0 :=
  box27686_23_gram358_run0_eq

def box27686_23_gram358 : Tree 12 := .close 30 0xa965957496a3a6939562635296a154715371a94063b996b8b39861a5a675917492a3a98397839083a2735273763287a175a1a471a371a03186219840
private theorem box27686_23_gram358_checked : box27686_23_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram358_run (by decide +kernel)

def box27686_23_gram356 : Tree 12 := .split 83 0x61a5917497838273817321738073a653635287a184718741321052738173217387a18741213032108173217387a187418041817387a18741817387a184718741817387a1817387a184718741213032108173217387a18173874121306320321084932173605284715031a940984021303210849352738173217380738471537140312130321087a375a384732173a0739853954387a175a15471a37153714371703121303210 1 10 (105745263104631) box27686_23_gram357 box27686_23_gram358
private theorem box27686_23_gram356_checked : box27686_23_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram354_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram356_run box27686_23_gram356_left_eq box27686_23_gram356_right_eq box27686_23_gram357_checked box27686_23_gram358_checked

def box27686_23_gram354 : Tree 12 := .split 5 0x21732130321021732130 1 7 (-82972851789727) box27686_23_gram355 box27686_23_gram356
private theorem box27686_23_gram354_checked : box27686_23_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram348_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram354_run box27686_23_gram354_left_eq box27686_23_gram354_right_eq box27686_23_gram355_checked box27686_23_gram356_checked

def box27686_23_gram348 : Tree 12 := .split 7 0x9541437587a375a154a1a371a941 3 7 (-16666236474296) box27686_23_gram349 box27686_23_gram354
private theorem box27686_23_gram348_checked : box27686_23_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram344_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram348_run box27686_23_gram348_left_eq box27686_23_gram348_right_eq box27686_23_gram349_checked box27686_23_gram354_checked

def box27686_23_gram344 : Tree 12 := .split 6 0x9230327087a3a471a3717031 1 10 (94359057447178) box27686_23_gram345 box27686_23_gram348
private theorem box27686_23_gram344_checked : box27686_23_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram344_run box27686_23_gram344_left_eq box27686_23_gram344_right_eq box27686_23_gram345_checked box27686_23_gram348_checked

def box27686_23_gram334 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram335 box27686_23_gram344
theorem box27686_23_gram334_checked : box27686_23_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram333_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram334_run box27686_23_gram334_left_eq box27686_23_gram334_right_eq box27686_23_gram335_checked box27686_23_gram344_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
