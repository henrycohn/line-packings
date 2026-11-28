module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram299_run : box27686_20_gram281_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram281_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram281_right

private def box27686_20_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram281_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram299_left : Option (Grid 12) := box27686_20_gram299_leftRows.map Grid.ofRows
private theorem box27686_20_gram299_left_eq : splitChild? row27686Orientation.signs box27686_20_gram281_right 0 0 1 7 (-93128684350647) false = box27686_20_gram299_left := by decide +kernel

private def box27686_20_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram281_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram299_right : Option (Grid 12) := box27686_20_gram299_rightRows.map Grid.ofRows
private theorem box27686_20_gram299_right_eq : splitChild? row27686Orientation.signs box27686_20_gram281_right 0 0 1 7 (-93128684350647) true = box27686_20_gram299_right := by decide +kernel

private def box27686_20_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram299_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram300_run0 : Option (Grid 12) := box27686_20_gram300_run0Rows.map Grid.ofRows
private theorem box27686_20_gram300_run0_eq : (box27686_20_gram299_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram300_run0 := by decide +kernel

private theorem box27686_20_gram300_run : box27686_20_gram299_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram300_run0 :=
  box27686_20_gram300_run0_eq

private def box27686_20_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram300_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram300_left : Option (Grid 12) := box27686_20_gram300_leftRows.map Grid.ofRows
private theorem box27686_20_gram300_left_eq : splitChild? row27686Orientation.signs box27686_20_gram300_run0 0 0 1 10 (93128684350646) false = box27686_20_gram300_left := by decide +kernel

private def box27686_20_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram300_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram300_right : Option (Grid 12) := box27686_20_gram300_rightRows.map Grid.ofRows
private theorem box27686_20_gram300_right_eq : splitChild? row27686Orientation.signs box27686_20_gram300_run0 0 0 1 10 (93128684350646) true = box27686_20_gram300_right := by decide +kernel

private def box27686_20_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram300_left.bind (run row27686Orientation.signs 27 0x9810809491749783807387a184a18471974198409140981084a78173807387a1403187a3849391434371a341437575a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram301_run0 : Option (Grid 12) := box27686_20_gram301_run0Rows.map Grid.ofRows
private theorem box27686_20_gram301_run0_eq : (box27686_20_gram300_left.bind (run row27686Orientation.signs 27 0x9810809491749783807387a184a18471974198409140981084a78173807387a1403187a3849391434371a341437575a154a1a471a371)) = box27686_20_gram301_run0 := by decide +kernel

private theorem box27686_20_gram301_run : box27686_20_gram300_left.bind (run row27686Orientation.signs 27 0x9810809491749783807387a184a18471974198409140981084a78173807387a1403187a3849391434371a341437575a154a1a471a371) = box27686_20_gram301_run0 :=
  box27686_20_gram301_run0_eq

def box27686_20_gram301 : Tree 12 := .close 27 0x9810809491749783807387a184a18471974198409140981084a78173807387a1403187a3849391434371a341437575a154a1a471a371
private theorem box27686_20_gram301_checked : box27686_20_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram301_run (by decide +kernel)

private def box27686_20_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram300_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram302_run0 : Option (Grid 12) := box27686_20_gram302_run0Rows.map Grid.ofRows
private theorem box27686_20_gram302_run0_eq : (box27686_20_gram300_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_20_gram302_run0 := by decide +kernel

private theorem box27686_20_gram302_run : box27686_20_gram300_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_20_gram302_run0 :=
  box27686_20_gram302_run0_eq

private def box27686_20_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram302_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram302_left : Option (Grid 12) := box27686_20_gram302_leftRows.map Grid.ofRows
private theorem box27686_20_gram302_left_eq : splitChild? row27686Orientation.signs box27686_20_gram302_run0 0 0 3 7 (5707186192698) false = box27686_20_gram302_left := by decide +kernel

private def box27686_20_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram302_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram302_right : Option (Grid 12) := box27686_20_gram302_rightRows.map Grid.ofRows
private theorem box27686_20_gram302_right_eq : splitChild? row27686Orientation.signs box27686_20_gram302_run0 0 0 3 7 (5707186192698) true = box27686_20_gram302_right := by decide +kernel

private def box27686_20_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram302_left.bind (run row27686Orientation.signs 24 0x71a881a7879381939873917397319174978387a18173874198408493847198108473807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_20_gram303_run0 : Option (Grid 12) := box27686_20_gram303_run0Rows.map Grid.ofRows
private theorem box27686_20_gram303_run0_eq : (box27686_20_gram302_left.bind (run row27686Orientation.signs 24 0x71a881a7879381939873917397319174978387a18173874198408493847198108473807387a187a39143a37143717031)) = box27686_20_gram303_run0 := by decide +kernel

private theorem box27686_20_gram303_run : box27686_20_gram302_left.bind (run row27686Orientation.signs 24 0x71a881a7879381939873917397319174978387a18173874198408493847198108473807387a187a39143a37143717031) = box27686_20_gram303_run0 :=
  box27686_20_gram303_run0_eq

def box27686_20_gram303 : Tree 12 := .close 24 0x71a881a7879381939873917397319174978387a18173874198408493847198108473807387a187a39143a37143717031
private theorem box27686_20_gram303_checked : box27686_20_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram302_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram303_run (by decide +kernel)

private def box27686_20_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram302_right.bind (run row27686Orientation.signs 24 0x81a771948793819397839873917387a19731819098109174978380919810917497839810807387a187a39143a3717031))).map Grid.toRows)
private def box27686_20_gram304_run0 : Option (Grid 12) := box27686_20_gram304_run0Rows.map Grid.ofRows
private theorem box27686_20_gram304_run0_eq : (box27686_20_gram302_right.bind (run row27686Orientation.signs 24 0x81a771948793819397839873917387a19731819098109174978380919810917497839810807387a187a39143a3717031)) = box27686_20_gram304_run0 := by decide +kernel

private theorem box27686_20_gram304_run : box27686_20_gram302_right.bind (run row27686Orientation.signs 24 0x81a771948793819397839873917387a19731819098109174978380919810917497839810807387a187a39143a3717031) = box27686_20_gram304_run0 :=
  box27686_20_gram304_run0_eq

def box27686_20_gram304 : Tree 12 := .close 24 0x81a771948793819397839873917387a19731819098109174978380919810917497839810807387a187a39143a3717031
private theorem box27686_20_gram304_checked : box27686_20_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram302_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram304_run (by decide +kernel)

def box27686_20_gram302 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (5707186192698) box27686_20_gram303 box27686_20_gram304
private theorem box27686_20_gram302_checked : box27686_20_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram300_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram302_run box27686_20_gram302_left_eq box27686_20_gram302_right_eq box27686_20_gram303_checked box27686_20_gram304_checked

def box27686_20_gram300 : Tree 12 := .split 1 0x7031 1 10 (93128684350646) box27686_20_gram301 box27686_20_gram302
private theorem box27686_20_gram300_checked : box27686_20_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram299_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram300_run box27686_20_gram300_left_eq box27686_20_gram300_right_eq box27686_20_gram301_checked box27686_20_gram302_checked

private def box27686_20_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram299_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_20_gram305_run0 : Option (Grid 12) := box27686_20_gram305_run0Rows.map Grid.ofRows
private theorem box27686_20_gram305_run0_eq : (box27686_20_gram299_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_20_gram305_run0 := by decide +kernel

private theorem box27686_20_gram305_run : box27686_20_gram299_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_20_gram305_run0 :=
  box27686_20_gram305_run0_eq

private def box27686_20_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram305_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram305_left : Option (Grid 12) := box27686_20_gram305_leftRows.map Grid.ofRows
private theorem box27686_20_gram305_left_eq : splitChild? row27686Orientation.signs box27686_20_gram305_run0 0 0 1 10 (93128684350646) false = box27686_20_gram305_left := by decide +kernel

private def box27686_20_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram305_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram305_right : Option (Grid 12) := box27686_20_gram305_rightRows.map Grid.ofRows
private theorem box27686_20_gram305_right_eq : splitChild? row27686Orientation.signs box27686_20_gram305_run0 0 0 1 10 (93128684350646) true = box27686_20_gram305_right := by decide +kernel

private def box27686_20_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram305_left.bind (run row27686Orientation.signs 32 0x91879174978387a18791973171949174819397839873917387a1973191749783817387a197319840981081738073914387a18471437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_20_gram306_run0 : Option (Grid 12) := box27686_20_gram306_run0Rows.map Grid.ofRows
private theorem box27686_20_gram306_run0_eq : (box27686_20_gram305_left.bind (run row27686Orientation.signs 32 0x91879174978387a18791973171949174819397839873917387a1973191749783817387a197319840981081738073914387a18471437184a74375817387a175a154a1a471)) = box27686_20_gram306_run0 := by decide +kernel

private def box27686_20_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram306_run0.bind (run row27686Orientation.signs 2 0x91879174))).map Grid.toRows)
private def box27686_20_gram306_run32 : Option (Grid 12) := box27686_20_gram306_run32Rows.map Grid.ofRows
private theorem box27686_20_gram306_run32_eq : (box27686_20_gram306_run0.bind (run row27686Orientation.signs 2 0x91879174)) = box27686_20_gram306_run32 := by decide +kernel

private theorem box27686_20_gram306_run : box27686_20_gram305_left.bind (run row27686Orientation.signs 34 0x91879174978387a18791973171949174819397839873917387a1973191749783817387a197319840981081738073914387a18471437184a74375817387a175a154a1a471) = box27686_20_gram306_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x91879174978387a18791973171949174819397839873917387a1973191749783817387a197319840981081738073914387a18471437184a74375817387a175a154a1a471 box27686_20_gram306_run0_eq (box27686_20_gram306_run32_eq)

def box27686_20_gram306 : Tree 12 := .close 34 0x91879174978387a18791973171949174819397839873917387a1973191749783817387a197319840981081738073914387a18471437184a74375817387a175a154a1a471
private theorem box27686_20_gram306_checked : box27686_20_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram305_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram306_run (by decide +kernel)

private def box27686_20_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram305_right.bind (run row27686Orientation.signs 11 0x857387a187a39541a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram307_run0 : Option (Grid 12) := box27686_20_gram307_run0Rows.map Grid.ofRows
private theorem box27686_20_gram307_run0_eq : (box27686_20_gram305_right.bind (run row27686Orientation.signs 11 0x857387a187a39541a34191434371437575a154a1a471)) = box27686_20_gram307_run0 := by decide +kernel

private theorem box27686_20_gram307_run : box27686_20_gram305_right.bind (run row27686Orientation.signs 11 0x857387a187a39541a34191434371437575a154a1a471) = box27686_20_gram307_run0 :=
  box27686_20_gram307_run0_eq

private def box27686_20_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram307_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram307_left : Option (Grid 12) := box27686_20_gram307_leftRows.map Grid.ofRows
private theorem box27686_20_gram307_left_eq : splitChild? row27686Orientation.signs box27686_20_gram307_run0 0 0 3 7 (5707186192698) false = box27686_20_gram307_left := by decide +kernel

private def box27686_20_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram307_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram307_right : Option (Grid 12) := box27686_20_gram307_rightRows.map Grid.ofRows
private theorem box27686_20_gram307_right_eq : splitChild? row27686Orientation.signs box27686_20_gram307_run0 0 0 3 7 (5707186192698) true = box27686_20_gram307_right := by decide +kernel

private def box27686_20_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram307_left.bind (run row27686Orientation.signs 32 0x91749783817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a1847187418493817387a18471984084938173807387a184718473817387a1817387a1817387a14031817398539543537143717031))).map Grid.toRows)
private def box27686_20_gram308_run0 : Option (Grid 12) := box27686_20_gram308_run0Rows.map Grid.ofRows
private theorem box27686_20_gram308_run0_eq : (box27686_20_gram307_left.bind (run row27686Orientation.signs 32 0x91749783817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a1847187418493817387a18471984084938173807387a184718473817387a1817387a1817387a14031817398539543537143717031)) = box27686_20_gram308_run0 := by decide +kernel

private def box27686_20_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram308_run0.bind (run row27686Orientation.signs 17 0x91749783817387a18741817387a184718741817387a184718741817387a184718741))).map Grid.toRows)
private def box27686_20_gram308_run32 : Option (Grid 12) := box27686_20_gram308_run32Rows.map Grid.ofRows
private theorem box27686_20_gram308_run32_eq : (box27686_20_gram308_run0.bind (run row27686Orientation.signs 17 0x91749783817387a18741817387a184718741817387a184718741817387a184718741)) = box27686_20_gram308_run32 := by decide +kernel

private theorem box27686_20_gram308_run : box27686_20_gram307_left.bind (run row27686Orientation.signs 49 0x91749783817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a1847187418493817387a18471984084938173807387a184718473817387a1817387a1817387a14031817398539543537143717031) = box27686_20_gram308_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x91749783817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a1847187418493817387a18471984084938173807387a184718473817387a1817387a1817387a14031817398539543537143717031 box27686_20_gram308_run0_eq (box27686_20_gram308_run32_eq)

private def box27686_20_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram308_run32 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram308_left : Option (Grid 12) := box27686_20_gram308_leftRows.map Grid.ofRows
private theorem box27686_20_gram308_left_eq : splitChild? row27686Orientation.signs box27686_20_gram308_run32 0 0 1 7 (-81674856769581) false = box27686_20_gram308_left := by decide +kernel

private def box27686_20_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram308_run32 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram308_right : Option (Grid 12) := box27686_20_gram308_rightRows.map Grid.ofRows
private theorem box27686_20_gram308_right_eq : splitChild? row27686Orientation.signs box27686_20_gram308_run32 0 0 1 7 (-81674856769581) true = box27686_20_gram308_right := by decide +kernel

private def box27686_20_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram308_left.bind (run row27686Orientation.signs 17 0xa098a0839873807387a1a0918091a9719731917497839173817387a1a37187417031))).map Grid.toRows)
private def box27686_20_gram309_run0 : Option (Grid 12) := box27686_20_gram309_run0Rows.map Grid.ofRows
private theorem box27686_20_gram309_run0_eq : (box27686_20_gram308_left.bind (run row27686Orientation.signs 17 0xa098a0839873807387a1a0918091a9719731917497839173817387a1a37187417031)) = box27686_20_gram309_run0 := by decide +kernel

private theorem box27686_20_gram309_run : box27686_20_gram308_left.bind (run row27686Orientation.signs 17 0xa098a0839873807387a1a0918091a9719731917497839173817387a1a37187417031) = box27686_20_gram309_run0 :=
  box27686_20_gram309_run0_eq

def box27686_20_gram309 : Tree 12 := .close 17 0xa098a0839873807387a1a0918091a9719731917497839173817387a1a37187417031
private theorem box27686_20_gram309_checked : box27686_20_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram308_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram309_run (by decide +kernel)

private def box27686_20_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram308_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b78187413210b398b198b265917497839873b573b27352738173217387a1b78197313210b398b198b7949174b193978398738173217387a1537187413270b39884939873817387a175a14371874197317031))).map Grid.toRows)
private def box27686_20_gram310_run0 : Option (Grid 12) := box27686_20_gram310_run0Rows.map Grid.ofRows
private theorem box27686_20_gram310_run0_eq : (box27686_20_gram308_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b78187413210b398b198b265917497839873b573b27352738173217387a1b78197313210b398b198b7949174b193978398738173217387a1537187413270b39884939873817387a175a14371874197317031)) = box27686_20_gram310_run0 := by decide +kernel

private def box27686_20_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram310_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b732b78187413210b398b198b265917497839873))).map Grid.toRows)
private def box27686_20_gram310_run32 : Option (Grid 12) := box27686_20_gram310_run32Rows.map Grid.ofRows
private theorem box27686_20_gram310_run32_eq : (box27686_20_gram310_run0.bind (run row27686Orientation.signs 14 0xb265b573b273b753b732b78187413210b398b198b265917497839873)) = box27686_20_gram310_run32 := by decide +kernel

private theorem box27686_20_gram310_run : box27686_20_gram308_right.bind (run row27686Orientation.signs 46 0xb265b573b273b753b732b78187413210b398b198b265917497839873b573b27352738173217387a1b78197313210b398b198b7949174b193978398738173217387a1537187413270b39884939873817387a175a14371874197317031) = box27686_20_gram310_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b573b273b753b732b78187413210b398b198b265917497839873b573b27352738173217387a1b78197313210b398b198b7949174b193978398738173217387a1537187413270b39884939873817387a175a14371874197317031 box27686_20_gram310_run0_eq (box27686_20_gram310_run32_eq)

def box27686_20_gram310 : Tree 12 := .close 46 0xb265b573b273b753b732b78187413210b398b198b265917497839873b573b27352738173217387a1b78197313210b398b198b7949174b193978398738173217387a1537187413270b39884939873817387a175a14371874197317031
private theorem box27686_20_gram310_checked : box27686_20_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram308_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram310_run (by decide +kernel)

def box27686_20_gram308 : Tree 12 := .split 49 0x91749783817387a18741817387a184718741817387a184718741817387a184718741817387a184718741817387a1847187418493817387a18471984084938173807387a184718473817387a1817387a1817387a14031817398539543537143717031 1 7 (-81674856769581) box27686_20_gram309 box27686_20_gram310
private theorem box27686_20_gram308_checked : box27686_20_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram308_run box27686_20_gram308_left_eq box27686_20_gram308_right_eq box27686_20_gram309_checked box27686_20_gram310_checked

private def box27686_20_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram307_right.bind (run row27686Orientation.signs 32 0x817387a18471817387a18493817387a19810917497838173807387a19810917497838173807387a19810917497838173807387a19840849384738173807387a1984084938473817387a198108173807387a14031817343717031))).map Grid.toRows)
private def box27686_20_gram311_run0 : Option (Grid 12) := box27686_20_gram311_run0Rows.map Grid.ofRows
private theorem box27686_20_gram311_run0_eq : (box27686_20_gram307_right.bind (run row27686Orientation.signs 32 0x817387a18471817387a18493817387a19810917497838173807387a19810917497838173807387a19810917497838173807387a19840849384738173807387a1984084938473817387a198108173807387a14031817343717031)) = box27686_20_gram311_run0 := by decide +kernel

private def box27686_20_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram311_run0.bind (run row27686Orientation.signs 13 0x817387a18471817387a18493817387a198109174978381738073))).map Grid.toRows)
private def box27686_20_gram311_run32 : Option (Grid 12) := box27686_20_gram311_run32Rows.map Grid.ofRows
private theorem box27686_20_gram311_run32_eq : (box27686_20_gram311_run0.bind (run row27686Orientation.signs 13 0x817387a18471817387a18493817387a198109174978381738073)) = box27686_20_gram311_run32 := by decide +kernel

private theorem box27686_20_gram311_run : box27686_20_gram307_right.bind (run row27686Orientation.signs 45 0x817387a18471817387a18493817387a19810917497838173807387a19810917497838173807387a19810917497838173807387a19840849384738173807387a1984084938473817387a198108173807387a14031817343717031) = box27686_20_gram311_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x817387a18471817387a18493817387a19810917497838173807387a19810917497838173807387a19810917497838173807387a19840849384738173807387a1984084938473817387a198108173807387a14031817343717031 box27686_20_gram311_run0_eq (box27686_20_gram311_run32_eq)

private def box27686_20_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram311_run32 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram311_left : Option (Grid 12) := box27686_20_gram311_leftRows.map Grid.ofRows
private theorem box27686_20_gram311_left_eq : splitChild? row27686Orientation.signs box27686_20_gram311_run32 0 0 1 7 (-81674856769581) false = box27686_20_gram311_left := by decide +kernel

private def box27686_20_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram311_run32 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram311_right : Option (Grid 12) := box27686_20_gram311_rightRows.map Grid.ofRows
private theorem box27686_20_gram311_right_eq : splitChild? row27686Orientation.signs box27686_20_gram311_run32 0 0 1 7 (-81674856769581) true = box27686_20_gram311_right := by decide +kernel

private def box27686_20_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram311_left.bind (run row27686Orientation.signs 24 0xa08780a4a084a083a073807387a18091a4818741a34140319174849397839173817387a1a4718471a371437187417031))).map Grid.toRows)
private def box27686_20_gram312_run0 : Option (Grid 12) := box27686_20_gram312_run0Rows.map Grid.ofRows
private theorem box27686_20_gram312_run0_eq : (box27686_20_gram311_left.bind (run row27686Orientation.signs 24 0xa08780a4a084a083a073807387a18091a4818741a34140319174849397839173817387a1a4718471a371437187417031)) = box27686_20_gram312_run0 := by decide +kernel

private theorem box27686_20_gram312_run : box27686_20_gram311_left.bind (run row27686Orientation.signs 24 0xa08780a4a084a083a073807387a18091a4818741a34140319174849397839173817387a1a4718471a371437187417031) = box27686_20_gram312_run0 :=
  box27686_20_gram312_run0_eq

def box27686_20_gram312 : Tree 12 := .close 24 0xa08780a4a084a083a073807387a18091a4818741a34140319174849397839173817387a1a4718471a371437187417031
private theorem box27686_20_gram312_checked : box27686_20_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram311_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram312_run (by decide +kernel)

private def box27686_20_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram311_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a19731b3989174978398739173817387a153718741973132708493817387a175a1847143718741))).map Grid.toRows)
private def box27686_20_gram313_run0 : Option (Grid 12) := box27686_20_gram313_run0Rows.map Grid.ofRows
private theorem box27686_20_gram313_run0_eq : (box27686_20_gram311_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a19731b3989174978398739173817387a153718741973132708493817387a175a1847143718741)) = box27686_20_gram313_run0 := by decide +kernel

private def box27686_20_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram313_run0.bind (run row27686Orientation.signs 5 0x52b6b573b2735273b753))).map Grid.toRows)
private def box27686_20_gram313_run32 : Option (Grid 12) := box27686_20_gram313_run32Rows.map Grid.ofRows
private theorem box27686_20_gram313_run32_eq : (box27686_20_gram313_run0.bind (run row27686Orientation.signs 5 0x52b6b573b2735273b753)) = box27686_20_gram313_run32 := by decide +kernel

private theorem box27686_20_gram313_run : box27686_20_gram311_right.bind (run row27686Orientation.signs 37 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a19731b3989174978398739173817387a153718741973132708493817387a175a1847143718741) = box27686_20_gram313_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a19731b3989174978398739173817387a153718741973132708493817387a175a1847143718741 box27686_20_gram313_run0_eq (box27686_20_gram313_run32_eq)

def box27686_20_gram313 : Tree 12 := .close 37 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a19731b3989174978398739173817387a153718741973132708493817387a175a1847143718741
private theorem box27686_20_gram313_checked : box27686_20_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram311_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram313_run (by decide +kernel)

def box27686_20_gram311 : Tree 12 := .split 45 0x817387a18471817387a18493817387a19810917497838173807387a19810917497838173807387a19810917497838173807387a19840849384738173807387a1984084938473817387a198108173807387a14031817343717031 1 7 (-81674856769581) box27686_20_gram312 box27686_20_gram313
private theorem box27686_20_gram311_checked : box27686_20_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram311_run box27686_20_gram311_left_eq box27686_20_gram311_right_eq box27686_20_gram312_checked box27686_20_gram313_checked

def box27686_20_gram307 : Tree 12 := .split 11 0x857387a187a39541a34191434371437575a154a1a471 3 7 (5707186192698) box27686_20_gram308 box27686_20_gram311
private theorem box27686_20_gram307_checked : box27686_20_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram305_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram307_run box27686_20_gram307_left_eq box27686_20_gram307_right_eq box27686_20_gram308_checked box27686_20_gram311_checked

def box27686_20_gram305 : Tree 12 := .split 2 0x87a3a371 1 10 (93128684350646) box27686_20_gram306 box27686_20_gram307
private theorem box27686_20_gram305_checked : box27686_20_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram299_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram305_run box27686_20_gram305_left_eq box27686_20_gram305_right_eq box27686_20_gram306_checked box27686_20_gram307_checked

def box27686_20_gram299 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram300 box27686_20_gram305
theorem box27686_20_gram299_checked : box27686_20_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram299_run box27686_20_gram299_left_eq box27686_20_gram299_right_eq box27686_20_gram300_checked box27686_20_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
