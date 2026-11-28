module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram295_run : box27686_19_gram279_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram279_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram279_right

private def box27686_19_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram279_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram295_left : Option (Grid 12) := box27686_19_gram295_leftRows.map Grid.ofRows
private theorem box27686_19_gram295_left_eq : splitChild? row27686Orientation.signs box27686_19_gram279_right 0 0 1 7 (-92719166090921) false = box27686_19_gram295_left := by decide +kernel

private def box27686_19_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram279_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram295_right : Option (Grid 12) := box27686_19_gram295_rightRows.map Grid.ofRows
private theorem box27686_19_gram295_right_eq : splitChild? row27686Orientation.signs box27686_19_gram279_right 0 0 1 7 (-92719166090921) true = box27686_19_gram295_right := by decide +kernel

private def box27686_19_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram295_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram296_run0 : Option (Grid 12) := box27686_19_gram296_run0Rows.map Grid.ofRows
private theorem box27686_19_gram296_run0_eq : (box27686_19_gram295_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram296_run0 := by decide +kernel

private theorem box27686_19_gram296_run : box27686_19_gram295_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram296_run0 :=
  box27686_19_gram296_run0_eq

private def box27686_19_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram296_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram296_left : Option (Grid 12) := box27686_19_gram296_leftRows.map Grid.ofRows
private theorem box27686_19_gram296_left_eq : splitChild? row27686Orientation.signs box27686_19_gram296_run0 0 0 1 10 (92719166090920) false = box27686_19_gram296_left := by decide +kernel

private def box27686_19_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram296_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram296_right : Option (Grid 12) := box27686_19_gram296_rightRows.map Grid.ofRows
private theorem box27686_19_gram296_right_eq : splitChild? row27686Orientation.signs box27686_19_gram296_run0 0 0 1 10 (92719166090920) true = box27686_19_gram296_right := by decide +kernel

private def box27686_19_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram296_left.bind (run row27686Orientation.signs 23 0x9810809491749783807387a184719840981084a78173807387a187a3849391434371a341437575a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram297_run0 : Option (Grid 12) := box27686_19_gram297_run0Rows.map Grid.ofRows
private theorem box27686_19_gram297_run0_eq : (box27686_19_gram296_left.bind (run row27686Orientation.signs 23 0x9810809491749783807387a184719840981084a78173807387a187a3849391434371a341437575a154a1a471a371)) = box27686_19_gram297_run0 := by decide +kernel

private theorem box27686_19_gram297_run : box27686_19_gram296_left.bind (run row27686Orientation.signs 23 0x9810809491749783807387a184719840981084a78173807387a187a3849391434371a341437575a154a1a471a371) = box27686_19_gram297_run0 :=
  box27686_19_gram297_run0_eq

def box27686_19_gram297 : Tree 12 := .close 23 0x9810809491749783807387a184719840981084a78173807387a187a3849391434371a341437575a154a1a471a371
private theorem box27686_19_gram297_checked : box27686_19_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram296_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram297_run (by decide +kernel)

private def box27686_19_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram296_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram298_run0 : Option (Grid 12) := box27686_19_gram298_run0Rows.map Grid.ofRows
private theorem box27686_19_gram298_run0_eq : (box27686_19_gram296_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_19_gram298_run0 := by decide +kernel

private theorem box27686_19_gram298_run : box27686_19_gram296_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_19_gram298_run0 :=
  box27686_19_gram298_run0_eq

private def box27686_19_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram298_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram298_left : Option (Grid 12) := box27686_19_gram298_leftRows.map Grid.ofRows
private theorem box27686_19_gram298_left_eq : splitChild? row27686Orientation.signs box27686_19_gram298_run0 0 0 3 7 (5276488015076) false = box27686_19_gram298_left := by decide +kernel

private def box27686_19_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram298_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram298_right : Option (Grid 12) := box27686_19_gram298_rightRows.map Grid.ofRows
private theorem box27686_19_gram298_right_eq : splitChild? row27686Orientation.signs box27686_19_gram298_run0 0 0 3 7 (5276488015076) true = box27686_19_gram298_right := by decide +kernel

private def box27686_19_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram298_left.bind (run row27686Orientation.signs 32 0xa981a97197318190981071a881a77194917487938193978398739173807387a197319031917497839173817387a1809187419810917484939783817387a18471981084738173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_19_gram299_run0 : Option (Grid 12) := box27686_19_gram299_run0Rows.map Grid.ofRows
private theorem box27686_19_gram299_run0_eq : (box27686_19_gram298_left.bind (run row27686Orientation.signs 32 0xa981a97197318190981071a881a77194917487938193978398739173807387a197319031917497839173817387a1809187419810917484939783817387a18471981084738173807387a187a39143a37143717031)) = box27686_19_gram299_run0 := by decide +kernel

private def box27686_19_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram299_run0.bind (run row27686Orientation.signs 10 0xa981a97197318190981071a881a7719491748793))).map Grid.toRows)
private def box27686_19_gram299_run32 : Option (Grid 12) := box27686_19_gram299_run32Rows.map Grid.ofRows
private theorem box27686_19_gram299_run32_eq : (box27686_19_gram299_run0.bind (run row27686Orientation.signs 10 0xa981a97197318190981071a881a7719491748793)) = box27686_19_gram299_run32 := by decide +kernel

private theorem box27686_19_gram299_run : box27686_19_gram298_left.bind (run row27686Orientation.signs 42 0xa981a97197318190981071a881a77194917487938193978398739173807387a197319031917497839173817387a1809187419810917484939783817387a18471981084738173807387a187a39143a37143717031) = box27686_19_gram299_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa981a97197318190981071a881a77194917487938193978398739173807387a197319031917497839173817387a1809187419810917484939783817387a18471981084738173807387a187a39143a37143717031 box27686_19_gram299_run0_eq (box27686_19_gram299_run32_eq)

def box27686_19_gram299 : Tree 12 := .close 42 0xa981a97197318190981071a881a77194917487938193978398739173807387a197319031917497839173817387a1809187419810917484939783817387a18471981084738173807387a187a39143a37143717031
private theorem box27686_19_gram299_checked : box27686_19_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram299_run (by decide +kernel)

private def box27686_19_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram298_right.bind (run row27686Orientation.signs 17 0x91749783917387a18190917497839810917497839810807387a187a39143a3717031))).map Grid.toRows)
private def box27686_19_gram300_run0 : Option (Grid 12) := box27686_19_gram300_run0Rows.map Grid.ofRows
private theorem box27686_19_gram300_run0_eq : (box27686_19_gram298_right.bind (run row27686Orientation.signs 17 0x91749783917387a18190917497839810917497839810807387a187a39143a3717031)) = box27686_19_gram300_run0 := by decide +kernel

private theorem box27686_19_gram300_run : box27686_19_gram298_right.bind (run row27686Orientation.signs 17 0x91749783917387a18190917497839810917497839810807387a187a39143a3717031) = box27686_19_gram300_run0 :=
  box27686_19_gram300_run0_eq

def box27686_19_gram300 : Tree 12 := .close 17 0x91749783917387a18190917497839810917497839810807387a187a39143a3717031
private theorem box27686_19_gram300_checked : box27686_19_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram300_run (by decide +kernel)

def box27686_19_gram298 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (5276488015076) box27686_19_gram299 box27686_19_gram300
private theorem box27686_19_gram298_checked : box27686_19_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram298_run box27686_19_gram298_left_eq box27686_19_gram298_right_eq box27686_19_gram299_checked box27686_19_gram300_checked

def box27686_19_gram296 : Tree 12 := .split 1 0x7031 1 10 (92719166090920) box27686_19_gram297 box27686_19_gram298
private theorem box27686_19_gram296_checked : box27686_19_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram296_run box27686_19_gram296_left_eq box27686_19_gram296_right_eq box27686_19_gram297_checked box27686_19_gram298_checked

private def box27686_19_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram295_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_19_gram301_run0 : Option (Grid 12) := box27686_19_gram301_run0Rows.map Grid.ofRows
private theorem box27686_19_gram301_run0_eq : (box27686_19_gram295_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_19_gram301_run0 := by decide +kernel

private theorem box27686_19_gram301_run : box27686_19_gram295_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_19_gram301_run0 :=
  box27686_19_gram301_run0_eq

private def box27686_19_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram301_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram301_left : Option (Grid 12) := box27686_19_gram301_leftRows.map Grid.ofRows
private theorem box27686_19_gram301_left_eq : splitChild? row27686Orientation.signs box27686_19_gram301_run0 0 0 1 10 (92719166090920) false = box27686_19_gram301_left := by decide +kernel

private def box27686_19_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram301_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram301_right : Option (Grid 12) := box27686_19_gram301_rightRows.map Grid.ofRows
private theorem box27686_19_gram301_right_eq : splitChild? row27686Orientation.signs box27686_19_gram301_run0 0 0 1 10 (92719166090920) true = box27686_19_gram301_right := by decide +kernel

private def box27686_19_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram301_left.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a981978171949174819397839873917387a1a941973191749783817387a19840981081738073914387a18471437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_19_gram302_run0 : Option (Grid 12) := box27686_19_gram302_run0Rows.map Grid.ofRows
private theorem box27686_19_gram302_run0_eq : (box27686_19_gram301_left.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a981978171949174819397839873917387a1a941973191749783817387a19840981081738073914387a18471437184a74375817387a175a154a1a471)) = box27686_19_gram302_run0 := by decide +kernel

private def box27686_19_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram302_run0.bind (run row27686Orientation.signs 4 0x91749783917397a1))).map Grid.toRows)
private def box27686_19_gram302_run32 : Option (Grid 12) := box27686_19_gram302_run32Rows.map Grid.ofRows
private theorem box27686_19_gram302_run32_eq : (box27686_19_gram302_run0.bind (run row27686Orientation.signs 4 0x91749783917397a1)) = box27686_19_gram302_run32 := by decide +kernel

private theorem box27686_19_gram302_run : box27686_19_gram301_left.bind (run row27686Orientation.signs 36 0x91749783917397a187a17391a981978171949174819397839873917387a1a941973191749783817387a19840981081738073914387a18471437184a74375817387a175a154a1a471) = box27686_19_gram302_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x91749783917397a187a17391a981978171949174819397839873917387a1a941973191749783817387a19840981081738073914387a18471437184a74375817387a175a154a1a471 box27686_19_gram302_run0_eq (box27686_19_gram302_run32_eq)

def box27686_19_gram302 : Tree 12 := .close 36 0x91749783917397a187a17391a981978171949174819397839873917387a1a941973191749783817387a19840981081738073914387a18471437184a74375817387a175a154a1a471
private theorem box27686_19_gram302_checked : box27686_19_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram301_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram302_run (by decide +kernel)

private def box27686_19_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram301_right.bind (run row27686Orientation.signs 8 0x87a187a3a3414371437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram303_run0 : Option (Grid 12) := box27686_19_gram303_run0Rows.map Grid.ofRows
private theorem box27686_19_gram303_run0_eq : (box27686_19_gram301_right.bind (run row27686Orientation.signs 8 0x87a187a3a3414371437575a154a1a471)) = box27686_19_gram303_run0 := by decide +kernel

private theorem box27686_19_gram303_run : box27686_19_gram301_right.bind (run row27686Orientation.signs 8 0x87a187a3a3414371437575a154a1a471) = box27686_19_gram303_run0 :=
  box27686_19_gram303_run0_eq

private def box27686_19_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram303_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram303_left : Option (Grid 12) := box27686_19_gram303_leftRows.map Grid.ofRows
private theorem box27686_19_gram303_left_eq : splitChild? row27686Orientation.signs box27686_19_gram303_run0 0 0 3 7 (5276488015076) false = box27686_19_gram303_left := by decide +kernel

private def box27686_19_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram303_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram303_right : Option (Grid 12) := box27686_19_gram303_rightRows.map Grid.ofRows
private theorem box27686_19_gram303_right_eq : splitChild? row27686Orientation.signs box27686_19_gram303_run0 0 0 3 7 (5276488015076) true = box27686_19_gram303_right := by decide +kernel

private def box27686_19_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram303_left.bind (run row27686Orientation.signs 32 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a184718741973191749783817387a1817387a184718741817387a18741849381738471984087a1847184938473817387a1817387a13270981081738073914343717031))).map Grid.toRows)
private def box27686_19_gram304_run0 : Option (Grid 12) := box27686_19_gram304_run0Rows.map Grid.ofRows
private theorem box27686_19_gram304_run0_eq : (box27686_19_gram303_left.bind (run row27686Orientation.signs 32 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a184718741973191749783817387a1817387a184718741817387a18741849381738471984087a1847184938473817387a1817387a13270981081738073914343717031)) = box27686_19_gram304_run0 := by decide +kernel

private def box27686_19_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram304_run0.bind (run row27686Orientation.signs 20 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a18471))).map Grid.toRows)
private def box27686_19_gram304_run32 : Option (Grid 12) := box27686_19_gram304_run32Rows.map Grid.ofRows
private theorem box27686_19_gram304_run32_eq : (box27686_19_gram304_run0.bind (run row27686Orientation.signs 20 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a18471)) = box27686_19_gram304_run32 := by decide +kernel

private theorem box27686_19_gram304_run : box27686_19_gram303_left.bind (run row27686Orientation.signs 52 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a184718741973191749783817387a1817387a184718741817387a18741849381738471984087a1847184938473817387a1817387a13270981081738073914343717031) = box27686_19_gram304_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a184718741973191749783817387a1817387a184718741817387a18741849381738471984087a1847184938473817387a1817387a13270981081738073914343717031 box27686_19_gram304_run0_eq (box27686_19_gram304_run32_eq)

private def box27686_19_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram304_run32 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram304_left : Option (Grid 12) := box27686_19_gram304_leftRows.map Grid.ofRows
private theorem box27686_19_gram304_left_eq : splitChild? row27686Orientation.signs box27686_19_gram304_run32 0 0 1 7 (-81242858479229) false = box27686_19_gram304_left := by decide +kernel

private def box27686_19_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram304_run32 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram304_right : Option (Grid 12) := box27686_19_gram304_rightRows.map Grid.ofRows
private theorem box27686_19_gram304_right_eq : splitChild? row27686Orientation.signs box27686_19_gram304_run32 0 0 1 7 (-81242858479229) true = box27686_19_gram304_right := by decide +kernel

private def box27686_19_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram304_left.bind (run row27686Orientation.signs 16 0x87a18791973181909810719491749783908398739173807387a1809197417031))).map Grid.toRows)
private def box27686_19_gram305_run0 : Option (Grid 12) := box27686_19_gram305_run0Rows.map Grid.ofRows
private theorem box27686_19_gram305_run0_eq : (box27686_19_gram304_left.bind (run row27686Orientation.signs 16 0x87a18791973181909810719491749783908398739173807387a1809197417031)) = box27686_19_gram305_run0 := by decide +kernel

private theorem box27686_19_gram305_run : box27686_19_gram304_left.bind (run row27686Orientation.signs 16 0x87a18791973181909810719491749783908398739173807387a1809197417031) = box27686_19_gram305_run0 :=
  box27686_19_gram305_run0_eq

def box27686_19_gram305 : Tree 12 := .close 16 0x87a18791973181909810719491749783908398739173807387a1809197417031
private theorem box27686_19_gram305_checked : box27686_19_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram304_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram305_run (by decide +kernel)

private def box27686_19_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram304_right.bind (run row27686Orientation.signs 22 0x52b6b573b2735273b753b781537187413210b398b198b79484939873b573217387a175a1b781537143719731))).map Grid.toRows)
private def box27686_19_gram306_run0 : Option (Grid 12) := box27686_19_gram306_run0Rows.map Grid.ofRows
private theorem box27686_19_gram306_run0_eq : (box27686_19_gram304_right.bind (run row27686Orientation.signs 22 0x52b6b573b2735273b753b781537187413210b398b198b79484939873b573217387a175a1b781537143719731)) = box27686_19_gram306_run0 := by decide +kernel

private theorem box27686_19_gram306_run : box27686_19_gram304_right.bind (run row27686Orientation.signs 22 0x52b6b573b2735273b753b781537187413210b398b198b79484939873b573217387a175a1b781537143719731) = box27686_19_gram306_run0 :=
  box27686_19_gram306_run0_eq

def box27686_19_gram306 : Tree 12 := .close 22 0x52b6b573b2735273b753b781537187413210b398b198b79484939873b573217387a175a1b781537143719731
private theorem box27686_19_gram306_checked : box27686_19_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram304_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram306_run (by decide +kernel)

def box27686_19_gram304 : Tree 12 := .split 52 0xb198917497839173817387a1817387a18741b193b7839783817387a18741b3989873817387a184718741973191749783817387a1817387a184718741817387a18741849381738471984087a1847184938473817387a1817387a13270981081738073914343717031 1 7 (-81242858479229) box27686_19_gram305 box27686_19_gram306
private theorem box27686_19_gram304_checked : box27686_19_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram303_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram304_run box27686_19_gram304_left_eq box27686_19_gram304_right_eq box27686_19_gram305_checked box27686_19_gram306_checked

private def box27686_19_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram303_right.bind (run row27686Orientation.signs 32 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471817387a187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a198108173807387a140318173914343717031))).map Grid.toRows)
private def box27686_19_gram307_run0 : Option (Grid 12) := box27686_19_gram307_run0Rows.map Grid.ofRows
private theorem box27686_19_gram307_run0_eq : (box27686_19_gram303_right.bind (run row27686Orientation.signs 32 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471817387a187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a198108173807387a140318173914343717031)) = box27686_19_gram307_run0 := by decide +kernel

private def box27686_19_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram307_run0.bind (run row27686Orientation.signs 29 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471))).map Grid.toRows)
private def box27686_19_gram307_run32 : Option (Grid 12) := box27686_19_gram307_run32Rows.map Grid.ofRows
private theorem box27686_19_gram307_run32_eq : (box27686_19_gram307_run0.bind (run row27686Orientation.signs 29 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471)) = box27686_19_gram307_run32 := by decide +kernel

private theorem box27686_19_gram307_run : box27686_19_gram303_right.bind (run row27686Orientation.signs 61 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471817387a187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a198108173807387a140318173914343717031) = box27686_19_gram307_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471817387a187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a198108173807387a140318173914343717031 box27686_19_gram307_run0_eq (box27686_19_gram307_run32_eq)

private def box27686_19_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram307_run32 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram307_left : Option (Grid 12) := box27686_19_gram307_leftRows.map Grid.ofRows
private theorem box27686_19_gram307_left_eq : splitChild? row27686Orientation.signs box27686_19_gram307_run32 0 0 1 7 (-81242858479229) false = box27686_19_gram307_left := by decide +kernel

private def box27686_19_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram307_run32 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram307_right : Option (Grid 12) := box27686_19_gram307_rightRows.map Grid.ofRows
private theorem box27686_19_gram307_right_eq : splitChild? row27686Orientation.signs box27686_19_gram307_run32 0 0 1 7 (-81242858479229) true = box27686_19_gram307_right := by decide +kernel

private def box27686_19_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram307_left.bind (run row27686Orientation.signs 16 0xa981a971973181909810719491749783908398739173807387a1809197417031))).map Grid.toRows)
private def box27686_19_gram308_run0 : Option (Grid 12) := box27686_19_gram308_run0Rows.map Grid.ofRows
private theorem box27686_19_gram308_run0_eq : (box27686_19_gram307_left.bind (run row27686Orientation.signs 16 0xa981a971973181909810719491749783908398739173807387a1809197417031)) = box27686_19_gram308_run0 := by decide +kernel

private theorem box27686_19_gram308_run : box27686_19_gram307_left.bind (run row27686Orientation.signs 16 0xa981a971973181909810719491749783908398739173807387a1809197417031) = box27686_19_gram308_run0 :=
  box27686_19_gram308_run0_eq

def box27686_19_gram308 : Tree 12 := .close 16 0xa981a971973181909810719491749783908398739173807387a1809197417031
private theorem box27686_19_gram308_checked : box27686_19_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram307_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram308_run (by decide +kernel)

private def box27686_19_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram307_right.bind (run row27686Orientation.signs 27 0x52b6b573b2735273b753b78187413210b398b198b794917497839873217387a1537197313270917484939783817387a175a143718741))).map Grid.toRows)
private def box27686_19_gram309_run0 : Option (Grid 12) := box27686_19_gram309_run0Rows.map Grid.ofRows
private theorem box27686_19_gram309_run0_eq : (box27686_19_gram307_right.bind (run row27686Orientation.signs 27 0x52b6b573b2735273b753b78187413210b398b198b794917497839873217387a1537197313270917484939783817387a175a143718741)) = box27686_19_gram309_run0 := by decide +kernel

private theorem box27686_19_gram309_run : box27686_19_gram307_right.bind (run row27686Orientation.signs 27 0x52b6b573b2735273b753b78187413210b398b198b794917497839873217387a1537197313270917484939783817387a175a143718741) = box27686_19_gram309_run0 :=
  box27686_19_gram309_run0_eq

def box27686_19_gram309 : Tree 12 := .close 27 0x52b6b573b2735273b753b78187413210b398b198b794917497839873217387a1537197313270917484939783817387a175a143718741
private theorem box27686_19_gram309_checked : box27686_19_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram307_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram309_run (by decide +kernel)

def box27686_19_gram307 : Tree 12 := .split 61 0x917497839173817387a18741b1939783817387a184718741b3989873817387a184718741817387a184718741817387a184718741817387a18471817387a187419731917484939783817387a1847198109174978384738173807387a19840849384738173807387a198108173807387a140318173914343717031 1 7 (-81242858479229) box27686_19_gram308 box27686_19_gram309
private theorem box27686_19_gram307_checked : box27686_19_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram303_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram307_run box27686_19_gram307_left_eq box27686_19_gram307_right_eq box27686_19_gram308_checked box27686_19_gram309_checked

def box27686_19_gram303 : Tree 12 := .split 8 0x87a187a3a3414371437575a154a1a471 3 7 (5276488015076) box27686_19_gram304 box27686_19_gram307
private theorem box27686_19_gram303_checked : box27686_19_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram301_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram303_run box27686_19_gram303_left_eq box27686_19_gram303_right_eq box27686_19_gram304_checked box27686_19_gram307_checked

def box27686_19_gram301 : Tree 12 := .split 2 0x87a3a371 1 10 (92719166090920) box27686_19_gram302 box27686_19_gram303
private theorem box27686_19_gram301_checked : box27686_19_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram301_run box27686_19_gram301_left_eq box27686_19_gram301_right_eq box27686_19_gram302_checked box27686_19_gram303_checked

def box27686_19_gram295 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram296 box27686_19_gram301
theorem box27686_19_gram295_checked : box27686_19_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram279_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram295_run box27686_19_gram295_left_eq box27686_19_gram295_right_eq box27686_19_gram296_checked box27686_19_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
