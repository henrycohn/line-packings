module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11137_8_start : Option (Grid 12) := box11137_8_startRows.map Grid.ofRows
private theorem box11137_8_start_eq : (some (angleStart row11137Pattern row11137Cuts (206743370393976, 207112806300908))) = box11137_8_start := by decide +kernel

private def box11137_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_start.bind (run row11137Orientation.signs 13 0x402195b793a753a7ba97a18782a493846384b184a083a1425142))).map Grid.toRows)
private def box11137_8_gram0_run0 : Option (Grid 12) := box11137_8_gram0_run0Rows.map Grid.ofRows
private theorem box11137_8_gram0_run0_eq : (box11137_8_start.bind (run row11137Orientation.signs 13 0x402195b793a753a7ba97a18782a493846384b184a083a1425142)) = box11137_8_gram0_run0 := by decide +kernel

private theorem box11137_8_gram0_run : box11137_8_start.bind (run row11137Orientation.signs 13 0x402195b793a753a7ba97a18782a493846384b184a083a1425142) = box11137_8_gram0_run0 :=
  box11137_8_gram0_run0_eq

private def box11137_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram0_run0 0 0 1 10 (100243937511785) false).map Grid.toRows)
private def box11137_8_gram0_left : Option (Grid 12) := box11137_8_gram0_leftRows.map Grid.ofRows
private theorem box11137_8_gram0_left_eq : splitChild? row11137Orientation.signs box11137_8_gram0_run0 0 0 1 10 (100243937511785) false = box11137_8_gram0_left := by decide +kernel

private def box11137_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram0_run0 0 0 1 10 (100243937511785) true).map Grid.toRows)
private def box11137_8_gram0_right : Option (Grid 12) := box11137_8_gram0_rightRows.map Grid.ofRows
private theorem box11137_8_gram0_right_eq : splitChild? row11137Orientation.signs box11137_8_gram0_run0 0 0 1 10 (100243937511785) true = box11137_8_gram0_right := by decide +kernel

private def box11137_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram0_left.bind (run row11137Orientation.signs 32 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3a1837183a083a24381434381a671a6418431a03180312140519781a371a3814340a1b3a791a781a7438661a4a964a16471a3a671a031a16471a363a1a671a641))).map Grid.toRows)
private def box11137_8_gram1_run0 : Option (Grid 12) := box11137_8_gram1_run0Rows.map Grid.ofRows
private theorem box11137_8_gram1_run0_eq : (box11137_8_gram0_left.bind (run row11137Orientation.signs 32 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3a1837183a083a24381434381a671a6418431a03180312140519781a371a3814340a1b3a791a781a7438661a4a964a16471a3a671a031a16471a363a1a671a641)) = box11137_8_gram1_run0 := by decide +kernel

private def box11137_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram1_run0.bind (run row11137Orientation.signs 32 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3))).map Grid.toRows)
private def box11137_8_gram1_run32 : Option (Grid 12) := box11137_8_gram1_run32Rows.map Grid.ofRows
private theorem box11137_8_gram1_run32_eq : (box11137_8_gram1_run0.bind (run row11137Orientation.signs 32 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3)) = box11137_8_gram1_run32 := by decide +kernel

private def box11137_8_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram1_run32.bind (run row11137Orientation.signs 2 0xa0525032))).map Grid.toRows)
private def box11137_8_gram1_run64 : Option (Grid 12) := box11137_8_gram1_run64Rows.map Grid.ofRows
private theorem box11137_8_gram1_run64_eq : (box11137_8_gram1_run32.bind (run row11137Orientation.signs 2 0xa0525032)) = box11137_8_gram1_run64 := by decide +kernel

private theorem box11137_8_gram1_run : box11137_8_gram0_left.bind (run row11137Orientation.signs 66 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3a1837183a083a24381434381a671a6418431a03180312140519781a371a3814340a1b3a791a781a7438661a4a964a16471a3a671a031a16471a363a1a671a641) = box11137_8_gram1_run64 :=
  run_from_eq row11137Orientation.signs 32 34 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3a1837183a083a24381434381a671a6418431a03180312140519781a371a3814340a1b3a791a781a7438661a4a964a16471a3a671a031a16471a363a1a671a641 box11137_8_gram1_run0_eq (run_from_eq row11137Orientation.signs 32 2 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3 box11137_8_gram1_run32_eq (box11137_8_gram1_run64_eq))

def box11137_8_gram1 : Tree 12 := .close 66 0xa052503232a150a1a03151a0a210321053a92176a2b572b5a964a1647183b243814393a143a1b4814381ba71a671a03121a03210b3a851b791a7ba97b197b175a96491a3a1837183a083a24381434381a671a6418431a03180312140519781a371a3814340a1b3a791a781a7438661a4a964a16471a3a671a031a16471a363a1a671a641
private theorem box11137_8_gram1_checked : box11137_8_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram1_run (by decide +kernel)

private def box11137_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram0_right.bind (run row11137Orientation.signs 4 0x90417081408181a3))).map Grid.toRows)
private def box11137_8_gram2_run0 : Option (Grid 12) := box11137_8_gram2_run0Rows.map Grid.ofRows
private theorem box11137_8_gram2_run0_eq : (box11137_8_gram0_right.bind (run row11137Orientation.signs 4 0x90417081408181a3)) = box11137_8_gram2_run0 := by decide +kernel

private theorem box11137_8_gram2_run : box11137_8_gram0_right.bind (run row11137Orientation.signs 4 0x90417081408181a3) = box11137_8_gram2_run0 :=
  box11137_8_gram2_run0_eq

private def box11137_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram2_run0 0 0 1 10 (133934869312519) false).map Grid.toRows)
private def box11137_8_gram2_left : Option (Grid 12) := box11137_8_gram2_leftRows.map Grid.ofRows
private theorem box11137_8_gram2_left_eq : splitChild? row11137Orientation.signs box11137_8_gram2_run0 0 0 1 10 (133934869312519) false = box11137_8_gram2_left := by decide +kernel

private def box11137_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram2_run0 0 0 1 10 (133934869312519) true).map Grid.toRows)
private def box11137_8_gram2_right : Option (Grid 12) := box11137_8_gram2_rightRows.map Grid.ofRows
private theorem box11137_8_gram2_right_eq : splitChild? row11137Orientation.signs box11137_8_gram2_run0 0 0 1 10 (133934869312519) true = box11137_8_gram2_right := by decide +kernel

private def box11137_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram2_left.bind (run row11137Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box11137_8_gram3_run0 : Option (Grid 12) := box11137_8_gram3_run0Rows.map Grid.ofRows
private theorem box11137_8_gram3_run0_eq : (box11137_8_gram2_left.bind (run row11137Orientation.signs 1 0x91a4)) = box11137_8_gram3_run0 := by decide +kernel

private theorem box11137_8_gram3_run : box11137_8_gram2_left.bind (run row11137Orientation.signs 1 0x91a4) = box11137_8_gram3_run0 :=
  box11137_8_gram3_run0_eq

private def box11137_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram3_run0 0 0 1 10 (117089403412152) false).map Grid.toRows)
private def box11137_8_gram3_left : Option (Grid 12) := box11137_8_gram3_leftRows.map Grid.ofRows
private theorem box11137_8_gram3_left_eq : splitChild? row11137Orientation.signs box11137_8_gram3_run0 0 0 1 10 (117089403412152) false = box11137_8_gram3_left := by decide +kernel

private def box11137_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram3_run0 0 0 1 10 (117089403412152) true).map Grid.toRows)
private def box11137_8_gram3_right : Option (Grid 12) := box11137_8_gram3_rightRows.map Grid.ofRows
private theorem box11137_8_gram3_right_eq : splitChild? row11137Orientation.signs box11137_8_gram3_run0 0 0 1 10 (117089403412152) true = box11137_8_gram3_right := by decide +kernel

private def box11137_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram3_left.bind (run row11137Orientation.signs 32 0x605260818671657151a0652075a950a995b7a964976474a381a35062605243a190a16081a6718671657151a07480431091a781a7509771a390a370a390a140a1a031))).map Grid.toRows)
private def box11137_8_gram4_run0 : Option (Grid 12) := box11137_8_gram4_run0Rows.map Grid.ofRows
private theorem box11137_8_gram4_run0_eq : (box11137_8_gram3_left.bind (run row11137Orientation.signs 32 0x605260818671657151a0652075a950a995b7a964976474a381a35062605243a190a16081a6718671657151a07480431091a781a7509771a390a370a390a140a1a031)) = box11137_8_gram4_run0 := by decide +kernel

private def box11137_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram4_run0.bind (run row11137Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11137_8_gram4_run32 : Option (Grid 12) := box11137_8_gram4_run32Rows.map Grid.ofRows
private theorem box11137_8_gram4_run32_eq : (box11137_8_gram4_run0.bind (run row11137Orientation.signs 1 0x6052)) = box11137_8_gram4_run32 := by decide +kernel

private theorem box11137_8_gram4_run : box11137_8_gram3_left.bind (run row11137Orientation.signs 33 0x605260818671657151a0652075a950a995b7a964976474a381a35062605243a190a16081a6718671657151a07480431091a781a7509771a390a370a390a140a1a031) = box11137_8_gram4_run32 :=
  run_from_eq row11137Orientation.signs 32 1 0x605260818671657151a0652075a950a995b7a964976474a381a35062605243a190a16081a6718671657151a07480431091a781a7509771a390a370a390a140a1a031 box11137_8_gram4_run0_eq (box11137_8_gram4_run32_eq)

def box11137_8_gram4 : Tree 12 := .close 33 0x605260818671657151a0652075a950a995b7a964976474a381a35062605243a190a16081a6718671657151a07480431091a781a7509771a390a370a390a140a1a031
private theorem box11137_8_gram4_checked : box11137_8_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram4_run (by decide +kernel)

private def box11137_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram3_right.bind (run row11137Orientation.signs 5 0x3210708165a881a3a671))).map Grid.toRows)
private def box11137_8_gram5_run0 : Option (Grid 12) := box11137_8_gram5_run0Rows.map Grid.ofRows
private theorem box11137_8_gram5_run0_eq : (box11137_8_gram3_right.bind (run row11137Orientation.signs 5 0x3210708165a881a3a671)) = box11137_8_gram5_run0 := by decide +kernel

private theorem box11137_8_gram5_run : box11137_8_gram3_right.bind (run row11137Orientation.signs 5 0x3210708165a881a3a671) = box11137_8_gram5_run0 :=
  box11137_8_gram5_run0_eq

private def box11137_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram5_run0 0 0 1 10 (125512136362335) false).map Grid.toRows)
private def box11137_8_gram5_left : Option (Grid 12) := box11137_8_gram5_leftRows.map Grid.ofRows
private theorem box11137_8_gram5_left_eq : splitChild? row11137Orientation.signs box11137_8_gram5_run0 0 0 1 10 (125512136362335) false = box11137_8_gram5_left := by decide +kernel

private def box11137_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram5_run0 0 0 1 10 (125512136362335) true).map Grid.toRows)
private def box11137_8_gram5_right : Option (Grid 12) := box11137_8_gram5_rightRows.map Grid.ofRows
private theorem box11137_8_gram5_right_eq : splitChild? row11137Orientation.signs box11137_8_gram5_run0 0 0 1 10 (125512136362335) true = box11137_8_gram5_right := by decide +kernel

private theorem box11137_8_gram6_run : box11137_8_gram5_left.bind (run row11137Orientation.signs 0 0x0) = box11137_8_gram5_left :=
  run_from_zero row11137Orientation.signs 0 box11137_8_gram5_left

private def box11137_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram5_left 0 0 1 10 (121300769887243) false).map Grid.toRows)
private def box11137_8_gram6_left : Option (Grid 12) := box11137_8_gram6_leftRows.map Grid.ofRows
private theorem box11137_8_gram6_left_eq : splitChild? row11137Orientation.signs box11137_8_gram5_left 0 0 1 10 (121300769887243) false = box11137_8_gram6_left := by decide +kernel

private def box11137_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram5_left 0 0 1 10 (121300769887243) true).map Grid.toRows)
private def box11137_8_gram6_right : Option (Grid 12) := box11137_8_gram6_rightRows.map Grid.ofRows
private theorem box11137_8_gram6_right_eq : splitChild? row11137Orientation.signs box11137_8_gram5_left 0 0 1 10 (121300769887243) true = box11137_8_gram6_right := by decide +kernel

private def box11137_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram6_left.bind (run row11137Orientation.signs 9 0x605260a150a1a671657151a0519771a3a031))).map Grid.toRows)
private def box11137_8_gram7_run0 : Option (Grid 12) := box11137_8_gram7_run0Rows.map Grid.ofRows
private theorem box11137_8_gram7_run0_eq : (box11137_8_gram6_left.bind (run row11137Orientation.signs 9 0x605260a150a1a671657151a0519771a3a031)) = box11137_8_gram7_run0 := by decide +kernel

private theorem box11137_8_gram7_run : box11137_8_gram6_left.bind (run row11137Orientation.signs 9 0x605260a150a1a671657151a0519771a3a031) = box11137_8_gram7_run0 :=
  box11137_8_gram7_run0_eq

def box11137_8_gram7 : Tree 12 := .close 9 0x605260a150a1a671657151a0519771a3a031
private theorem box11137_8_gram7_checked : box11137_8_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram7_run (by decide +kernel)

private def box11137_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram6_right.bind (run row11137Orientation.signs 4 0x408163a781a351a3))).map Grid.toRows)
private def box11137_8_gram8_run0 : Option (Grid 12) := box11137_8_gram8_run0Rows.map Grid.ofRows
private theorem box11137_8_gram8_run0_eq : (box11137_8_gram6_right.bind (run row11137Orientation.signs 4 0x408163a781a351a3)) = box11137_8_gram8_run0 := by decide +kernel

private theorem box11137_8_gram8_run : box11137_8_gram6_right.bind (run row11137Orientation.signs 4 0x408163a781a351a3) = box11137_8_gram8_run0 :=
  box11137_8_gram8_run0_eq

private def box11137_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram8_run0 0 0 1 10 (123406453124789) false).map Grid.toRows)
private def box11137_8_gram8_left : Option (Grid 12) := box11137_8_gram8_leftRows.map Grid.ofRows
private theorem box11137_8_gram8_left_eq : splitChild? row11137Orientation.signs box11137_8_gram8_run0 0 0 1 10 (123406453124789) false = box11137_8_gram8_left := by decide +kernel

private def box11137_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram8_run0 0 0 1 10 (123406453124789) true).map Grid.toRows)
private def box11137_8_gram8_right : Option (Grid 12) := box11137_8_gram8_rightRows.map Grid.ofRows
private theorem box11137_8_gram8_right_eq : splitChild? row11137Orientation.signs box11137_8_gram8_run0 0 0 1 10 (123406453124789) true = box11137_8_gram8_right := by decide +kernel

private def box11137_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram8_left.bind (run row11137Orientation.signs 23 0x208682a585a4608484a354a38073a253a243536243a140a1438186716371a0717031324081a771a370a343a1a031))).map Grid.toRows)
private def box11137_8_gram9_run0 : Option (Grid 12) := box11137_8_gram9_run0Rows.map Grid.ofRows
private theorem box11137_8_gram9_run0_eq : (box11137_8_gram8_left.bind (run row11137Orientation.signs 23 0x208682a585a4608484a354a38073a253a243536243a140a1438186716371a0717031324081a771a370a343a1a031)) = box11137_8_gram9_run0 := by decide +kernel

private theorem box11137_8_gram9_run : box11137_8_gram8_left.bind (run row11137Orientation.signs 23 0x208682a585a4608484a354a38073a253a243536243a140a1438186716371a0717031324081a771a370a343a1a031) = box11137_8_gram9_run0 :=
  box11137_8_gram9_run0_eq

def box11137_8_gram9 : Tree 12 := .close 23 0x208682a585a4608484a354a38073a253a243536243a140a1438186716371a0717031324081a771a370a343a1a031
private theorem box11137_8_gram9_checked : box11137_8_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram9_run (by decide +kernel)

private def box11137_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram8_right.bind (run row11137Orientation.signs 7 0x50626081408151a961a481a3a671))).map Grid.toRows)
private def box11137_8_gram10_run0 : Option (Grid 12) := box11137_8_gram10_run0Rows.map Grid.ofRows
private theorem box11137_8_gram10_run0_eq : (box11137_8_gram8_right.bind (run row11137Orientation.signs 7 0x50626081408151a961a481a3a671)) = box11137_8_gram10_run0 := by decide +kernel

private theorem box11137_8_gram10_run : box11137_8_gram8_right.bind (run row11137Orientation.signs 7 0x50626081408151a961a481a3a671) = box11137_8_gram10_run0 :=
  box11137_8_gram10_run0_eq

private def box11137_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram10_run0 0 0 0 10 (23501039783825) false).map Grid.toRows)
private def box11137_8_gram10_left : Option (Grid 12) := box11137_8_gram10_leftRows.map Grid.ofRows
private theorem box11137_8_gram10_left_eq : splitChild? row11137Orientation.signs box11137_8_gram10_run0 0 0 0 10 (23501039783825) false = box11137_8_gram10_left := by decide +kernel

private def box11137_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram10_run0 0 0 0 10 (23501039783825) true).map Grid.toRows)
private def box11137_8_gram10_right : Option (Grid 12) := box11137_8_gram10_rightRows.map Grid.ofRows
private theorem box11137_8_gram10_right_eq : splitChild? row11137Orientation.signs box11137_8_gram10_run0 0 0 0 10 (23501039783825) true = box11137_8_gram10_right := by decide +kernel

private def box11137_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram10_left.bind (run row11137Orientation.signs 17 0x42b8b2a8b4979764b25484a374a354a382a3a243824343a1748184a043a032a0a240))).map Grid.toRows)
private def box11137_8_gram11_run0 : Option (Grid 12) := box11137_8_gram11_run0Rows.map Grid.ofRows
private theorem box11137_8_gram11_run0_eq : (box11137_8_gram10_left.bind (run row11137Orientation.signs 17 0x42b8b2a8b4979764b25484a374a354a382a3a243824343a1748184a043a032a0a240)) = box11137_8_gram11_run0 := by decide +kernel

private theorem box11137_8_gram11_run : box11137_8_gram10_left.bind (run row11137Orientation.signs 17 0x42b8b2a8b4979764b25484a374a354a382a3a243824343a1748184a043a032a0a240) = box11137_8_gram11_run0 :=
  box11137_8_gram11_run0_eq

def box11137_8_gram11 : Tree 12 := .close 17 0x42b8b2a8b4979764b25484a374a354a382a3a243824343a1748184a043a032a0a240
private theorem box11137_8_gram11_checked : box11137_8_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram11_run (by decide +kernel)

private def box11137_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram10_right.bind (run row11137Orientation.signs 13 0x52a1a25151a021a0a250a24050a990a590a390a150a140a1a031))).map Grid.toRows)
private def box11137_8_gram12_run0 : Option (Grid 12) := box11137_8_gram12_run0Rows.map Grid.ofRows
private theorem box11137_8_gram12_run0_eq : (box11137_8_gram10_right.bind (run row11137Orientation.signs 13 0x52a1a25151a021a0a250a24050a990a590a390a150a140a1a031)) = box11137_8_gram12_run0 := by decide +kernel

private theorem box11137_8_gram12_run : box11137_8_gram10_right.bind (run row11137Orientation.signs 13 0x52a1a25151a021a0a250a24050a990a590a390a150a140a1a031) = box11137_8_gram12_run0 :=
  box11137_8_gram12_run0_eq

def box11137_8_gram12 : Tree 12 := .close 13 0x52a1a25151a021a0a250a24050a990a590a390a150a140a1a031
private theorem box11137_8_gram12_checked : box11137_8_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11137_8_gram12_run (by decide +kernel)

def box11137_8_gram10 : Tree 12 := .split 7 0x50626081408151a961a481a3a671 0 10 (23501039783825) box11137_8_gram11 box11137_8_gram12
private theorem box11137_8_gram10_checked : box11137_8_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11137_8_gram10_run box11137_8_gram10_left_eq box11137_8_gram10_right_eq box11137_8_gram11_checked box11137_8_gram12_checked

def box11137_8_gram8 : Tree 12 := .split 4 0x408163a781a351a3 1 10 (123406453124789) box11137_8_gram9 box11137_8_gram10
private theorem box11137_8_gram8_checked : box11137_8_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box11137_8_gram8_run box11137_8_gram8_left_eq box11137_8_gram8_right_eq box11137_8_gram9_checked box11137_8_gram10_checked

def box11137_8_gram6 : Tree 12 := .split 0 0x0 1 10 (121300769887243) box11137_8_gram7 box11137_8_gram8
private theorem box11137_8_gram6_checked : box11137_8_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box11137_8_gram6_run box11137_8_gram6_left_eq box11137_8_gram6_right_eq box11137_8_gram7_checked box11137_8_gram8_checked

private def box11137_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram5_right.bind (run row11137Orientation.signs 7 0x4081324081a343a140a1a041a031))).map Grid.toRows)
private def box11137_8_gram13_run0 : Option (Grid 12) := box11137_8_gram13_run0Rows.map Grid.ofRows
private theorem box11137_8_gram13_run0_eq : (box11137_8_gram5_right.bind (run row11137Orientation.signs 7 0x4081324081a343a140a1a041a031)) = box11137_8_gram13_run0 := by decide +kernel

private theorem box11137_8_gram13_run : box11137_8_gram5_right.bind (run row11137Orientation.signs 7 0x4081324081a343a140a1a041a031) = box11137_8_gram13_run0 :=
  box11137_8_gram13_run0_eq

private def box11137_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram13_run0 0 0 1 10 (129723502837427) false).map Grid.toRows)
private def box11137_8_gram13_left : Option (Grid 12) := box11137_8_gram13_leftRows.map Grid.ofRows
private theorem box11137_8_gram13_left_eq : splitChild? row11137Orientation.signs box11137_8_gram13_run0 0 0 1 10 (129723502837427) false = box11137_8_gram13_left := by decide +kernel

private def box11137_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram13_run0 0 0 1 10 (129723502837427) true).map Grid.toRows)
private def box11137_8_gram13_right : Option (Grid 12) := box11137_8_gram13_rightRows.map Grid.ofRows
private theorem box11137_8_gram13_right_eq : splitChild? row11137Orientation.signs box11137_8_gram13_run0 0 0 1 10 (129723502837427) true = box11137_8_gram13_right := by decide +kernel

private def box11137_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram13_left.bind (run row11137Orientation.signs 2 0x53623240))).map Grid.toRows)
private def box11137_8_gram14_run0 : Option (Grid 12) := box11137_8_gram14_run0Rows.map Grid.ofRows
private theorem box11137_8_gram14_run0_eq : (box11137_8_gram13_left.bind (run row11137Orientation.signs 2 0x53623240)) = box11137_8_gram14_run0 := by decide +kernel

private theorem box11137_8_gram14_run : box11137_8_gram13_left.bind (run row11137Orientation.signs 2 0x53623240) = box11137_8_gram14_run0 :=
  box11137_8_gram14_run0_eq

private def box11137_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram14_run0 0 0 1 10 (127617819599881) false).map Grid.toRows)
private def box11137_8_gram14_left : Option (Grid 12) := box11137_8_gram14_leftRows.map Grid.ofRows
private theorem box11137_8_gram14_left_eq : splitChild? row11137Orientation.signs box11137_8_gram14_run0 0 0 1 10 (127617819599881) false = box11137_8_gram14_left := by decide +kernel

private def box11137_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram14_run0 0 0 1 10 (127617819599881) true).map Grid.toRows)
private def box11137_8_gram14_right : Option (Grid 12) := box11137_8_gram14_rightRows.map Grid.ofRows
private theorem box11137_8_gram14_right_eq : splitChild? row11137Orientation.signs box11137_8_gram14_run0 0 0 1 10 (127617819599881) true = box11137_8_gram14_right := by decide +kernel

private def box11137_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram14_left.bind (run row11137Orientation.signs 12 0x51a4549650626532608163a761a45362a671324071a343a1))).map Grid.toRows)
private def box11137_8_gram15_run0 : Option (Grid 12) := box11137_8_gram15_run0Rows.map Grid.ofRows
private theorem box11137_8_gram15_run0_eq : (box11137_8_gram14_left.bind (run row11137Orientation.signs 12 0x51a4549650626532608163a761a45362a671324071a343a1)) = box11137_8_gram15_run0 := by decide +kernel

private theorem box11137_8_gram15_run : box11137_8_gram14_left.bind (run row11137Orientation.signs 12 0x51a4549650626532608163a761a45362a671324071a343a1) = box11137_8_gram15_run0 :=
  box11137_8_gram15_run0_eq

private def box11137_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram15_run0 0 0 0 10 (24378853462241) false).map Grid.toRows)
private def box11137_8_gram15_left : Option (Grid 12) := box11137_8_gram15_leftRows.map Grid.ofRows
private theorem box11137_8_gram15_left_eq : splitChild? row11137Orientation.signs box11137_8_gram15_run0 0 0 0 10 (24378853462241) false = box11137_8_gram15_left := by decide +kernel

private def box11137_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram15_run0 0 0 0 10 (24378853462241) true).map Grid.toRows)
private def box11137_8_gram15_right : Option (Grid 12) := box11137_8_gram15_rightRows.map Grid.ofRows
private theorem box11137_8_gram15_right_eq : splitChild? row11137Orientation.signs box11137_8_gram15_run0 0 0 0 10 (24378853462241) true = box11137_8_gram15_right := by decide +kernel

private def box11137_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram15_left.bind (run row11137Orientation.signs 17 0x42b8b2a8ba97b497427682a5b475976484a374a382a372a37483a243824343a143a0))).map Grid.toRows)
private def box11137_8_gram16_run0 : Option (Grid 12) := box11137_8_gram16_run0Rows.map Grid.ofRows
private theorem box11137_8_gram16_run0_eq : (box11137_8_gram15_left.bind (run row11137Orientation.signs 17 0x42b8b2a8ba97b497427682a5b475976484a374a382a372a37483a243824343a143a0)) = box11137_8_gram16_run0 := by decide +kernel

private theorem box11137_8_gram16_run : box11137_8_gram15_left.bind (run row11137Orientation.signs 17 0x42b8b2a8ba97b497427682a5b475976484a374a382a372a37483a243824343a143a0) = box11137_8_gram16_run0 :=
  box11137_8_gram16_run0_eq

def box11137_8_gram16 : Tree 12 := .close 17 0x42b8b2a8ba97b497427682a5b475976484a374a382a372a37483a243824343a143a0
private theorem box11137_8_gram16_checked : box11137_8_gram16.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram16_run (by decide +kernel)

private def box11137_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram15_right.bind (run row11137Orientation.signs 12 0xa25151a021a0a250a24050a990a550a490a390a140a1a031))).map Grid.toRows)
private def box11137_8_gram17_run0 : Option (Grid 12) := box11137_8_gram17_run0Rows.map Grid.ofRows
private theorem box11137_8_gram17_run0_eq : (box11137_8_gram15_right.bind (run row11137Orientation.signs 12 0xa25151a021a0a250a24050a990a550a490a390a140a1a031)) = box11137_8_gram17_run0 := by decide +kernel

private theorem box11137_8_gram17_run : box11137_8_gram15_right.bind (run row11137Orientation.signs 12 0xa25151a021a0a250a24050a990a550a490a390a140a1a031) = box11137_8_gram17_run0 :=
  box11137_8_gram17_run0_eq

def box11137_8_gram17 : Tree 12 := .close 12 0xa25151a021a0a250a24050a990a550a490a390a140a1a031
private theorem box11137_8_gram17_checked : box11137_8_gram17.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11137_8_gram17_run (by decide +kernel)

def box11137_8_gram15 : Tree 12 := .split 12 0x51a4549650626532608163a761a45362a671324071a343a1 0 10 (24378853462241) box11137_8_gram16 box11137_8_gram17
private theorem box11137_8_gram15_checked : box11137_8_gram15.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11137_8_gram15_run box11137_8_gram15_left_eq box11137_8_gram15_right_eq box11137_8_gram16_checked box11137_8_gram17_checked

private def box11137_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram14_right.bind (run row11137Orientation.signs 32 0xb497b496b694b052b496b69450a1b671b271b041b197b496b17551a4b69472a3b4965496b675b694986491645062653260818671213063a7b496b67561a4536265327481a671324063a774a371a343a140a1a671a041a031))).map Grid.toRows)
private def box11137_8_gram18_run0 : Option (Grid 12) := box11137_8_gram18_run0Rows.map Grid.ofRows
private theorem box11137_8_gram18_run0_eq : (box11137_8_gram14_right.bind (run row11137Orientation.signs 32 0xb497b496b694b052b496b69450a1b671b271b041b197b496b17551a4b69472a3b4965496b675b694986491645062653260818671213063a7b496b67561a4536265327481a671324063a774a371a343a140a1a671a041a031)) = box11137_8_gram18_run0 := by decide +kernel

private def box11137_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram18_run0.bind (run row11137Orientation.signs 12 0xb497b496b694b052b496b69450a1b671b271b041b197b496))).map Grid.toRows)
private def box11137_8_gram18_run32 : Option (Grid 12) := box11137_8_gram18_run32Rows.map Grid.ofRows
private theorem box11137_8_gram18_run32_eq : (box11137_8_gram18_run0.bind (run row11137Orientation.signs 12 0xb497b496b694b052b496b69450a1b671b271b041b197b496)) = box11137_8_gram18_run32 := by decide +kernel

private theorem box11137_8_gram18_run : box11137_8_gram14_right.bind (run row11137Orientation.signs 44 0xb497b496b694b052b496b69450a1b671b271b041b197b496b17551a4b69472a3b4965496b675b694986491645062653260818671213063a7b496b67561a4536265327481a671324063a774a371a343a140a1a671a041a031) = box11137_8_gram18_run32 :=
  run_from_eq row11137Orientation.signs 32 12 0xb497b496b694b052b496b69450a1b671b271b041b197b496b17551a4b69472a3b4965496b675b694986491645062653260818671213063a7b496b67561a4536265327481a671324063a774a371a343a140a1a671a041a031 box11137_8_gram18_run0_eq (box11137_8_gram18_run32_eq)

private def box11137_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram18_run32 0 0 0 10 (25253551726668) false).map Grid.toRows)
private def box11137_8_gram18_left : Option (Grid 12) := box11137_8_gram18_leftRows.map Grid.ofRows
private theorem box11137_8_gram18_left_eq : splitChild? row11137Orientation.signs box11137_8_gram18_run32 0 0 0 10 (25253551726668) false = box11137_8_gram18_left := by decide +kernel

private def box11137_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_8_gram18_run32 0 0 0 10 (25253551726668) true).map Grid.toRows)
private def box11137_8_gram18_right : Option (Grid 12) := box11137_8_gram18_rightRows.map Grid.ofRows
private theorem box11137_8_gram18_right_eq : splitChild? row11137Orientation.signs box11137_8_gram18_run32 0 0 0 10 (25253551726668) true = box11137_8_gram18_right := by decide +kernel

private def box11137_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram18_left.bind (run row11137Orientation.signs 9 0x90b8b0a8986490a380a3b04240a1a03184a0))).map Grid.toRows)
private def box11137_8_gram19_run0 : Option (Grid 12) := box11137_8_gram19_run0Rows.map Grid.ofRows
private theorem box11137_8_gram19_run0_eq : (box11137_8_gram18_left.bind (run row11137Orientation.signs 9 0x90b8b0a8986490a380a3b04240a1a03184a0)) = box11137_8_gram19_run0 := by decide +kernel

private theorem box11137_8_gram19_run : box11137_8_gram18_left.bind (run row11137Orientation.signs 9 0x90b8b0a8986490a380a3b04240a1a03184a0) = box11137_8_gram19_run0 :=
  box11137_8_gram19_run0_eq

def box11137_8_gram19 : Tree 12 := .close 9 0x90b8b0a8986490a380a3b04240a1a03184a0
private theorem box11137_8_gram19_checked : box11137_8_gram19.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box11137_8_gram19_run (by decide +kernel)

private def box11137_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram18_right.bind (run row11137Orientation.signs 12 0x90b890a580a39062b0526052b04290a150a140a1a03151a0))).map Grid.toRows)
private def box11137_8_gram20_run0 : Option (Grid 12) := box11137_8_gram20_run0Rows.map Grid.ofRows
private theorem box11137_8_gram20_run0_eq : (box11137_8_gram18_right.bind (run row11137Orientation.signs 12 0x90b890a580a39062b0526052b04290a150a140a1a03151a0)) = box11137_8_gram20_run0 := by decide +kernel

private theorem box11137_8_gram20_run : box11137_8_gram18_right.bind (run row11137Orientation.signs 12 0x90b890a580a39062b0526052b04290a150a140a1a03151a0) = box11137_8_gram20_run0 :=
  box11137_8_gram20_run0_eq

def box11137_8_gram20 : Tree 12 := .close 12 0x90b890a580a39062b0526052b04290a150a140a1a03151a0
private theorem box11137_8_gram20_checked : box11137_8_gram20.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box11137_8_gram20_run (by decide +kernel)

def box11137_8_gram18 : Tree 12 := .split 44 0xb497b496b694b052b496b69450a1b671b271b041b197b496b17551a4b69472a3b4965496b675b694986491645062653260818671213063a7b496b67561a4536265327481a671324063a774a371a343a140a1a671a041a031 0 10 (25253551726668) box11137_8_gram19 box11137_8_gram20
private theorem box11137_8_gram18_checked : box11137_8_gram18.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box11137_8_gram18_run box11137_8_gram18_left_eq box11137_8_gram18_right_eq box11137_8_gram19_checked box11137_8_gram20_checked

def box11137_8_gram14 : Tree 12 := .split 2 0x53623240 1 10 (127617819599881) box11137_8_gram15 box11137_8_gram18
private theorem box11137_8_gram14_checked : box11137_8_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11137_8_gram14_run box11137_8_gram14_left_eq box11137_8_gram14_right_eq box11137_8_gram15_checked box11137_8_gram18_checked

private def box11137_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram13_right.bind (run row11137Orientation.signs 32 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687b496928661a49864916474a382a38073a2535362b68174814081a671867182403240a2b5b295b17561a484a381a371a351a390a370a3924343a140a1a671a031))).map Grid.toRows)
private def box11137_8_gram21_run0 : Option (Grid 12) := box11137_8_gram21_run0Rows.map Grid.ofRows
private theorem box11137_8_gram21_run0_eq : (box11137_8_gram13_right.bind (run row11137Orientation.signs 32 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687b496928661a49864916474a382a38073a2535362b68174814081a671867182403240a2b5b295b17561a484a381a371a351a390a370a3924343a140a1a671a031)) = box11137_8_gram21_run0 := by decide +kernel

private def box11137_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram21_run0.bind (run row11137Orientation.signs 32 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687))).map Grid.toRows)
private def box11137_8_gram21_run32 : Option (Grid 12) := box11137_8_gram21_run32Rows.map Grid.ofRows
private theorem box11137_8_gram21_run32_eq : (box11137_8_gram21_run0.bind (run row11137Orientation.signs 32 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687)) = box11137_8_gram21_run32 := by decide +kernel

private def box11137_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram21_run32.bind (run row11137Orientation.signs 32 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9))).map Grid.toRows)
private def box11137_8_gram21_run64 : Option (Grid 12) := box11137_8_gram21_run64Rows.map Grid.ofRows
private theorem box11137_8_gram21_run64_eq : (box11137_8_gram21_run32.bind (run row11137Orientation.signs 32 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9)) = box11137_8_gram21_run64 := by decide +kernel

private def box11137_8_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram21_run64.bind (run row11137Orientation.signs 21 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3))).map Grid.toRows)
private def box11137_8_gram21_run96 : Option (Grid 12) := box11137_8_gram21_run96Rows.map Grid.ofRows
private theorem box11137_8_gram21_run96_eq : (box11137_8_gram21_run64.bind (run row11137Orientation.signs 21 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3)) = box11137_8_gram21_run96 := by decide +kernel

private theorem box11137_8_gram21_run : box11137_8_gram13_right.bind (run row11137Orientation.signs 117 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687b496928661a49864916474a382a38073a2535362b68174814081a671867182403240a2b5b295b17561a484a381a371a351a390a370a3924343a140a1a671a031) = box11137_8_gram21_run96 :=
  run_from_eq row11137Orientation.signs 32 85 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687b496928661a49864916474a382a38073a2535362b68174814081a671867182403240a2b5b295b17561a484a381a371a351a390a370a3924343a140a1a671a031 box11137_8_gram21_run0_eq (run_from_eq row11137Orientation.signs 32 53 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687 box11137_8_gram21_run32_eq (run_from_eq row11137Orientation.signs 32 21 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9 box11137_8_gram21_run64_eq (box11137_8_gram21_run96_eq)))

def box11137_8_gram21 : Tree 12 := .close 117 0xb09440b343a2b062b34242a1b681908198b0b490b480b1809180321090b8a2b521a551a4b694b2a390a3b073a0737062b052b34250a160814081ba802180b2403210b497b4965496a2b582b551a4b694b073a0738073b2437062b052b3426532b27185402130321050a9b3a893a7ba97b197b4965496217672b5b675b694a9649864916472a3b183b243536290625062653254a160814081a67186713240213051a9b3a8b39863a7a687b496928661a49864916474a382a38073a2535362b68174814081a671867182403240a2b5b295b17561a484a381a371a351a390a370a3924343a140a1a671a031
private theorem box11137_8_gram21_checked : box11137_8_gram21.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box11137_8_gram21_run (by decide +kernel)

def box11137_8_gram13 : Tree 12 := .split 7 0x4081324081a343a140a1a041a031 1 10 (129723502837427) box11137_8_gram14 box11137_8_gram21
private theorem box11137_8_gram13_checked : box11137_8_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_8_gram13_run box11137_8_gram13_left_eq box11137_8_gram13_right_eq box11137_8_gram14_checked box11137_8_gram21_checked

def box11137_8_gram5 : Tree 12 := .split 5 0x3210708165a881a3a671 1 10 (125512136362335) box11137_8_gram6 box11137_8_gram13
private theorem box11137_8_gram5_checked : box11137_8_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_8_gram5_run box11137_8_gram5_left_eq box11137_8_gram5_right_eq box11137_8_gram6_checked box11137_8_gram13_checked

def box11137_8_gram3 : Tree 12 := .split 1 0x91a4 1 10 (117089403412152) box11137_8_gram4 box11137_8_gram5
private theorem box11137_8_gram3_checked : box11137_8_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_8_gram3_run box11137_8_gram3_left_eq box11137_8_gram3_right_eq box11137_8_gram4_checked box11137_8_gram5_checked

private def box11137_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_8_gram2_right.bind (run row11137Orientation.signs 31 0x40b8b496b694b052b6814081b2717261214084b950a8b197b4969864916480735062b6816081408186718571b17561a491a381a371a351a370a3a671a031))).map Grid.toRows)
private def box11137_8_gram22_run0 : Option (Grid 12) := box11137_8_gram22_run0Rows.map Grid.ofRows
private theorem box11137_8_gram22_run0_eq : (box11137_8_gram2_right.bind (run row11137Orientation.signs 31 0x40b8b496b694b052b6814081b2717261214084b950a8b197b4969864916480735062b6816081408186718571b17561a491a381a371a351a370a3a671a031)) = box11137_8_gram22_run0 := by decide +kernel

private theorem box11137_8_gram22_run : box11137_8_gram2_right.bind (run row11137Orientation.signs 31 0x40b8b496b694b052b6814081b2717261214084b950a8b197b4969864916480735062b6816081408186718571b17561a491a381a371a351a370a3a671a031) = box11137_8_gram22_run0 :=
  box11137_8_gram22_run0_eq

def box11137_8_gram22 : Tree 12 := .close 31 0x40b8b496b694b052b6814081b2717261214084b950a8b197b4969864916480735062b6816081408186718571b17561a491a381a371a351a370a3a671a031
private theorem box11137_8_gram22_checked : box11137_8_gram22.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_8_gram22_run (by decide +kernel)

def box11137_8_gram2 : Tree 12 := .split 4 0x90417081408181a3 1 10 (133934869312519) box11137_8_gram3 box11137_8_gram22
private theorem box11137_8_gram2_checked : box11137_8_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_8_gram2_run box11137_8_gram2_left_eq box11137_8_gram2_right_eq box11137_8_gram3_checked box11137_8_gram22_checked

def box11137_8_gram0 : Tree 12 := .split 13 0x402195b793a753a7ba97a18782a493846384b184a083a1425142 1 10 (100243937511785) box11137_8_gram1 box11137_8_gram2
private theorem box11137_8_gram0_checked : box11137_8_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_8_start = true :=
  Tree.checkToFrom_split_eq box11137_8_gram0_run box11137_8_gram0_left_eq box11137_8_gram0_right_eq box11137_8_gram1_checked box11137_8_gram2_checked

def box11137_8 : CoherenceTree 12 := .box box11137_8_gram0

theorem box11137_8_checked : box11137_8.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11137_8_gram0)
    box11137_8_start_eq box11137_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
