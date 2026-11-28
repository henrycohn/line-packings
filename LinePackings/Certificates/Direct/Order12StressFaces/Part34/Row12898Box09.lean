module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12898_9_start : Option (Grid 12) := box12898_9_startRows.map Grid.ofRows
private theorem box12898_9_start_eq : (some (angleStart row12898Pattern row12898Cuts (207112806300908, 207482242207841))) = box12898_9_start := by decide +kernel

private def box12898_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_start.bind (run row12898Orientation.signs 6 0x2130326060323260a942b295))).map Grid.toRows)
private def box12898_9_gram0_run0 : Option (Grid 12) := box12898_9_gram0_run0Rows.map Grid.ofRows
private theorem box12898_9_gram0_run0_eq : (box12898_9_start.bind (run row12898Orientation.signs 6 0x2130326060323260a942b295)) = box12898_9_gram0_run0 := by decide +kernel

private theorem box12898_9_gram0_run : box12898_9_start.bind (run row12898Orientation.signs 6 0x2130326060323260a942b295) = box12898_9_gram0_run0 :=
  box12898_9_gram0_run0_eq

private def box12898_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram0_run0 0 0 6 7 (115399824534877) false).map Grid.toRows)
private def box12898_9_gram0_left : Option (Grid 12) := box12898_9_gram0_leftRows.map Grid.ofRows
private theorem box12898_9_gram0_left_eq : splitChild? row12898Orientation.signs box12898_9_gram0_run0 0 0 6 7 (115399824534877) false = box12898_9_gram0_left := by decide +kernel

private def box12898_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram0_run0 0 0 6 7 (115399824534877) true).map Grid.toRows)
private def box12898_9_gram0_right : Option (Grid 12) := box12898_9_gram0_rightRows.map Grid.ofRows
private theorem box12898_9_gram0_right_eq : splitChild? row12898Orientation.signs box12898_9_gram0_run0 0 0 6 7 (115399824534877) true = box12898_9_gram0_right := by decide +kernel

private theorem box12898_9_gram1_run : box12898_9_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_9_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_9_gram0_left

private def box12898_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram0_left 0 0 7 8 (118733811187249) false).map Grid.toRows)
private def box12898_9_gram1_left : Option (Grid 12) := box12898_9_gram1_leftRows.map Grid.ofRows
private theorem box12898_9_gram1_left_eq : splitChild? row12898Orientation.signs box12898_9_gram0_left 0 0 7 8 (118733811187249) false = box12898_9_gram1_left := by decide +kernel

private def box12898_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram0_left 0 0 7 8 (118733811187249) true).map Grid.toRows)
private def box12898_9_gram1_right : Option (Grid 12) := box12898_9_gram1_rightRows.map Grid.ofRows
private theorem box12898_9_gram1_right_eq : splitChild? row12898Orientation.signs box12898_9_gram0_left 0 0 7 8 (118733811187249) true = box12898_9_gram1_right := by decide +kernel

private def box12898_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173))).map Grid.toRows)
private def box12898_9_gram2_run0 : Option (Grid 12) := box12898_9_gram2_run0Rows.map Grid.ofRows
private theorem box12898_9_gram2_run0_eq : (box12898_9_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173)) = box12898_9_gram2_run0 := by decide +kernel

private theorem box12898_9_gram2_run : box12898_9_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173) = box12898_9_gram2_run0 :=
  box12898_9_gram2_run0_eq

private def box12898_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram2_run0 0 0 6 7 (69358615698395) false).map Grid.toRows)
private def box12898_9_gram2_left : Option (Grid 12) := box12898_9_gram2_leftRows.map Grid.ofRows
private theorem box12898_9_gram2_left_eq : splitChild? row12898Orientation.signs box12898_9_gram2_run0 0 0 6 7 (69358615698395) false = box12898_9_gram2_left := by decide +kernel

private def box12898_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram2_run0 0 0 6 7 (69358615698395) true).map Grid.toRows)
private def box12898_9_gram2_right : Option (Grid 12) := box12898_9_gram2_rightRows.map Grid.ofRows
private theorem box12898_9_gram2_right_eq : splitChild? row12898Orientation.signs box12898_9_gram2_run0 0 0 6 7 (69358615698395) true = box12898_9_gram2_right := by decide +kernel

private theorem box12898_9_gram3_run : box12898_9_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_9_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_9_gram2_left

private def box12898_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram2_left 0 0 7 8 (78964769654993) false).map Grid.toRows)
private def box12898_9_gram3_left : Option (Grid 12) := box12898_9_gram3_leftRows.map Grid.ofRows
private theorem box12898_9_gram3_left_eq : splitChild? row12898Orientation.signs box12898_9_gram2_left 0 0 7 8 (78964769654993) false = box12898_9_gram3_left := by decide +kernel

private def box12898_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram2_left 0 0 7 8 (78964769654993) true).map Grid.toRows)
private def box12898_9_gram3_right : Option (Grid 12) := box12898_9_gram3_rightRows.map Grid.ofRows
private theorem box12898_9_gram3_right_eq : splitChild? row12898Orientation.signs box12898_9_gram2_left 0 0 7 8 (78964769654993) true = box12898_9_gram3_right := by decide +kernel

private def box12898_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_9_gram4_run0 : Option (Grid 12) := box12898_9_gram4_run0Rows.map Grid.ofRows
private theorem box12898_9_gram4_run0_eq : (box12898_9_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_9_gram4_run0 := by decide +kernel

private theorem box12898_9_gram4_run : box12898_9_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_9_gram4_run0 :=
  box12898_9_gram4_run0_eq

def box12898_9_gram4 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_9_gram4_checked : box12898_9_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram4_run (by decide +kernel)

private def box12898_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram3_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_9_gram5_run0 : Option (Grid 12) := box12898_9_gram5_run0Rows.map Grid.ofRows
private theorem box12898_9_gram5_run0_eq : (box12898_9_gram3_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_9_gram5_run0 := by decide +kernel

private theorem box12898_9_gram5_run : box12898_9_gram3_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_9_gram5_run0 :=
  box12898_9_gram5_run0_eq

private def box12898_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram5_run0 0 0 6 7 (46338011280154) false).map Grid.toRows)
private def box12898_9_gram5_left : Option (Grid 12) := box12898_9_gram5_leftRows.map Grid.ofRows
private theorem box12898_9_gram5_left_eq : splitChild? row12898Orientation.signs box12898_9_gram5_run0 0 0 6 7 (46338011280154) false = box12898_9_gram5_left := by decide +kernel

private def box12898_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram5_run0 0 0 6 7 (46338011280154) true).map Grid.toRows)
private def box12898_9_gram5_right : Option (Grid 12) := box12898_9_gram5_rightRows.map Grid.ofRows
private theorem box12898_9_gram5_right_eq : splitChild? row12898Orientation.signs box12898_9_gram5_run0 0 0 6 7 (46338011280154) true = box12898_9_gram5_right := by decide +kernel

private def box12898_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram5_left.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_9_gram6_run0 : Option (Grid 12) := box12898_9_gram6_run0Rows.map Grid.ofRows
private theorem box12898_9_gram6_run0_eq : (box12898_9_gram5_left.bind (run row12898Orientation.signs 1 0xb673)) = box12898_9_gram6_run0 := by decide +kernel

private theorem box12898_9_gram6_run : box12898_9_gram5_left.bind (run row12898Orientation.signs 1 0xb673) = box12898_9_gram6_run0 :=
  box12898_9_gram6_run0_eq

private def box12898_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram6_run0 0 0 7 8 (98849290421121) false).map Grid.toRows)
private def box12898_9_gram6_left : Option (Grid 12) := box12898_9_gram6_leftRows.map Grid.ofRows
private theorem box12898_9_gram6_left_eq : splitChild? row12898Orientation.signs box12898_9_gram6_run0 0 0 7 8 (98849290421121) false = box12898_9_gram6_left := by decide +kernel

private def box12898_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram6_run0 0 0 7 8 (98849290421121) true).map Grid.toRows)
private def box12898_9_gram6_right : Option (Grid 12) := box12898_9_gram6_rightRows.map Grid.ofRows
private theorem box12898_9_gram6_right_eq : splitChild? row12898Orientation.signs box12898_9_gram6_run0 0 0 7 8 (98849290421121) true = box12898_9_gram6_right := by decide +kernel

private def box12898_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram6_left.bind (run row12898Orientation.signs 32 0x64a3649393828231432121303210a3b842a8ba87a286827621767183726372b1ba71a8712130321021b991a781a76187a976b1837183726363b8619881a7b687b3879786))).map Grid.toRows)
private def box12898_9_gram7_run0 : Option (Grid 12) := box12898_9_gram7_run0Rows.map Grid.ofRows
private theorem box12898_9_gram7_run0_eq : (box12898_9_gram6_left.bind (run row12898Orientation.signs 32 0x64a3649393828231432121303210a3b842a8ba87a286827621767183726372b1ba71a8712130321021b991a781a76187a976b1837183726363b8619881a7b687b3879786)) = box12898_9_gram7_run0 := by decide +kernel

private def box12898_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram7_run0.bind (run row12898Orientation.signs 2 0x64a36493))).map Grid.toRows)
private def box12898_9_gram7_run32 : Option (Grid 12) := box12898_9_gram7_run32Rows.map Grid.ofRows
private theorem box12898_9_gram7_run32_eq : (box12898_9_gram7_run0.bind (run row12898Orientation.signs 2 0x64a36493)) = box12898_9_gram7_run32 := by decide +kernel

private theorem box12898_9_gram7_run : box12898_9_gram6_left.bind (run row12898Orientation.signs 34 0x64a3649393828231432121303210a3b842a8ba87a286827621767183726372b1ba71a8712130321021b991a781a76187a976b1837183726363b8619881a7b687b3879786) = box12898_9_gram7_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x64a3649393828231432121303210a3b842a8ba87a286827621767183726372b1ba71a8712130321021b991a781a76187a976b1837183726363b8619881a7b687b3879786 box12898_9_gram7_run0_eq (box12898_9_gram7_run32_eq)

def box12898_9_gram7 : Tree 12 := .close 34 0x64a3649393828231432121303210a3b842a8ba87a286827621767183726372b1ba71a8712130321021b991a781a76187a976b1837183726363b8619881a7b687b3879786
private theorem box12898_9_gram7_checked : box12898_9_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram7_run (by decide +kernel)

private def box12898_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram6_right.bind (run row12898Orientation.signs 32 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2b062603281703260613063b860b8b673b07380737063b0626032326063b860b89076b673b073b0626032326063b860879376b6737063906263b8b687b3879786))).map Grid.toRows)
private def box12898_9_gram8_run0 : Option (Grid 12) := box12898_9_gram8_run0Rows.map Grid.ofRows
private theorem box12898_9_gram8_run0_eq : (box12898_9_gram6_right.bind (run row12898Orientation.signs 32 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2b062603281703260613063b860b8b673b07380737063b0626032326063b860b89076b673b073b0626032326063b860879376b6737063906263b8b687b3879786)) = box12898_9_gram8_run0 := by decide +kernel

private def box12898_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram8_run0.bind (run row12898Orientation.signs 26 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2))).map Grid.toRows)
private def box12898_9_gram8_run32 : Option (Grid 12) := box12898_9_gram8_run32Rows.map Grid.ofRows
private theorem box12898_9_gram8_run32_eq : (box12898_9_gram8_run0.bind (run row12898Orientation.signs 26 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2)) = box12898_9_gram8_run32 := by decide +kernel

private theorem box12898_9_gram8_run : box12898_9_gram6_right.bind (run row12898Orientation.signs 58 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2b062603281703260613063b860b8b673b07380737063b0626032326063b860b89076b673b073b0626032326063b860879376b6737063906263b8b687b3879786) = box12898_9_gram8_run32 :=
  run_from_eq row12898Orientation.signs 32 26 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2b062603281703260613063b860b8b673b07380737063b0626032326063b860b89076b673b073b0626032326063b860879376b6737063906263b8b687b3879786 box12898_9_gram8_run0_eq (box12898_9_gram8_run32_eq)

def box12898_9_gram8 : Tree 12 := .close 58 0x632032b860b8b28782767263b06272b1b2902130321021b9b183718390b1903191b0938081302130b18380737263b163706390b2b062603281703260613063b860b8b673b07380737063b0626032326063b860b89076b673b073b0626032326063b860879376b6737063906263b8b687b3879786
private theorem box12898_9_gram8_checked : box12898_9_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram8_run (by decide +kernel)

def box12898_9_gram6 : Tree 12 := .split 1 0xb673 7 8 (98849290421121) box12898_9_gram7 box12898_9_gram8
private theorem box12898_9_gram6_checked : box12898_9_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram6_run box12898_9_gram6_left_eq box12898_9_gram6_right_eq box12898_9_gram7_checked box12898_9_gram8_checked

private theorem box12898_9_gram9_run : box12898_9_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_9_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_9_gram5_right

private def box12898_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram5_right 0 0 7 8 (98849290421121) false).map Grid.toRows)
private def box12898_9_gram9_left : Option (Grid 12) := box12898_9_gram9_leftRows.map Grid.ofRows
private theorem box12898_9_gram9_left_eq : splitChild? row12898Orientation.signs box12898_9_gram5_right 0 0 7 8 (98849290421121) false = box12898_9_gram9_left := by decide +kernel

private def box12898_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram5_right 0 0 7 8 (98849290421121) true).map Grid.toRows)
private def box12898_9_gram9_right : Option (Grid 12) := box12898_9_gram9_rightRows.map Grid.ofRows
private theorem box12898_9_gram9_right_eq : splitChild? row12898Orientation.signs box12898_9_gram5_right 0 0 7 8 (98849290421121) true = box12898_9_gram9_right := by decide +kernel

private def box12898_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram9_left.bind (run row12898Orientation.signs 5 0x71a881a7a187a8768173))).map Grid.toRows)
private def box12898_9_gram10_run0 : Option (Grid 12) := box12898_9_gram10_run0Rows.map Grid.ofRows
private theorem box12898_9_gram10_run0_eq : (box12898_9_gram9_left.bind (run row12898Orientation.signs 5 0x71a881a7a187a8768173)) = box12898_9_gram10_run0 := by decide +kernel

private theorem box12898_9_gram10_run : box12898_9_gram9_left.bind (run row12898Orientation.signs 5 0x71a881a7a187a8768173) = box12898_9_gram10_run0 :=
  box12898_9_gram10_run0_eq

def box12898_9_gram10 : Tree 12 := .close 5 0x71a881a7a187a8768173
private theorem box12898_9_gram10_checked : box12898_9_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram10_run (by decide +kernel)

private def box12898_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram9_right.bind (run row12898Orientation.signs 3 0x91b2b183b387))).map Grid.toRows)
private def box12898_9_gram11_run0 : Option (Grid 12) := box12898_9_gram11_run0Rows.map Grid.ofRows
private theorem box12898_9_gram11_run0_eq : (box12898_9_gram9_right.bind (run row12898Orientation.signs 3 0x91b2b183b387)) = box12898_9_gram11_run0 := by decide +kernel

private theorem box12898_9_gram11_run : box12898_9_gram9_right.bind (run row12898Orientation.signs 3 0x91b2b183b387) = box12898_9_gram11_run0 :=
  box12898_9_gram11_run0_eq

private def box12898_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram11_run0 0 0 6 7 (57848313489274) false).map Grid.toRows)
private def box12898_9_gram11_left : Option (Grid 12) := box12898_9_gram11_leftRows.map Grid.ofRows
private theorem box12898_9_gram11_left_eq : splitChild? row12898Orientation.signs box12898_9_gram11_run0 0 0 6 7 (57848313489274) false = box12898_9_gram11_left := by decide +kernel

private def box12898_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram11_run0 0 0 6 7 (57848313489274) true).map Grid.toRows)
private def box12898_9_gram11_right : Option (Grid 12) := box12898_9_gram11_rightRows.map Grid.ofRows
private theorem box12898_9_gram11_right_eq : splitChild? row12898Orientation.signs box12898_9_gram11_run0 0 0 6 7 (57848313489274) true = box12898_9_gram11_right := by decide +kernel

private def box12898_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376))).map Grid.toRows)
private def box12898_9_gram12_run0 : Option (Grid 12) := box12898_9_gram12_run0Rows.map Grid.ofRows
private theorem box12898_9_gram12_run0_eq : (box12898_9_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376)) = box12898_9_gram12_run0 := by decide +kernel

private theorem box12898_9_gram12_run : box12898_9_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376) = box12898_9_gram12_run0 :=
  box12898_9_gram12_run0_eq

def box12898_9_gram12 : Tree 12 := .close 5 0xa83181a7a387a876a376
private theorem box12898_9_gram12_checked : box12898_9_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram12_run (by decide +kernel)

private def box12898_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram11_right.bind (run row12898Orientation.signs 32 0x632121306120321021767263603161302130321072b961a797a6217661a371837263a942a2302130321072b921b96198b18781a397837263a03193b7a387638797a6a376a076))).map Grid.toRows)
private def box12898_9_gram13_run0 : Option (Grid 12) := box12898_9_gram13_run0Rows.map Grid.ofRows
private theorem box12898_9_gram13_run0_eq : (box12898_9_gram11_right.bind (run row12898Orientation.signs 32 0x632121306120321021767263603161302130321072b961a797a6217661a371837263a942a2302130321072b921b96198b18781a397837263a03193b7a387638797a6a376a076)) = box12898_9_gram13_run0 := by decide +kernel

private def box12898_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram13_run0.bind (run row12898Orientation.signs 3 0x632121306120))).map Grid.toRows)
private def box12898_9_gram13_run32 : Option (Grid 12) := box12898_9_gram13_run32Rows.map Grid.ofRows
private theorem box12898_9_gram13_run32_eq : (box12898_9_gram13_run0.bind (run row12898Orientation.signs 3 0x632121306120)) = box12898_9_gram13_run32 := by decide +kernel

private theorem box12898_9_gram13_run : box12898_9_gram11_right.bind (run row12898Orientation.signs 35 0x632121306120321021767263603161302130321072b961a797a6217661a371837263a942a2302130321072b921b96198b18781a397837263a03193b7a387638797a6a376a076) = box12898_9_gram13_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x632121306120321021767263603161302130321072b961a797a6217661a371837263a942a2302130321072b921b96198b18781a397837263a03193b7a387638797a6a376a076 box12898_9_gram13_run0_eq (box12898_9_gram13_run32_eq)

def box12898_9_gram13 : Tree 12 := .close 35 0x632121306120321021767263603161302130321072b961a797a6217661a371837263a942a2302130321072b921b96198b18781a397837263a03193b7a387638797a6a376a076
private theorem box12898_9_gram13_checked : box12898_9_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram13_run (by decide +kernel)

def box12898_9_gram11 : Tree 12 := .split 3 0x91b2b183b387 6 7 (57848313489274) box12898_9_gram12 box12898_9_gram13
private theorem box12898_9_gram11_checked : box12898_9_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram11_run box12898_9_gram11_left_eq box12898_9_gram11_right_eq box12898_9_gram12_checked box12898_9_gram13_checked

def box12898_9_gram9 : Tree 12 := .split 0 0x0 7 8 (98849290421121) box12898_9_gram10 box12898_9_gram11
private theorem box12898_9_gram9_checked : box12898_9_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram9_run box12898_9_gram9_left_eq box12898_9_gram9_right_eq box12898_9_gram10_checked box12898_9_gram11_checked

def box12898_9_gram5 : Tree 12 := .split 1 0xb387 6 7 (46338011280154) box12898_9_gram6 box12898_9_gram9
private theorem box12898_9_gram5_checked : box12898_9_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram5_run box12898_9_gram5_left_eq box12898_9_gram5_right_eq box12898_9_gram6_checked box12898_9_gram9_checked

def box12898_9_gram3 : Tree 12 := .split 0 0x0 7 8 (78964769654993) box12898_9_gram4 box12898_9_gram5
private theorem box12898_9_gram3_checked : box12898_9_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram3_run box12898_9_gram3_left_eq box12898_9_gram3_right_eq box12898_9_gram4_checked box12898_9_gram5_checked

private def box12898_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram2_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_9_gram14_run0 : Option (Grid 12) := box12898_9_gram14_run0Rows.map Grid.ofRows
private theorem box12898_9_gram14_run0_eq : (box12898_9_gram2_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_9_gram14_run0 := by decide +kernel

private theorem box12898_9_gram14_run : box12898_9_gram2_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_9_gram14_run0 :=
  box12898_9_gram14_run0_eq

private def box12898_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram14_run0 0 0 7 8 (78964769654993) false).map Grid.toRows)
private def box12898_9_gram14_left : Option (Grid 12) := box12898_9_gram14_leftRows.map Grid.ofRows
private theorem box12898_9_gram14_left_eq : splitChild? row12898Orientation.signs box12898_9_gram14_run0 0 0 7 8 (78964769654993) false = box12898_9_gram14_left := by decide +kernel

private def box12898_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram14_run0 0 0 7 8 (78964769654993) true).map Grid.toRows)
private def box12898_9_gram14_right : Option (Grid 12) := box12898_9_gram14_rightRows.map Grid.ofRows
private theorem box12898_9_gram14_right_eq : splitChild? row12898Orientation.signs box12898_9_gram14_run0 0 0 7 8 (78964769654993) true = box12898_9_gram14_right := by decide +kernel

private def box12898_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_9_gram15_run0 : Option (Grid 12) := box12898_9_gram15_run0Rows.map Grid.ofRows
private theorem box12898_9_gram15_run0_eq : (box12898_9_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_9_gram15_run0 := by decide +kernel

private theorem box12898_9_gram15_run : box12898_9_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_9_gram15_run0 :=
  box12898_9_gram15_run0_eq

def box12898_9_gram15 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_9_gram15_checked : box12898_9_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram15_run (by decide +kernel)

private def box12898_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram14_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_9_gram16_run0 : Option (Grid 12) := box12898_9_gram16_run0Rows.map Grid.ofRows
private theorem box12898_9_gram16_run0_eq : (box12898_9_gram14_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_9_gram16_run0 := by decide +kernel

private theorem box12898_9_gram16_run : box12898_9_gram14_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_9_gram16_run0 :=
  box12898_9_gram16_run0_eq

private def box12898_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram16_run0 0 0 6 7 (92379220116636) false).map Grid.toRows)
private def box12898_9_gram16_left : Option (Grid 12) := box12898_9_gram16_leftRows.map Grid.ofRows
private theorem box12898_9_gram16_left_eq : splitChild? row12898Orientation.signs box12898_9_gram16_run0 0 0 6 7 (92379220116636) false = box12898_9_gram16_left := by decide +kernel

private def box12898_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram16_run0 0 0 6 7 (92379220116636) true).map Grid.toRows)
private def box12898_9_gram16_right : Option (Grid 12) := box12898_9_gram16_rightRows.map Grid.ofRows
private theorem box12898_9_gram16_right_eq : splitChild? row12898Orientation.signs box12898_9_gram16_run0 0 0 6 7 (92379220116636) true = box12898_9_gram16_right := by decide +kernel

private def box12898_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram16_left.bind (run row12898Orientation.signs 3 0xb18381a3a376))).map Grid.toRows)
private def box12898_9_gram17_run0 : Option (Grid 12) := box12898_9_gram17_run0Rows.map Grid.ofRows
private theorem box12898_9_gram17_run0_eq : (box12898_9_gram16_left.bind (run row12898Orientation.signs 3 0xb18381a3a376)) = box12898_9_gram17_run0 := by decide +kernel

private theorem box12898_9_gram17_run : box12898_9_gram16_left.bind (run row12898Orientation.signs 3 0xb18381a3a376) = box12898_9_gram17_run0 :=
  box12898_9_gram17_run0_eq

private def box12898_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram17_run0 0 0 7 8 (98849290421121) false).map Grid.toRows)
private def box12898_9_gram17_left : Option (Grid 12) := box12898_9_gram17_leftRows.map Grid.ofRows
private theorem box12898_9_gram17_left_eq : splitChild? row12898Orientation.signs box12898_9_gram17_run0 0 0 7 8 (98849290421121) false = box12898_9_gram17_left := by decide +kernel

private def box12898_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram17_run0 0 0 7 8 (98849290421121) true).map Grid.toRows)
private def box12898_9_gram17_right : Option (Grid 12) := box12898_9_gram17_rightRows.map Grid.ofRows
private theorem box12898_9_gram17_right_eq : splitChild? row12898Orientation.signs box12898_9_gram17_run0 0 0 7 8 (98849290421121) true = box12898_9_gram17_right := by decide +kernel

private def box12898_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram17_left.bind (run row12898Orientation.signs 3 0x81a7a187a876))).map Grid.toRows)
private def box12898_9_gram18_run0 : Option (Grid 12) := box12898_9_gram18_run0Rows.map Grid.ofRows
private theorem box12898_9_gram18_run0_eq : (box12898_9_gram17_left.bind (run row12898Orientation.signs 3 0x81a7a187a876)) = box12898_9_gram18_run0 := by decide +kernel

private theorem box12898_9_gram18_run : box12898_9_gram17_left.bind (run row12898Orientation.signs 3 0x81a7a187a876) = box12898_9_gram18_run0 :=
  box12898_9_gram18_run0_eq

def box12898_9_gram18 : Tree 12 := .close 3 0x81a7a187a876
private theorem box12898_9_gram18_checked : box12898_9_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram18_run (by decide +kernel)

private def box12898_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram17_right.bind (run row12898Orientation.signs 28 0x603232616031632121306120321021767263603260312130321021b961a7b183718391b22130321021b96198b18781a3b18391b2b387a387))).map Grid.toRows)
private def box12898_9_gram19_run0 : Option (Grid 12) := box12898_9_gram19_run0Rows.map Grid.ofRows
private theorem box12898_9_gram19_run0_eq : (box12898_9_gram17_right.bind (run row12898Orientation.signs 28 0x603232616031632121306120321021767263603260312130321021b961a7b183718391b22130321021b96198b18781a3b18391b2b387a387)) = box12898_9_gram19_run0 := by decide +kernel

private theorem box12898_9_gram19_run : box12898_9_gram17_right.bind (run row12898Orientation.signs 28 0x603232616031632121306120321021767263603260312130321021b961a7b183718391b22130321021b96198b18781a3b18391b2b387a387) = box12898_9_gram19_run0 :=
  box12898_9_gram19_run0_eq

def box12898_9_gram19 : Tree 12 := .close 28 0x603232616031632121306120321021767263603260312130321021b961a7b183718391b22130321021b96198b18781a3b18391b2b387a387
private theorem box12898_9_gram19_checked : box12898_9_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram19_run (by decide +kernel)

def box12898_9_gram17 : Tree 12 := .split 3 0xb18381a3a376 7 8 (98849290421121) box12898_9_gram18 box12898_9_gram19
private theorem box12898_9_gram17_checked : box12898_9_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram17_run box12898_9_gram17_left_eq box12898_9_gram17_right_eq box12898_9_gram18_checked box12898_9_gram19_checked

private def box12898_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram16_right.bind (run row12898Orientation.signs 2 0xa3766173))).map Grid.toRows)
private def box12898_9_gram20_run0 : Option (Grid 12) := box12898_9_gram20_run0Rows.map Grid.ofRows
private theorem box12898_9_gram20_run0_eq : (box12898_9_gram16_right.bind (run row12898Orientation.signs 2 0xa3766173)) = box12898_9_gram20_run0 := by decide +kernel

private theorem box12898_9_gram20_run : box12898_9_gram16_right.bind (run row12898Orientation.signs 2 0xa3766173) = box12898_9_gram20_run0 :=
  box12898_9_gram20_run0_eq

private def box12898_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram20_run0 0 0 7 8 (98849290421121) false).map Grid.toRows)
private def box12898_9_gram20_left : Option (Grid 12) := box12898_9_gram20_leftRows.map Grid.ofRows
private theorem box12898_9_gram20_left_eq : splitChild? row12898Orientation.signs box12898_9_gram20_run0 0 0 7 8 (98849290421121) false = box12898_9_gram20_left := by decide +kernel

private def box12898_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram20_run0 0 0 7 8 (98849290421121) true).map Grid.toRows)
private def box12898_9_gram20_right : Option (Grid 12) := box12898_9_gram20_rightRows.map Grid.ofRows
private theorem box12898_9_gram20_right_eq : splitChild? row12898Orientation.signs box12898_9_gram20_run0 0 0 7 8 (98849290421121) true = box12898_9_gram20_right := by decide +kernel

private def box12898_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram20_left.bind (run row12898Orientation.signs 3 0x81a381a7a387))).map Grid.toRows)
private def box12898_9_gram21_run0 : Option (Grid 12) := box12898_9_gram21_run0Rows.map Grid.ofRows
private theorem box12898_9_gram21_run0_eq : (box12898_9_gram20_left.bind (run row12898Orientation.signs 3 0x81a381a7a387)) = box12898_9_gram21_run0 := by decide +kernel

private theorem box12898_9_gram21_run : box12898_9_gram20_left.bind (run row12898Orientation.signs 3 0x81a381a7a387) = box12898_9_gram21_run0 :=
  box12898_9_gram21_run0_eq

def box12898_9_gram21 : Tree 12 := .close 3 0x81a381a7a387
private theorem box12898_9_gram21_checked : box12898_9_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram21_run (by decide +kernel)

private def box12898_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram20_right.bind (run row12898Orientation.signs 25 0xb1737163b162b2612130321021b961a7b687918797a6a9839783b183718391b276a16198b18793b681a3b183b687b387a387))).map Grid.toRows)
private def box12898_9_gram22_run0 : Option (Grid 12) := box12898_9_gram22_run0Rows.map Grid.ofRows
private theorem box12898_9_gram22_run0_eq : (box12898_9_gram20_right.bind (run row12898Orientation.signs 25 0xb1737163b162b2612130321021b961a7b687918797a6a9839783b183718391b276a16198b18793b681a3b183b687b387a387)) = box12898_9_gram22_run0 := by decide +kernel

private theorem box12898_9_gram22_run : box12898_9_gram20_right.bind (run row12898Orientation.signs 25 0xb1737163b162b2612130321021b961a7b687918797a6a9839783b183718391b276a16198b18793b681a3b183b687b387a387) = box12898_9_gram22_run0 :=
  box12898_9_gram22_run0_eq

def box12898_9_gram22 : Tree 12 := .close 25 0xb1737163b162b2612130321021b961a7b687918797a6a9839783b183718391b276a16198b18793b681a3b183b687b387a387
private theorem box12898_9_gram22_checked : box12898_9_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram22_run (by decide +kernel)

def box12898_9_gram20 : Tree 12 := .split 2 0xa3766173 7 8 (98849290421121) box12898_9_gram21 box12898_9_gram22
private theorem box12898_9_gram20_checked : box12898_9_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram20_run box12898_9_gram20_left_eq box12898_9_gram20_right_eq box12898_9_gram21_checked box12898_9_gram22_checked

def box12898_9_gram16 : Tree 12 := .split 1 0xb387 6 7 (92379220116636) box12898_9_gram17 box12898_9_gram20
private theorem box12898_9_gram16_checked : box12898_9_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram16_run box12898_9_gram16_left_eq box12898_9_gram16_right_eq box12898_9_gram17_checked box12898_9_gram20_checked

def box12898_9_gram14 : Tree 12 := .split 1 0x6173 7 8 (78964769654993) box12898_9_gram15 box12898_9_gram16
private theorem box12898_9_gram14_checked : box12898_9_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram14_run box12898_9_gram14_left_eq box12898_9_gram14_right_eq box12898_9_gram15_checked box12898_9_gram16_checked

def box12898_9_gram2 : Tree 12 := .split 3 0x97b870838173 6 7 (69358615698395) box12898_9_gram3 box12898_9_gram14
private theorem box12898_9_gram2_checked : box12898_9_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram2_run box12898_9_gram2_left_eq box12898_9_gram2_right_eq box12898_9_gram3_checked box12898_9_gram14_checked

private theorem box12898_9_gram23_run : box12898_9_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_9_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_9_gram1_right

private def box12898_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram1_right 0 0 6 7 (69358615698395) false).map Grid.toRows)
private def box12898_9_gram23_left : Option (Grid 12) := box12898_9_gram23_leftRows.map Grid.ofRows
private theorem box12898_9_gram23_left_eq : splitChild? row12898Orientation.signs box12898_9_gram1_right 0 0 6 7 (69358615698395) false = box12898_9_gram23_left := by decide +kernel

private def box12898_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram1_right 0 0 6 7 (69358615698395) true).map Grid.toRows)
private def box12898_9_gram23_right : Option (Grid 12) := box12898_9_gram23_rightRows.map Grid.ofRows
private theorem box12898_9_gram23_right_eq : splitChild? row12898Orientation.signs box12898_9_gram1_right 0 0 6 7 (69358615698395) true = box12898_9_gram23_right := by decide +kernel

private theorem box12898_9_gram24_run : box12898_9_gram23_left.bind (run row12898Orientation.signs 0 0x0) = box12898_9_gram23_left :=
  run_from_zero row12898Orientation.signs 0 box12898_9_gram23_left

private def box12898_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram23_left 0 0 7 8 (162580559534621) false).map Grid.toRows)
private def box12898_9_gram24_left : Option (Grid 12) := box12898_9_gram24_leftRows.map Grid.ofRows
private theorem box12898_9_gram24_left_eq : splitChild? row12898Orientation.signs box12898_9_gram23_left 0 0 7 8 (162580559534621) false = box12898_9_gram24_left := by decide +kernel

private def box12898_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram23_left 0 0 7 8 (162580559534621) true).map Grid.toRows)
private def box12898_9_gram24_right : Option (Grid 12) := box12898_9_gram24_rightRows.map Grid.ofRows
private theorem box12898_9_gram24_right_eq : splitChild? row12898Orientation.signs box12898_9_gram23_left 0 0 7 8 (162580559534621) true = box12898_9_gram24_right := by decide +kernel

private def box12898_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram24_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_9_gram25_run0 : Option (Grid 12) := box12898_9_gram25_run0Rows.map Grid.ofRows
private theorem box12898_9_gram25_run0_eq : (box12898_9_gram24_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_9_gram25_run0 := by decide +kernel

private theorem box12898_9_gram25_run : box12898_9_gram24_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_9_gram25_run0 :=
  box12898_9_gram25_run0_eq

private def box12898_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram25_run0 0 0 6 7 (46338011280154) false).map Grid.toRows)
private def box12898_9_gram25_left : Option (Grid 12) := box12898_9_gram25_leftRows.map Grid.ofRows
private theorem box12898_9_gram25_left_eq : splitChild? row12898Orientation.signs box12898_9_gram25_run0 0 0 6 7 (46338011280154) false = box12898_9_gram25_left := by decide +kernel

private def box12898_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram25_run0 0 0 6 7 (46338011280154) true).map Grid.toRows)
private def box12898_9_gram25_right : Option (Grid 12) := box12898_9_gram25_rightRows.map Grid.ofRows
private theorem box12898_9_gram25_right_eq : splitChild? row12898Orientation.signs box12898_9_gram25_run0 0 0 6 7 (46338011280154) true = box12898_9_gram25_right := by decide +kernel

private def box12898_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram25_left.bind (run row12898Orientation.signs 1 0xa263))).map Grid.toRows)
private def box12898_9_gram26_run0 : Option (Grid 12) := box12898_9_gram26_run0Rows.map Grid.ofRows
private theorem box12898_9_gram26_run0_eq : (box12898_9_gram25_left.bind (run row12898Orientation.signs 1 0xa263)) = box12898_9_gram26_run0 := by decide +kernel

private theorem box12898_9_gram26_run : box12898_9_gram25_left.bind (run row12898Orientation.signs 1 0xa263) = box12898_9_gram26_run0 :=
  box12898_9_gram26_run0_eq

private def box12898_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram26_run0 0 0 7 8 (140657185360935) false).map Grid.toRows)
private def box12898_9_gram26_left : Option (Grid 12) := box12898_9_gram26_leftRows.map Grid.ofRows
private theorem box12898_9_gram26_left_eq : splitChild? row12898Orientation.signs box12898_9_gram26_run0 0 0 7 8 (140657185360935) false = box12898_9_gram26_left := by decide +kernel

private def box12898_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram26_run0 0 0 7 8 (140657185360935) true).map Grid.toRows)
private def box12898_9_gram26_right : Option (Grid 12) := box12898_9_gram26_rightRows.map Grid.ofRows
private theorem box12898_9_gram26_right_eq : splitChild? row12898Orientation.signs box12898_9_gram26_run0 0 0 7 8 (140657185360935) true = box12898_9_gram26_right := by decide +kernel

private def box12898_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram26_left.bind (run row12898Orientation.signs 4 0x9786978393b8b387))).map Grid.toRows)
private def box12898_9_gram27_run0 : Option (Grid 12) := box12898_9_gram27_run0Rows.map Grid.ofRows
private theorem box12898_9_gram27_run0_eq : (box12898_9_gram26_left.bind (run row12898Orientation.signs 4 0x9786978393b8b387)) = box12898_9_gram27_run0 := by decide +kernel

private theorem box12898_9_gram27_run : box12898_9_gram26_left.bind (run row12898Orientation.signs 4 0x9786978393b8b387) = box12898_9_gram27_run0 :=
  box12898_9_gram27_run0_eq

private def box12898_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram27_run0 0 0 6 7 (34827709071034) false).map Grid.toRows)
private def box12898_9_gram27_left : Option (Grid 12) := box12898_9_gram27_leftRows.map Grid.ofRows
private theorem box12898_9_gram27_left_eq : splitChild? row12898Orientation.signs box12898_9_gram27_run0 0 0 6 7 (34827709071034) false = box12898_9_gram27_left := by decide +kernel

private def box12898_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram27_run0 0 0 6 7 (34827709071034) true).map Grid.toRows)
private def box12898_9_gram27_right : Option (Grid 12) := box12898_9_gram27_rightRows.map Grid.ofRows
private theorem box12898_9_gram27_right_eq : splitChild? row12898Orientation.signs box12898_9_gram27_run0 0 0 6 7 (34827709071034) true = box12898_9_gram27_right := by decide +kernel

private def box12898_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram27_left.bind (run row12898Orientation.signs 28 0x76212130321061972197927632769176619464a372639172617261302130321072b963b82197a3767295b673726375b963b8b6879786b673))).map Grid.toRows)
private def box12898_9_gram28_run0 : Option (Grid 12) := box12898_9_gram28_run0Rows.map Grid.ofRows
private theorem box12898_9_gram28_run0_eq : (box12898_9_gram27_left.bind (run row12898Orientation.signs 28 0x76212130321061972197927632769176619464a372639172617261302130321072b963b82197a3767295b673726375b963b8b6879786b673)) = box12898_9_gram28_run0 := by decide +kernel

private theorem box12898_9_gram28_run : box12898_9_gram27_left.bind (run row12898Orientation.signs 28 0x76212130321061972197927632769176619464a372639172617261302130321072b963b82197a3767295b673726375b963b8b6879786b673) = box12898_9_gram28_run0 :=
  box12898_9_gram28_run0_eq

def box12898_9_gram28 : Tree 12 := .close 28 0x76212130321061972197927632769176619464a372639172617261302130321072b963b82197a3767295b673726375b963b8b6879786b673
private theorem box12898_9_gram28_checked : box12898_9_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram28_run (by decide +kernel)

private def box12898_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram27_right.bind (run row12898Orientation.signs 13 0x3120219732767263321063b82197b68772b9b69797a6a9767263))).map Grid.toRows)
private def box12898_9_gram29_run0 : Option (Grid 12) := box12898_9_gram29_run0Rows.map Grid.ofRows
private theorem box12898_9_gram29_run0_eq : (box12898_9_gram27_right.bind (run row12898Orientation.signs 13 0x3120219732767263321063b82197b68772b9b69797a6a9767263)) = box12898_9_gram29_run0 := by decide +kernel

private theorem box12898_9_gram29_run : box12898_9_gram27_right.bind (run row12898Orientation.signs 13 0x3120219732767263321063b82197b68772b9b69797a6a9767263) = box12898_9_gram29_run0 :=
  box12898_9_gram29_run0_eq

def box12898_9_gram29 : Tree 12 := .close 13 0x3120219732767263321063b82197b68772b9b69797a6a9767263
private theorem box12898_9_gram29_checked : box12898_9_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram29_run (by decide +kernel)

def box12898_9_gram27 : Tree 12 := .split 4 0x9786978393b8b387 6 7 (34827709071034) box12898_9_gram28 box12898_9_gram29
private theorem box12898_9_gram27_checked : box12898_9_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram27_run box12898_9_gram27_left_eq box12898_9_gram27_right_eq box12898_9_gram28_checked box12898_9_gram29_checked

private def box12898_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram26_right.bind (run row12898Orientation.signs 3 0x93b8b3879786))).map Grid.toRows)
private def box12898_9_gram30_run0 : Option (Grid 12) := box12898_9_gram30_run0Rows.map Grid.ofRows
private theorem box12898_9_gram30_run0_eq : (box12898_9_gram26_right.bind (run row12898Orientation.signs 3 0x93b8b3879786)) = box12898_9_gram30_run0 := by decide +kernel

private theorem box12898_9_gram30_run : box12898_9_gram26_right.bind (run row12898Orientation.signs 3 0x93b8b3879786) = box12898_9_gram30_run0 :=
  box12898_9_gram30_run0_eq

private def box12898_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram30_run0 0 0 6 7 (34827709071034) false).map Grid.toRows)
private def box12898_9_gram30_left : Option (Grid 12) := box12898_9_gram30_leftRows.map Grid.ofRows
private theorem box12898_9_gram30_left_eq : splitChild? row12898Orientation.signs box12898_9_gram30_run0 0 0 6 7 (34827709071034) false = box12898_9_gram30_left := by decide +kernel

private def box12898_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram30_run0 0 0 6 7 (34827709071034) true).map Grid.toRows)
private def box12898_9_gram30_right : Option (Grid 12) := box12898_9_gram30_rightRows.map Grid.ofRows
private theorem box12898_9_gram30_right_eq : splitChild? row12898Orientation.signs box12898_9_gram30_run0 0 0 6 7 (34827709071034) true = box12898_9_gram30_right := by decide +kernel

private def box12898_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram30_left.bind (run row12898Orientation.signs 29 0x31202197327672633210219772633210219772633210219797832130321072b921979376978372b9937697839376978372a69786937697837263))).map Grid.toRows)
private def box12898_9_gram31_run0 : Option (Grid 12) := box12898_9_gram31_run0Rows.map Grid.ofRows
private theorem box12898_9_gram31_run0_eq : (box12898_9_gram30_left.bind (run row12898Orientation.signs 29 0x31202197327672633210219772633210219772633210219797832130321072b921979376978372b9937697839376978372a69786937697837263)) = box12898_9_gram31_run0 := by decide +kernel

private theorem box12898_9_gram31_run : box12898_9_gram30_left.bind (run row12898Orientation.signs 29 0x31202197327672633210219772633210219772633210219797832130321072b921979376978372b9937697839376978372a69786937697837263) = box12898_9_gram31_run0 :=
  box12898_9_gram31_run0_eq

def box12898_9_gram31 : Tree 12 := .close 29 0x31202197327672633210219772633210219772633210219797832130321072b921979376978372b9937697839376978372a69786937697837263
private theorem box12898_9_gram31_checked : box12898_9_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram31_run (by decide +kernel)

private def box12898_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram30_right.bind (run row12898Orientation.signs 7 0x72b9937697839376978372a69786))).map Grid.toRows)
private def box12898_9_gram32_run0 : Option (Grid 12) := box12898_9_gram32_run0Rows.map Grid.ofRows
private theorem box12898_9_gram32_run0_eq : (box12898_9_gram30_right.bind (run row12898Orientation.signs 7 0x72b9937697839376978372a69786)) = box12898_9_gram32_run0 := by decide +kernel

private theorem box12898_9_gram32_run : box12898_9_gram30_right.bind (run row12898Orientation.signs 7 0x72b9937697839376978372a69786) = box12898_9_gram32_run0 :=
  box12898_9_gram32_run0_eq

private def box12898_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram32_run0 0 0 7 8 (151618872447778) false).map Grid.toRows)
private def box12898_9_gram32_left : Option (Grid 12) := box12898_9_gram32_leftRows.map Grid.ofRows
private theorem box12898_9_gram32_left_eq : splitChild? row12898Orientation.signs box12898_9_gram32_run0 0 0 7 8 (151618872447778) false = box12898_9_gram32_left := by decide +kernel

private def box12898_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram32_run0 0 0 7 8 (151618872447778) true).map Grid.toRows)
private def box12898_9_gram32_right : Option (Grid 12) := box12898_9_gram32_rightRows.map Grid.ofRows
private theorem box12898_9_gram32_right_eq : splitChild? row12898Orientation.signs box12898_9_gram32_run0 0 0 7 8 (151618872447778) true = box12898_9_gram32_right := by decide +kernel

private def box12898_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram32_left.bind (run row12898Orientation.signs 13 0x763272912130321072b9b2972197927672639172321021979786))).map Grid.toRows)
private def box12898_9_gram33_run0 : Option (Grid 12) := box12898_9_gram33_run0Rows.map Grid.ofRows
private theorem box12898_9_gram33_run0_eq : (box12898_9_gram32_left.bind (run row12898Orientation.signs 13 0x763272912130321072b9b2972197927672639172321021979786)) = box12898_9_gram33_run0 := by decide +kernel

private theorem box12898_9_gram33_run : box12898_9_gram32_left.bind (run row12898Orientation.signs 13 0x763272912130321072b9b2972197927672639172321021979786) = box12898_9_gram33_run0 :=
  box12898_9_gram33_run0_eq

def box12898_9_gram33 : Tree 12 := .close 13 0x763272912130321072b9b2972197927672639172321021979786
private theorem box12898_9_gram33_checked : box12898_9_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram33_run (by decide +kernel)

private def box12898_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram32_right.bind (run row12898Orientation.signs 22 0xb653536265325320321053b953b7b69765972197978372632130321075b972b993b72197b687b38797869783))).map Grid.toRows)
private def box12898_9_gram34_run0 : Option (Grid 12) := box12898_9_gram34_run0Rows.map Grid.ofRows
private theorem box12898_9_gram34_run0_eq : (box12898_9_gram32_right.bind (run row12898Orientation.signs 22 0xb653536265325320321053b953b7b69765972197978372632130321075b972b993b72197b687b38797869783)) = box12898_9_gram34_run0 := by decide +kernel

private theorem box12898_9_gram34_run : box12898_9_gram32_right.bind (run row12898Orientation.signs 22 0xb653536265325320321053b953b7b69765972197978372632130321075b972b993b72197b687b38797869783) = box12898_9_gram34_run0 :=
  box12898_9_gram34_run0_eq

def box12898_9_gram34 : Tree 12 := .close 22 0xb653536265325320321053b953b7b69765972197978372632130321075b972b993b72197b687b38797869783
private theorem box12898_9_gram34_checked : box12898_9_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram34_run (by decide +kernel)

def box12898_9_gram32 : Tree 12 := .split 7 0x72b9937697839376978372a69786 7 8 (151618872447778) box12898_9_gram33 box12898_9_gram34
private theorem box12898_9_gram32_checked : box12898_9_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram32_run box12898_9_gram32_left_eq box12898_9_gram32_right_eq box12898_9_gram33_checked box12898_9_gram34_checked

def box12898_9_gram30 : Tree 12 := .split 3 0x93b8b3879786 6 7 (34827709071034) box12898_9_gram31 box12898_9_gram32
private theorem box12898_9_gram30_checked : box12898_9_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram30_run box12898_9_gram30_left_eq box12898_9_gram30_right_eq box12898_9_gram31_checked box12898_9_gram32_checked

def box12898_9_gram26 : Tree 12 := .split 1 0xa263 7 8 (140657185360935) box12898_9_gram27 box12898_9_gram30
private theorem box12898_9_gram26_checked : box12898_9_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram26_run box12898_9_gram26_left_eq box12898_9_gram26_right_eq box12898_9_gram27_checked box12898_9_gram30_checked

private def box12898_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram25_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_9_gram35_run0 : Option (Grid 12) := box12898_9_gram35_run0Rows.map Grid.ofRows
private theorem box12898_9_gram35_run0_eq : (box12898_9_gram25_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_9_gram35_run0 := by decide +kernel

private theorem box12898_9_gram35_run : box12898_9_gram25_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_9_gram35_run0 :=
  box12898_9_gram35_run0_eq

private def box12898_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram35_run0 0 0 7 8 (140657185360935) false).map Grid.toRows)
private def box12898_9_gram35_left : Option (Grid 12) := box12898_9_gram35_leftRows.map Grid.ofRows
private theorem box12898_9_gram35_left_eq : splitChild? row12898Orientation.signs box12898_9_gram35_run0 0 0 7 8 (140657185360935) false = box12898_9_gram35_left := by decide +kernel

private def box12898_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram35_run0 0 0 7 8 (140657185360935) true).map Grid.toRows)
private def box12898_9_gram35_right : Option (Grid 12) := box12898_9_gram35_rightRows.map Grid.ofRows
private theorem box12898_9_gram35_right_eq : splitChild? row12898Orientation.signs box12898_9_gram35_run0 0 0 7 8 (140657185360935) true = box12898_9_gram35_right := by decide +kernel

private def box12898_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram35_left.bind (run row12898Orientation.signs 4 0xb18393b8b3878173))).map Grid.toRows)
private def box12898_9_gram36_run0 : Option (Grid 12) := box12898_9_gram36_run0Rows.map Grid.ofRows
private theorem box12898_9_gram36_run0_eq : (box12898_9_gram35_left.bind (run row12898Orientation.signs 4 0xb18393b8b3878173)) = box12898_9_gram36_run0 := by decide +kernel

private theorem box12898_9_gram36_run : box12898_9_gram35_left.bind (run row12898Orientation.signs 4 0xb18393b8b3878173) = box12898_9_gram36_run0 :=
  box12898_9_gram36_run0_eq

private def box12898_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram36_run0 0 0 6 7 (57848313489274) false).map Grid.toRows)
private def box12898_9_gram36_left : Option (Grid 12) := box12898_9_gram36_leftRows.map Grid.ofRows
private theorem box12898_9_gram36_left_eq : splitChild? row12898Orientation.signs box12898_9_gram36_run0 0 0 6 7 (57848313489274) false = box12898_9_gram36_left := by decide +kernel

private def box12898_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram36_run0 0 0 6 7 (57848313489274) true).map Grid.toRows)
private def box12898_9_gram36_right : Option (Grid 12) := box12898_9_gram36_rightRows.map Grid.ofRows
private theorem box12898_9_gram36_right_eq : splitChild? row12898Orientation.signs box12898_9_gram36_run0 0 0 6 7 (57848313489274) true = box12898_9_gram36_right := by decide +kernel

private def box12898_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram36_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_9_gram37_run0 : Option (Grid 12) := box12898_9_gram37_run0Rows.map Grid.ofRows
private theorem box12898_9_gram37_run0_eq : (box12898_9_gram36_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_9_gram37_run0 := by decide +kernel

private theorem box12898_9_gram37_run : box12898_9_gram36_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_9_gram37_run0 :=
  box12898_9_gram37_run0_eq

private def box12898_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram37_run0 0 0 7 8 (129695498274092) false).map Grid.toRows)
private def box12898_9_gram37_left : Option (Grid 12) := box12898_9_gram37_leftRows.map Grid.ofRows
private theorem box12898_9_gram37_left_eq : splitChild? row12898Orientation.signs box12898_9_gram37_run0 0 0 7 8 (129695498274092) false = box12898_9_gram37_left := by decide +kernel

private def box12898_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram37_run0 0 0 7 8 (129695498274092) true).map Grid.toRows)
private def box12898_9_gram37_right : Option (Grid 12) := box12898_9_gram37_rightRows.map Grid.ofRows
private theorem box12898_9_gram37_right_eq : splitChild? row12898Orientation.signs box12898_9_gram37_run0 0 0 7 8 (129695498274092) true = box12898_9_gram37_right := by decide +kernel

private def box12898_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram37_left.bind (run row12898Orientation.signs 21 0xb263b2535362321053b963b893b753b765972197b68797a6a976b673726375b972b9b387638797869783))).map Grid.toRows)
private def box12898_9_gram38_run0 : Option (Grid 12) := box12898_9_gram38_run0Rows.map Grid.ofRows
private theorem box12898_9_gram38_run0_eq : (box12898_9_gram37_left.bind (run row12898Orientation.signs 21 0xb263b2535362321053b963b893b753b765972197b68797a6a976b673726375b972b9b387638797869783)) = box12898_9_gram38_run0 := by decide +kernel

private theorem box12898_9_gram38_run : box12898_9_gram37_left.bind (run row12898Orientation.signs 21 0xb263b2535362321053b963b893b753b765972197b68797a6a976b673726375b972b9b387638797869783) = box12898_9_gram38_run0 :=
  box12898_9_gram38_run0_eq

def box12898_9_gram38 : Tree 12 := .close 21 0xb263b2535362321053b963b893b753b765972197b68797a6a976b673726375b972b9b387638797869783
private theorem box12898_9_gram38_checked : box12898_9_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram38_run (by decide +kernel)

private def box12898_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram37_right.bind (run row12898Orientation.signs 19 0x97212130321072b921979276726321303210219772633210219772b99786978393b7b3879786))).map Grid.toRows)
private def box12898_9_gram39_run0 : Option (Grid 12) := box12898_9_gram39_run0Rows.map Grid.ofRows
private theorem box12898_9_gram39_run0_eq : (box12898_9_gram37_right.bind (run row12898Orientation.signs 19 0x97212130321072b921979276726321303210219772633210219772b99786978393b7b3879786)) = box12898_9_gram39_run0 := by decide +kernel

private theorem box12898_9_gram39_run : box12898_9_gram37_right.bind (run row12898Orientation.signs 19 0x97212130321072b921979276726321303210219772633210219772b99786978393b7b3879786) = box12898_9_gram39_run0 :=
  box12898_9_gram39_run0_eq

def box12898_9_gram39 : Tree 12 := .close 19 0x97212130321072b921979276726321303210219772633210219772b99786978393b7b3879786
private theorem box12898_9_gram39_checked : box12898_9_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram39_run (by decide +kernel)

def box12898_9_gram37 : Tree 12 := .split 1 0x7263 7 8 (129695498274092) box12898_9_gram38 box12898_9_gram39
private theorem box12898_9_gram37_checked : box12898_9_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram37_run box12898_9_gram37_left_eq box12898_9_gram37_right_eq box12898_9_gram38_checked box12898_9_gram39_checked

private def box12898_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram36_right.bind (run row12898Orientation.signs 10 0x61a7619891b2b18793b681a3b6879786a3766173))).map Grid.toRows)
private def box12898_9_gram40_run0 : Option (Grid 12) := box12898_9_gram40_run0Rows.map Grid.ofRows
private theorem box12898_9_gram40_run0_eq : (box12898_9_gram36_right.bind (run row12898Orientation.signs 10 0x61a7619891b2b18793b681a3b6879786a3766173)) = box12898_9_gram40_run0 := by decide +kernel

private theorem box12898_9_gram40_run : box12898_9_gram36_right.bind (run row12898Orientation.signs 10 0x61a7619891b2b18793b681a3b6879786a3766173) = box12898_9_gram40_run0 :=
  box12898_9_gram40_run0_eq

private def box12898_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram40_run0 0 0 7 8 (129695498274092) false).map Grid.toRows)
private def box12898_9_gram40_left : Option (Grid 12) := box12898_9_gram40_leftRows.map Grid.ofRows
private theorem box12898_9_gram40_left_eq : splitChild? row12898Orientation.signs box12898_9_gram40_run0 0 0 7 8 (129695498274092) false = box12898_9_gram40_left := by decide +kernel

private def box12898_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram40_run0 0 0 7 8 (129695498274092) true).map Grid.toRows)
private def box12898_9_gram40_right : Option (Grid 12) := box12898_9_gram40_rightRows.map Grid.ofRows
private theorem box12898_9_gram40_right_eq : splitChild? row12898Orientation.signs box12898_9_gram40_run0 0 0 7 8 (129695498274092) true = box12898_9_gram40_right := by decide +kernel

private def box12898_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram40_left.bind (run row12898Orientation.signs 32 0x63216130213032106398938797a69376217672636032a97160312130321072b961a7219797a6a9837183a94272b993b797869376a276917681a3978372b9a3769376978393b7b3876387))).map Grid.toRows)
private def box12898_9_gram41_run0 : Option (Grid 12) := box12898_9_gram41_run0Rows.map Grid.ofRows
private theorem box12898_9_gram41_run0_eq : (box12898_9_gram40_left.bind (run row12898Orientation.signs 32 0x63216130213032106398938797a69376217672636032a97160312130321072b961a7219797a6a9837183a94272b993b797869376a276917681a3978372b9a3769376978393b7b3876387)) = box12898_9_gram41_run0 := by decide +kernel

private def box12898_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram41_run0.bind (run row12898Orientation.signs 5 0x63216130213032106398))).map Grid.toRows)
private def box12898_9_gram41_run32 : Option (Grid 12) := box12898_9_gram41_run32Rows.map Grid.ofRows
private theorem box12898_9_gram41_run32_eq : (box12898_9_gram41_run0.bind (run row12898Orientation.signs 5 0x63216130213032106398)) = box12898_9_gram41_run32 := by decide +kernel

private theorem box12898_9_gram41_run : box12898_9_gram40_left.bind (run row12898Orientation.signs 37 0x63216130213032106398938797a69376217672636032a97160312130321072b961a7219797a6a9837183a94272b993b797869376a276917681a3978372b9a3769376978393b7b3876387) = box12898_9_gram41_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x63216130213032106398938797a69376217672636032a97160312130321072b961a7219797a6a9837183a94272b993b797869376a276917681a3978372b9a3769376978393b7b3876387 box12898_9_gram41_run0_eq (box12898_9_gram41_run32_eq)

def box12898_9_gram41 : Tree 12 := .close 37 0x63216130213032106398938797a69376217672636032a97160312130321072b961a7219797a6a9837183a94272b993b797869376a276917681a3978372b9a3769376978393b7b3876387
private theorem box12898_9_gram41_checked : box12898_9_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram41_run (by decide +kernel)

private def box12898_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram40_right.bind (run row12898Orientation.signs 24 0x72a1a2717261213061203210a2762176726360312130321072b9217672959783617372b963b893b7b687b38797869783))).map Grid.toRows)
private def box12898_9_gram42_run0 : Option (Grid 12) := box12898_9_gram42_run0Rows.map Grid.ofRows
private theorem box12898_9_gram42_run0_eq : (box12898_9_gram40_right.bind (run row12898Orientation.signs 24 0x72a1a2717261213061203210a2762176726360312130321072b9217672959783617372b963b893b7b687b38797869783)) = box12898_9_gram42_run0 := by decide +kernel

private theorem box12898_9_gram42_run : box12898_9_gram40_right.bind (run row12898Orientation.signs 24 0x72a1a2717261213061203210a2762176726360312130321072b9217672959783617372b963b893b7b687b38797869783) = box12898_9_gram42_run0 :=
  box12898_9_gram42_run0_eq

def box12898_9_gram42 : Tree 12 := .close 24 0x72a1a2717261213061203210a2762176726360312130321072b9217672959783617372b963b893b7b687b38797869783
private theorem box12898_9_gram42_checked : box12898_9_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram42_run (by decide +kernel)

def box12898_9_gram40 : Tree 12 := .split 10 0x61a7619891b2b18793b681a3b6879786a3766173 7 8 (129695498274092) box12898_9_gram41 box12898_9_gram42
private theorem box12898_9_gram40_checked : box12898_9_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram40_run box12898_9_gram40_left_eq box12898_9_gram40_right_eq box12898_9_gram41_checked box12898_9_gram42_checked

def box12898_9_gram36 : Tree 12 := .split 4 0xb18393b8b3878173 6 7 (57848313489274) box12898_9_gram37 box12898_9_gram40
private theorem box12898_9_gram36_checked : box12898_9_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram36_run box12898_9_gram36_left_eq box12898_9_gram36_right_eq box12898_9_gram37_checked box12898_9_gram40_checked

private def box12898_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram35_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387))).map Grid.toRows)
private def box12898_9_gram43_run0 : Option (Grid 12) := box12898_9_gram43_run0Rows.map Grid.ofRows
private theorem box12898_9_gram43_run0_eq : (box12898_9_gram35_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387)) = box12898_9_gram43_run0 := by decide +kernel

private theorem box12898_9_gram43_run : box12898_9_gram35_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387) = box12898_9_gram43_run0 :=
  box12898_9_gram43_run0_eq

private def box12898_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram43_run0 0 0 6 7 (57848313489274) false).map Grid.toRows)
private def box12898_9_gram43_left : Option (Grid 12) := box12898_9_gram43_leftRows.map Grid.ofRows
private theorem box12898_9_gram43_left_eq : splitChild? row12898Orientation.signs box12898_9_gram43_run0 0 0 6 7 (57848313489274) false = box12898_9_gram43_left := by decide +kernel

private def box12898_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram43_run0 0 0 6 7 (57848313489274) true).map Grid.toRows)
private def box12898_9_gram43_right : Option (Grid 12) := box12898_9_gram43_rightRows.map Grid.ofRows
private theorem box12898_9_gram43_right_eq : splitChild? row12898Orientation.signs box12898_9_gram43_run0 0 0 6 7 (57848313489274) true = box12898_9_gram43_right := by decide +kernel

private def box12898_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram43_left.bind (run row12898Orientation.signs 15 0x213072b99783326075b993769783937672959783603263b893b7b6879786))).map Grid.toRows)
private def box12898_9_gram44_run0 : Option (Grid 12) := box12898_9_gram44_run0Rows.map Grid.ofRows
private theorem box12898_9_gram44_run0_eq : (box12898_9_gram43_left.bind (run row12898Orientation.signs 15 0x213072b99783326075b993769783937672959783603263b893b7b6879786)) = box12898_9_gram44_run0 := by decide +kernel

private theorem box12898_9_gram44_run : box12898_9_gram43_left.bind (run row12898Orientation.signs 15 0x213072b99783326075b993769783937672959783603263b893b7b6879786) = box12898_9_gram44_run0 :=
  box12898_9_gram44_run0_eq

private def box12898_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram44_run0 0 0 7 8 (151618872447778) false).map Grid.toRows)
private def box12898_9_gram44_left : Option (Grid 12) := box12898_9_gram44_leftRows.map Grid.ofRows
private theorem box12898_9_gram44_left_eq : splitChild? row12898Orientation.signs box12898_9_gram44_run0 0 0 7 8 (151618872447778) false = box12898_9_gram44_left := by decide +kernel

private def box12898_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram44_run0 0 0 7 8 (151618872447778) true).map Grid.toRows)
private def box12898_9_gram44_right : Option (Grid 12) := box12898_9_gram44_rightRows.map Grid.ofRows
private theorem box12898_9_gram44_right_eq : splitChild? row12898Orientation.signs box12898_9_gram44_run0 0 0 7 8 (151618872447778) true = box12898_9_gram44_right := by decide +kernel

private def box12898_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram44_left.bind (run row12898Orientation.signs 19 0xb263b653b25353626532532032102197927672632130321072b953b7b69765972197b3879783))).map Grid.toRows)
private def box12898_9_gram45_run0 : Option (Grid 12) := box12898_9_gram45_run0Rows.map Grid.ofRows
private theorem box12898_9_gram45_run0_eq : (box12898_9_gram44_left.bind (run row12898Orientation.signs 19 0xb263b653b25353626532532032102197927672632130321072b953b7b69765972197b3879783)) = box12898_9_gram45_run0 := by decide +kernel

private theorem box12898_9_gram45_run : box12898_9_gram44_left.bind (run row12898Orientation.signs 19 0xb263b653b25353626532532032102197927672632130321072b953b7b69765972197b3879783) = box12898_9_gram45_run0 :=
  box12898_9_gram45_run0_eq

def box12898_9_gram45 : Tree 12 := .close 19 0xb263b653b25353626532532032102197927672632130321072b953b7b69765972197b3879783
private theorem box12898_9_gram45_checked : box12898_9_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram45_run (by decide +kernel)

private def box12898_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram44_right.bind (run row12898Orientation.signs 17 0x3120219732b69276b2959783b6839183726332102197b987b687b387938763879786))).map Grid.toRows)
private def box12898_9_gram46_run0 : Option (Grid 12) := box12898_9_gram46_run0Rows.map Grid.ofRows
private theorem box12898_9_gram46_run0_eq : (box12898_9_gram44_right.bind (run row12898Orientation.signs 17 0x3120219732b69276b2959783b6839183726332102197b987b687b387938763879786)) = box12898_9_gram46_run0 := by decide +kernel

private theorem box12898_9_gram46_run : box12898_9_gram44_right.bind (run row12898Orientation.signs 17 0x3120219732b69276b2959783b6839183726332102197b987b687b387938763879786) = box12898_9_gram46_run0 :=
  box12898_9_gram46_run0_eq

def box12898_9_gram46 : Tree 12 := .close 17 0x3120219732b69276b2959783b6839183726332102197b987b687b387938763879786
private theorem box12898_9_gram46_checked : box12898_9_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram46_run (by decide +kernel)

def box12898_9_gram44 : Tree 12 := .split 15 0x213072b99783326075b993769783937672959783603263b893b7b6879786 7 8 (151618872447778) box12898_9_gram45 box12898_9_gram46
private theorem box12898_9_gram44_checked : box12898_9_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram44_run box12898_9_gram44_left_eq box12898_9_gram44_right_eq box12898_9_gram45_checked box12898_9_gram46_checked

private def box12898_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram43_right.bind (run row12898Orientation.signs 19 0x76212130321061a761972197726321303210619821977295917581a3978375b993b79786a376))).map Grid.toRows)
private def box12898_9_gram47_run0 : Option (Grid 12) := box12898_9_gram47_run0Rows.map Grid.ofRows
private theorem box12898_9_gram47_run0_eq : (box12898_9_gram43_right.bind (run row12898Orientation.signs 19 0x76212130321061a761972197726321303210619821977295917581a3978375b993b79786a376)) = box12898_9_gram47_run0 := by decide +kernel

private theorem box12898_9_gram47_run : box12898_9_gram43_right.bind (run row12898Orientation.signs 19 0x76212130321061a761972197726321303210619821977295917581a3978375b993b79786a376) = box12898_9_gram47_run0 :=
  box12898_9_gram47_run0_eq

def box12898_9_gram47 : Tree 12 := .close 19 0x76212130321061a761972197726321303210619821977295917581a3978375b993b79786a376
private theorem box12898_9_gram47_checked : box12898_9_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram47_run (by decide +kernel)

def box12898_9_gram43 : Tree 12 := .split 4 0x978393b6b687b387 6 7 (57848313489274) box12898_9_gram44 box12898_9_gram47
private theorem box12898_9_gram43_checked : box12898_9_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram43_run box12898_9_gram43_left_eq box12898_9_gram43_right_eq box12898_9_gram44_checked box12898_9_gram47_checked

def box12898_9_gram35 : Tree 12 := .split 1 0x7263 7 8 (140657185360935) box12898_9_gram36 box12898_9_gram43
private theorem box12898_9_gram35_checked : box12898_9_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram35_run box12898_9_gram35_left_eq box12898_9_gram35_right_eq box12898_9_gram36_checked box12898_9_gram43_checked

def box12898_9_gram25 : Tree 12 := .split 1 0x8173 6 7 (46338011280154) box12898_9_gram26 box12898_9_gram35
private theorem box12898_9_gram25_checked : box12898_9_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram25_run box12898_9_gram25_left_eq box12898_9_gram25_right_eq box12898_9_gram26_checked box12898_9_gram35_checked

private theorem box12898_9_gram48_run : box12898_9_gram24_right.bind (run row12898Orientation.signs 0 0x0) = box12898_9_gram24_right :=
  run_from_zero row12898Orientation.signs 0 box12898_9_gram24_right

private def box12898_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram24_right 0 0 6 7 (46338011280154) false).map Grid.toRows)
private def box12898_9_gram48_left : Option (Grid 12) := box12898_9_gram48_leftRows.map Grid.ofRows
private theorem box12898_9_gram48_left_eq : splitChild? row12898Orientation.signs box12898_9_gram24_right 0 0 6 7 (46338011280154) false = box12898_9_gram48_left := by decide +kernel

private def box12898_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram24_right 0 0 6 7 (46338011280154) true).map Grid.toRows)
private def box12898_9_gram48_right : Option (Grid 12) := box12898_9_gram48_rightRows.map Grid.ofRows
private theorem box12898_9_gram48_right_eq : splitChild? row12898Orientation.signs box12898_9_gram24_right 0 0 6 7 (46338011280154) true = box12898_9_gram48_right := by decide +kernel

private def box12898_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram48_left.bind (run row12898Orientation.signs 3 0x9786a8767263))).map Grid.toRows)
private def box12898_9_gram49_run0 : Option (Grid 12) := box12898_9_gram49_run0Rows.map Grid.ofRows
private theorem box12898_9_gram49_run0_eq : (box12898_9_gram48_left.bind (run row12898Orientation.signs 3 0x9786a8767263)) = box12898_9_gram49_run0 := by decide +kernel

private theorem box12898_9_gram49_run : box12898_9_gram48_left.bind (run row12898Orientation.signs 3 0x9786a8767263) = box12898_9_gram49_run0 :=
  box12898_9_gram49_run0_eq

private def box12898_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram49_run0 0 0 7 8 (184503933708307) false).map Grid.toRows)
private def box12898_9_gram49_left : Option (Grid 12) := box12898_9_gram49_leftRows.map Grid.ofRows
private theorem box12898_9_gram49_left_eq : splitChild? row12898Orientation.signs box12898_9_gram49_run0 0 0 7 8 (184503933708307) false = box12898_9_gram49_left := by decide +kernel

private def box12898_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram49_run0 0 0 7 8 (184503933708307) true).map Grid.toRows)
private def box12898_9_gram49_right : Option (Grid 12) := box12898_9_gram49_rightRows.map Grid.ofRows
private theorem box12898_9_gram49_right_eq : splitChild? row12898Orientation.signs box12898_9_gram49_run0 0 0 7 8 (184503933708307) true = box12898_9_gram49_right := by decide +kernel

private def box12898_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram49_left.bind (run row12898Orientation.signs 23 0x64a86498849664a86498849664a86498849664a86498849664a864988496759272b964988496978393b864a8b387))).map Grid.toRows)
private def box12898_9_gram50_run0 : Option (Grid 12) := box12898_9_gram50_run0Rows.map Grid.ofRows
private theorem box12898_9_gram50_run0_eq : (box12898_9_gram49_left.bind (run row12898Orientation.signs 23 0x64a86498849664a86498849664a86498849664a86498849664a864988496759272b964988496978393b864a8b387)) = box12898_9_gram50_run0 := by decide +kernel

private theorem box12898_9_gram50_run : box12898_9_gram49_left.bind (run row12898Orientation.signs 23 0x64a86498849664a86498849664a86498849664a86498849664a864988496759272b964988496978393b864a8b387) = box12898_9_gram50_run0 :=
  box12898_9_gram50_run0_eq

private def box12898_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram50_run0 0 0 6 7 (34827709071034) false).map Grid.toRows)
private def box12898_9_gram50_left : Option (Grid 12) := box12898_9_gram50_leftRows.map Grid.ofRows
private theorem box12898_9_gram50_left_eq : splitChild? row12898Orientation.signs box12898_9_gram50_run0 0 0 6 7 (34827709071034) false = box12898_9_gram50_left := by decide +kernel

private def box12898_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram50_run0 0 0 6 7 (34827709071034) true).map Grid.toRows)
private def box12898_9_gram50_right : Option (Grid 12) := box12898_9_gram50_rightRows.map Grid.ofRows
private theorem box12898_9_gram50_right_eq : splitChild? row12898Orientation.signs box12898_9_gram50_run0 0 0 6 7 (34827709071034) true = box12898_9_gram50_right := by decide +kernel

private def box12898_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram50_left.bind (run row12898Orientation.signs 23 0x32103276217672632130321072b96197219772a69176a29461949783917242a861a772a6a9869786a8769376a276))).map Grid.toRows)
private def box12898_9_gram51_run0 : Option (Grid 12) := box12898_9_gram51_run0Rows.map Grid.ofRows
private theorem box12898_9_gram51_run0_eq : (box12898_9_gram50_left.bind (run row12898Orientation.signs 23 0x32103276217672632130321072b96197219772a69176a29461949783917242a861a772a6a9869786a8769376a276)) = box12898_9_gram51_run0 := by decide +kernel

private theorem box12898_9_gram51_run : box12898_9_gram50_left.bind (run row12898Orientation.signs 23 0x32103276217672632130321072b96197219772a69176a29461949783917242a861a772a6a9869786a8769376a276) = box12898_9_gram51_run0 :=
  box12898_9_gram51_run0_eq

def box12898_9_gram51 : Tree 12 := .close 23 0x32103276217672632130321072b96197219772a69176a29461949783917242a861a772a6a9869786a8769376a276
private theorem box12898_9_gram51_checked : box12898_9_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram51_run (by decide +kernel)

private def box12898_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram50_right.bind (run row12898Orientation.signs 26 0x726372612130321072b961a86197219772a69175a2946194978375b964a893a842a8649893b751978496a9869786a876a376a276))).map Grid.toRows)
private def box12898_9_gram52_run0 : Option (Grid 12) := box12898_9_gram52_run0Rows.map Grid.ofRows
private theorem box12898_9_gram52_run0_eq : (box12898_9_gram50_right.bind (run row12898Orientation.signs 26 0x726372612130321072b961a86197219772a69175a2946194978375b964a893a842a8649893b751978496a9869786a876a376a276)) = box12898_9_gram52_run0 := by decide +kernel

private theorem box12898_9_gram52_run : box12898_9_gram50_right.bind (run row12898Orientation.signs 26 0x726372612130321072b961a86197219772a69175a2946194978375b964a893a842a8649893b751978496a9869786a876a376a276) = box12898_9_gram52_run0 :=
  box12898_9_gram52_run0_eq

def box12898_9_gram52 : Tree 12 := .close 26 0x726372612130321072b961a86197219772a69175a2946194978375b964a893a842a8649893b751978496a9869786a876a376a276
private theorem box12898_9_gram52_checked : box12898_9_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram52_run (by decide +kernel)

def box12898_9_gram50 : Tree 12 := .split 23 0x64a86498849664a86498849664a86498849664a86498849664a864988496759272b964988496978393b864a8b387 6 7 (34827709071034) box12898_9_gram51 box12898_9_gram52
private theorem box12898_9_gram50_checked : box12898_9_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram50_run box12898_9_gram50_left_eq box12898_9_gram50_right_eq box12898_9_gram51_checked box12898_9_gram52_checked

private def box12898_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram49_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_9_gram53_run0 : Option (Grid 12) := box12898_9_gram53_run0Rows.map Grid.ofRows
private theorem box12898_9_gram53_run0_eq : (box12898_9_gram49_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_9_gram53_run0 := by decide +kernel

private theorem box12898_9_gram53_run : box12898_9_gram49_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_9_gram53_run0 :=
  box12898_9_gram53_run0_eq

def box12898_9_gram53 : Tree 12 := .close 1 0x8076
private theorem box12898_9_gram53_checked : box12898_9_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram53_run (by decide +kernel)

def box12898_9_gram49 : Tree 12 := .split 3 0x9786a8767263 7 8 (184503933708307) box12898_9_gram50 box12898_9_gram53
private theorem box12898_9_gram49_checked : box12898_9_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram49_run box12898_9_gram49_left_eq box12898_9_gram49_right_eq box12898_9_gram50_checked box12898_9_gram53_checked

private def box12898_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram48_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_9_gram54_run0 : Option (Grid 12) := box12898_9_gram54_run0Rows.map Grid.ofRows
private theorem box12898_9_gram54_run0_eq : (box12898_9_gram48_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_9_gram54_run0 := by decide +kernel

private theorem box12898_9_gram54_run : box12898_9_gram48_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_9_gram54_run0 :=
  box12898_9_gram54_run0_eq

def box12898_9_gram54 : Tree 12 := .close 1 0x8076
private theorem box12898_9_gram54_checked : box12898_9_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram54_run (by decide +kernel)

def box12898_9_gram48 : Tree 12 := .split 0 0x0 6 7 (46338011280154) box12898_9_gram49 box12898_9_gram54
private theorem box12898_9_gram48_checked : box12898_9_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram48_run box12898_9_gram48_left_eq box12898_9_gram48_right_eq box12898_9_gram49_checked box12898_9_gram54_checked

def box12898_9_gram24 : Tree 12 := .split 0 0x0 7 8 (162580559534621) box12898_9_gram25 box12898_9_gram48
private theorem box12898_9_gram24_checked : box12898_9_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram24_run box12898_9_gram24_left_eq box12898_9_gram24_right_eq box12898_9_gram25_checked box12898_9_gram48_checked

private def box12898_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram23_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_9_gram55_run0 : Option (Grid 12) := box12898_9_gram55_run0Rows.map Grid.ofRows
private theorem box12898_9_gram55_run0_eq : (box12898_9_gram23_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_9_gram55_run0 := by decide +kernel

private theorem box12898_9_gram55_run : box12898_9_gram23_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_9_gram55_run0 :=
  box12898_9_gram55_run0_eq

private def box12898_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram55_run0 0 0 7 8 (145618422330344) false).map Grid.toRows)
private def box12898_9_gram55_left : Option (Grid 12) := box12898_9_gram55_leftRows.map Grid.ofRows
private theorem box12898_9_gram55_left_eq : splitChild? row12898Orientation.signs box12898_9_gram55_run0 0 0 7 8 (145618422330344) false = box12898_9_gram55_left := by decide +kernel

private def box12898_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram55_run0 0 0 7 8 (145618422330344) true).map Grid.toRows)
private def box12898_9_gram55_right : Option (Grid 12) := box12898_9_gram55_rightRows.map Grid.ofRows
private theorem box12898_9_gram55_right_eq : splitChild? row12898Orientation.signs box12898_9_gram55_run0 0 0 7 8 (145618422330344) true = box12898_9_gram55_right := by decide +kernel

private def box12898_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram55_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_9_gram56_run0 : Option (Grid 12) := box12898_9_gram56_run0Rows.map Grid.ofRows
private theorem box12898_9_gram56_run0_eq : (box12898_9_gram55_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_9_gram56_run0 := by decide +kernel

private theorem box12898_9_gram56_run : box12898_9_gram55_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_9_gram56_run0 :=
  box12898_9_gram56_run0_eq

private def box12898_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram56_run0 0 0 6 7 (92379220116636) false).map Grid.toRows)
private def box12898_9_gram56_left : Option (Grid 12) := box12898_9_gram56_leftRows.map Grid.ofRows
private theorem box12898_9_gram56_left_eq : splitChild? row12898Orientation.signs box12898_9_gram56_run0 0 0 6 7 (92379220116636) false = box12898_9_gram56_left := by decide +kernel

private def box12898_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram56_run0 0 0 6 7 (92379220116636) true).map Grid.toRows)
private def box12898_9_gram56_right : Option (Grid 12) := box12898_9_gram56_rightRows.map Grid.ofRows
private theorem box12898_9_gram56_right_eq : splitChild? row12898Orientation.signs box12898_9_gram56_run0 0 0 6 7 (92379220116636) true = box12898_9_gram56_right := by decide +kernel

private def box12898_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram56_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_9_gram57_run0 : Option (Grid 12) := box12898_9_gram57_run0Rows.map Grid.ofRows
private theorem box12898_9_gram57_run0_eq : (box12898_9_gram56_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_9_gram57_run0 := by decide +kernel

private theorem box12898_9_gram57_run : box12898_9_gram56_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_9_gram57_run0 :=
  box12898_9_gram57_run0_eq

private def box12898_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram57_run0 0 0 7 8 (132176116758796) false).map Grid.toRows)
private def box12898_9_gram57_left : Option (Grid 12) := box12898_9_gram57_leftRows.map Grid.ofRows
private theorem box12898_9_gram57_left_eq : splitChild? row12898Orientation.signs box12898_9_gram57_run0 0 0 7 8 (132176116758796) false = box12898_9_gram57_left := by decide +kernel

private def box12898_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram57_run0 0 0 7 8 (132176116758796) true).map Grid.toRows)
private def box12898_9_gram57_right : Option (Grid 12) := box12898_9_gram57_rightRows.map Grid.ofRows
private theorem box12898_9_gram57_right_eq : splitChild? row12898Orientation.signs box12898_9_gram57_run0 0 0 7 8 (132176116758796) true = box12898_9_gram57_right := by decide +kernel

private def box12898_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram57_left.bind (run row12898Orientation.signs 5 0x619891b2b183b3878173))).map Grid.toRows)
private def box12898_9_gram58_run0 : Option (Grid 12) := box12898_9_gram58_run0Rows.map Grid.ofRows
private theorem box12898_9_gram58_run0_eq : (box12898_9_gram57_left.bind (run row12898Orientation.signs 5 0x619891b2b183b3878173)) = box12898_9_gram58_run0 := by decide +kernel

private theorem box12898_9_gram58_run : box12898_9_gram57_left.bind (run row12898Orientation.signs 5 0x619891b2b183b3878173) = box12898_9_gram58_run0 :=
  box12898_9_gram58_run0_eq

private def box12898_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram58_run0 0 0 6 7 (80868917907515) false).map Grid.toRows)
private def box12898_9_gram58_left : Option (Grid 12) := box12898_9_gram58_leftRows.map Grid.ofRows
private theorem box12898_9_gram58_left_eq : splitChild? row12898Orientation.signs box12898_9_gram58_run0 0 0 6 7 (80868917907515) false = box12898_9_gram58_left := by decide +kernel

private def box12898_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_9_gram58_run0 0 0 6 7 (80868917907515) true).map Grid.toRows)
private def box12898_9_gram58_right : Option (Grid 12) := box12898_9_gram58_rightRows.map Grid.ofRows
private theorem box12898_9_gram58_right_eq : splitChild? row12898Orientation.signs box12898_9_gram58_run0 0 0 6 7 (80868917907515) true = box12898_9_gram58_right := by decide +kernel

private def box12898_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram58_left.bind (run row12898Orientation.signs 8 0x3120217672633210217672b961a79786))).map Grid.toRows)
private def box12898_9_gram59_run0 : Option (Grid 12) := box12898_9_gram59_run0Rows.map Grid.ofRows
private theorem box12898_9_gram59_run0_eq : (box12898_9_gram58_left.bind (run row12898Orientation.signs 8 0x3120217672633210217672b961a79786)) = box12898_9_gram59_run0 := by decide +kernel

private theorem box12898_9_gram59_run : box12898_9_gram58_left.bind (run row12898Orientation.signs 8 0x3120217672633210217672b961a79786) = box12898_9_gram59_run0 :=
  box12898_9_gram59_run0_eq

def box12898_9_gram59 : Tree 12 := .close 8 0x3120217672633210217672b961a79786
private theorem box12898_9_gram59_checked : box12898_9_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box12898_9_gram59_run (by decide +kernel)

private def box12898_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram58_right.bind (run row12898Orientation.signs 11 0x216021306120321021767295603172b961a761879786))).map Grid.toRows)
private def box12898_9_gram60_run0 : Option (Grid 12) := box12898_9_gram60_run0Rows.map Grid.ofRows
private theorem box12898_9_gram60_run0_eq : (box12898_9_gram58_right.bind (run row12898Orientation.signs 11 0x216021306120321021767295603172b961a761879786)) = box12898_9_gram60_run0 := by decide +kernel

private theorem box12898_9_gram60_run : box12898_9_gram58_right.bind (run row12898Orientation.signs 11 0x216021306120321021767295603172b961a761879786) = box12898_9_gram60_run0 :=
  box12898_9_gram60_run0_eq

def box12898_9_gram60 : Tree 12 := .close 11 0x216021306120321021767295603172b961a761879786
private theorem box12898_9_gram60_checked : box12898_9_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram60_run (by decide +kernel)

def box12898_9_gram58 : Tree 12 := .split 5 0x619891b2b183b3878173 6 7 (80868917907515) box12898_9_gram59 box12898_9_gram60
private theorem box12898_9_gram58_checked : box12898_9_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram58_run box12898_9_gram58_left_eq box12898_9_gram58_right_eq box12898_9_gram59_checked box12898_9_gram60_checked

private def box12898_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram57_right.bind (run row12898Orientation.signs 17 0x76212130321061a721977263213032106198219772959175978375b993b7b3879786))).map Grid.toRows)
private def box12898_9_gram61_run0 : Option (Grid 12) := box12898_9_gram61_run0Rows.map Grid.ofRows
private theorem box12898_9_gram61_run0_eq : (box12898_9_gram57_right.bind (run row12898Orientation.signs 17 0x76212130321061a721977263213032106198219772959175978375b993b7b3879786)) = box12898_9_gram61_run0 := by decide +kernel

private theorem box12898_9_gram61_run : box12898_9_gram57_right.bind (run row12898Orientation.signs 17 0x76212130321061a721977263213032106198219772959175978375b993b7b3879786) = box12898_9_gram61_run0 :=
  box12898_9_gram61_run0_eq

def box12898_9_gram61 : Tree 12 := .close 17 0x76212130321061a721977263213032106198219772959175978375b993b7b3879786
private theorem box12898_9_gram61_checked : box12898_9_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram61_run (by decide +kernel)

def box12898_9_gram57 : Tree 12 := .split 2 0x81a3a376 7 8 (132176116758796) box12898_9_gram58 box12898_9_gram61
private theorem box12898_9_gram57_checked : box12898_9_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram57_run box12898_9_gram57_left_eq box12898_9_gram57_right_eq box12898_9_gram58_checked box12898_9_gram61_checked

private def box12898_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram56_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_9_gram62_run0 : Option (Grid 12) := box12898_9_gram62_run0Rows.map Grid.ofRows
private theorem box12898_9_gram62_run0_eq : (box12898_9_gram56_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_9_gram62_run0 := by decide +kernel

private theorem box12898_9_gram62_run : box12898_9_gram56_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_9_gram62_run0 :=
  box12898_9_gram62_run0_eq

def box12898_9_gram62 : Tree 12 := .close 1 0x8076
private theorem box12898_9_gram62_checked : box12898_9_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram62_run (by decide +kernel)

def box12898_9_gram56 : Tree 12 := .split 1 0x8173 6 7 (92379220116636) box12898_9_gram57 box12898_9_gram62
private theorem box12898_9_gram56_checked : box12898_9_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram56_run box12898_9_gram56_left_eq box12898_9_gram56_right_eq box12898_9_gram57_checked box12898_9_gram62_checked

private def box12898_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram55_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_9_gram63_run0 : Option (Grid 12) := box12898_9_gram63_run0Rows.map Grid.ofRows
private theorem box12898_9_gram63_run0_eq : (box12898_9_gram55_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_9_gram63_run0 := by decide +kernel

private theorem box12898_9_gram63_run : box12898_9_gram55_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_9_gram63_run0 :=
  box12898_9_gram63_run0_eq

def box12898_9_gram63 : Tree 12 := .close 1 0x8076
private theorem box12898_9_gram63_checked : box12898_9_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram63_run (by decide +kernel)

def box12898_9_gram55 : Tree 12 := .split 2 0x61737263 7 8 (145618422330344) box12898_9_gram56 box12898_9_gram63
private theorem box12898_9_gram55_checked : box12898_9_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram55_run box12898_9_gram55_left_eq box12898_9_gram55_right_eq box12898_9_gram56_checked box12898_9_gram63_checked

def box12898_9_gram23 : Tree 12 := .split 0 0x0 6 7 (69358615698395) box12898_9_gram24 box12898_9_gram55
private theorem box12898_9_gram23_checked : box12898_9_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_9_gram23_run box12898_9_gram23_left_eq box12898_9_gram23_right_eq box12898_9_gram24_checked box12898_9_gram55_checked

def box12898_9_gram1 : Tree 12 := .split 0 0x0 7 8 (118733811187249) box12898_9_gram2 box12898_9_gram23
private theorem box12898_9_gram1_checked : box12898_9_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_9_gram1_run box12898_9_gram1_left_eq box12898_9_gram1_right_eq box12898_9_gram2_checked box12898_9_gram23_checked

private def box12898_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_9_gram0_right.bind (run row12898Orientation.signs 3 0x63a7a38663a7))).map Grid.toRows)
private def box12898_9_gram64_run0 : Option (Grid 12) := box12898_9_gram64_run0Rows.map Grid.ofRows
private theorem box12898_9_gram64_run0_eq : (box12898_9_gram0_right.bind (run row12898Orientation.signs 3 0x63a7a38663a7)) = box12898_9_gram64_run0 := by decide +kernel

private theorem box12898_9_gram64_run : box12898_9_gram0_right.bind (run row12898Orientation.signs 3 0x63a7a38663a7) = box12898_9_gram64_run0 :=
  box12898_9_gram64_run0_eq

def box12898_9_gram64 : Tree 12 := .close 3 0x63a7a38663a7
private theorem box12898_9_gram64_checked : box12898_9_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_9_gram64_run (by decide +kernel)

def box12898_9_gram0 : Tree 12 := .split 6 0x2130326060323260a942b295 6 7 (115399824534877) box12898_9_gram1 box12898_9_gram64
private theorem box12898_9_gram0_checked : box12898_9_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_9_start = true :=
  Tree.checkToFrom_split_eq box12898_9_gram0_run box12898_9_gram0_left_eq box12898_9_gram0_right_eq box12898_9_gram1_checked box12898_9_gram64_checked

def box12898_9 : CoherenceTree 12 := .box box12898_9_gram0

theorem box12898_9_checked : box12898_9.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12898_9_gram0)
    box12898_9_start_eq box12898_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
