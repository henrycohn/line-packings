module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12107_9_start : Option (Grid 12) := box12107_9_startRows.map Grid.ofRows
private theorem box12107_9_start_eq : (some (angleStart row12107Pattern row12107Cuts (207112806300908, 207482242207841))) = box12107_9_start := by decide +kernel

private def box12107_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_start.bind (run row12107Orientation.signs 24 0x21303210b3a792b6b29621303210a3b7b3a792b6b296a3b7b3a792b6b29621303210a3b792b6b296439161949174b083))).map Grid.toRows)
private def box12107_9_gram0_run0 : Option (Grid 12) := box12107_9_gram0_run0Rows.map Grid.ofRows
private theorem box12107_9_gram0_run0_eq : (box12107_9_start.bind (run row12107Orientation.signs 24 0x21303210b3a792b6b29621303210a3b7b3a792b6b296a3b7b3a792b6b29621303210a3b792b6b296439161949174b083)) = box12107_9_gram0_run0 := by decide +kernel

private theorem box12107_9_gram0_run : box12107_9_start.bind (run row12107Orientation.signs 24 0x21303210b3a792b6b29621303210a3b7b3a792b6b296a3b7b3a792b6b29621303210a3b792b6b296439161949174b083) = box12107_9_gram0_run0 :=
  box12107_9_gram0_run0_eq

private def box12107_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram0_run0 0 0 4 8 (117870043746146) false).map Grid.toRows)
private def box12107_9_gram0_left : Option (Grid 12) := box12107_9_gram0_leftRows.map Grid.ofRows
private theorem box12107_9_gram0_left_eq : splitChild? row12107Orientation.signs box12107_9_gram0_run0 0 0 4 8 (117870043746146) false = box12107_9_gram0_left := by decide +kernel

private def box12107_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram0_run0 0 0 4 8 (117870043746146) true).map Grid.toRows)
private def box12107_9_gram0_right : Option (Grid 12) := box12107_9_gram0_rightRows.map Grid.ofRows
private theorem box12107_9_gram0_right_eq : splitChild? row12107Orientation.signs box12107_9_gram0_run0 0 0 4 8 (117870043746146) true = box12107_9_gram0_right := by decide +kernel

private def box12107_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram0_left.bind (run row12107Orientation.signs 6 0x7230b4988491708140818194))).map Grid.toRows)
private def box12107_9_gram1_run0 : Option (Grid 12) := box12107_9_gram1_run0Rows.map Grid.ofRows
private theorem box12107_9_gram1_run0_eq : (box12107_9_gram0_left.bind (run row12107Orientation.signs 6 0x7230b4988491708140818194)) = box12107_9_gram1_run0 := by decide +kernel

private theorem box12107_9_gram1_run : box12107_9_gram0_left.bind (run row12107Orientation.signs 6 0x7230b4988491708140818194) = box12107_9_gram1_run0 :=
  box12107_9_gram1_run0_eq

private def box12107_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram1_run0 0 0 4 11 (-129113684336157) false).map Grid.toRows)
private def box12107_9_gram1_left : Option (Grid 12) := box12107_9_gram1_leftRows.map Grid.ofRows
private theorem box12107_9_gram1_left_eq : splitChild? row12107Orientation.signs box12107_9_gram1_run0 0 0 4 11 (-129113684336157) false = box12107_9_gram1_left := by decide +kernel

private def box12107_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram1_run0 0 0 4 11 (-129113684336157) true).map Grid.toRows)
private def box12107_9_gram1_right : Option (Grid 12) := box12107_9_gram1_rightRows.map Grid.ofRows
private theorem box12107_9_gram1_right_eq : splitChild? row12107Orientation.signs box12107_9_gram1_run0 0 0 4 11 (-129113684336157) true = box12107_9_gram1_right := by decide +kernel

private def box12107_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram1_left.bind (run row12107Orientation.signs 7 0x51989580408190418194917474ba))).map Grid.toRows)
private def box12107_9_gram2_run0 : Option (Grid 12) := box12107_9_gram2_run0Rows.map Grid.ofRows
private theorem box12107_9_gram2_run0_eq : (box12107_9_gram1_left.bind (run row12107Orientation.signs 7 0x51989580408190418194917474ba)) = box12107_9_gram2_run0 := by decide +kernel

private theorem box12107_9_gram2_run : box12107_9_gram1_left.bind (run row12107Orientation.signs 7 0x51989580408190418194917474ba) = box12107_9_gram2_run0 :=
  box12107_9_gram2_run0_eq

private def box12107_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram2_run0 0 0 4 8 (75136600153898) false).map Grid.toRows)
private def box12107_9_gram2_left : Option (Grid 12) := box12107_9_gram2_leftRows.map Grid.ofRows
private theorem box12107_9_gram2_left_eq : splitChild? row12107Orientation.signs box12107_9_gram2_run0 0 0 4 8 (75136600153898) false = box12107_9_gram2_left := by decide +kernel

private def box12107_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram2_run0 0 0 4 8 (75136600153898) true).map Grid.toRows)
private def box12107_9_gram2_right : Option (Grid 12) := box12107_9_gram2_rightRows.map Grid.ofRows
private theorem box12107_9_gram2_right_eq : splitChild? row12107Orientation.signs box12107_9_gram2_run0 0 0 4 8 (75136600153898) true = box12107_9_gram2_right := by decide +kernel

private def box12107_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram2_left.bind (run row12107Orientation.signs 23 0x972172b0b23072302130321021b870949784b1849184b084908482b18491408180418731b19481947194b1849184))).map Grid.toRows)
private def box12107_9_gram3_run0 : Option (Grid 12) := box12107_9_gram3_run0Rows.map Grid.ofRows
private theorem box12107_9_gram3_run0_eq : (box12107_9_gram2_left.bind (run row12107Orientation.signs 23 0x972172b0b23072302130321021b870949784b1849184b084908482b18491408180418731b19481947194b1849184)) = box12107_9_gram3_run0 := by decide +kernel

private theorem box12107_9_gram3_run : box12107_9_gram2_left.bind (run row12107Orientation.signs 23 0x972172b0b23072302130321021b870949784b1849184b084908482b18491408180418731b19481947194b1849184) = box12107_9_gram3_run0 :=
  box12107_9_gram3_run0_eq

def box12107_9_gram3 : Tree 12 := .close 23 0x972172b0b23072302130321021b870949784b1849184b084908482b18491408180418731b19481947194b1849184
private theorem box12107_9_gram3_checked : box12107_9_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_9_gram3_run (by decide +kernel)

private def box12107_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram2_right.bind (run row12107Orientation.signs 1 0x6084))).map Grid.toRows)
private def box12107_9_gram4_run0 : Option (Grid 12) := box12107_9_gram4_run0Rows.map Grid.ofRows
private theorem box12107_9_gram4_run0_eq : (box12107_9_gram2_right.bind (run row12107Orientation.signs 1 0x6084)) = box12107_9_gram4_run0 := by decide +kernel

private theorem box12107_9_gram4_run : box12107_9_gram2_right.bind (run row12107Orientation.signs 1 0x6084) = box12107_9_gram4_run0 :=
  box12107_9_gram4_run0_eq

private def box12107_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram4_run0 0 0 4 11 (-168297963271999) false).map Grid.toRows)
private def box12107_9_gram4_left : Option (Grid 12) := box12107_9_gram4_leftRows.map Grid.ofRows
private theorem box12107_9_gram4_left_eq : splitChild? row12107Orientation.signs box12107_9_gram4_run0 0 0 4 11 (-168297963271999) false = box12107_9_gram4_left := by decide +kernel

private def box12107_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram4_run0 0 0 4 11 (-168297963271999) true).map Grid.toRows)
private def box12107_9_gram4_right : Option (Grid 12) := box12107_9_gram4_rightRows.map Grid.ofRows
private theorem box12107_9_gram4_right_eq : splitChild? row12107Orientation.signs box12107_9_gram4_run0 0 0 4 11 (-168297963271999) true = box12107_9_gram4_right := by decide +kernel

private def box12107_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram4_left.bind (run row12107Orientation.signs 7 0x408181949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_9_gram5_run0 : Option (Grid 12) := box12107_9_gram5_run0Rows.map Grid.ofRows
private theorem box12107_9_gram5_run0_eq : (box12107_9_gram4_left.bind (run row12107Orientation.signs 7 0x408181949174a96474ba64b9a9b4)) = box12107_9_gram5_run0 := by decide +kernel

private theorem box12107_9_gram5_run : box12107_9_gram4_left.bind (run row12107Orientation.signs 7 0x408181949174a96474ba64b9a9b4) = box12107_9_gram5_run0 :=
  box12107_9_gram5_run0_eq

private def box12107_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram5_run0 0 0 4 8 (96503321950022) false).map Grid.toRows)
private def box12107_9_gram5_left : Option (Grid 12) := box12107_9_gram5_leftRows.map Grid.ofRows
private theorem box12107_9_gram5_left_eq : splitChild? row12107Orientation.signs box12107_9_gram5_run0 0 0 4 8 (96503321950022) false = box12107_9_gram5_left := by decide +kernel

private def box12107_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram5_run0 0 0 4 8 (96503321950022) true).map Grid.toRows)
private def box12107_9_gram5_right : Option (Grid 12) := box12107_9_gram5_rightRows.map Grid.ofRows
private theorem box12107_9_gram5_right_eq : splitChild? row12107Orientation.signs box12107_9_gram5_run0 0 0 4 8 (96503321950022) true = box12107_9_gram5_right := by decide +kernel

private def box12107_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram5_left.bind (run row12107Orientation.signs 30 0xb320b3a7b096b08490846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408180414310869481944081))).map Grid.toRows)
private def box12107_9_gram6_run0 : Option (Grid 12) := box12107_9_gram6_run0Rows.map Grid.ofRows
private theorem box12107_9_gram6_run0_eq : (box12107_9_gram5_left.bind (run row12107Orientation.signs 30 0xb320b3a7b096b08490846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408180414310869481944081)) = box12107_9_gram6_run0 := by decide +kernel

private theorem box12107_9_gram6_run : box12107_9_gram5_left.bind (run row12107Orientation.signs 30 0xb320b3a7b096b08490846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408180414310869481944081) = box12107_9_gram6_run0 :=
  box12107_9_gram6_run0_eq

def box12107_9_gram6 : Tree 12 := .close 30 0xb320b3a7b096b08490846084a3646032a3919041804140313260864063406310431061b9a1b793846384b18460844381408180414310869481944081
private theorem box12107_9_gram6_checked : box12107_9_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12107_9_gram6_run (by decide +kernel)

private def box12107_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram5_right.bind (run row12107Orientation.signs 2 0x61208694))).map Grid.toRows)
private def box12107_9_gram7_run0 : Option (Grid 12) := box12107_9_gram7_run0Rows.map Grid.ofRows
private theorem box12107_9_gram7_run0_eq : (box12107_9_gram5_right.bind (run row12107Orientation.signs 2 0x61208694)) = box12107_9_gram7_run0 := by decide +kernel

private theorem box12107_9_gram7_run : box12107_9_gram5_right.bind (run row12107Orientation.signs 2 0x61208694) = box12107_9_gram7_run0 :=
  box12107_9_gram7_run0_eq

private def box12107_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram7_run0 0 0 4 11 (-187890102739920) false).map Grid.toRows)
private def box12107_9_gram7_left : Option (Grid 12) := box12107_9_gram7_leftRows.map Grid.ofRows
private theorem box12107_9_gram7_left_eq : splitChild? row12107Orientation.signs box12107_9_gram7_run0 0 0 4 11 (-187890102739920) false = box12107_9_gram7_left := by decide +kernel

private def box12107_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram7_run0 0 0 4 11 (-187890102739920) true).map Grid.toRows)
private def box12107_9_gram7_right : Option (Grid 12) := box12107_9_gram7_rightRows.map Grid.ofRows
private theorem box12107_9_gram7_right_eq : splitChild? row12107Orientation.signs box12107_9_gram7_run0 0 0 4 11 (-187890102739920) true = box12107_9_gram7_right := by decide +kernel

private def box12107_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram7_left.bind (run row12107Orientation.signs 19 0x21b992b6b296927121606130631072b6b1a461a4769463846084a174917474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_9_gram8_run0 : Option (Grid 12) := box12107_9_gram8_run0Rows.map Grid.ofRows
private theorem box12107_9_gram8_run0_eq : (box12107_9_gram7_left.bind (run row12107Orientation.signs 19 0x21b992b6b296927121606130631072b6b1a461a4769463846084a174917474ba64b9a197a9b4)) = box12107_9_gram8_run0 := by decide +kernel

private theorem box12107_9_gram8_run : box12107_9_gram7_left.bind (run row12107Orientation.signs 19 0x21b992b6b296927121606130631072b6b1a461a4769463846084a174917474ba64b9a197a9b4) = box12107_9_gram8_run0 :=
  box12107_9_gram8_run0_eq

def box12107_9_gram8 : Tree 12 := .close 19 0x21b992b6b296927121606130631072b6b1a461a4769463846084a174917474ba64b9a197a9b4
private theorem box12107_9_gram8_checked : box12107_9_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_9_gram8_run (by decide +kernel)

private def box12107_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram7_right.bind (run row12107Orientation.signs 20 0x7164615221606130631065b851b876b461a486947694819463846084917474ba64b9a1b7b894b184))).map Grid.toRows)
private def box12107_9_gram9_run0 : Option (Grid 12) := box12107_9_gram9_run0Rows.map Grid.ofRows
private theorem box12107_9_gram9_run0_eq : (box12107_9_gram7_right.bind (run row12107Orientation.signs 20 0x7164615221606130631065b851b876b461a486947694819463846084917474ba64b9a1b7b894b184)) = box12107_9_gram9_run0 := by decide +kernel

private theorem box12107_9_gram9_run : box12107_9_gram7_right.bind (run row12107Orientation.signs 20 0x7164615221606130631065b851b876b461a486947694819463846084917474ba64b9a1b7b894b184) = box12107_9_gram9_run0 :=
  box12107_9_gram9_run0_eq

def box12107_9_gram9 : Tree 12 := .close 20 0x7164615221606130631065b851b876b461a486947694819463846084917474ba64b9a1b7b894b184
private theorem box12107_9_gram9_checked : box12107_9_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram9_run (by decide +kernel)

def box12107_9_gram7 : Tree 12 := .split 2 0x61208694 4 11 (-187890102739920) box12107_9_gram8 box12107_9_gram9
private theorem box12107_9_gram7_checked : box12107_9_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box12107_9_gram7_run box12107_9_gram7_left_eq box12107_9_gram7_right_eq box12107_9_gram8_checked box12107_9_gram9_checked

def box12107_9_gram5 : Tree 12 := .split 7 0x408181949174a96474ba64b9a9b4 4 8 (96503321950022) box12107_9_gram6 box12107_9_gram7
private theorem box12107_9_gram5_checked : box12107_9_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_9_gram5_run box12107_9_gram5_left_eq box12107_9_gram5_right_eq box12107_9_gram6_checked box12107_9_gram7_checked

private def box12107_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram4_right.bind (run row12107Orientation.signs 32 0x972172b02160b23072306120b3a721977285b08461746074706475b182b1a3919381408187418041b180723051b8a1b776b4879476948194b1847084917481746074a964b18074ba64b9a9b4b184b084))).map Grid.toRows)
private def box12107_9_gram10_run0 : Option (Grid 12) := box12107_9_gram10_run0Rows.map Grid.ofRows
private theorem box12107_9_gram10_run0_eq : (box12107_9_gram4_right.bind (run row12107Orientation.signs 32 0x972172b02160b23072306120b3a721977285b08461746074706475b182b1a3919381408187418041b180723051b8a1b776b4879476948194b1847084917481746074a964b18074ba64b9a9b4b184b084)) = box12107_9_gram10_run0 := by decide +kernel

private def box12107_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram10_run0.bind (run row12107Orientation.signs 8 0x972172b02160b23072306120b3a72197))).map Grid.toRows)
private def box12107_9_gram10_run32 : Option (Grid 12) := box12107_9_gram10_run32Rows.map Grid.ofRows
private theorem box12107_9_gram10_run32_eq : (box12107_9_gram10_run0.bind (run row12107Orientation.signs 8 0x972172b02160b23072306120b3a72197)) = box12107_9_gram10_run32 := by decide +kernel

private theorem box12107_9_gram10_run : box12107_9_gram4_right.bind (run row12107Orientation.signs 40 0x972172b02160b23072306120b3a721977285b08461746074706475b182b1a3919381408187418041b180723051b8a1b776b4879476948194b1847084917481746074a964b18074ba64b9a9b4b184b084) = box12107_9_gram10_run32 :=
  run_from_eq row12107Orientation.signs 32 8 0x972172b02160b23072306120b3a721977285b08461746074706475b182b1a3919381408187418041b180723051b8a1b776b4879476948194b1847084917481746074a964b18074ba64b9a9b4b184b084 box12107_9_gram10_run0_eq (box12107_9_gram10_run32_eq)

def box12107_9_gram10 : Tree 12 := .close 40 0x972172b02160b23072306120b3a721977285b08461746074706475b182b1a3919381408187418041b180723051b8a1b776b4879476948194b1847084917481746074a964b18074ba64b9a9b4b184b084
private theorem box12107_9_gram10_checked : box12107_9_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram10_run (by decide +kernel)

def box12107_9_gram4 : Tree 12 := .split 1 0x6084 4 11 (-168297963271999) box12107_9_gram5 box12107_9_gram10
private theorem box12107_9_gram4_checked : box12107_9_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_9_gram4_run box12107_9_gram4_left_eq box12107_9_gram4_right_eq box12107_9_gram5_checked box12107_9_gram10_checked

def box12107_9_gram2 : Tree 12 := .split 7 0x51989580408190418194917474ba 4 8 (75136600153898) box12107_9_gram3 box12107_9_gram4
private theorem box12107_9_gram2_checked : box12107_9_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_9_gram2_run box12107_9_gram2_left_eq box12107_9_gram2_right_eq box12107_9_gram3_checked box12107_9_gram4_checked

private def box12107_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram1_right.bind (run row12107Orientation.signs 25 0xb96292b19271b261b23172b0b180b230b1302130b32061203210219792b6b184b08460846174b230b13084b9619886b4b084))).map Grid.toRows)
private def box12107_9_gram11_run0 : Option (Grid 12) := box12107_9_gram11_run0Rows.map Grid.ofRows
private theorem box12107_9_gram11_run0_eq : (box12107_9_gram1_right.bind (run row12107Orientation.signs 25 0xb96292b19271b261b23172b0b180b230b1302130b32061203210219792b6b184b08460846174b230b13084b9619886b4b084)) = box12107_9_gram11_run0 := by decide +kernel

private theorem box12107_9_gram11_run : box12107_9_gram1_right.bind (run row12107Orientation.signs 25 0xb96292b19271b261b23172b0b180b230b1302130b32061203210219792b6b184b08460846174b230b13084b9619886b4b084) = box12107_9_gram11_run0 :=
  box12107_9_gram11_run0_eq

def box12107_9_gram11 : Tree 12 := .close 25 0xb96292b19271b261b23172b0b180b230b1302130b32061203210219792b6b184b08460846174b230b13084b9619886b4b084
private theorem box12107_9_gram11_checked : box12107_9_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram11_run (by decide +kernel)

def box12107_9_gram1 : Tree 12 := .split 6 0x7230b4988491708140818194 4 11 (-129113684336157) box12107_9_gram2 box12107_9_gram11
private theorem box12107_9_gram1_checked : box12107_9_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_9_gram1_run box12107_9_gram1_left_eq box12107_9_gram1_right_eq box12107_9_gram2_checked box12107_9_gram11_checked

private def box12107_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8))).map Grid.toRows)
private def box12107_9_gram12_run0 : Option (Grid 12) := box12107_9_gram12_run0Rows.map Grid.ofRows
private theorem box12107_9_gram12_run0_eq : (box12107_9_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8)) = box12107_9_gram12_run0 := by decide +kernel

private theorem box12107_9_gram12_run : box12107_9_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8) = box12107_9_gram12_run0 :=
  box12107_9_gram12_run0_eq

private def box12107_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram12_run0 0 0 4 11 (-145362570757089) false).map Grid.toRows)
private def box12107_9_gram12_left : Option (Grid 12) := box12107_9_gram12_leftRows.map Grid.ofRows
private theorem box12107_9_gram12_left_eq : splitChild? row12107Orientation.signs box12107_9_gram12_run0 0 0 4 11 (-145362570757089) false = box12107_9_gram12_left := by decide +kernel

private def box12107_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram12_run0 0 0 4 11 (-145362570757089) true).map Grid.toRows)
private def box12107_9_gram12_right : Option (Grid 12) := box12107_9_gram12_rightRows.map Grid.ofRows
private theorem box12107_9_gram12_right_eq : splitChild? row12107Orientation.signs box12107_9_gram12_run0 0 0 4 11 (-145362570757089) true = box12107_9_gram12_right := by decide +kernel

private def box12107_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram12_left.bind (run row12107Orientation.signs 1 0x64b9))).map Grid.toRows)
private def box12107_9_gram13_run0 : Option (Grid 12) := box12107_9_gram13_run0Rows.map Grid.ofRows
private theorem box12107_9_gram13_run0_eq : (box12107_9_gram12_left.bind (run row12107Orientation.signs 1 0x64b9)) = box12107_9_gram13_run0 := by decide +kernel

private theorem box12107_9_gram13_run : box12107_9_gram12_left.bind (run row12107Orientation.signs 1 0x64b9) = box12107_9_gram13_run0 :=
  box12107_9_gram13_run0_eq

private def box12107_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram13_run0 0 0 4 8 (162676142976993) false).map Grid.toRows)
private def box12107_9_gram13_left : Option (Grid 12) := box12107_9_gram13_leftRows.map Grid.ofRows
private theorem box12107_9_gram13_left_eq : splitChild? row12107Orientation.signs box12107_9_gram13_run0 0 0 4 8 (162676142976993) false = box12107_9_gram13_left := by decide +kernel

private def box12107_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram13_run0 0 0 4 8 (162676142976993) true).map Grid.toRows)
private def box12107_9_gram13_right : Option (Grid 12) := box12107_9_gram13_rightRows.map Grid.ofRows
private theorem box12107_9_gram13_right_eq : splitChild? row12107Orientation.signs box12107_9_gram13_run0 0 0 4 8 (162676142976993) true = box12107_9_gram13_right := by decide +kernel

private def box12107_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram13_left.bind (run row12107Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box12107_9_gram14_run0 : Option (Grid 12) := box12107_9_gram14_run0Rows.map Grid.ofRows
private theorem box12107_9_gram14_run0_eq : (box12107_9_gram13_left.bind (run row12107Orientation.signs 3 0x403143104031)) = box12107_9_gram14_run0 := by decide +kernel

private theorem box12107_9_gram14_run : box12107_9_gram13_left.bind (run row12107Orientation.signs 3 0x403143104031) = box12107_9_gram14_run0 :=
  box12107_9_gram14_run0_eq

private def box12107_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram14_run0 0 0 4 11 (-176422406482465) false).map Grid.toRows)
private def box12107_9_gram14_left : Option (Grid 12) := box12107_9_gram14_leftRows.map Grid.ofRows
private theorem box12107_9_gram14_left_eq : splitChild? row12107Orientation.signs box12107_9_gram14_run0 0 0 4 11 (-176422406482465) false = box12107_9_gram14_left := by decide +kernel

private def box12107_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram14_run0 0 0 4 11 (-176422406482465) true).map Grid.toRows)
private def box12107_9_gram14_right : Option (Grid 12) := box12107_9_gram14_rightRows.map Grid.ofRows
private theorem box12107_9_gram14_right_eq : splitChild? row12107Orientation.signs box12107_9_gram14_run0 0 0 4 11 (-176422406482465) true = box12107_9_gram14_right := by decide +kernel

private def box12107_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram14_left.bind (run row12107Orientation.signs 13 0x4031b1a461a44391a041a19772b69174a96474ba64b976a9a9b4))).map Grid.toRows)
private def box12107_9_gram15_run0 : Option (Grid 12) := box12107_9_gram15_run0Rows.map Grid.ofRows
private theorem box12107_9_gram15_run0_eq : (box12107_9_gram14_left.bind (run row12107Orientation.signs 13 0x4031b1a461a44391a041a19772b69174a96474ba64b976a9a9b4)) = box12107_9_gram15_run0 := by decide +kernel

private theorem box12107_9_gram15_run : box12107_9_gram14_left.bind (run row12107Orientation.signs 13 0x4031b1a461a44391a041a19772b69174a96474ba64b976a9a9b4) = box12107_9_gram15_run0 :=
  box12107_9_gram15_run0_eq

private def box12107_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram15_run0 0 0 4 8 (140273093361569) false).map Grid.toRows)
private def box12107_9_gram15_left : Option (Grid 12) := box12107_9_gram15_leftRows.map Grid.ofRows
private theorem box12107_9_gram15_left_eq : splitChild? row12107Orientation.signs box12107_9_gram15_run0 0 0 4 8 (140273093361569) false = box12107_9_gram15_left := by decide +kernel

private def box12107_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram15_run0 0 0 4 8 (140273093361569) true).map Grid.toRows)
private def box12107_9_gram15_right : Option (Grid 12) := box12107_9_gram15_rightRows.map Grid.ofRows
private theorem box12107_9_gram15_right_eq : splitChild? row12107Orientation.signs box12107_9_gram15_run0 0 0 4 8 (140273093361569) true = box12107_9_gram15_right := by decide +kernel

private def box12107_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram15_left.bind (run row12107Orientation.signs 12 0x612021b992b6b29692712160608440318640612043108694))).map Grid.toRows)
private def box12107_9_gram16_run0 : Option (Grid 12) := box12107_9_gram16_run0Rows.map Grid.ofRows
private theorem box12107_9_gram16_run0_eq : (box12107_9_gram15_left.bind (run row12107Orientation.signs 12 0x612021b992b6b29692712160608440318640612043108694)) = box12107_9_gram16_run0 := by decide +kernel

private theorem box12107_9_gram16_run : box12107_9_gram15_left.bind (run row12107Orientation.signs 12 0x612021b992b6b29692712160608440318640612043108694) = box12107_9_gram16_run0 :=
  box12107_9_gram16_run0_eq

def box12107_9_gram16 : Tree 12 := .close 12 0x612021b992b6b29692712160608440318640612043108694
private theorem box12107_9_gram16_checked : box12107_9_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box12107_9_gram16_run (by decide +kernel)

private def box12107_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram15_right.bind (run row12107Orientation.signs 15 0x60a440314310a0b840316120431060a440314310b084a074a86440314310))).map Grid.toRows)
private def box12107_9_gram17_run0 : Option (Grid 12) := box12107_9_gram17_run0Rows.map Grid.ofRows
private theorem box12107_9_gram17_run0_eq : (box12107_9_gram15_right.bind (run row12107Orientation.signs 15 0x60a440314310a0b840316120431060a440314310b084a074a86440314310)) = box12107_9_gram17_run0 := by decide +kernel

private theorem box12107_9_gram17_run : box12107_9_gram15_right.bind (run row12107Orientation.signs 15 0x60a440314310a0b840316120431060a440314310b084a074a86440314310) = box12107_9_gram17_run0 :=
  box12107_9_gram17_run0_eq

private def box12107_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram17_run0 0 0 4 11 (-191952324345153) false).map Grid.toRows)
private def box12107_9_gram17_left : Option (Grid 12) := box12107_9_gram17_leftRows.map Grid.ofRows
private theorem box12107_9_gram17_left_eq : splitChild? row12107Orientation.signs box12107_9_gram17_run0 0 0 4 11 (-191952324345153) false = box12107_9_gram17_left := by decide +kernel

private def box12107_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram17_run0 0 0 4 11 (-191952324345153) true).map Grid.toRows)
private def box12107_9_gram17_right : Option (Grid 12) := box12107_9_gram17_rightRows.map Grid.ofRows
private theorem box12107_9_gram17_right_eq : splitChild? row12107Orientation.signs box12107_9_gram17_run0 0 0 4 11 (-191952324345153) true = box12107_9_gram17_right := by decide +kernel

private def box12107_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram17_left.bind (run row12107Orientation.signs 16 0x621021b992b6b2869286b1a461a486946084a174864074ba64b986a9a9b486b4))).map Grid.toRows)
private def box12107_9_gram18_run0 : Option (Grid 12) := box12107_9_gram18_run0Rows.map Grid.ofRows
private theorem box12107_9_gram18_run0_eq : (box12107_9_gram17_left.bind (run row12107Orientation.signs 16 0x621021b992b6b2869286b1a461a486946084a174864074ba64b986a9a9b486b4)) = box12107_9_gram18_run0 := by decide +kernel

private theorem box12107_9_gram18_run : box12107_9_gram17_left.bind (run row12107Orientation.signs 16 0x621021b992b6b2869286b1a461a486946084a174864074ba64b986a9a9b486b4) = box12107_9_gram18_run0 :=
  box12107_9_gram18_run0_eq

def box12107_9_gram18 : Tree 12 := .close 16 0x621021b992b6b2869286b1a461a486946084a174864074ba64b986a9a9b486b4
private theorem box12107_9_gram18_checked : box12107_9_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12107_9_gram18_run (by decide +kernel)

private def box12107_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram17_right.bind (run row12107Orientation.signs 24 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b976a9a197a9b497b486b476b4b894))).map Grid.toRows)
private def box12107_9_gram19_run0 : Option (Grid 12) := box12107_9_gram19_run0Rows.map Grid.ofRows
private theorem box12107_9_gram19_run0_eq : (box12107_9_gram17_right.bind (run row12107Orientation.signs 24 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b976a9a197a9b497b486b476b4b894)) = box12107_9_gram19_run0 := by decide +kernel

private theorem box12107_9_gram19_run : box12107_9_gram17_right.bind (run row12107Orientation.signs 24 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b976a9a197a9b497b486b476b4b894) = box12107_9_gram19_run0 :=
  box12107_9_gram19_run0_eq

def box12107_9_gram19 : Tree 12 := .close 24 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b976a9a197a9b497b486b476b4b894
private theorem box12107_9_gram19_checked : box12107_9_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram19_run (by decide +kernel)

def box12107_9_gram17 : Tree 12 := .split 15 0x60a440314310a0b840316120431060a440314310b084a074a86440314310 4 11 (-191952324345153) box12107_9_gram18 box12107_9_gram19
private theorem box12107_9_gram17_checked : box12107_9_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box12107_9_gram17_run box12107_9_gram17_left_eq box12107_9_gram17_right_eq box12107_9_gram18_checked box12107_9_gram19_checked

def box12107_9_gram15 : Tree 12 := .split 13 0x4031b1a461a44391a041a19772b69174a96474ba64b976a9a9b4 4 8 (140273093361569) box12107_9_gram16 box12107_9_gram17
private theorem box12107_9_gram15_checked : box12107_9_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box12107_9_gram15_run box12107_9_gram15_left_eq box12107_9_gram15_right_eq box12107_9_gram16_checked box12107_9_gram17_checked

private def box12107_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram14_right.bind (run row12107Orientation.signs 21 0x6120219792b6b2966174607492714031723091747064439197ba76b4769460849174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_9_gram20_run0 : Option (Grid 12) := box12107_9_gram20_run0Rows.map Grid.ofRows
private theorem box12107_9_gram20_run0_eq : (box12107_9_gram14_right.bind (run row12107Orientation.signs 21 0x6120219792b6b2966174607492714031723091747064439197ba76b4769460849174a96474ba64b9a9b4)) = box12107_9_gram20_run0 := by decide +kernel

private theorem box12107_9_gram20_run : box12107_9_gram14_right.bind (run row12107Orientation.signs 21 0x6120219792b6b2966174607492714031723091747064439197ba76b4769460849174a96474ba64b9a9b4) = box12107_9_gram20_run0 :=
  box12107_9_gram20_run0_eq

def box12107_9_gram20 : Tree 12 := .close 21 0x6120219792b6b2966174607492714031723091747064439197ba76b4769460849174a96474ba64b9a9b4
private theorem box12107_9_gram20_checked : box12107_9_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram20_run (by decide +kernel)

def box12107_9_gram14 : Tree 12 := .split 3 0x403143104031 4 11 (-176422406482465) box12107_9_gram15 box12107_9_gram20
private theorem box12107_9_gram14_checked : box12107_9_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box12107_9_gram14_run box12107_9_gram14_left_eq box12107_9_gram14_right_eq box12107_9_gram15_checked box12107_9_gram20_checked

private def box12107_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram13_right.bind (run row12107Orientation.signs 9 0x725475a8428587baa864421054a886a4a864))).map Grid.toRows)
private def box12107_9_gram21_run0 : Option (Grid 12) := box12107_9_gram21_run0Rows.map Grid.ofRows
private theorem box12107_9_gram21_run0_eq : (box12107_9_gram13_right.bind (run row12107Orientation.signs 9 0x725475a8428587baa864421054a886a4a864)) = box12107_9_gram21_run0 := by decide +kernel

private theorem box12107_9_gram21_run : box12107_9_gram13_right.bind (run row12107Orientation.signs 9 0x725475a8428587baa864421054a886a4a864) = box12107_9_gram21_run0 :=
  box12107_9_gram21_run0_eq

private def box12107_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram21_run0 0 0 4 11 (-176422406482465) false).map Grid.toRows)
private def box12107_9_gram21_left : Option (Grid 12) := box12107_9_gram21_leftRows.map Grid.ofRows
private theorem box12107_9_gram21_left_eq : splitChild? row12107Orientation.signs box12107_9_gram21_run0 0 0 4 11 (-176422406482465) false = box12107_9_gram21_left := by decide +kernel

private def box12107_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_9_gram21_run0 0 0 4 11 (-176422406482465) true).map Grid.toRows)
private def box12107_9_gram21_right : Option (Grid 12) := box12107_9_gram21_rightRows.map Grid.ofRows
private theorem box12107_9_gram21_right_eq : splitChild? row12107Orientation.signs box12107_9_gram21_run0 0 0 4 11 (-176422406482465) true = box12107_9_gram21_right := by decide +kernel

private def box12107_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram21_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_9_gram22_run0 : Option (Grid 12) := box12107_9_gram22_run0Rows.map Grid.ofRows
private theorem box12107_9_gram22_run0_eq : (box12107_9_gram21_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4)) = box12107_9_gram22_run0 := by decide +kernel

private theorem box12107_9_gram22_run : box12107_9_gram21_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4) = box12107_9_gram22_run0 :=
  box12107_9_gram22_run0_eq

def box12107_9_gram22 : Tree 12 := .close 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4
private theorem box12107_9_gram22_checked : box12107_9_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box12107_9_gram22_run (by decide +kernel)

private def box12107_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram21_right.bind (run row12107Orientation.signs 16 0x7641612060a8219772b6a08576b486a461a47694a1949174a07474ba64b9a9b4))).map Grid.toRows)
private def box12107_9_gram23_run0 : Option (Grid 12) := box12107_9_gram23_run0Rows.map Grid.ofRows
private theorem box12107_9_gram23_run0_eq : (box12107_9_gram21_right.bind (run row12107Orientation.signs 16 0x7641612060a8219772b6a08576b486a461a47694a1949174a07474ba64b9a9b4)) = box12107_9_gram23_run0 := by decide +kernel

private theorem box12107_9_gram23_run : box12107_9_gram21_right.bind (run row12107Orientation.signs 16 0x7641612060a8219772b6a08576b486a461a47694a1949174a07474ba64b9a9b4) = box12107_9_gram23_run0 :=
  box12107_9_gram23_run0_eq

def box12107_9_gram23 : Tree 12 := .close 16 0x7641612060a8219772b6a08576b486a461a47694a1949174a07474ba64b9a9b4
private theorem box12107_9_gram23_checked : box12107_9_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram23_run (by decide +kernel)

def box12107_9_gram21 : Tree 12 := .split 9 0x725475a8428587baa864421054a886a4a864 4 11 (-176422406482465) box12107_9_gram22 box12107_9_gram23
private theorem box12107_9_gram21_checked : box12107_9_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box12107_9_gram21_run box12107_9_gram21_left_eq box12107_9_gram21_right_eq box12107_9_gram22_checked box12107_9_gram23_checked

def box12107_9_gram13 : Tree 12 := .split 1 0x64b9 4 8 (162676142976993) box12107_9_gram14 box12107_9_gram21
private theorem box12107_9_gram13_checked : box12107_9_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box12107_9_gram13_run box12107_9_gram13_left_eq box12107_9_gram13_right_eq box12107_9_gram14_checked box12107_9_gram21_checked

private def box12107_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_9_gram12_right.bind (run row12107Orientation.signs 21 0x432042b9b4a892b642a0a850b230a085b084a864a06440314310a0b8b08440314391917484ba74ba64b9))).map Grid.toRows)
private def box12107_9_gram24_run0 : Option (Grid 12) := box12107_9_gram24_run0Rows.map Grid.ofRows
private theorem box12107_9_gram24_run0_eq : (box12107_9_gram12_right.bind (run row12107Orientation.signs 21 0x432042b9b4a892b642a0a850b230a085b084a864a06440314310a0b8b08440314391917484ba74ba64b9)) = box12107_9_gram24_run0 := by decide +kernel

private theorem box12107_9_gram24_run : box12107_9_gram12_right.bind (run row12107Orientation.signs 21 0x432042b9b4a892b642a0a850b230a085b084a864a06440314310a0b8b08440314391917484ba74ba64b9) = box12107_9_gram24_run0 :=
  box12107_9_gram24_run0_eq

def box12107_9_gram24 : Tree 12 := .close 21 0x432042b9b4a892b642a0a850b230a085b084a864a06440314310a0b8b08440314391917484ba74ba64b9
private theorem box12107_9_gram24_checked : box12107_9_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_9_gram24_run (by decide +kernel)

def box12107_9_gram12 : Tree 12 := .split 7 0x431040314310403143104031b4a8 4 11 (-145362570757089) box12107_9_gram13 box12107_9_gram24
private theorem box12107_9_gram12_checked : box12107_9_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_9_gram12_run box12107_9_gram12_left_eq box12107_9_gram12_right_eq box12107_9_gram13_checked box12107_9_gram24_checked

def box12107_9_gram0 : Tree 12 := .split 24 0x21303210b3a792b6b29621303210a3b7b3a792b6b296a3b7b3a792b6b29621303210a3b792b6b296439161949174b083 4 8 (117870043746146) box12107_9_gram1 box12107_9_gram12
private theorem box12107_9_gram0_checked : box12107_9_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_9_start = true :=
  Tree.checkToFrom_split_eq box12107_9_gram0_run box12107_9_gram0_left_eq box12107_9_gram0_right_eq box12107_9_gram1_checked box12107_9_gram12_checked

def box12107_9 : CoherenceTree 12 := .box box12107_9_gram0

theorem box12107_9_checked : box12107_9.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12107_9_gram0)
    box12107_9_start_eq box12107_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
