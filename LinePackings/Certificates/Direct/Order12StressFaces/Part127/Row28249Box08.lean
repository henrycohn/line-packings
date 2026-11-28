module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box28249_8_start : Option (Grid 12) := box28249_8_startRows.map Grid.ofRows
private theorem box28249_8_start_eq : (some (angleStart row28249Pattern row28249Cuts (206743370393976, 207112806300908))) = box28249_8_start := by decide +kernel

private def box28249_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_start.bind (run row28249Orientation.signs 6 0x6390a083a273904395318230))).map Grid.toRows)
private def box28249_8_gram0_run0 : Option (Grid 12) := box28249_8_gram0_run0Rows.map Grid.ofRows
private theorem box28249_8_gram0_run0_eq : (box28249_8_start.bind (run row28249Orientation.signs 6 0x6390a083a273904395318230)) = box28249_8_gram0_run0 := by decide +kernel

private theorem box28249_8_gram0_run : box28249_8_start.bind (run row28249Orientation.signs 6 0x6390a083a273904395318230) = box28249_8_gram0_run0 :=
  box28249_8_gram0_run0_eq

private def box28249_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram0_run0 0 0 0 10 (-83294522310436) false).map Grid.toRows)
private def box28249_8_gram0_left : Option (Grid 12) := box28249_8_gram0_leftRows.map Grid.ofRows
private theorem box28249_8_gram0_left_eq : splitChild? row28249Orientation.signs box28249_8_gram0_run0 0 0 0 10 (-83294522310436) false = box28249_8_gram0_left := by decide +kernel

private def box28249_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram0_run0 0 0 0 10 (-83294522310436) true).map Grid.toRows)
private def box28249_8_gram0_right : Option (Grid 12) := box28249_8_gram0_rightRows.map Grid.ofRows
private theorem box28249_8_gram0_right_eq : splitChild? row28249Orientation.signs box28249_8_gram0_run0 0 0 0 10 (-83294522310436) true = box28249_8_gram0_right := by decide +kernel

private def box28249_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_8_gram1_run0 : Option (Grid 12) := box28249_8_gram1_run0Rows.map Grid.ofRows
private theorem box28249_8_gram1_run0_eq : (box28249_8_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_8_gram1_run0 := by decide +kernel

private theorem box28249_8_gram1_run : box28249_8_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_8_gram1_run0 :=
  box28249_8_gram1_run0_eq

private def box28249_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram1_run0 0 0 0 7 (80056553395009) false).map Grid.toRows)
private def box28249_8_gram1_left : Option (Grid 12) := box28249_8_gram1_leftRows.map Grid.ofRows
private theorem box28249_8_gram1_left_eq : splitChild? row28249Orientation.signs box28249_8_gram1_run0 0 0 0 7 (80056553395009) false = box28249_8_gram1_left := by decide +kernel

private def box28249_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram1_run0 0 0 0 7 (80056553395009) true).map Grid.toRows)
private def box28249_8_gram1_right : Option (Grid 12) := box28249_8_gram1_rightRows.map Grid.ofRows
private theorem box28249_8_gram1_right_eq : splitChild? row28249Orientation.signs box28249_8_gram1_run0 0 0 0 7 (80056553395009) true = box28249_8_gram1_right := by decide +kernel

private def box28249_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram1_left.bind (run row28249Orientation.signs 10 0x73a88793a370734070a88793734070a887939740))).map Grid.toRows)
private def box28249_8_gram2_run0 : Option (Grid 12) := box28249_8_gram2_run0Rows.map Grid.ofRows
private theorem box28249_8_gram2_run0_eq : (box28249_8_gram1_left.bind (run row28249Orientation.signs 10 0x73a88793a370734070a88793734070a887939740)) = box28249_8_gram2_run0 := by decide +kernel

private theorem box28249_8_gram2_run : box28249_8_gram1_left.bind (run row28249Orientation.signs 10 0x73a88793a370734070a88793734070a887939740) = box28249_8_gram2_run0 :=
  box28249_8_gram2_run0_eq

def box28249_8_gram2 : Tree 12 := .close 10 0x73a88793a370734070a88793734070a887939740
private theorem box28249_8_gram2_checked : box28249_8_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram2_run (by decide +kernel)

private def box28249_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_8_gram3_run0 : Option (Grid 12) := box28249_8_gram3_run0Rows.map Grid.ofRows
private theorem box28249_8_gram3_run0_eq : (box28249_8_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_8_gram3_run0 := by decide +kernel

private theorem box28249_8_gram3_run : box28249_8_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_8_gram3_run0 :=
  box28249_8_gram3_run0_eq

private def box28249_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram3_run0 0 0 0 10 (-133649759525598) false).map Grid.toRows)
private def box28249_8_gram3_left : Option (Grid 12) := box28249_8_gram3_leftRows.map Grid.ofRows
private theorem box28249_8_gram3_left_eq : splitChild? row28249Orientation.signs box28249_8_gram3_run0 0 0 0 10 (-133649759525598) false = box28249_8_gram3_left := by decide +kernel

private def box28249_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram3_run0 0 0 0 10 (-133649759525598) true).map Grid.toRows)
private def box28249_8_gram3_right : Option (Grid 12) := box28249_8_gram3_rightRows.map Grid.ofRows
private theorem box28249_8_gram3_right_eq : splitChild? row28249Orientation.signs box28249_8_gram3_run0 0 0 0 10 (-133649759525598) true = box28249_8_gram3_right := by decide +kernel

private def box28249_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram3_left.bind (run row28249Orientation.signs 2 0xa981a190))).map Grid.toRows)
private def box28249_8_gram4_run0 : Option (Grid 12) := box28249_8_gram4_run0Rows.map Grid.ofRows
private theorem box28249_8_gram4_run0_eq : (box28249_8_gram3_left.bind (run row28249Orientation.signs 2 0xa981a190)) = box28249_8_gram4_run0 := by decide +kernel

private theorem box28249_8_gram4_run : box28249_8_gram3_left.bind (run row28249Orientation.signs 2 0xa981a190) = box28249_8_gram4_run0 :=
  box28249_8_gram4_run0_eq

private def box28249_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram4_run0 0 0 0 7 (108010440578178) false).map Grid.toRows)
private def box28249_8_gram4_left : Option (Grid 12) := box28249_8_gram4_leftRows.map Grid.ofRows
private theorem box28249_8_gram4_left_eq : splitChild? row28249Orientation.signs box28249_8_gram4_run0 0 0 0 7 (108010440578178) false = box28249_8_gram4_left := by decide +kernel

private def box28249_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram4_run0 0 0 0 7 (108010440578178) true).map Grid.toRows)
private def box28249_8_gram4_right : Option (Grid 12) := box28249_8_gram4_rightRows.map Grid.ofRows
private theorem box28249_8_gram4_right_eq : splitChild? row28249Orientation.signs box28249_8_gram4_run0 0 0 0 7 (108010440578178) true = box28249_8_gram4_right := by decide +kernel

private def box28249_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram4_left.bind (run row28249Orientation.signs 9 0x987387a187a0a1907190a970974073407140))).map Grid.toRows)
private def box28249_8_gram5_run0 : Option (Grid 12) := box28249_8_gram5_run0Rows.map Grid.ofRows
private theorem box28249_8_gram5_run0_eq : (box28249_8_gram4_left.bind (run row28249Orientation.signs 9 0x987387a187a0a1907190a970974073407140)) = box28249_8_gram5_run0 := by decide +kernel

private theorem box28249_8_gram5_run : box28249_8_gram4_left.bind (run row28249Orientation.signs 9 0x987387a187a0a1907190a970974073407140) = box28249_8_gram5_run0 :=
  box28249_8_gram5_run0_eq

def box28249_8_gram5 : Tree 12 := .close 9 0x987387a187a0a1907190a970974073407140
private theorem box28249_8_gram5_checked : box28249_8_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram5_run (by decide +kernel)

private def box28249_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram4_right.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840974021303210718421738073703287a1a091a971a190a9703270974021307184703287a1a091a190a9703270714097437032a091a97187a03270974071407320))).map Grid.toRows)
private def box28249_8_gram6_run0 : Option (Grid 12) := box28249_8_gram6_run0Rows.map Grid.ofRows
private theorem box28249_8_gram6_run0_eq : (box28249_8_gram4_right.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840974021303210718421738073703287a1a091a971a190a9703270974021307184703287a1a091a190a9703270714097437032a091a97187a03270974071407320)) = box28249_8_gram6_run0 := by decide +kernel

private def box28249_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram6_run0.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840))).map Grid.toRows)
private def box28249_8_gram6_run32 : Option (Grid 12) := box28249_8_gram6_run32Rows.map Grid.ofRows
private theorem box28249_8_gram6_run32_eq : (box28249_8_gram6_run0.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840)) = box28249_8_gram6_run32 := by decide +kernel

private def box28249_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram6_run32.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a19098409740734021402130))).map Grid.toRows)
private def box28249_8_gram6_run64 : Option (Grid 12) := box28249_8_gram6_run64Rows.map Grid.ofRows
private theorem box28249_8_gram6_run64_eq : (box28249_8_gram6_run32.bind (run row28249Orientation.signs 32 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a19098409740734021402130)) = box28249_8_gram6_run64 := by decide +kernel

private def box28249_8_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram6_run64.bind (run row28249Orientation.signs 15 0x847287a182a1a2714231a190a97097407140214021303210428771848493))).map Grid.toRows)
private def box28249_8_gram6_run96 : Option (Grid 12) := box28249_8_gram6_run96Rows.map Grid.ofRows
private theorem box28249_8_gram6_run96_eq : (box28249_8_gram6_run64.bind (run row28249Orientation.signs 15 0x847287a182a1a2714231a190a97097407140214021303210428771848493)) = box28249_8_gram6_run96 := by decide +kernel

private theorem box28249_8_gram6_run : box28249_8_gram4_right.bind (run row28249Orientation.signs 111 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840974021303210718421738073703287a1a091a971a190a9703270974021307184703287a1a091a190a9703270714097437032a091a97187a03270974071407320) = box28249_8_gram6_run96 :=
  run_from_eq row28249Orientation.signs 32 79 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840974021303210718421738073703287a1a091a971a190a9703270974021307184703287a1a091a190a9703270714097437032a091a97187a03270974071407320 box28249_8_gram6_run0_eq (run_from_eq row28249Orientation.signs 32 47 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840 box28249_8_gram6_run32_eq (run_from_eq row28249Orientation.signs 32 15 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a19098409740734021402130 box28249_8_gram6_run64_eq (box28249_8_gram6_run96_eq)))

def box28249_8_gram6 : Tree 12 := .close 111 0x847287a182a1a2714231a190a970974071402140213032104287718484938173a073a38287327132703287a1a271a190a2709840734021402130321042877184849382738173807387327132703287a1a971a190984097407340214021304210321042877184849382738173217380737132703287a1a0914281a971a1909840974021303210718484938173217380737132703287a1a091a971a1909840974021303210718421738073703287a1a091a971a190a9703270974021307184703287a1a091a190a9703270714097437032a091a97187a03270974071407320
private theorem box28249_8_gram6_checked : box28249_8_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_8_gram6_run (by decide +kernel)

def box28249_8_gram4 : Tree 12 := .split 2 0xa981a190 0 7 (108010440578178) box28249_8_gram5 box28249_8_gram6
private theorem box28249_8_gram4_checked : box28249_8_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_8_gram4_run box28249_8_gram4_left_eq box28249_8_gram4_right_eq box28249_8_gram5_checked box28249_8_gram6_checked

private theorem box28249_8_gram7_run : box28249_8_gram3_right.bind (run row28249Orientation.signs 0 0x0) = box28249_8_gram3_right :=
  run_from_zero row28249Orientation.signs 0 box28249_8_gram3_right

private def box28249_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram3_right 0 0 0 7 (108010440578178) false).map Grid.toRows)
private def box28249_8_gram7_left : Option (Grid 12) := box28249_8_gram7_leftRows.map Grid.ofRows
private theorem box28249_8_gram7_left_eq : splitChild? row28249Orientation.signs box28249_8_gram3_right 0 0 0 7 (108010440578178) false = box28249_8_gram7_left := by decide +kernel

private def box28249_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram3_right 0 0 0 7 (108010440578178) true).map Grid.toRows)
private def box28249_8_gram7_right : Option (Grid 12) := box28249_8_gram7_rightRows.map Grid.ofRows
private theorem box28249_8_gram7_right_eq : splitChild? row28249Orientation.signs box28249_8_gram3_right 0 0 0 7 (108010440578178) true = box28249_8_gram7_right := by decide +kernel

private def box28249_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram7_left.bind (run row28249Orientation.signs 5 0x73a88793a390a9709740))).map Grid.toRows)
private def box28249_8_gram8_run0 : Option (Grid 12) := box28249_8_gram8_run0Rows.map Grid.ofRows
private theorem box28249_8_gram8_run0_eq : (box28249_8_gram7_left.bind (run row28249Orientation.signs 5 0x73a88793a390a9709740)) = box28249_8_gram8_run0 := by decide +kernel

private theorem box28249_8_gram8_run : box28249_8_gram7_left.bind (run row28249Orientation.signs 5 0x73a88793a390a9709740) = box28249_8_gram8_run0 :=
  box28249_8_gram8_run0_eq

def box28249_8_gram8 : Tree 12 := .close 5 0x73a88793a390a9709740
private theorem box28249_8_gram8_checked : box28249_8_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram8_run (by decide +kernel)

private def box28249_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram7_right.bind (run row28249Orientation.signs 5 0x70323270703232707320))).map Grid.toRows)
private def box28249_8_gram9_run0 : Option (Grid 12) := box28249_8_gram9_run0Rows.map Grid.ofRows
private theorem box28249_8_gram9_run0_eq : (box28249_8_gram7_right.bind (run row28249Orientation.signs 5 0x70323270703232707320)) = box28249_8_gram9_run0 := by decide +kernel

private theorem box28249_8_gram9_run : box28249_8_gram7_right.bind (run row28249Orientation.signs 5 0x70323270703232707320) = box28249_8_gram9_run0 :=
  box28249_8_gram9_run0_eq

private def box28249_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram9_run0 0 0 0 10 (-108472140918017) false).map Grid.toRows)
private def box28249_8_gram9_left : Option (Grid 12) := box28249_8_gram9_leftRows.map Grid.ofRows
private theorem box28249_8_gram9_left_eq : splitChild? row28249Orientation.signs box28249_8_gram9_run0 0 0 0 10 (-108472140918017) false = box28249_8_gram9_left := by decide +kernel

private def box28249_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram9_run0 0 0 0 10 (-108472140918017) true).map Grid.toRows)
private def box28249_8_gram9_right : Option (Grid 12) := box28249_8_gram9_rightRows.map Grid.ofRows
private theorem box28249_8_gram9_right_eq : splitChild? row28249Orientation.signs box28249_8_gram9_run0 0 0 0 10 (-108472140918017) true = box28249_8_gram9_right := by decide +kernel

private def box28249_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram9_left.bind (run row28249Orientation.signs 23 0xa27073402130a382703282a132a0a190a970a270974021739743a382703232a071402130a32082a032a0a370a270))).map Grid.toRows)
private def box28249_8_gram10_run0 : Option (Grid 12) := box28249_8_gram10_run0Rows.map Grid.ofRows
private theorem box28249_8_gram10_run0_eq : (box28249_8_gram9_left.bind (run row28249Orientation.signs 23 0xa27073402130a382703282a132a0a190a970a270974021739743a382703232a071402130a32082a032a0a370a270)) = box28249_8_gram10_run0 := by decide +kernel

private theorem box28249_8_gram10_run : box28249_8_gram9_left.bind (run row28249Orientation.signs 23 0xa27073402130a382703282a132a0a190a970a270974021739743a382703232a071402130a32082a032a0a370a270) = box28249_8_gram10_run0 :=
  box28249_8_gram10_run0_eq

private def box28249_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram10_run0 0 0 0 10 (-121060950221808) false).map Grid.toRows)
private def box28249_8_gram10_left : Option (Grid 12) := box28249_8_gram10_leftRows.map Grid.ofRows
private theorem box28249_8_gram10_left_eq : splitChild? row28249Orientation.signs box28249_8_gram10_run0 0 0 0 10 (-121060950221808) false = box28249_8_gram10_left := by decide +kernel

private def box28249_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram10_run0 0 0 0 10 (-121060950221808) true).map Grid.toRows)
private def box28249_8_gram10_right : Option (Grid 12) := box28249_8_gram10_rightRows.map Grid.ofRows
private theorem box28249_8_gram10_right_eq : splitChild? row28249Orientation.signs box28249_8_gram10_run0 0 0 0 10 (-121060950221808) true = box28249_8_gram10_right := by decide +kernel

private def box28249_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram10_left.bind (run row28249Orientation.signs 15 0xa382a37232a07340a230a32082a3a273a382703282a132a0a270a130a320))).map Grid.toRows)
private def box28249_8_gram11_run0 : Option (Grid 12) := box28249_8_gram11_run0Rows.map Grid.ofRows
private theorem box28249_8_gram11_run0_eq : (box28249_8_gram10_left.bind (run row28249Orientation.signs 15 0xa382a37232a07340a230a32082a3a273a382703282a132a0a270a130a320)) = box28249_8_gram11_run0 := by decide +kernel

private theorem box28249_8_gram11_run : box28249_8_gram10_left.bind (run row28249Orientation.signs 15 0xa382a37232a07340a230a32082a3a273a382703282a132a0a270a130a320) = box28249_8_gram11_run0 :=
  box28249_8_gram11_run0_eq

def box28249_8_gram11 : Tree 12 := .close 15 0xa382a37232a07340a230a32082a3a273a382703282a132a0a270a130a320
private theorem box28249_8_gram11_checked : box28249_8_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram11_run (by decide +kernel)

private def box28249_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram10_right.bind (run row28249Orientation.signs 32 0xb287b796b296b9a5b7a587a395a375a392a382a3a283a2737692a382873282a192a032a0ba90a190a970a27097407340a2302130a320b0a880a3a983a382703282a1ba8132a0a270a130))).map Grid.toRows)
private def box28249_8_gram12_run0 : Option (Grid 12) := box28249_8_gram12_run0Rows.map Grid.ofRows
private theorem box28249_8_gram12_run0_eq : (box28249_8_gram10_right.bind (run row28249Orientation.signs 32 0xb287b796b296b9a5b7a587a395a375a392a382a3a283a2737692a382873282a192a032a0ba90a190a970a27097407340a2302130a320b0a880a3a983a382703282a1ba8132a0a270a130)) = box28249_8_gram12_run0 := by decide +kernel

private def box28249_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram12_run0.bind (run row28249Orientation.signs 5 0xb287b796b296b9a5b7a5))).map Grid.toRows)
private def box28249_8_gram12_run32 : Option (Grid 12) := box28249_8_gram12_run32Rows.map Grid.ofRows
private theorem box28249_8_gram12_run32_eq : (box28249_8_gram12_run0.bind (run row28249Orientation.signs 5 0xb287b796b296b9a5b7a5)) = box28249_8_gram12_run32 := by decide +kernel

private theorem box28249_8_gram12_run : box28249_8_gram10_right.bind (run row28249Orientation.signs 37 0xb287b796b296b9a5b7a587a395a375a392a382a3a283a2737692a382873282a192a032a0ba90a190a970a27097407340a2302130a320b0a880a3a983a382703282a1ba8132a0a270a130) = box28249_8_gram12_run32 :=
  run_from_eq row28249Orientation.signs 32 5 0xb287b796b296b9a5b7a587a395a375a392a382a3a283a2737692a382873282a192a032a0ba90a190a970a27097407340a2302130a320b0a880a3a983a382703282a1ba8132a0a270a130 box28249_8_gram12_run0_eq (box28249_8_gram12_run32_eq)

def box28249_8_gram12 : Tree 12 := .close 37 0xb287b796b296b9a5b7a587a395a375a392a382a3a283a2737692a382873282a192a032a0ba90a190a970a27097407340a2302130a320b0a880a3a983a382703282a1ba8132a0a270a130
private theorem box28249_8_gram12_checked : box28249_8_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box28249_8_gram12_run (by decide +kernel)

def box28249_8_gram10 : Tree 12 := .split 23 0xa27073402130a382703282a132a0a190a970a270974021739743a382703232a071402130a32082a032a0a370a270 0 10 (-121060950221808) box28249_8_gram11 box28249_8_gram12
private theorem box28249_8_gram10_checked : box28249_8_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box28249_8_gram10_run box28249_8_gram10_left_eq box28249_8_gram10_right_eq box28249_8_gram11_checked box28249_8_gram12_checked

private def box28249_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram9_right.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a860977194a2737692a3827632703287a082a032a0a490a390a970927097409210a27321739743a38282a032a0a270734071402130a320a382703282a032a0a370a270))).map Grid.toRows)
private def box28249_8_gram13_run0 : Option (Grid 12) := box28249_8_gram13_run0Rows.map Grid.ofRows
private theorem box28249_8_gram13_run0_eq : (box28249_8_gram9_right.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a860977194a2737692a3827632703287a082a032a0a490a390a970927097409210a27321739743a38282a032a0a270734071402130a320a382703282a032a0a370a270)) = box28249_8_gram13_run0 := by decide +kernel

private def box28249_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram13_run0.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a86097))).map Grid.toRows)
private def box28249_8_gram13_run32 : Option (Grid 12) := box28249_8_gram13_run32Rows.map Grid.ofRows
private theorem box28249_8_gram13_run32_eq : (box28249_8_gram13_run0.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a86097)) = box28249_8_gram13_run32 := by decide +kernel

private def box28249_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram13_run32.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983))).map Grid.toRows)
private def box28249_8_gram13_run64 : Option (Grid 12) := box28249_8_gram13_run64Rows.map Grid.ofRows
private theorem box28249_8_gram13_run64_eq : (box28249_8_gram13_run32.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983)) = box28249_8_gram13_run64 := by decide +kernel

private def box28249_8_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram13_run64.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470))).map Grid.toRows)
private def box28249_8_gram13_run96 : Option (Grid 12) := box28249_8_gram13_run96Rows.map Grid.ofRows
private theorem box28249_8_gram13_run96_eq : (box28249_8_gram13_run64.bind (run row28249Orientation.signs 32 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470)) = box28249_8_gram13_run96 := by decide +kernel

private def box28249_8_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram13_run96.bind (run row28249Orientation.signs 12 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2))).map Grid.toRows)
private def box28249_8_gram13_run128 : Option (Grid 12) := box28249_8_gram13_run128Rows.map Grid.ofRows
private theorem box28249_8_gram13_run128_eq : (box28249_8_gram13_run96.bind (run row28249Orientation.signs 12 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2)) = box28249_8_gram13_run128 := by decide +kernel

private theorem box28249_8_gram13_run : box28249_8_gram9_right.bind (run row28249Orientation.signs 140 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a860977194a2737692a3827632703287a082a032a0a490a390a970927097409210a27321739743a38282a032a0a270734071402130a320a382703282a032a0a370a270) = box28249_8_gram13_run128 :=
  run_from_eq row28249Orientation.signs 32 108 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a860977194a2737692a3827632703287a082a032a0a490a390a970927097409210a27321739743a38282a032a0a270734071402130a320a382703282a032a0a370a270 box28249_8_gram13_run0_eq (run_from_eq row28249Orientation.signs 32 76 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a86097 box28249_8_gram13_run32_eq (run_from_eq row28249Orientation.signs 32 44 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983 box28249_8_gram13_run64_eq (run_from_eq row28249Orientation.signs 32 12 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470 box28249_8_gram13_run96_eq (box28249_8_gram13_run128_eq))))

def box28249_8_gram13 : Tree 12 := .close 140 0x732032baa3b8b3a8ba96b296a6b5b983a9836573a273b3a2a382ba32a632763275a132a0a190a970a2709740a3409210b3a86397b296739475a3a983a27382732173a38276327032b9a187a192a032a0ba90a190a970a470a2709740a340714021309210b0a86397b1a57394a983a27382732173a3827632703287a132a0ba90a190a970a470a2709740a34071402130b0a863977394a983a2738273a382703287a182a032a0ba90a190a970a470a2709740a34071407394a273a382b0627032ba8182a032a0a390a190a970a470a2709740a620b0a860977194a2737692a3827632703287a082a032a0a490a390a970927097409210a27321739743a38282a032a0a270734071402130a320a382703282a032a0a370a270
private theorem box28249_8_gram13_checked : box28249_8_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box28249_8_gram13_run (by decide +kernel)

def box28249_8_gram9 : Tree 12 := .split 5 0x70323270703232707320 0 10 (-108472140918017) box28249_8_gram10 box28249_8_gram13
private theorem box28249_8_gram9_checked : box28249_8_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box28249_8_gram9_run box28249_8_gram9_left_eq box28249_8_gram9_right_eq box28249_8_gram10_checked box28249_8_gram13_checked

def box28249_8_gram7 : Tree 12 := .split 0 0x0 0 7 (108010440578178) box28249_8_gram8 box28249_8_gram9
private theorem box28249_8_gram7_checked : box28249_8_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_8_gram7_run box28249_8_gram7_left_eq box28249_8_gram7_right_eq box28249_8_gram8_checked box28249_8_gram9_checked

def box28249_8_gram3 : Tree 12 := .split 1 0x7032 0 10 (-133649759525598) box28249_8_gram4 box28249_8_gram7
private theorem box28249_8_gram3_checked : box28249_8_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_8_gram3_run box28249_8_gram3_left_eq box28249_8_gram3_right_eq box28249_8_gram4_checked box28249_8_gram7_checked

def box28249_8_gram1 : Tree 12 := .split 2 0xa091a981 0 7 (80056553395009) box28249_8_gram2 box28249_8_gram3
private theorem box28249_8_gram1_checked : box28249_8_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_8_gram1_run box28249_8_gram1_left_eq box28249_8_gram1_right_eq box28249_8_gram2_checked box28249_8_gram3_checked

private def box28249_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram0_right.bind (run row28249Orientation.signs 1 0xa930))).map Grid.toRows)
private def box28249_8_gram14_run0 : Option (Grid 12) := box28249_8_gram14_run0Rows.map Grid.ofRows
private theorem box28249_8_gram14_run0_eq : (box28249_8_gram0_right.bind (run row28249Orientation.signs 1 0xa930)) = box28249_8_gram14_run0 := by decide +kernel

private theorem box28249_8_gram14_run : box28249_8_gram0_right.bind (run row28249Orientation.signs 1 0xa930) = box28249_8_gram14_run0 :=
  box28249_8_gram14_run0_eq

private def box28249_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram14_run0 0 0 0 7 (80056553395009) false).map Grid.toRows)
private def box28249_8_gram14_left : Option (Grid 12) := box28249_8_gram14_leftRows.map Grid.ofRows
private theorem box28249_8_gram14_left_eq : splitChild? row28249Orientation.signs box28249_8_gram14_run0 0 0 0 7 (80056553395009) false = box28249_8_gram14_left := by decide +kernel

private def box28249_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram14_run0 0 0 0 7 (80056553395009) true).map Grid.toRows)
private def box28249_8_gram14_right : Option (Grid 12) := box28249_8_gram14_rightRows.map Grid.ofRows
private theorem box28249_8_gram14_right_eq : splitChild? row28249Orientation.signs box28249_8_gram14_run0 0 0 0 7 (80056553395009) true = box28249_8_gram14_right := by decide +kernel

private def box28249_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram14_left.bind (run row28249Orientation.signs 8 0xb0515091b781879395737190a9709740))).map Grid.toRows)
private def box28249_8_gram15_run0 : Option (Grid 12) := box28249_8_gram15_run0Rows.map Grid.ofRows
private theorem box28249_8_gram15_run0_eq : (box28249_8_gram14_left.bind (run row28249Orientation.signs 8 0xb0515091b781879395737190a9709740)) = box28249_8_gram15_run0 := by decide +kernel

private theorem box28249_8_gram15_run : box28249_8_gram14_left.bind (run row28249Orientation.signs 8 0xb0515091b781879395737190a9709740) = box28249_8_gram15_run0 :=
  box28249_8_gram15_run0_eq

private def box28249_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram15_run0 0 0 0 10 (-32423318564627) false).map Grid.toRows)
private def box28249_8_gram15_left : Option (Grid 12) := box28249_8_gram15_leftRows.map Grid.ofRows
private theorem box28249_8_gram15_left_eq : splitChild? row28249Orientation.signs box28249_8_gram15_run0 0 0 0 10 (-32423318564627) false = box28249_8_gram15_left := by decide +kernel

private def box28249_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram15_run0 0 0 0 10 (-32423318564627) true).map Grid.toRows)
private def box28249_8_gram15_right : Option (Grid 12) := box28249_8_gram15_rightRows.map Grid.ofRows
private theorem box28249_8_gram15_right_eq : splitChild? row28249Orientation.signs box28249_8_gram15_run0 0 0 0 10 (-32423318564627) true = box28249_8_gram15_right := by decide +kernel

private def box28249_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram15_left.bind (run row28249Orientation.signs 4 0x704373a8a390a970))).map Grid.toRows)
private def box28249_8_gram16_run0 : Option (Grid 12) := box28249_8_gram16_run0Rows.map Grid.ofRows
private theorem box28249_8_gram16_run0_eq : (box28249_8_gram15_left.bind (run row28249Orientation.signs 4 0x704373a8a390a970)) = box28249_8_gram16_run0 := by decide +kernel

private theorem box28249_8_gram16_run : box28249_8_gram15_left.bind (run row28249Orientation.signs 4 0x704373a8a390a970) = box28249_8_gram16_run0 :=
  box28249_8_gram16_run0_eq

def box28249_8_gram16 : Tree 12 := .close 4 0x704373a8a390a970
private theorem box28249_8_gram16_checked : box28249_8_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram16_run (by decide +kernel)

private def box28249_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram15_right.bind (run row28249Orientation.signs 24 0xb9a8a9b5b9a5ba909830951050a9a9b8ba81b051a190b97098408430951050a9b7a8b0a887a380a3a983ba81a190a340))).map Grid.toRows)
private def box28249_8_gram17_run0 : Option (Grid 12) := box28249_8_gram17_run0Rows.map Grid.ofRows
private theorem box28249_8_gram17_run0_eq : (box28249_8_gram15_right.bind (run row28249Orientation.signs 24 0xb9a8a9b5b9a5ba909830951050a9a9b8ba81b051a190b97098408430951050a9b7a8b0a887a380a3a983ba81a190a340)) = box28249_8_gram17_run0 := by decide +kernel

private theorem box28249_8_gram17_run : box28249_8_gram15_right.bind (run row28249Orientation.signs 24 0xb9a8a9b5b9a5ba909830951050a9a9b8ba81b051a190b97098408430951050a9b7a8b0a887a380a3a983ba81a190a340) = box28249_8_gram17_run0 :=
  box28249_8_gram17_run0_eq

def box28249_8_gram17 : Tree 12 := .close 24 0xb9a8a9b5b9a5ba909830951050a9a9b8ba81b051a190b97098408430951050a9b7a8b0a887a380a3a983ba81a190a340
private theorem box28249_8_gram17_checked : box28249_8_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box28249_8_gram17_run (by decide +kernel)

def box28249_8_gram15 : Tree 12 := .split 8 0xb0515091b781879395737190a9709740 0 10 (-32423318564627) box28249_8_gram16 box28249_8_gram17
private theorem box28249_8_gram15_checked : box28249_8_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box28249_8_gram15_run box28249_8_gram15_left_eq box28249_8_gram15_right_eq box28249_8_gram16_checked box28249_8_gram17_checked

private def box28249_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram14_right.bind (run row28249Orientation.signs 4 0x7032327097407032))).map Grid.toRows)
private def box28249_8_gram18_run0 : Option (Grid 12) := box28249_8_gram18_run0Rows.map Grid.ofRows
private theorem box28249_8_gram18_run0_eq : (box28249_8_gram14_right.bind (run row28249Orientation.signs 4 0x7032327097407032)) = box28249_8_gram18_run0 := by decide +kernel

private theorem box28249_8_gram18_run : box28249_8_gram14_right.bind (run row28249Orientation.signs 4 0x7032327097407032) = box28249_8_gram18_run0 :=
  box28249_8_gram18_run0_eq

private def box28249_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram18_run0 0 0 0 10 (-32423318564627) false).map Grid.toRows)
private def box28249_8_gram18_left : Option (Grid 12) := box28249_8_gram18_leftRows.map Grid.ofRows
private theorem box28249_8_gram18_left_eq : splitChild? row28249Orientation.signs box28249_8_gram18_run0 0 0 0 10 (-32423318564627) false = box28249_8_gram18_left := by decide +kernel

private def box28249_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram18_run0 0 0 0 10 (-32423318564627) true).map Grid.toRows)
private def box28249_8_gram18_right : Option (Grid 12) := box28249_8_gram18_rightRows.map Grid.ofRows
private theorem box28249_8_gram18_right_eq : splitChild? row28249Orientation.signs box28249_8_gram18_run0 0 0 0 10 (-32423318564627) true = box28249_8_gram18_right := by decide +kernel

private def box28249_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram18_left.bind (run row28249Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box28249_8_gram19_run0 : Option (Grid 12) := box28249_8_gram19_run0Rows.map Grid.ofRows
private theorem box28249_8_gram19_run0_eq : (box28249_8_gram18_left.bind (run row28249Orientation.signs 1 0xb0a8)) = box28249_8_gram19_run0 := by decide +kernel

private theorem box28249_8_gram19_run : box28249_8_gram18_left.bind (run row28249Orientation.signs 1 0xb0a8) = box28249_8_gram19_run0 :=
  box28249_8_gram19_run0_eq

private def box28249_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram19_run0 0 0 0 7 (108010440578178) false).map Grid.toRows)
private def box28249_8_gram19_left : Option (Grid 12) := box28249_8_gram19_leftRows.map Grid.ofRows
private theorem box28249_8_gram19_left_eq : splitChild? row28249Orientation.signs box28249_8_gram19_run0 0 0 0 7 (108010440578178) false = box28249_8_gram19_left := by decide +kernel

private def box28249_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram19_run0 0 0 0 7 (108010440578178) true).map Grid.toRows)
private def box28249_8_gram19_right : Option (Grid 12) := box28249_8_gram19_rightRows.map Grid.ofRows
private theorem box28249_8_gram19_right_eq : splitChild? row28249Orientation.signs box28249_8_gram19_run0 0 0 0 7 (108010440578178) true = box28249_8_gram19_right := by decide +kernel

private def box28249_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram19_left.bind (run row28249Orientation.signs 32 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971ba90b79063976097b796b0627632b970b7a86397609787a387939273b06276323270714063976097b1a573947692ba81b7818741a1907190a970a37092709740))).map Grid.toRows)
private def box28249_8_gram20_run0 : Option (Grid 12) := box28249_8_gram20_run0Rows.map Grid.ofRows
private theorem box28249_8_gram20_run0_eq : (box28249_8_gram19_left.bind (run row28249Orientation.signs 32 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971ba90b79063976097b796b0627632b970b7a86397609787a387939273b06276323270714063976097b1a573947692ba81b7818741a1907190a970a37092709740)) = box28249_8_gram20_run0 := by decide +kernel

private def box28249_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram20_run0.bind (run row28249Orientation.signs 32 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971))).map Grid.toRows)
private def box28249_8_gram20_run32 : Option (Grid 12) := box28249_8_gram20_run32Rows.map Grid.ofRows
private theorem box28249_8_gram20_run32_eq : (box28249_8_gram20_run0.bind (run row28249Orientation.signs 32 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971)) = box28249_8_gram20_run32 := by decide +kernel

private def box28249_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram20_run32.bind (run row28249Orientation.signs 4 0xa9b0a970a0b9b072))).map Grid.toRows)
private def box28249_8_gram20_run64 : Option (Grid 12) := box28249_8_gram20_run64Rows.map Grid.ofRows
private theorem box28249_8_gram20_run64_eq : (box28249_8_gram20_run32.bind (run row28249Orientation.signs 4 0xa9b0a970a0b9b072)) = box28249_8_gram20_run64 := by decide +kernel

private theorem box28249_8_gram20_run : box28249_8_gram19_left.bind (run row28249Orientation.signs 68 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971ba90b79063976097b796b0627632b970b7a86397609787a387939273b06276323270714063976097b1a573947692ba81b7818741a1907190a970a37092709740) = box28249_8_gram20_run64 :=
  run_from_eq row28249Orientation.signs 32 36 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971ba90b79063976097b796b0627632b970b7a86397609787a387939273b06276323270714063976097b1a573947692ba81b7818741a1907190a970a37092709740 box28249_8_gram20_run0_eq (run_from_eq row28249Orientation.signs 32 4 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971 box28249_8_gram20_run32_eq (box28249_8_gram20_run64_eq))

def box28249_8_gram20 : Tree 12 := .close 68 0xa9b0a970a0b9b072b062a9b8b9a8b7a86097b296ba71b971b7a8b1a5ba71a190a9b8b7a8b796b1a5ba71b971b7a8b796b1a57632b971ba90b970b7a86397b796b1a5b0627632b971ba90b79063976097b796b0627632b970b7a86397609787a387939273b06276323270714063976097b1a573947692ba81b7818741a1907190a970a37092709740
private theorem box28249_8_gram20_checked : box28249_8_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram20_run (by decide +kernel)

private def box28249_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram19_right.bind (run row28249Orientation.signs 2 0xa3707320))).map Grid.toRows)
private def box28249_8_gram21_run0 : Option (Grid 12) := box28249_8_gram21_run0Rows.map Grid.ofRows
private theorem box28249_8_gram21_run0_eq : (box28249_8_gram19_right.bind (run row28249Orientation.signs 2 0xa3707320)) = box28249_8_gram21_run0 := by decide +kernel

private theorem box28249_8_gram21_run : box28249_8_gram19_right.bind (run row28249Orientation.signs 2 0xa3707320) = box28249_8_gram21_run0 :=
  box28249_8_gram21_run0_eq

private def box28249_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram21_run0 0 0 0 10 (-57858920437532) false).map Grid.toRows)
private def box28249_8_gram21_left : Option (Grid 12) := box28249_8_gram21_leftRows.map Grid.ofRows
private theorem box28249_8_gram21_left_eq : splitChild? row28249Orientation.signs box28249_8_gram21_run0 0 0 0 10 (-57858920437532) false = box28249_8_gram21_left := by decide +kernel

private def box28249_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_8_gram21_run0 0 0 0 10 (-57858920437532) true).map Grid.toRows)
private def box28249_8_gram21_right : Option (Grid 12) := box28249_8_gram21_rightRows.map Grid.ofRows
private theorem box28249_8_gram21_right_eq : splitChild? row28249Orientation.signs box28249_8_gram21_run0 0 0 0 10 (-57858920437532) true = box28249_8_gram21_right := by decide +kernel

private def box28249_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram21_left.bind (run row28249Orientation.signs 30 0x972092b6b983b3a2b296b9a1b1a5ba90b0a8ba90a190a9709740b0a880a397437032ba8192a032a0a190a970a370a2709740703232a0a270a940a430))).map Grid.toRows)
private def box28249_8_gram22_run0 : Option (Grid 12) := box28249_8_gram22_run0Rows.map Grid.ofRows
private theorem box28249_8_gram22_run0_eq : (box28249_8_gram21_left.bind (run row28249Orientation.signs 30 0x972092b6b983b3a2b296b9a1b1a5ba90b0a8ba90a190a9709740b0a880a397437032ba8192a032a0a190a970a370a2709740703232a0a270a940a430)) = box28249_8_gram22_run0 := by decide +kernel

private theorem box28249_8_gram22_run : box28249_8_gram21_left.bind (run row28249Orientation.signs 30 0x972092b6b983b3a2b296b9a1b1a5ba90b0a8ba90a190a9709740b0a880a397437032ba8192a032a0a190a970a370a2709740703232a0a270a940a430) = box28249_8_gram22_run0 :=
  box28249_8_gram22_run0_eq

def box28249_8_gram22 : Tree 12 := .close 30 0x972092b6b983b3a2b296b9a1b1a5ba90b0a8ba90a190a9709740b0a880a397437032ba8192a032a0a190a970a370a2709740703232a0a270a940a430
private theorem box28249_8_gram22_checked : box28249_8_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box28249_8_gram22_run (by decide +kernel)

private def box28249_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram21_right.bind (run row28249Orientation.signs 26 0x21b8b296b9a5b1a52173b9a092a082a0ba90a190a9709740714021309510b0a880a350a37032ba8132a0a370a270a940a430a130))).map Grid.toRows)
private def box28249_8_gram23_run0 : Option (Grid 12) := box28249_8_gram23_run0Rows.map Grid.ofRows
private theorem box28249_8_gram23_run0_eq : (box28249_8_gram21_right.bind (run row28249Orientation.signs 26 0x21b8b296b9a5b1a52173b9a092a082a0ba90a190a9709740714021309510b0a880a350a37032ba8132a0a370a270a940a430a130)) = box28249_8_gram23_run0 := by decide +kernel

private theorem box28249_8_gram23_run : box28249_8_gram21_right.bind (run row28249Orientation.signs 26 0x21b8b296b9a5b1a52173b9a092a082a0ba90a190a9709740714021309510b0a880a350a37032ba8132a0a370a270a940a430a130) = box28249_8_gram23_run0 :=
  box28249_8_gram23_run0_eq

def box28249_8_gram23 : Tree 12 := .close 26 0x21b8b296b9a5b1a52173b9a092a082a0ba90a190a9709740714021309510b0a880a350a37032ba8132a0a370a270a940a430a130
private theorem box28249_8_gram23_checked : box28249_8_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box28249_8_gram23_run (by decide +kernel)

def box28249_8_gram21 : Tree 12 := .split 2 0xa3707320 0 10 (-57858920437532) box28249_8_gram22 box28249_8_gram23
private theorem box28249_8_gram21_checked : box28249_8_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box28249_8_gram21_run box28249_8_gram21_left_eq box28249_8_gram21_right_eq box28249_8_gram22_checked box28249_8_gram23_checked

def box28249_8_gram19 : Tree 12 := .split 1 0xb0a8 0 7 (108010440578178) box28249_8_gram20 box28249_8_gram21
private theorem box28249_8_gram19_checked : box28249_8_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box28249_8_gram19_run box28249_8_gram19_left_eq box28249_8_gram19_right_eq box28249_8_gram20_checked box28249_8_gram21_checked

private def box28249_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_8_gram18_right.bind (run row28249Orientation.signs 31 0xb490b480b410b1a5b0848493b091b481b081b451ba9098308130b0a8b1a554a1ba90a190a94098408430b0a880a3ba81a190a970a470a370a940a430a130))).map Grid.toRows)
private def box28249_8_gram24_run0 : Option (Grid 12) := box28249_8_gram24_run0Rows.map Grid.ofRows
private theorem box28249_8_gram24_run0_eq : (box28249_8_gram18_right.bind (run row28249Orientation.signs 31 0xb490b480b410b1a5b0848493b091b481b081b451ba9098308130b0a8b1a554a1ba90a190a94098408430b0a880a3ba81a190a970a470a370a940a430a130)) = box28249_8_gram24_run0 := by decide +kernel

private theorem box28249_8_gram24_run : box28249_8_gram18_right.bind (run row28249Orientation.signs 31 0xb490b480b410b1a5b0848493b091b481b081b451ba9098308130b0a8b1a554a1ba90a190a94098408430b0a880a3ba81a190a970a470a370a940a430a130) = box28249_8_gram24_run0 :=
  box28249_8_gram24_run0_eq

def box28249_8_gram24 : Tree 12 := .close 31 0xb490b480b410b1a5b0848493b091b481b081b451ba9098308130b0a8b1a554a1ba90a190a94098408430b0a880a3ba81a190a970a470a370a940a430a130
private theorem box28249_8_gram24_checked : box28249_8_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box28249_8_gram24_run (by decide +kernel)

def box28249_8_gram18 : Tree 12 := .split 4 0x7032327097407032 0 10 (-32423318564627) box28249_8_gram19 box28249_8_gram24
private theorem box28249_8_gram18_checked : box28249_8_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box28249_8_gram18_run box28249_8_gram18_left_eq box28249_8_gram18_right_eq box28249_8_gram19_checked box28249_8_gram24_checked

def box28249_8_gram14 : Tree 12 := .split 1 0xa930 0 7 (80056553395009) box28249_8_gram15 box28249_8_gram18
private theorem box28249_8_gram14_checked : box28249_8_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_8_gram14_run box28249_8_gram14_left_eq box28249_8_gram14_right_eq box28249_8_gram15_checked box28249_8_gram18_checked

def box28249_8_gram0 : Tree 12 := .split 6 0x6390a083a273904395318230 0 10 (-83294522310436) box28249_8_gram1 box28249_8_gram14
private theorem box28249_8_gram0_checked : box28249_8_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_8_start = true :=
  Tree.checkToFrom_split_eq box28249_8_gram0_run box28249_8_gram0_left_eq box28249_8_gram0_right_eq box28249_8_gram1_checked box28249_8_gram14_checked

def box28249_8 : CoherenceTree 12 := .box box28249_8_gram0

theorem box28249_8_checked : box28249_8.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box28249_8_gram0)
    box28249_8_start_eq box28249_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
