module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09.Bounds

/-! # Gram checks for row 27758 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_9_gram1_run : box27758_9_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram0_left

private def box27758_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram0_left 0 0 1 9 (130003205782059) false).map Grid.toRows)
private def box27758_9_gram1_left : Option (Grid 12) := box27758_9_gram1_leftRows.map Grid.ofRows
private theorem box27758_9_gram1_left_eq : splitChild? row27758Orientation.signs box27758_9_gram0_left 0 0 1 9 (130003205782059) false = box27758_9_gram1_left := by decide +kernel

private def box27758_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram0_left 0 0 1 9 (130003205782059) true).map Grid.toRows)
private def box27758_9_gram1_right : Option (Grid 12) := box27758_9_gram1_rightRows.map Grid.ofRows
private theorem box27758_9_gram1_right_eq : splitChild? row27758Orientation.signs box27758_9_gram0_left 0 0 1 9 (130003205782059) true = box27758_9_gram1_right := by decide +kernel

private def box27758_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram1_left.bind (run row27758Orientation.signs 8 0x95409053954076949053439150919741))).map Grid.toRows)
private def box27758_9_gram2_run0 : Option (Grid 12) := box27758_9_gram2_run0Rows.map Grid.ofRows
private theorem box27758_9_gram2_run0_eq : (box27758_9_gram1_left.bind (run row27758Orientation.signs 8 0x95409053954076949053439150919741)) = box27758_9_gram2_run0 := by decide +kernel

private theorem box27758_9_gram2_run : box27758_9_gram1_left.bind (run row27758Orientation.signs 8 0x95409053954076949053439150919741) = box27758_9_gram2_run0 :=
  box27758_9_gram2_run0_eq

private def box27758_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram2_run0 0 0 4 6 (-162505405643905) false).map Grid.toRows)
private def box27758_9_gram2_left : Option (Grid 12) := box27758_9_gram2_leftRows.map Grid.ofRows
private theorem box27758_9_gram2_left_eq : splitChild? row27758Orientation.signs box27758_9_gram2_run0 0 0 4 6 (-162505405643905) false = box27758_9_gram2_left := by decide +kernel

private def box27758_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram2_run0 0 0 4 6 (-162505405643905) true).map Grid.toRows)
private def box27758_9_gram2_right : Option (Grid 12) := box27758_9_gram2_rightRows.map Grid.ofRows
private theorem box27758_9_gram2_right_eq : splitChild? row27758Orientation.signs box27758_9_gram2_run0 0 0 4 6 (-162505405643905) true = box27758_9_gram2_right := by decide +kernel

private def box27758_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram2_left.bind (run row27758Orientation.signs 11 0x95105074706275914031609543657694659460949764))).map Grid.toRows)
private def box27758_9_gram3_run0 : Option (Grid 12) := box27758_9_gram3_run0Rows.map Grid.ofRows
private theorem box27758_9_gram3_run0_eq : (box27758_9_gram2_left.bind (run row27758Orientation.signs 11 0x95105074706275914031609543657694659460949764)) = box27758_9_gram3_run0 := by decide +kernel

private theorem box27758_9_gram3_run : box27758_9_gram2_left.bind (run row27758Orientation.signs 11 0x95105074706275914031609543657694659460949764) = box27758_9_gram3_run0 :=
  box27758_9_gram3_run0_eq

def box27758_9_gram3 : Tree 12 := .close 11 0x95105074706275914031609543657694659460949764
private theorem box27758_9_gram3_checked : box27758_9_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram3_run (by decide +kernel)

private def box27758_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram2_right.bind (run row27758Orientation.signs 4 0x7062769460949764))).map Grid.toRows)
private def box27758_9_gram4_run0 : Option (Grid 12) := box27758_9_gram4_run0Rows.map Grid.ofRows
private theorem box27758_9_gram4_run0_eq : (box27758_9_gram2_right.bind (run row27758Orientation.signs 4 0x7062769460949764)) = box27758_9_gram4_run0 := by decide +kernel

private theorem box27758_9_gram4_run : box27758_9_gram2_right.bind (run row27758Orientation.signs 4 0x7062769460949764) = box27758_9_gram4_run0 :=
  box27758_9_gram4_run0_eq

private def box27758_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram4_run0 0 0 1 9 (91263687569168) false).map Grid.toRows)
private def box27758_9_gram4_left : Option (Grid 12) := box27758_9_gram4_leftRows.map Grid.ofRows
private theorem box27758_9_gram4_left_eq : splitChild? row27758Orientation.signs box27758_9_gram4_run0 0 0 1 9 (91263687569168) false = box27758_9_gram4_left := by decide +kernel

private def box27758_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram4_run0 0 0 1 9 (91263687569168) true).map Grid.toRows)
private def box27758_9_gram4_right : Option (Grid 12) := box27758_9_gram4_rightRows.map Grid.ofRows
private theorem box27758_9_gram4_right_eq : splitChild? row27758Orientation.signs box27758_9_gram4_run0 0 0 1 9 (91263687569168) true = box27758_9_gram4_right := by decide +kernel

private def box27758_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram4_left.bind (run row27758Orientation.signs 11 0x76207694609470549053607275915391709150919741))).map Grid.toRows)
private def box27758_9_gram5_run0 : Option (Grid 12) := box27758_9_gram5_run0Rows.map Grid.ofRows
private theorem box27758_9_gram5_run0_eq : (box27758_9_gram4_left.bind (run row27758Orientation.signs 11 0x76207694609470549053607275915391709150919741)) = box27758_9_gram5_run0 := by decide +kernel

private theorem box27758_9_gram5_run : box27758_9_gram4_left.bind (run row27758Orientation.signs 11 0x76207694609470549053607275915391709150919741) = box27758_9_gram5_run0 :=
  box27758_9_gram5_run0_eq

def box27758_9_gram5 : Tree 12 := .close 11 0x76207694609470549053607275915391709150919741
private theorem box27758_9_gram5_checked : box27758_9_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram5_run (by decide +kernel)

private def box27758_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram4_right.bind (run row27758Orientation.signs 32 0x7062769170919071976197417190917061707620769461749764607270627091974176207694719497646072974176207194976470547062759076206094976470549053607270625341403176207694619460947054905375914391509197419541))).map Grid.toRows)
private def box27758_9_gram6_run0 : Option (Grid 12) := box27758_9_gram6_run0Rows.map Grid.ofRows
private theorem box27758_9_gram6_run0_eq : (box27758_9_gram4_right.bind (run row27758Orientation.signs 32 0x7062769170919071976197417190917061707620769461749764607270627091974176207694719497646072974176207194976470547062759076206094976470549053607270625341403176207694619460947054905375914391509197419541)) = box27758_9_gram6_run0 := by decide +kernel

private def box27758_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram6_run0.bind (run row27758Orientation.signs 17 0x70627691709190719761974171909170617076207694617497646072706270919741))).map Grid.toRows)
private def box27758_9_gram6_run32 : Option (Grid 12) := box27758_9_gram6_run32Rows.map Grid.ofRows
private theorem box27758_9_gram6_run32_eq : (box27758_9_gram6_run0.bind (run row27758Orientation.signs 17 0x70627691709190719761974171909170617076207694617497646072706270919741)) = box27758_9_gram6_run32 := by decide +kernel

private theorem box27758_9_gram6_run : box27758_9_gram4_right.bind (run row27758Orientation.signs 49 0x7062769170919071976197417190917061707620769461749764607270627091974176207694719497646072974176207194976470547062759076206094976470549053607270625341403176207694619460947054905375914391509197419541) = box27758_9_gram6_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0x7062769170919071976197417190917061707620769461749764607270627091974176207694719497646072974176207194976470547062759076206094976470549053607270625341403176207694619460947054905375914391509197419541 box27758_9_gram6_run0_eq (box27758_9_gram6_run32_eq)

def box27758_9_gram6 : Tree 12 := .close 49 0x7062769170919071976197417190917061707620769461749764607270627091974176207694719497646072974176207194976470547062759076206094976470549053607270625341403176207694619460947054905375914391509197419541
private theorem box27758_9_gram6_checked : box27758_9_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram6_run (by decide +kernel)

def box27758_9_gram4 : Tree 12 := .split 4 0x7062769460949764 1 9 (91263687569168) box27758_9_gram5 box27758_9_gram6
private theorem box27758_9_gram4_checked : box27758_9_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram4_run box27758_9_gram4_left_eq box27758_9_gram4_right_eq box27758_9_gram5_checked box27758_9_gram6_checked

def box27758_9_gram2 : Tree 12 := .split 8 0x95409053954076949053439150919741 4 6 (-162505405643905) box27758_9_gram3 box27758_9_gram4
private theorem box27758_9_gram2_checked : box27758_9_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram2_run box27758_9_gram2_left_eq box27758_9_gram2_right_eq box27758_9_gram3_checked box27758_9_gram4_checked

private theorem box27758_9_gram7_run : box27758_9_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram1_right

private def box27758_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram1_right 0 0 4 6 (-162505405643905) false).map Grid.toRows)
private def box27758_9_gram7_left : Option (Grid 12) := box27758_9_gram7_leftRows.map Grid.ofRows
private theorem box27758_9_gram7_left_eq : splitChild? row27758Orientation.signs box27758_9_gram1_right 0 0 4 6 (-162505405643905) false = box27758_9_gram7_left := by decide +kernel

private def box27758_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram1_right 0 0 4 6 (-162505405643905) true).map Grid.toRows)
private def box27758_9_gram7_right : Option (Grid 12) := box27758_9_gram7_rightRows.map Grid.ofRows
private theorem box27758_9_gram7_right_eq : splitChild? row27758Orientation.signs box27758_9_gram1_right 0 0 4 6 (-162505405643905) true = box27758_9_gram7_right := by decide +kernel

private def box27758_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594))).map Grid.toRows)
private def box27758_9_gram8_run0 : Option (Grid 12) := box27758_9_gram8_run0Rows.map Grid.ofRows
private theorem box27758_9_gram8_run0_eq : (box27758_9_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594)) = box27758_9_gram8_run0 := by decide +kernel

private theorem box27758_9_gram8_run : box27758_9_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594) = box27758_9_gram8_run0 :=
  box27758_9_gram8_run0_eq

private def box27758_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram8_run0 0 0 1 9 (168742723994950) false).map Grid.toRows)
private def box27758_9_gram8_left : Option (Grid 12) := box27758_9_gram8_leftRows.map Grid.ofRows
private theorem box27758_9_gram8_left_eq : splitChild? row27758Orientation.signs box27758_9_gram8_run0 0 0 1 9 (168742723994950) false = box27758_9_gram8_left := by decide +kernel

private def box27758_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram8_run0 0 0 1 9 (168742723994950) true).map Grid.toRows)
private def box27758_9_gram8_right : Option (Grid 12) := box27758_9_gram8_rightRows.map Grid.ofRows
private theorem box27758_9_gram8_right_eq : splitChild? row27758Orientation.signs box27758_9_gram8_run0 0 0 1 9 (168742723994950) true = box27758_9_gram8_right := by decide +kernel

private def box27758_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541))).map Grid.toRows)
private def box27758_9_gram9_run0 : Option (Grid 12) := box27758_9_gram9_run0Rows.map Grid.ofRows
private theorem box27758_9_gram9_run0_eq : (box27758_9_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541)) = box27758_9_gram9_run0 := by decide +kernel

private theorem box27758_9_gram9_run : box27758_9_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541) = box27758_9_gram9_run0 :=
  box27758_9_gram9_run0_eq

def box27758_9_gram9 : Tree 12 := .close 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541
private theorem box27758_9_gram9_checked : box27758_9_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram9_run (by decide +kernel)

private def box27758_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram8_right.bind (run row27758Orientation.signs 21 0x85bab5747540b4a875845041874070624081a84185418490609440818031849081938093804343919031))).map Grid.toRows)
private def box27758_9_gram10_run0 : Option (Grid 12) := box27758_9_gram10_run0Rows.map Grid.ofRows
private theorem box27758_9_gram10_run0_eq : (box27758_9_gram8_right.bind (run row27758Orientation.signs 21 0x85bab5747540b4a875845041874070624081a84185418490609440818031849081938093804343919031)) = box27758_9_gram10_run0 := by decide +kernel

private theorem box27758_9_gram10_run : box27758_9_gram8_right.bind (run row27758Orientation.signs 21 0x85bab5747540b4a875845041874070624081a84185418490609440818031849081938093804343919031) = box27758_9_gram10_run0 :=
  box27758_9_gram10_run0_eq

def box27758_9_gram10 : Tree 12 := .close 21 0x85bab5747540b4a875845041874070624081a84185418490609440818031849081938093804343919031
private theorem box27758_9_gram10_checked : box27758_9_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram10_run (by decide +kernel)

def box27758_9_gram8 : Tree 12 := .split 4 0xa154a46576946594 1 9 (168742723994950) box27758_9_gram9 box27758_9_gram10
private theorem box27758_9_gram8_checked : box27758_9_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram8_run box27758_9_gram8_left_eq box27758_9_gram8_right_eq box27758_9_gram9_checked box27758_9_gram10_checked

private theorem box27758_9_gram11_run : box27758_9_gram7_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram7_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram7_right

private def box27758_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram7_right 0 0 1 9 (168742723994950) false).map Grid.toRows)
private def box27758_9_gram11_left : Option (Grid 12) := box27758_9_gram11_leftRows.map Grid.ofRows
private theorem box27758_9_gram11_left_eq : splitChild? row27758Orientation.signs box27758_9_gram7_right 0 0 1 9 (168742723994950) false = box27758_9_gram11_left := by decide +kernel

private def box27758_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram7_right 0 0 1 9 (168742723994950) true).map Grid.toRows)
private def box27758_9_gram11_right : Option (Grid 12) := box27758_9_gram11_rightRows.map Grid.ofRows
private theorem box27758_9_gram11_right_eq : splitChild? row27758Orientation.signs box27758_9_gram7_right 0 0 1 9 (168742723994950) true = box27758_9_gram11_right := by decide +kernel

private def box27758_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram11_left.bind (run row27758Orientation.signs 5 0x40317381438181934391))).map Grid.toRows)
private def box27758_9_gram12_run0 : Option (Grid 12) := box27758_9_gram12_run0Rows.map Grid.ofRows
private theorem box27758_9_gram12_run0_eq : (box27758_9_gram11_left.bind (run row27758Orientation.signs 5 0x40317381438181934391)) = box27758_9_gram12_run0 := by decide +kernel

private theorem box27758_9_gram12_run : box27758_9_gram11_left.bind (run row27758Orientation.signs 5 0x40317381438181934391) = box27758_9_gram12_run0 :=
  box27758_9_gram12_run0_eq

private def box27758_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram12_run0 0 0 4 6 (-140016987361937) false).map Grid.toRows)
private def box27758_9_gram12_left : Option (Grid 12) := box27758_9_gram12_leftRows.map Grid.ofRows
private theorem box27758_9_gram12_left_eq : splitChild? row27758Orientation.signs box27758_9_gram12_run0 0 0 4 6 (-140016987361937) false = box27758_9_gram12_left := by decide +kernel

private def box27758_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram12_run0 0 0 4 6 (-140016987361937) true).map Grid.toRows)
private def box27758_9_gram12_right : Option (Grid 12) := box27758_9_gram12_rightRows.map Grid.ofRows
private theorem box27758_9_gram12_right_eq : splitChild? row27758Orientation.signs box27758_9_gram12_run0 0 0 4 6 (-140016987361937) true = box27758_9_gram12_right := by decide +kernel

private def box27758_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram12_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_9_gram13_run0 : Option (Grid 12) := box27758_9_gram13_run0Rows.map Grid.ofRows
private theorem box27758_9_gram13_run0_eq : (box27758_9_gram12_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_9_gram13_run0 := by decide +kernel

private theorem box27758_9_gram13_run : box27758_9_gram12_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_9_gram13_run0 :=
  box27758_9_gram13_run0_eq

private def box27758_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram13_run0 0 0 1 9 (149372964888504) false).map Grid.toRows)
private def box27758_9_gram13_left : Option (Grid 12) := box27758_9_gram13_leftRows.map Grid.ofRows
private theorem box27758_9_gram13_left_eq : splitChild? row27758Orientation.signs box27758_9_gram13_run0 0 0 1 9 (149372964888504) false = box27758_9_gram13_left := by decide +kernel

private def box27758_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram13_run0 0 0 1 9 (149372964888504) true).map Grid.toRows)
private def box27758_9_gram13_right : Option (Grid 12) := box27758_9_gram13_rightRows.map Grid.ofRows
private theorem box27758_9_gram13_right_eq : splitChild? row27758Orientation.signs box27758_9_gram13_run0 0 0 1 9 (149372964888504) true = box27758_9_gram13_right := by decide +kernel

private def box27758_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram13_left.bind (run row27758Orientation.signs 13 0x7062708187417641803176206194609481938043439170919031))).map Grid.toRows)
private def box27758_9_gram14_run0 : Option (Grid 12) := box27758_9_gram14_run0Rows.map Grid.ofRows
private theorem box27758_9_gram14_run0_eq : (box27758_9_gram13_left.bind (run row27758Orientation.signs 13 0x7062708187417641803176206194609481938043439170919031)) = box27758_9_gram14_run0 := by decide +kernel

private theorem box27758_9_gram14_run : box27758_9_gram13_left.bind (run row27758Orientation.signs 13 0x7062708187417641803176206194609481938043439170919031) = box27758_9_gram14_run0 :=
  box27758_9_gram14_run0_eq

def box27758_9_gram14 : Tree 12 := .close 13 0x7062708187417641803176206194609481938043439170919031
private theorem box27758_9_gram14_checked : box27758_9_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram14_run (by decide +kernel)

private def box27758_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram13_right.bind (run row27758Orientation.signs 12 0x409660946072708140818741764180316194819380439031))).map Grid.toRows)
private def box27758_9_gram15_run0 : Option (Grid 12) := box27758_9_gram15_run0Rows.map Grid.ofRows
private theorem box27758_9_gram15_run0_eq : (box27758_9_gram13_right.bind (run row27758Orientation.signs 12 0x409660946072708140818741764180316194819380439031)) = box27758_9_gram15_run0 := by decide +kernel

private theorem box27758_9_gram15_run : box27758_9_gram13_right.bind (run row27758Orientation.signs 12 0x409660946072708140818741764180316194819380439031) = box27758_9_gram15_run0 :=
  box27758_9_gram15_run0_eq

def box27758_9_gram15 : Tree 12 := .close 12 0x409660946072708140818741764180316194819380439031
private theorem box27758_9_gram15_checked : box27758_9_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram15_run (by decide +kernel)

def box27758_9_gram13 : Tree 12 := .split 1 0x9764 1 9 (149372964888504) box27758_9_gram14 box27758_9_gram15
private theorem box27758_9_gram13_checked : box27758_9_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram13_run box27758_9_gram13_left_eq box27758_9_gram13_right_eq box27758_9_gram14_checked box27758_9_gram15_checked

private theorem box27758_9_gram16_run : box27758_9_gram12_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram12_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram12_right

private def box27758_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram12_right 0 0 1 9 (149372964888504) false).map Grid.toRows)
private def box27758_9_gram16_left : Option (Grid 12) := box27758_9_gram16_leftRows.map Grid.ofRows
private theorem box27758_9_gram16_left_eq : splitChild? row27758Orientation.signs box27758_9_gram12_right 0 0 1 9 (149372964888504) false = box27758_9_gram16_left := by decide +kernel

private def box27758_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram12_right 0 0 1 9 (149372964888504) true).map Grid.toRows)
private def box27758_9_gram16_right : Option (Grid 12) := box27758_9_gram16_rightRows.map Grid.ofRows
private theorem box27758_9_gram16_right_eq : splitChild? row27758Orientation.signs box27758_9_gram12_right 0 0 1 9 (149372964888504) true = box27758_9_gram16_right := by decide +kernel

private def box27758_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram16_left.bind (run row27758Orientation.signs 32 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b0727081408180719741874187107310739571949764706276206094758473548593607270624381708187417641534180314031619460948493819380434391509195419031))).map Grid.toRows)
private def box27758_9_gram17_run0 : Option (Grid 12) := box27758_9_gram17_run0Rows.map Grid.ofRows
private theorem box27758_9_gram17_run0_eq : (box27758_9_gram16_left.bind (run row27758Orientation.signs 32 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b0727081408180719741874187107310739571949764706276206094758473548593607270624381708187417641534180314031619460948493819380434391509195419031)) = box27758_9_gram17_run0 := by decide +kernel

private def box27758_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram17_run0.bind (run row27758Orientation.signs 19 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b07270814081))).map Grid.toRows)
private def box27758_9_gram17_run32 : Option (Grid 12) := box27758_9_gram17_run32Rows.map Grid.ofRows
private theorem box27758_9_gram17_run32_eq : (box27758_9_gram17_run0.bind (run row27758Orientation.signs 19 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b07270814081)) = box27758_9_gram17_run32 := by decide +kernel

private theorem box27758_9_gram17_run : box27758_9_gram16_left.bind (run row27758Orientation.signs 51 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b0727081408180719741874187107310739571949764706276206094758473548593607270624381708187417641534180314031619460948493819380434391509195419031) = box27758_9_gram17_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b0727081408180719741874187107310739571949764706276206094758473548593607270624381708187417641534180314031619460948493819380434391509195419031 box27758_9_gram17_run0_eq (box27758_9_gram17_run32_eq)

def box27758_9_gram17 : Tree 12 := .close 51 0xb087b0855074b054b07340818541b5908490b980b480b970754087107310b073b0727081408180719741874187107310739571949764706276206094758473548593607270624381708187417641534180314031619460948493819380434391509195419031
private theorem box27758_9_gram17_checked : box27758_9_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram17_run (by decide +kernel)

private def box27758_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram16_right.bind (run row27758Orientation.signs 32 0x85baa82121808271a26182612180b58482618541b48021608230609440813261849021606094b0838643b07270814081874180318490a1656594619481938043439195419031))).map Grid.toRows)
private def box27758_9_gram18_run0 : Option (Grid 12) := box27758_9_gram18_run0Rows.map Grid.ofRows
private theorem box27758_9_gram18_run0_eq : (box27758_9_gram16_right.bind (run row27758Orientation.signs 32 0x85baa82121808271a26182612180b58482618541b48021608230609440813261849021606094b0838643b07270814081874180318490a1656594619481938043439195419031)) = box27758_9_gram18_run0 := by decide +kernel

private def box27758_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram18_run0.bind (run row27758Orientation.signs 3 0x85baa8212180))).map Grid.toRows)
private def box27758_9_gram18_run32 : Option (Grid 12) := box27758_9_gram18_run32Rows.map Grid.ofRows
private theorem box27758_9_gram18_run32_eq : (box27758_9_gram18_run0.bind (run row27758Orientation.signs 3 0x85baa8212180)) = box27758_9_gram18_run32 := by decide +kernel

private theorem box27758_9_gram18_run : box27758_9_gram16_right.bind (run row27758Orientation.signs 35 0x85baa82121808271a26182612180b58482618541b48021608230609440813261849021606094b0838643b07270814081874180318490a1656594619481938043439195419031) = box27758_9_gram18_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x85baa82121808271a26182612180b58482618541b48021608230609440813261849021606094b0838643b07270814081874180318490a1656594619481938043439195419031 box27758_9_gram18_run0_eq (box27758_9_gram18_run32_eq)

def box27758_9_gram18 : Tree 12 := .close 35 0x85baa82121808271a26182612180b58482618541b48021608230609440813261849021606094b0838643b07270814081874180318490a1656594619481938043439195419031
private theorem box27758_9_gram18_checked : box27758_9_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram18_run (by decide +kernel)

def box27758_9_gram16 : Tree 12 := .split 0 0x0 1 9 (149372964888504) box27758_9_gram17 box27758_9_gram18
private theorem box27758_9_gram16_checked : box27758_9_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram16_run box27758_9_gram16_left_eq box27758_9_gram16_right_eq box27758_9_gram17_checked box27758_9_gram18_checked

def box27758_9_gram12 : Tree 12 := .split 5 0x40317381438181934391 4 6 (-140016987361937) box27758_9_gram13 box27758_9_gram16
private theorem box27758_9_gram12_checked : box27758_9_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram12_run box27758_9_gram12_left_eq box27758_9_gram12_right_eq box27758_9_gram13_checked box27758_9_gram16_checked

private def box27758_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram11_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380434391))).map Grid.toRows)
private def box27758_9_gram19_run0 : Option (Grid 12) := box27758_9_gram19_run0Rows.map Grid.ofRows
private theorem box27758_9_gram19_run0_eq : (box27758_9_gram11_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380434391)) = box27758_9_gram19_run0 := by decide +kernel

private theorem box27758_9_gram19_run : box27758_9_gram11_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380434391) = box27758_9_gram19_run0 :=
  box27758_9_gram19_run0_eq

private def box27758_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram19_run0 0 0 4 6 (-140016987361937) false).map Grid.toRows)
private def box27758_9_gram19_left : Option (Grid 12) := box27758_9_gram19_leftRows.map Grid.ofRows
private theorem box27758_9_gram19_left_eq : splitChild? row27758Orientation.signs box27758_9_gram19_run0 0 0 4 6 (-140016987361937) false = box27758_9_gram19_left := by decide +kernel

private def box27758_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram19_run0 0 0 4 6 (-140016987361937) true).map Grid.toRows)
private def box27758_9_gram19_right : Option (Grid 12) := box27758_9_gram19_rightRows.map Grid.ofRows
private theorem box27758_9_gram19_right_eq : splitChild? row27758Orientation.signs box27758_9_gram19_run0 0 0 4 6 (-140016987361937) true = box27758_9_gram19_right := by decide +kernel

private def box27758_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram19_left.bind (run row27758Orientation.signs 2 0x61206094))).map Grid.toRows)
private def box27758_9_gram20_run0 : Option (Grid 12) := box27758_9_gram20_run0Rows.map Grid.ofRows
private theorem box27758_9_gram20_run0_eq : (box27758_9_gram19_left.bind (run row27758Orientation.signs 2 0x61206094)) = box27758_9_gram20_run0 := by decide +kernel

private theorem box27758_9_gram20_run : box27758_9_gram19_left.bind (run row27758Orientation.signs 2 0x61206094) = box27758_9_gram20_run0 :=
  box27758_9_gram20_run0_eq

private def box27758_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram20_run0 0 0 1 9 (188112483101395) false).map Grid.toRows)
private def box27758_9_gram20_left : Option (Grid 12) := box27758_9_gram20_leftRows.map Grid.ofRows
private theorem box27758_9_gram20_left_eq : splitChild? row27758Orientation.signs box27758_9_gram20_run0 0 0 1 9 (188112483101395) false = box27758_9_gram20_left := by decide +kernel

private def box27758_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram20_run0 0 0 1 9 (188112483101395) true).map Grid.toRows)
private def box27758_9_gram20_right : Option (Grid 12) := box27758_9_gram20_rightRows.map Grid.ofRows
private theorem box27758_9_gram20_right_eq : splitChild? row27758Orientation.signs box27758_9_gram20_run0 0 0 1 9 (188112483101395) true = box27758_9_gram20_right := by decide +kernel

private def box27758_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram20_left.bind (run row27758Orientation.signs 24 0x85bab563b671a84176418541534184906120b3986094b9844381408180318490a465a16565946194b184819395419031))).map Grid.toRows)
private def box27758_9_gram21_run0 : Option (Grid 12) := box27758_9_gram21_run0Rows.map Grid.ofRows
private theorem box27758_9_gram21_run0_eq : (box27758_9_gram20_left.bind (run row27758Orientation.signs 24 0x85bab563b671a84176418541534184906120b3986094b9844381408180318490a465a16565946194b184819395419031)) = box27758_9_gram21_run0 := by decide +kernel

private theorem box27758_9_gram21_run : box27758_9_gram20_left.bind (run row27758Orientation.signs 24 0x85bab563b671a84176418541534184906120b3986094b9844381408180318490a465a16565946194b184819395419031) = box27758_9_gram21_run0 :=
  box27758_9_gram21_run0_eq

def box27758_9_gram21 : Tree 12 := .close 24 0x85bab563b671a84176418541534184906120b3986094b9844381408180318490a465a16565946194b184819395419031
private theorem box27758_9_gram21_checked : box27758_9_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram21_run (by decide +kernel)

private def box27758_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram20_right.bind (run row27758Orientation.signs 32 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b0728261a451a841854153417041762184908230213061203210b3986094b984a1848643438140813261803184902160a465a1656594619460948193809395419031))).map Grid.toRows)
private def box27758_9_gram22_run0 : Option (Grid 12) := box27758_9_gram22_run0Rows.map Grid.ofRows
private theorem box27758_9_gram22_run0_eq : (box27758_9_gram20_right.bind (run row27758Orientation.signs 32 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b0728261a451a841854153417041762184908230213061203210b3986094b984a1848643438140813261803184902160a465a1656594619460948193809395419031)) = box27758_9_gram22_run0 := by decide +kernel

private def box27758_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram22_run0.bind (run row27758Orientation.signs 32 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b072))).map Grid.toRows)
private def box27758_9_gram22_run32 : Option (Grid 12) := box27758_9_gram22_run32Rows.map Grid.ofRows
private theorem box27758_9_gram22_run32_eq : (box27758_9_gram22_run0.bind (run row27758Orientation.signs 32 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b072)) = box27758_9_gram22_run32 := by decide +kernel

private def box27758_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram22_run32.bind (run row27758Orientation.signs 9 0x71b8b1a5a184b593b193b983b372b2818761))).map Grid.toRows)
private def box27758_9_gram22_run64 : Option (Grid 12) := box27758_9_gram22_run64Rows.map Grid.ofRows
private theorem box27758_9_gram22_run64_eq : (box27758_9_gram22_run32.bind (run row27758Orientation.signs 9 0x71b8b1a5a184b593b193b983b372b2818761)) = box27758_9_gram22_run64 := by decide +kernel

private theorem box27758_9_gram22_run : box27758_9_gram20_right.bind (run row27758Orientation.signs 73 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b0728261a451a841854153417041762184908230213061203210b3986094b984a1848643438140813261803184902160a465a1656594619460948193809395419031) = box27758_9_gram22_run64 :=
  run_from_eq row27758Orientation.signs 32 41 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b0728261a451a841854153417041762184908230213061203210b3986094b984a1848643438140813261803184902160a465a1656594619460948193809395419031 box27758_9_gram22_run0_eq (run_from_eq row27758Orientation.signs 32 9 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b072 box27758_9_gram22_run32_eq (box27758_9_gram22_run64_eq))

def box27758_9_gram22 : Tree 12 := .close 73 0x71b8b1a5a184b593b193b983b372b2818761736182613261a4518231762121303210b398b1a5b1a4b984a184b563b6713261a45121808740b14082303210b4a8b398b1a5a485b984a1847354b083b563b0728261a451a841854153417041762184908230213061203210b3986094b984a1848643438140813261803184902160a465a1656594619460948193809395419031
private theorem box27758_9_gram22_checked : box27758_9_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram22_run (by decide +kernel)

def box27758_9_gram20 : Tree 12 := .split 2 0x61206094 1 9 (188112483101395) box27758_9_gram21 box27758_9_gram22
private theorem box27758_9_gram20_checked : box27758_9_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram20_run box27758_9_gram20_left_eq box27758_9_gram20_right_eq box27758_9_gram21_checked box27758_9_gram22_checked

private theorem box27758_9_gram23_run : box27758_9_gram19_right.bind (run row27758Orientation.signs 0 0x0) = box27758_9_gram19_right :=
  run_from_zero row27758Orientation.signs 0 box27758_9_gram19_right

private def box27758_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram19_right 0 0 1 9 (188112483101395) false).map Grid.toRows)
private def box27758_9_gram23_left : Option (Grid 12) := box27758_9_gram23_leftRows.map Grid.ofRows
private theorem box27758_9_gram23_left_eq : splitChild? row27758Orientation.signs box27758_9_gram19_right 0 0 1 9 (188112483101395) false = box27758_9_gram23_left := by decide +kernel

private def box27758_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram19_right 0 0 1 9 (188112483101395) true).map Grid.toRows)
private def box27758_9_gram23_right : Option (Grid 12) := box27758_9_gram23_rightRows.map Grid.ofRows
private theorem box27758_9_gram23_right_eq : splitChild? row27758Orientation.signs box27758_9_gram19_right 0 0 1 9 (188112483101395) true = box27758_9_gram23_right := by decide +kernel

private def box27758_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram23_left.bind (run row27758Orientation.signs 32 0x8154845185bab593a821b9802180b398b0838271a2618261b9802180b398b0838261b980864021408230b398b984326153418490b480426021606094b083b07270814081874180318490a165659461948193439195419031))).map Grid.toRows)
private def box27758_9_gram24_run0 : Option (Grid 12) := box27758_9_gram24_run0Rows.map Grid.ofRows
private theorem box27758_9_gram24_run0_eq : (box27758_9_gram23_left.bind (run row27758Orientation.signs 32 0x8154845185bab593a821b9802180b398b0838271a2618261b9802180b398b0838261b980864021408230b398b984326153418490b480426021606094b083b07270814081874180318490a165659461948193439195419031)) = box27758_9_gram24_run0 := by decide +kernel

private def box27758_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram24_run0.bind (run row27758Orientation.signs 12 0x8154845185bab593a821b9802180b398b0838271a2618261))).map Grid.toRows)
private def box27758_9_gram24_run32 : Option (Grid 12) := box27758_9_gram24_run32Rows.map Grid.ofRows
private theorem box27758_9_gram24_run32_eq : (box27758_9_gram24_run0.bind (run row27758Orientation.signs 12 0x8154845185bab593a821b9802180b398b0838271a2618261)) = box27758_9_gram24_run32 := by decide +kernel

private theorem box27758_9_gram24_run : box27758_9_gram23_left.bind (run row27758Orientation.signs 44 0x8154845185bab593a821b9802180b398b0838271a2618261b9802180b398b0838261b980864021408230b398b984326153418490b480426021606094b083b07270814081874180318490a165659461948193439195419031) = box27758_9_gram24_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x8154845185bab593a821b9802180b398b0838271a2618261b9802180b398b0838261b980864021408230b398b984326153418490b480426021606094b083b07270814081874180318490a165659461948193439195419031 box27758_9_gram24_run0_eq (box27758_9_gram24_run32_eq)

def box27758_9_gram24 : Tree 12 := .close 44 0x8154845185bab593a821b9802180b398b0838271a2618261b9802180b398b0838261b980864021408230b398b984326153418490b480426021606094b083b07270814081874180318490a165659461948193439195419031
private theorem box27758_9_gram24_checked : box27758_9_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram24_run (by decide +kernel)

private def box27758_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram23_right.bind (run row27758Orientation.signs 24 0xb398b984b480b083b0724281826185415341704184908640321043814081803184902160619460948193809395419031))).map Grid.toRows)
private def box27758_9_gram25_run0 : Option (Grid 12) := box27758_9_gram25_run0Rows.map Grid.ofRows
private theorem box27758_9_gram25_run0_eq : (box27758_9_gram23_right.bind (run row27758Orientation.signs 24 0xb398b984b480b083b0724281826185415341704184908640321043814081803184902160619460948193809395419031)) = box27758_9_gram25_run0 := by decide +kernel

private theorem box27758_9_gram25_run : box27758_9_gram23_right.bind (run row27758Orientation.signs 24 0xb398b984b480b083b0724281826185415341704184908640321043814081803184902160619460948193809395419031) = box27758_9_gram25_run0 :=
  box27758_9_gram25_run0_eq

private def box27758_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram25_run0 0 0 4 6 (-128772778220953) false).map Grid.toRows)
private def box27758_9_gram25_left : Option (Grid 12) := box27758_9_gram25_leftRows.map Grid.ofRows
private theorem box27758_9_gram25_left_eq : splitChild? row27758Orientation.signs box27758_9_gram25_run0 0 0 4 6 (-128772778220953) false = box27758_9_gram25_left := by decide +kernel

private def box27758_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_9_gram25_run0 0 0 4 6 (-128772778220953) true).map Grid.toRows)
private def box27758_9_gram25_right : Option (Grid 12) := box27758_9_gram25_rightRows.map Grid.ofRows
private theorem box27758_9_gram25_right_eq : splitChild? row27758Orientation.signs box27758_9_gram25_run0 0 0 4 6 (-128772778220953) true = box27758_9_gram25_right := by decide +kernel

private def box27758_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram25_left.bind (run row27758Orientation.signs 32 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451a84182317621b1402130321085bab1a5a1843261a451a8412180b398b984a1848261a8418641b48082302130a465a1656594619473643264b083b56365434260))).map Grid.toRows)
private def box27758_9_gram26_run0 : Option (Grid 12) := box27758_9_gram26_run0Rows.map Grid.ofRows
private theorem box27758_9_gram26_run0_eq : (box27758_9_gram25_left.bind (run row27758Orientation.signs 32 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451a84182317621b1402130321085bab1a5a1843261a451a8412180b398b984a1848261a8418641b48082302130a465a1656594619473643264b083b56365434260)) = box27758_9_gram26_run0 := by decide +kernel

private def box27758_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram26_run0.bind (run row27758Orientation.signs 29 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451))).map Grid.toRows)
private def box27758_9_gram26_run32 : Option (Grid 12) := box27758_9_gram26_run32Rows.map Grid.ofRows
private theorem box27758_9_gram26_run32_eq : (box27758_9_gram26_run0.bind (run row27758Orientation.signs 29 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451)) = box27758_9_gram26_run32 := by decide +kernel

private theorem box27758_9_gram26_run : box27758_9_gram25_left.bind (run row27758Orientation.signs 61 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451a84182317621b1402130321085bab1a5a1843261a451a8412180b398b984a1848261a8418641b48082302130a465a1656594619473643264b083b56365434260) = box27758_9_gram26_run32 :=
  run_from_eq row27758Orientation.signs 32 29 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451a84182317621b1402130321085bab1a5a1843261a451a8412180b398b984a1848261a8418641b48082302130a465a1656594619473643264b083b56365434260 box27758_9_gram26_run0_eq (box27758_9_gram26_run32_eq)

def box27758_9_gram26 : Tree 12 := .close 61 0x21b882b7b297b1a5a18497649264b593b983b372b281428187617361826132619231762121803210b287b1a5a485a184b563b67187618261a451a84182317621b1402130321085bab1a5a1843261a451a8412180b398b984a1848261a8418641b48082302130a465a1656594619473643264b083b56365434260
private theorem box27758_9_gram26_checked : box27758_9_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_9_gram26_run (by decide +kernel)

private def box27758_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_9_gram25_right.bind (run row27758Orientation.signs 17 0x845185bab563b6a8b698b398b984a861a8418641b480a465a165659463946194b083))).map Grid.toRows)
private def box27758_9_gram27_run0 : Option (Grid 12) := box27758_9_gram27_run0Rows.map Grid.ofRows
private theorem box27758_9_gram27_run0_eq : (box27758_9_gram25_right.bind (run row27758Orientation.signs 17 0x845185bab563b6a8b698b398b984a861a8418641b480a465a165659463946194b083)) = box27758_9_gram27_run0 := by decide +kernel

private theorem box27758_9_gram27_run : box27758_9_gram25_right.bind (run row27758Orientation.signs 17 0x845185bab563b6a8b698b398b984a861a8418641b480a465a165659463946194b083) = box27758_9_gram27_run0 :=
  box27758_9_gram27_run0_eq

def box27758_9_gram27 : Tree 12 := .close 17 0x845185bab563b6a8b698b398b984a861a8418641b480a465a165659463946194b083
private theorem box27758_9_gram27_checked : box27758_9_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_9_gram27_run (by decide +kernel)

def box27758_9_gram25 : Tree 12 := .split 24 0xb398b984b480b083b0724281826185415341704184908640321043814081803184902160619460948193809395419031 4 6 (-128772778220953) box27758_9_gram26 box27758_9_gram27
private theorem box27758_9_gram25_checked : box27758_9_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram25_run box27758_9_gram25_left_eq box27758_9_gram25_right_eq box27758_9_gram26_checked box27758_9_gram27_checked

def box27758_9_gram23 : Tree 12 := .split 0 0x0 1 9 (188112483101395) box27758_9_gram24 box27758_9_gram25
private theorem box27758_9_gram23_checked : box27758_9_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram23_run box27758_9_gram23_left_eq box27758_9_gram23_right_eq box27758_9_gram24_checked box27758_9_gram25_checked

def box27758_9_gram19 : Tree 12 := .split 8 0x40818490738040818031819380434391 4 6 (-140016987361937) box27758_9_gram20 box27758_9_gram23
private theorem box27758_9_gram19_checked : box27758_9_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram19_run box27758_9_gram19_left_eq box27758_9_gram19_right_eq box27758_9_gram20_checked box27758_9_gram23_checked

def box27758_9_gram11 : Tree 12 := .split 0 0x0 1 9 (168742723994950) box27758_9_gram12 box27758_9_gram19
private theorem box27758_9_gram11_checked : box27758_9_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram11_run box27758_9_gram11_left_eq box27758_9_gram11_right_eq box27758_9_gram12_checked box27758_9_gram19_checked

def box27758_9_gram7 : Tree 12 := .split 0 0x0 4 6 (-162505405643905) box27758_9_gram8 box27758_9_gram11
private theorem box27758_9_gram7_checked : box27758_9_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_9_gram7_run box27758_9_gram7_left_eq box27758_9_gram7_right_eq box27758_9_gram8_checked box27758_9_gram11_checked

def box27758_9_gram1 : Tree 12 := .split 0 0x0 1 9 (130003205782059) box27758_9_gram2 box27758_9_gram7
theorem box27758_9_gram1_checked : box27758_9_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_9_gram1_run box27758_9_gram1_left_eq box27758_9_gram1_right_eq box27758_9_gram2_checked box27758_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
