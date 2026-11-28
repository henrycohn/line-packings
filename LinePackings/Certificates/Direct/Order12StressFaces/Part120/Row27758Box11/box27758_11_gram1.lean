module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

/-! # Gram checks for row 27758 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_11_gram1_run : box27758_11_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram0_left

private def box27758_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram0_left 0 0 1 9 (131280148111517) false).map Grid.toRows)
private def box27758_11_gram1_left : Option (Grid 12) := box27758_11_gram1_leftRows.map Grid.ofRows
private theorem box27758_11_gram1_left_eq : splitChild? row27758Orientation.signs box27758_11_gram0_left 0 0 1 9 (131280148111517) false = box27758_11_gram1_left := by decide +kernel

private def box27758_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram0_left 0 0 1 9 (131280148111517) true).map Grid.toRows)
private def box27758_11_gram1_right : Option (Grid 12) := box27758_11_gram1_rightRows.map Grid.ofRows
private theorem box27758_11_gram1_right_eq : splitChild? row27758Orientation.signs box27758_11_gram0_left 0 0 1 9 (131280148111517) true = box27758_11_gram1_right := by decide +kernel

private def box27758_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram1_left.bind (run row27758Orientation.signs 6 0x905395409053439150919741))).map Grid.toRows)
private def box27758_11_gram2_run0 : Option (Grid 12) := box27758_11_gram2_run0Rows.map Grid.ofRows
private theorem box27758_11_gram2_run0_eq : (box27758_11_gram1_left.bind (run row27758Orientation.signs 6 0x905395409053439150919741)) = box27758_11_gram2_run0 := by decide +kernel

private theorem box27758_11_gram2_run : box27758_11_gram1_left.bind (run row27758Orientation.signs 6 0x905395409053439150919741) = box27758_11_gram2_run0 :=
  box27758_11_gram2_run0_eq

private def box27758_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram2_run0 0 0 4 6 (-163571857746971) false).map Grid.toRows)
private def box27758_11_gram2_left : Option (Grid 12) := box27758_11_gram2_leftRows.map Grid.ofRows
private theorem box27758_11_gram2_left_eq : splitChild? row27758Orientation.signs box27758_11_gram2_run0 0 0 4 6 (-163571857746971) false = box27758_11_gram2_left := by decide +kernel

private def box27758_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram2_run0 0 0 4 6 (-163571857746971) true).map Grid.toRows)
private def box27758_11_gram2_right : Option (Grid 12) := box27758_11_gram2_rightRows.map Grid.ofRows
private theorem box27758_11_gram2_right_eq : splitChild? row27758Orientation.signs box27758_11_gram2_run0 0 0 4 6 (-163571857746971) true = box27758_11_gram2_right := by decide +kernel

private def box27758_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram2_left.bind (run row27758Orientation.signs 15 0x971091657194619497646154915390537062534195406095436576946594))).map Grid.toRows)
private def box27758_11_gram3_run0 : Option (Grid 12) := box27758_11_gram3_run0Rows.map Grid.ofRows
private theorem box27758_11_gram3_run0_eq : (box27758_11_gram2_left.bind (run row27758Orientation.signs 15 0x971091657194619497646154915390537062534195406095436576946594)) = box27758_11_gram3_run0 := by decide +kernel

private theorem box27758_11_gram3_run : box27758_11_gram2_left.bind (run row27758Orientation.signs 15 0x971091657194619497646154915390537062534195406095436576946594) = box27758_11_gram3_run0 :=
  box27758_11_gram3_run0_eq

def box27758_11_gram3 : Tree 12 := .close 15 0x971091657194619497646154915390537062534195406095436576946594
private theorem box27758_11_gram3_checked : box27758_11_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram3_run (by decide +kernel)

private def box27758_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram2_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_11_gram4_run0 : Option (Grid 12) := box27758_11_gram4_run0Rows.map Grid.ofRows
private theorem box27758_11_gram4_run0_eq : (box27758_11_gram2_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_11_gram4_run0 := by decide +kernel

private theorem box27758_11_gram4_run : box27758_11_gram2_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_11_gram4_run0 :=
  box27758_11_gram4_run0_eq

private def box27758_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram4_run0 0 0 1 9 (92809665156422) false).map Grid.toRows)
private def box27758_11_gram4_left : Option (Grid 12) := box27758_11_gram4_leftRows.map Grid.ofRows
private theorem box27758_11_gram4_left_eq : splitChild? row27758Orientation.signs box27758_11_gram4_run0 0 0 1 9 (92809665156422) false = box27758_11_gram4_left := by decide +kernel

private def box27758_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram4_run0 0 0 1 9 (92809665156422) true).map Grid.toRows)
private def box27758_11_gram4_right : Option (Grid 12) := box27758_11_gram4_rightRows.map Grid.ofRows
private theorem box27758_11_gram4_right_eq : splitChild? row27758Orientation.signs box27758_11_gram4_run0 0 0 1 9 (92809665156422) true = box27758_11_gram4_right := by decide +kernel

private def box27758_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741))).map Grid.toRows)
private def box27758_11_gram5_run0 : Option (Grid 12) := box27758_11_gram5_run0Rows.map Grid.ofRows
private theorem box27758_11_gram5_run0_eq : (box27758_11_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741)) = box27758_11_gram5_run0 := by decide +kernel

private theorem box27758_11_gram5_run : box27758_11_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741) = box27758_11_gram5_run0 :=
  box27758_11_gram5_run0_eq

def box27758_11_gram5 : Tree 12 := .close 7 0x7062769460947054759150919741
private theorem box27758_11_gram5_checked : box27758_11_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram5_run (by decide +kernel)

private def box27758_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram4_right.bind (run row27758Orientation.signs 32 0x7694719497646072709197417620719497646072706276207694607270627091974171949764762076946072706297417694719497649741769471949764974176207194976460727620705475909764706276206094705490536072706253414031769460947054905375914391509197419541))).map Grid.toRows)
private def box27758_11_gram6_run0 : Option (Grid 12) := box27758_11_gram6_run0Rows.map Grid.ofRows
private theorem box27758_11_gram6_run0_eq : (box27758_11_gram4_right.bind (run row27758Orientation.signs 32 0x7694719497646072709197417620719497646072706276207694607270627091974171949764762076946072706297417694719497649741769471949764974176207194976460727620705475909764706276206094705490536072706253414031769460947054905375914391509197419541)) = box27758_11_gram6_run0 := by decide +kernel

private def box27758_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram6_run0.bind (run row27758Orientation.signs 26 0x76947194976460727091974176207194976460727062762076946072706270919741719497647620769460727062974176947194))).map Grid.toRows)
private def box27758_11_gram6_run32 : Option (Grid 12) := box27758_11_gram6_run32Rows.map Grid.ofRows
private theorem box27758_11_gram6_run32_eq : (box27758_11_gram6_run0.bind (run row27758Orientation.signs 26 0x76947194976460727091974176207194976460727062762076946072706270919741719497647620769460727062974176947194)) = box27758_11_gram6_run32 := by decide +kernel

private theorem box27758_11_gram6_run : box27758_11_gram4_right.bind (run row27758Orientation.signs 58 0x7694719497646072709197417620719497646072706276207694607270627091974171949764762076946072706297417694719497649741769471949764974176207194976460727620705475909764706276206094705490536072706253414031769460947054905375914391509197419541) = box27758_11_gram6_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0x7694719497646072709197417620719497646072706276207694607270627091974171949764762076946072706297417694719497649741769471949764974176207194976460727620705475909764706276206094705490536072706253414031769460947054905375914391509197419541 box27758_11_gram6_run0_eq (box27758_11_gram6_run32_eq)

private def box27758_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram6_run32 0 0 4 6 (-141247229609603) false).map Grid.toRows)
private def box27758_11_gram6_left : Option (Grid 12) := box27758_11_gram6_leftRows.map Grid.ofRows
private theorem box27758_11_gram6_left_eq : splitChild? row27758Orientation.signs box27758_11_gram6_run32 0 0 4 6 (-141247229609603) false = box27758_11_gram6_left := by decide +kernel

private def box27758_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram6_run32 0 0 4 6 (-141247229609603) true).map Grid.toRows)
private def box27758_11_gram6_right : Option (Grid 12) := box27758_11_gram6_rightRows.map Grid.ofRows
private theorem box27758_11_gram6_right_eq : splitChild? row27758Orientation.signs box27758_11_gram6_run32 0 0 4 6 (-141247229609603) true = box27758_11_gram6_right := by decide +kernel

private def box27758_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram6_left.bind (run row27758Orientation.signs 14 0x76212190216092506120529721975296927676946194609491749764))).map Grid.toRows)
private def box27758_11_gram7_run0 : Option (Grid 12) := box27758_11_gram7_run0Rows.map Grid.ofRows
private theorem box27758_11_gram7_run0_eq : (box27758_11_gram6_left.bind (run row27758Orientation.signs 14 0x76212190216092506120529721975296927676946194609491749764)) = box27758_11_gram7_run0 := by decide +kernel

private theorem box27758_11_gram7_run : box27758_11_gram6_left.bind (run row27758Orientation.signs 14 0x76212190216092506120529721975296927676946194609491749764) = box27758_11_gram7_run0 :=
  box27758_11_gram7_run0_eq

def box27758_11_gram7 : Tree 12 := .close 14 0x76212190216092506120529721975296927676946194609491749764
private theorem box27758_11_gram7_checked : box27758_11_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram7_run (by decide +kernel)

private def box27758_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram6_right.bind (run row27758Orientation.signs 13 0x9710706270919071974176947194609491749764706297417620))).map Grid.toRows)
private def box27758_11_gram8_run0 : Option (Grid 12) := box27758_11_gram8_run0Rows.map Grid.ofRows
private theorem box27758_11_gram8_run0_eq : (box27758_11_gram6_right.bind (run row27758Orientation.signs 13 0x9710706270919071974176947194609491749764706297417620)) = box27758_11_gram8_run0 := by decide +kernel

private theorem box27758_11_gram8_run : box27758_11_gram6_right.bind (run row27758Orientation.signs 13 0x9710706270919071974176947194609491749764706297417620) = box27758_11_gram8_run0 :=
  box27758_11_gram8_run0_eq

def box27758_11_gram8 : Tree 12 := .close 13 0x9710706270919071974176947194609491749764706297417620
private theorem box27758_11_gram8_checked : box27758_11_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram8_run (by decide +kernel)

def box27758_11_gram6 : Tree 12 := .split 58 0x7694719497646072709197417620719497646072706276207694607270627091974171949764762076946072706297417694719497649741769471949764974176207194976460727620705475909764706276206094705490536072706253414031769460947054905375914391509197419541 4 6 (-141247229609603) box27758_11_gram7 box27758_11_gram8
private theorem box27758_11_gram6_checked : box27758_11_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram6_run box27758_11_gram6_left_eq box27758_11_gram6_right_eq box27758_11_gram7_checked box27758_11_gram8_checked

def box27758_11_gram4 : Tree 12 := .split 1 0x9764 1 9 (92809665156422) box27758_11_gram5 box27758_11_gram6
private theorem box27758_11_gram4_checked : box27758_11_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram4_run box27758_11_gram4_left_eq box27758_11_gram4_right_eq box27758_11_gram5_checked box27758_11_gram6_checked

def box27758_11_gram2 : Tree 12 := .split 6 0x905395409053439150919741 4 6 (-163571857746971) box27758_11_gram3 box27758_11_gram4
private theorem box27758_11_gram2_checked : box27758_11_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram2_run box27758_11_gram2_left_eq box27758_11_gram2_right_eq box27758_11_gram3_checked box27758_11_gram4_checked

private theorem box27758_11_gram9_run : box27758_11_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram1_right

private def box27758_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram1_right 0 0 4 6 (-163571857746971) false).map Grid.toRows)
private def box27758_11_gram9_left : Option (Grid 12) := box27758_11_gram9_leftRows.map Grid.ofRows
private theorem box27758_11_gram9_left_eq : splitChild? row27758Orientation.signs box27758_11_gram1_right 0 0 4 6 (-163571857746971) false = box27758_11_gram9_left := by decide +kernel

private def box27758_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram1_right 0 0 4 6 (-163571857746971) true).map Grid.toRows)
private def box27758_11_gram9_right : Option (Grid 12) := box27758_11_gram9_rightRows.map Grid.ofRows
private theorem box27758_11_gram9_right_eq : splitChild? row27758Orientation.signs box27758_11_gram1_right 0 0 4 6 (-163571857746971) true = box27758_11_gram9_right := by decide +kernel

private def box27758_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram9_left.bind (run row27758Orientation.signs 4 0xa154a46576946594))).map Grid.toRows)
private def box27758_11_gram10_run0 : Option (Grid 12) := box27758_11_gram10_run0Rows.map Grid.ofRows
private theorem box27758_11_gram10_run0_eq : (box27758_11_gram9_left.bind (run row27758Orientation.signs 4 0xa154a46576946594)) = box27758_11_gram10_run0 := by decide +kernel

private theorem box27758_11_gram10_run : box27758_11_gram9_left.bind (run row27758Orientation.signs 4 0xa154a46576946594) = box27758_11_gram10_run0 :=
  box27758_11_gram10_run0_eq

private def box27758_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram10_run0 0 0 1 9 (169750631066612) false).map Grid.toRows)
private def box27758_11_gram10_left : Option (Grid 12) := box27758_11_gram10_leftRows.map Grid.ofRows
private theorem box27758_11_gram10_left_eq : splitChild? row27758Orientation.signs box27758_11_gram10_run0 0 0 1 9 (169750631066612) false = box27758_11_gram10_left := by decide +kernel

private def box27758_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram10_run0 0 0 1 9 (169750631066612) true).map Grid.toRows)
private def box27758_11_gram10_right : Option (Grid 12) := box27758_11_gram10_rightRows.map Grid.ofRows
private theorem box27758_11_gram10_right_eq : splitChild? row27758Orientation.signs box27758_11_gram10_run0 0 0 1 9 (169750631066612) true = box27758_11_gram10_right := by decide +kernel

private def box27758_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram10_left.bind (run row27758Orientation.signs 15 0x85bab563b6715361a8418541b1a563956195b1a465946194a18481939541))).map Grid.toRows)
private def box27758_11_gram11_run0 : Option (Grid 12) := box27758_11_gram11_run0Rows.map Grid.ofRows
private theorem box27758_11_gram11_run0_eq : (box27758_11_gram10_left.bind (run row27758Orientation.signs 15 0x85bab563b6715361a8418541b1a563956195b1a465946194a18481939541)) = box27758_11_gram11_run0 := by decide +kernel

private theorem box27758_11_gram11_run : box27758_11_gram10_left.bind (run row27758Orientation.signs 15 0x85bab563b6715361a8418541b1a563956195b1a465946194a18481939541) = box27758_11_gram11_run0 :=
  box27758_11_gram11_run0_eq

def box27758_11_gram11 : Tree 12 := .close 15 0x85bab563b6715361a8418541b1a563956195b1a465946194a18481939541
private theorem box27758_11_gram11_checked : box27758_11_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram11_run (by decide +kernel)

private def box27758_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram10_right.bind (run row27758Orientation.signs 17 0x90844081845185bab5a4b4a8a8418490a15440818031a46565948193809195419031))).map Grid.toRows)
private def box27758_11_gram12_run0 : Option (Grid 12) := box27758_11_gram12_run0Rows.map Grid.ofRows
private theorem box27758_11_gram12_run0_eq : (box27758_11_gram10_right.bind (run row27758Orientation.signs 17 0x90844081845185bab5a4b4a8a8418490a15440818031a46565948193809195419031)) = box27758_11_gram12_run0 := by decide +kernel

private theorem box27758_11_gram12_run : box27758_11_gram10_right.bind (run row27758Orientation.signs 17 0x90844081845185bab5a4b4a8a8418490a15440818031a46565948193809195419031) = box27758_11_gram12_run0 :=
  box27758_11_gram12_run0_eq

def box27758_11_gram12 : Tree 12 := .close 17 0x90844081845185bab5a4b4a8a8418490a15440818031a46565948193809195419031
private theorem box27758_11_gram12_checked : box27758_11_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram12_run (by decide +kernel)

def box27758_11_gram10 : Tree 12 := .split 4 0xa154a46576946594 1 9 (169750631066612) box27758_11_gram11 box27758_11_gram12
private theorem box27758_11_gram10_checked : box27758_11_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram10_run box27758_11_gram10_left_eq box27758_11_gram10_right_eq box27758_11_gram11_checked box27758_11_gram12_checked

private theorem box27758_11_gram13_run : box27758_11_gram9_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram9_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram9_right

private def box27758_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram9_right 0 0 1 9 (169750631066612) false).map Grid.toRows)
private def box27758_11_gram13_left : Option (Grid 12) := box27758_11_gram13_leftRows.map Grid.ofRows
private theorem box27758_11_gram13_left_eq : splitChild? row27758Orientation.signs box27758_11_gram9_right 0 0 1 9 (169750631066612) false = box27758_11_gram13_left := by decide +kernel

private def box27758_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram9_right 0 0 1 9 (169750631066612) true).map Grid.toRows)
private def box27758_11_gram13_right : Option (Grid 12) := box27758_11_gram13_rightRows.map Grid.ofRows
private theorem box27758_11_gram13_right_eq : splitChild? row27758Orientation.signs box27758_11_gram9_right 0 0 1 9 (169750631066612) true = box27758_11_gram13_right := by decide +kernel

private def box27758_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram13_left.bind (run row27758Orientation.signs 5 0x53414031438181934391))).map Grid.toRows)
private def box27758_11_gram14_run0 : Option (Grid 12) := box27758_11_gram14_run0Rows.map Grid.ofRows
private theorem box27758_11_gram14_run0_eq : (box27758_11_gram13_left.bind (run row27758Orientation.signs 5 0x53414031438181934391)) = box27758_11_gram14_run0 := by decide +kernel

private theorem box27758_11_gram14_run : box27758_11_gram13_left.bind (run row27758Orientation.signs 5 0x53414031438181934391) = box27758_11_gram14_run0 :=
  box27758_11_gram14_run0_eq

private def box27758_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram14_run0 0 0 4 6 (-141247229609603) false).map Grid.toRows)
private def box27758_11_gram14_left : Option (Grid 12) := box27758_11_gram14_leftRows.map Grid.ofRows
private theorem box27758_11_gram14_left_eq : splitChild? row27758Orientation.signs box27758_11_gram14_run0 0 0 4 6 (-141247229609603) false = box27758_11_gram14_left := by decide +kernel

private def box27758_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram14_run0 0 0 4 6 (-141247229609603) true).map Grid.toRows)
private def box27758_11_gram14_right : Option (Grid 12) := box27758_11_gram14_rightRows.map Grid.ofRows
private theorem box27758_11_gram14_right_eq : splitChild? row27758Orientation.signs box27758_11_gram14_run0 0 0 4 6 (-141247229609603) true = box27758_11_gram14_right := by decide +kernel

private def box27758_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram14_left.bind (run row27758Orientation.signs 2 0xa1646194))).map Grid.toRows)
private def box27758_11_gram15_run0 : Option (Grid 12) := box27758_11_gram15_run0Rows.map Grid.ofRows
private theorem box27758_11_gram15_run0_eq : (box27758_11_gram14_left.bind (run row27758Orientation.signs 2 0xa1646194)) = box27758_11_gram15_run0 := by decide +kernel

private theorem box27758_11_gram15_run : box27758_11_gram14_left.bind (run row27758Orientation.signs 2 0xa1646194) = box27758_11_gram15_run0 :=
  box27758_11_gram15_run0_eq

private def box27758_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram15_run0 0 0 1 9 (150515389589064) false).map Grid.toRows)
private def box27758_11_gram15_left : Option (Grid 12) := box27758_11_gram15_leftRows.map Grid.ofRows
private theorem box27758_11_gram15_left_eq : splitChild? row27758Orientation.signs box27758_11_gram15_run0 0 0 1 9 (150515389589064) false = box27758_11_gram15_left := by decide +kernel

private def box27758_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram15_run0 0 0 1 9 (150515389589064) true).map Grid.toRows)
private def box27758_11_gram15_right : Option (Grid 12) := box27758_11_gram15_rightRows.map Grid.ofRows
private theorem box27758_11_gram15_right_eq : splitChild? row27758Orientation.signs box27758_11_gram15_run0 0 0 1 9 (150515389589064) true = box27758_11_gram15_right := by decide +kernel

private def box27758_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram15_left.bind (run row27758Orientation.signs 11 0x60946072708187417641403161948193804343919031))).map Grid.toRows)
private def box27758_11_gram16_run0 : Option (Grid 12) := box27758_11_gram16_run0Rows.map Grid.ofRows
private theorem box27758_11_gram16_run0_eq : (box27758_11_gram15_left.bind (run row27758Orientation.signs 11 0x60946072708187417641403161948193804343919031)) = box27758_11_gram16_run0 := by decide +kernel

private theorem box27758_11_gram16_run : box27758_11_gram15_left.bind (run row27758Orientation.signs 11 0x60946072708187417641403161948193804343919031) = box27758_11_gram16_run0 :=
  box27758_11_gram16_run0_eq

def box27758_11_gram16 : Tree 12 := .close 11 0x60946072708187417641403161948193804343919031
private theorem box27758_11_gram16_checked : box27758_11_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram16_run (by decide +kernel)

private def box27758_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram15_right.bind (run row27758Orientation.signs 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031))).map Grid.toRows)
private def box27758_11_gram17_run0 : Option (Grid 12) := box27758_11_gram17_run0Rows.map Grid.ofRows
private theorem box27758_11_gram17_run0_eq : (box27758_11_gram15_right.bind (run row27758Orientation.signs 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031)) = box27758_11_gram17_run0 := by decide +kernel

private theorem box27758_11_gram17_run : box27758_11_gram15_right.bind (run row27758Orientation.signs 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031) = box27758_11_gram17_run0 :=
  box27758_11_gram17_run0_eq

def box27758_11_gram17 : Tree 12 := .close 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031
private theorem box27758_11_gram17_checked : box27758_11_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram17_run (by decide +kernel)

def box27758_11_gram15 : Tree 12 := .split 2 0xa1646194 1 9 (150515389589064) box27758_11_gram16 box27758_11_gram17
private theorem box27758_11_gram15_checked : box27758_11_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram15_run box27758_11_gram15_left_eq box27758_11_gram15_right_eq box27758_11_gram16_checked box27758_11_gram17_checked

private theorem box27758_11_gram18_run : box27758_11_gram14_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram14_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram14_right

private def box27758_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram14_right 0 0 1 9 (150515389589064) false).map Grid.toRows)
private def box27758_11_gram18_left : Option (Grid 12) := box27758_11_gram18_leftRows.map Grid.ofRows
private theorem box27758_11_gram18_left_eq : splitChild? row27758Orientation.signs box27758_11_gram14_right 0 0 1 9 (150515389589064) false = box27758_11_gram18_left := by decide +kernel

private def box27758_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram14_right 0 0 1 9 (150515389589064) true).map Grid.toRows)
private def box27758_11_gram18_right : Option (Grid 12) := box27758_11_gram18_rightRows.map Grid.ofRows
private theorem box27758_11_gram18_right_eq : splitChild? row27758Orientation.signs box27758_11_gram14_right 0 0 1 9 (150515389589064) true = box27758_11_gram18_right := by decide +kernel

private def box27758_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram18_left.bind (run row27758Orientation.signs 23 0x76206094706270814031874060946072706284918091438170818741764180314031619460948193804343919031))).map Grid.toRows)
private def box27758_11_gram19_run0 : Option (Grid 12) := box27758_11_gram19_run0Rows.map Grid.ofRows
private theorem box27758_11_gram19_run0_eq : (box27758_11_gram18_left.bind (run row27758Orientation.signs 23 0x76206094706270814031874060946072706284918091438170818741764180314031619460948193804343919031)) = box27758_11_gram19_run0 := by decide +kernel

private theorem box27758_11_gram19_run : box27758_11_gram18_left.bind (run row27758Orientation.signs 23 0x76206094706270814031874060946072706284918091438170818741764180314031619460948193804343919031) = box27758_11_gram19_run0 :=
  box27758_11_gram19_run0_eq

private def box27758_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram19_run0 0 0 4 6 (-130084915540919) false).map Grid.toRows)
private def box27758_11_gram19_left : Option (Grid 12) := box27758_11_gram19_leftRows.map Grid.ofRows
private theorem box27758_11_gram19_left_eq : splitChild? row27758Orientation.signs box27758_11_gram19_run0 0 0 4 6 (-130084915540919) false = box27758_11_gram19_left := by decide +kernel

private def box27758_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram19_run0 0 0 4 6 (-130084915540919) true).map Grid.toRows)
private def box27758_11_gram19_right : Option (Grid 12) := box27758_11_gram19_rightRows.map Grid.ofRows
private theorem box27758_11_gram19_right_eq : splitChild? row27758Orientation.signs box27758_11_gram19_run0 0 0 4 6 (-130084915540919) true = box27758_11_gram19_right := by decide +kernel

private def box27758_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram19_left.bind (run row27758Orientation.signs 3 0x409660727641))).map Grid.toRows)
private def box27758_11_gram20_run0 : Option (Grid 12) := box27758_11_gram20_run0Rows.map Grid.ofRows
private theorem box27758_11_gram20_run0_eq : (box27758_11_gram19_left.bind (run row27758Orientation.signs 3 0x409660727641)) = box27758_11_gram20_run0 := by decide +kernel

private theorem box27758_11_gram20_run : box27758_11_gram19_left.bind (run row27758Orientation.signs 3 0x409660727641) = box27758_11_gram20_run0 :=
  box27758_11_gram20_run0_eq

def box27758_11_gram20 : Tree 12 := .close 3 0x409660727641
private theorem box27758_11_gram20_checked : box27758_11_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram20_run (by decide +kernel)

private def box27758_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram19_right.bind (run row27758Orientation.signs 10 0x7610607270627091974176417194619460949764))).map Grid.toRows)
private def box27758_11_gram21_run0 : Option (Grid 12) := box27758_11_gram21_run0Rows.map Grid.ofRows
private theorem box27758_11_gram21_run0_eq : (box27758_11_gram19_right.bind (run row27758Orientation.signs 10 0x7610607270627091974176417194619460949764)) = box27758_11_gram21_run0 := by decide +kernel

private theorem box27758_11_gram21_run : box27758_11_gram19_right.bind (run row27758Orientation.signs 10 0x7610607270627091974176417194619460949764) = box27758_11_gram21_run0 :=
  box27758_11_gram21_run0_eq

def box27758_11_gram21 : Tree 12 := .close 10 0x7610607270627091974176417194619460949764
private theorem box27758_11_gram21_checked : box27758_11_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram21_run (by decide +kernel)

def box27758_11_gram19 : Tree 12 := .split 23 0x76206094706270814031874060946072706284918091438170818741764180314031619460948193804343919031 4 6 (-130084915540919) box27758_11_gram20 box27758_11_gram21
private theorem box27758_11_gram19_checked : box27758_11_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram19_run box27758_11_gram19_left_eq box27758_11_gram19_right_eq box27758_11_gram20_checked box27758_11_gram21_checked

private def box27758_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram18_right.bind (run row27758Orientation.signs 32 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264b08342602160b3986094b98475844281408152618541534184902160823060948643b07243817081408187418031a16565946194849381934391809195419031))).map Grid.toRows)
private def box27758_11_gram22_run0 : Option (Grid 12) := box27758_11_gram22_run0Rows.map Grid.ofRows
private theorem box27758_11_gram22_run0_eq : (box27758_11_gram18_right.bind (run row27758Orientation.signs 32 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264b08342602160b3986094b98475844281408152618541534184902160823060948643b07243817081408187418031a16565946194849381934391809195419031)) = box27758_11_gram22_run0 := by decide +kernel

private def box27758_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram22_run0.bind (run row27758Orientation.signs 17 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264))).map Grid.toRows)
private def box27758_11_gram22_run32 : Option (Grid 12) := box27758_11_gram22_run32Rows.map Grid.ofRows
private theorem box27758_11_gram22_run32_eq : (box27758_11_gram22_run0.bind (run row27758Orientation.signs 17 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264)) = box27758_11_gram22_run32 := by decide +kernel

private theorem box27758_11_gram22_run : box27758_11_gram18_right.bind (run row27758Orientation.signs 49 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264b08342602160b3986094b98475844281408152618541534184902160823060948643b07243817081408187418031a16565946194849381934391809195419031) = box27758_11_gram22_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264b08342602160b3986094b98475844281408152618541534184902160823060948643b07243817081408187418031a16565946194849381934391809195419031 box27758_11_gram22_run0_eq (box27758_11_gram22_run32_eq)

def box27758_11_gram22 : Tree 12 := .close 49 0x85bab593a8218271a261b9802180b0838261b3988296b9849253b480321052749264b08342602160b3986094b98475844281408152618541534184902160823060948643b07243817081408187418031a16565946194849381934391809195419031
private theorem box27758_11_gram22_checked : box27758_11_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram22_run (by decide +kernel)

def box27758_11_gram18 : Tree 12 := .split 0 0x0 1 9 (150515389589064) box27758_11_gram19 box27758_11_gram22
private theorem box27758_11_gram18_checked : box27758_11_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram18_run box27758_11_gram18_left_eq box27758_11_gram18_right_eq box27758_11_gram19_checked box27758_11_gram22_checked

def box27758_11_gram14 : Tree 12 := .split 5 0x53414031438181934391 4 6 (-141247229609603) box27758_11_gram15 box27758_11_gram18
private theorem box27758_11_gram14_checked : box27758_11_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram14_run box27758_11_gram14_left_eq box27758_11_gram14_right_eq box27758_11_gram15_checked box27758_11_gram18_checked

private def box27758_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram13_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380919541))).map Grid.toRows)
private def box27758_11_gram23_run0 : Option (Grid 12) := box27758_11_gram23_run0Rows.map Grid.ofRows
private theorem box27758_11_gram23_run0_eq : (box27758_11_gram13_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380919541)) = box27758_11_gram23_run0 := by decide +kernel

private theorem box27758_11_gram23_run : box27758_11_gram13_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380919541) = box27758_11_gram23_run0 :=
  box27758_11_gram23_run0_eq

private def box27758_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram23_run0 0 0 4 6 (-141247229609603) false).map Grid.toRows)
private def box27758_11_gram23_left : Option (Grid 12) := box27758_11_gram23_leftRows.map Grid.ofRows
private theorem box27758_11_gram23_left_eq : splitChild? row27758Orientation.signs box27758_11_gram23_run0 0 0 4 6 (-141247229609603) false = box27758_11_gram23_left := by decide +kernel

private def box27758_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram23_run0 0 0 4 6 (-141247229609603) true).map Grid.toRows)
private def box27758_11_gram23_right : Option (Grid 12) := box27758_11_gram23_rightRows.map Grid.ofRows
private theorem box27758_11_gram23_right_eq : splitChild? row27758Orientation.signs box27758_11_gram23_run0 0 0 4 6 (-141247229609603) true = box27758_11_gram23_right := by decide +kernel

private def box27758_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram23_left.bind (run row27758Orientation.signs 5 0xa841a465a16565946194))).map Grid.toRows)
private def box27758_11_gram24_run0 : Option (Grid 12) := box27758_11_gram24_run0Rows.map Grid.ofRows
private theorem box27758_11_gram24_run0_eq : (box27758_11_gram23_left.bind (run row27758Orientation.signs 5 0xa841a465a16565946194)) = box27758_11_gram24_run0 := by decide +kernel

private theorem box27758_11_gram24_run : box27758_11_gram23_left.bind (run row27758Orientation.signs 5 0xa841a465a16565946194) = box27758_11_gram24_run0 :=
  box27758_11_gram24_run0_eq

private def box27758_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram24_run0 0 0 1 9 (188985872544159) false).map Grid.toRows)
private def box27758_11_gram24_left : Option (Grid 12) := box27758_11_gram24_leftRows.map Grid.ofRows
private theorem box27758_11_gram24_left_eq : splitChild? row27758Orientation.signs box27758_11_gram24_run0 0 0 1 9 (188985872544159) false = box27758_11_gram24_left := by decide +kernel

private def box27758_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram24_run0 0 0 1 9 (188985872544159) true).map Grid.toRows)
private def box27758_11_gram24_right : Option (Grid 12) := box27758_11_gram24_rightRows.map Grid.ofRows
private theorem box27758_11_gram24_right_eq : splitChild? row27758Orientation.signs box27758_11_gram24_run0 0 0 1 9 (188985872544159) true = box27758_11_gram24_right := by decide +kernel

private def box27758_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram24_left.bind (run row27758Orientation.signs 29 0x90848451849085bab563b671764153416120b398b1a56094b984b584b184a18443814081a8418541803184906594a18481938093439195419031))).map Grid.toRows)
private def box27758_11_gram25_run0 : Option (Grid 12) := box27758_11_gram25_run0Rows.map Grid.ofRows
private theorem box27758_11_gram25_run0_eq : (box27758_11_gram24_left.bind (run row27758Orientation.signs 29 0x90848451849085bab563b671764153416120b398b1a56094b984b584b184a18443814081a8418541803184906594a18481938093439195419031)) = box27758_11_gram25_run0 := by decide +kernel

private theorem box27758_11_gram25_run : box27758_11_gram24_left.bind (run row27758Orientation.signs 29 0x90848451849085bab563b671764153416120b398b1a56094b984b584b184a18443814081a8418541803184906594a18481938093439195419031) = box27758_11_gram25_run0 :=
  box27758_11_gram25_run0_eq

def box27758_11_gram25 : Tree 12 := .close 29 0x90848451849085bab563b671764153416120b398b1a56094b984b584b184a18443814081a8418541803184906594a18481938093439195419031
private theorem box27758_11_gram25_checked : box27758_11_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram25_run (by decide +kernel)

private def box27758_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram24_right.bind (run row27758Orientation.signs 32 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341b48021303210b4a8a485b07243813261a451a841854170418490216061206094a1847354864343814081803176218490a465a165659461948193439195419031))).map Grid.toRows)
private def box27758_11_gram26_run0 : Option (Grid 12) := box27758_11_gram26_run0Rows.map Grid.ofRows
private theorem box27758_11_gram26_run0_eq : (box27758_11_gram24_right.bind (run row27758Orientation.signs 32 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341b48021303210b4a8a485b07243813261a451a841854170418490216061206094a1847354864343814081803176218490a465a165659461948193439195419031)) = box27758_11_gram26_run0 := by decide +kernel

private def box27758_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram26_run0.bind (run row27758Orientation.signs 32 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341))).map Grid.toRows)
private def box27758_11_gram26_run32 : Option (Grid 12) := box27758_11_gram26_run32Rows.map Grid.ofRows
private theorem box27758_11_gram26_run32_eq : (box27758_11_gram26_run0.bind (run row27758Orientation.signs 32 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341)) = box27758_11_gram26_run32 := by decide +kernel

private def box27758_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram26_run32.bind (run row27758Orientation.signs 5 0x85bab593b983b372b281))).map Grid.toRows)
private def box27758_11_gram26_run64 : Option (Grid 12) := box27758_11_gram26_run64Rows.map Grid.ofRows
private theorem box27758_11_gram26_run64_eq : (box27758_11_gram26_run32.bind (run row27758Orientation.signs 5 0x85bab593b983b372b281)) = box27758_11_gram26_run64 := by decide +kernel

private theorem box27758_11_gram26_run : box27758_11_gram24_right.bind (run row27758Orientation.signs 69 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341b48021303210b4a8a485b07243813261a451a841854170418490216061206094a1847354864343814081803176218490a465a165659461948193439195419031) = box27758_11_gram26_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341b48021303210b4a8a485b07243813261a451a841854170418490216061206094a1847354864343814081803176218490a465a165659461948193439195419031 box27758_11_gram26_run0_eq (run_from_eq row27758Orientation.signs 32 5 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341 box27758_11_gram26_run32_eq (box27758_11_gram26_run64_eq))

def box27758_11_gram26 : Tree 12 := .close 69 0x85bab593b983b372b2817361826132618231762121303210b1a5a184b563b6713261a451218082303210b1a5b1a4a184b563b6718261a451823021303210b398b1a4b984a18432615341b48021303210b4a8a485b07243813261a451a841854170418490216061206094a1847354864343814081803176218490a465a165659461948193439195419031
private theorem box27758_11_gram26_checked : box27758_11_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram26_run (by decide +kernel)

def box27758_11_gram24 : Tree 12 := .split 5 0xa841a465a16565946194 1 9 (188985872544159) box27758_11_gram25 box27758_11_gram26
private theorem box27758_11_gram24_checked : box27758_11_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram24_run box27758_11_gram24_left_eq box27758_11_gram24_right_eq box27758_11_gram25_checked box27758_11_gram26_checked

private theorem box27758_11_gram27_run : box27758_11_gram23_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram23_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram23_right

private def box27758_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram23_right 0 0 1 9 (188985872544159) false).map Grid.toRows)
private def box27758_11_gram27_left : Option (Grid 12) := box27758_11_gram27_leftRows.map Grid.ofRows
private theorem box27758_11_gram27_left_eq : splitChild? row27758Orientation.signs box27758_11_gram23_right 0 0 1 9 (188985872544159) false = box27758_11_gram27_left := by decide +kernel

private def box27758_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram23_right 0 0 1 9 (188985872544159) true).map Grid.toRows)
private def box27758_11_gram27_right : Option (Grid 12) := box27758_11_gram27_rightRows.map Grid.ofRows
private theorem box27758_11_gram27_right_eq : splitChild? row27758Orientation.signs box27758_11_gram23_right 0 0 1 9 (188985872544159) true = box27758_11_gram27_right := by decide +kernel

private def box27758_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram27_left.bind (run row27758Orientation.signs 28 0xb0838230b398b98432615341b4802140b0834381854184904260b3986094b984b07270814081874180318490619481938093439195419031))).map Grid.toRows)
private def box27758_11_gram28_run0 : Option (Grid 12) := box27758_11_gram28_run0Rows.map Grid.ofRows
private theorem box27758_11_gram28_run0_eq : (box27758_11_gram27_left.bind (run row27758Orientation.signs 28 0xb0838230b398b98432615341b4802140b0834381854184904260b3986094b984b07270814081874180318490619481938093439195419031)) = box27758_11_gram28_run0 := by decide +kernel

private theorem box27758_11_gram28_run : box27758_11_gram27_left.bind (run row27758Orientation.signs 28 0xb0838230b398b98432615341b4802140b0834381854184904260b3986094b984b07270814081874180318490619481938093439195419031) = box27758_11_gram28_run0 :=
  box27758_11_gram28_run0_eq

private def box27758_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram28_run0 0 0 4 6 (-130084915540919) false).map Grid.toRows)
private def box27758_11_gram28_left : Option (Grid 12) := box27758_11_gram28_leftRows.map Grid.ofRows
private theorem box27758_11_gram28_left_eq : splitChild? row27758Orientation.signs box27758_11_gram28_run0 0 0 4 6 (-130084915540919) false = box27758_11_gram28_left := by decide +kernel

private def box27758_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram28_run0 0 0 4 6 (-130084915540919) true).map Grid.toRows)
private def box27758_11_gram28_right : Option (Grid 12) := box27758_11_gram28_rightRows.map Grid.ofRows
private theorem box27758_11_gram28_right_eq : splitChild? row27758Orientation.signs box27758_11_gram28_run0 0 0 4 6 (-130084915540919) true = box27758_11_gram28_right := by decide +kernel

private def box27758_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram28_left.bind (run row27758Orientation.signs 17 0x8094845185bab563b671a861a8418641b398b1a5a465a16565946194b984b184b480))).map Grid.toRows)
private def box27758_11_gram29_run0 : Option (Grid 12) := box27758_11_gram29_run0Rows.map Grid.ofRows
private theorem box27758_11_gram29_run0_eq : (box27758_11_gram28_left.bind (run row27758Orientation.signs 17 0x8094845185bab563b671a861a8418641b398b1a5a465a16565946194b984b184b480)) = box27758_11_gram29_run0 := by decide +kernel

private theorem box27758_11_gram29_run : box27758_11_gram28_left.bind (run row27758Orientation.signs 17 0x8094845185bab563b671a861a8418641b398b1a5a465a16565946194b984b184b480) = box27758_11_gram29_run0 :=
  box27758_11_gram29_run0_eq

def box27758_11_gram29 : Tree 12 := .close 17 0x8094845185bab563b671a861a8418641b398b1a5a465a16565946194b984b184b480
private theorem box27758_11_gram29_checked : box27758_11_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram29_run (by decide +kernel)

private def box27758_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram28_right.bind (run row27758Orientation.signs 27 0x85bab574a861a821b48075949764b0727081a261874176212180a1657164b08382618641654176212180b3986194b9848261b4808640))).map Grid.toRows)
private def box27758_11_gram30_run0 : Option (Grid 12) := box27758_11_gram30_run0Rows.map Grid.ofRows
private theorem box27758_11_gram30_run0_eq : (box27758_11_gram28_right.bind (run row27758Orientation.signs 27 0x85bab574a861a821b48075949764b0727081a261874176212180a1657164b08382618641654176212180b3986194b9848261b4808640)) = box27758_11_gram30_run0 := by decide +kernel

private theorem box27758_11_gram30_run : box27758_11_gram28_right.bind (run row27758Orientation.signs 27 0x85bab574a861a821b48075949764b0727081a261874176212180a1657164b08382618641654176212180b3986194b9848261b4808640) = box27758_11_gram30_run0 :=
  box27758_11_gram30_run0_eq

def box27758_11_gram30 : Tree 12 := .close 27 0x85bab574a861a821b48075949764b0727081a261874176212180a1657164b08382618641654176212180b3986194b9848261b4808640
private theorem box27758_11_gram30_checked : box27758_11_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram30_run (by decide +kernel)

def box27758_11_gram28 : Tree 12 := .split 28 0xb0838230b398b98432615341b4802140b0834381854184904260b3986094b984b07270814081874180318490619481938093439195419031 4 6 (-130084915540919) box27758_11_gram29 box27758_11_gram30
private theorem box27758_11_gram28_checked : box27758_11_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram28_run box27758_11_gram28_left_eq box27758_11_gram28_right_eq box27758_11_gram29_checked box27758_11_gram30_checked

private def box27758_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram27_right.bind (run row27758Orientation.signs 24 0xb083b398b984214082303210609443814281408182618541803184904260216086406194609481938093439195419031))).map Grid.toRows)
private def box27758_11_gram31_run0 : Option (Grid 12) := box27758_11_gram31_run0Rows.map Grid.ofRows
private theorem box27758_11_gram31_run0_eq : (box27758_11_gram27_right.bind (run row27758Orientation.signs 24 0xb083b398b984214082303210609443814281408182618541803184904260216086406194609481938093439195419031)) = box27758_11_gram31_run0 := by decide +kernel

private theorem box27758_11_gram31_run : box27758_11_gram27_right.bind (run row27758Orientation.signs 24 0xb083b398b984214082303210609443814281408182618541803184904260216086406194609481938093439195419031) = box27758_11_gram31_run0 :=
  box27758_11_gram31_run0_eq

private def box27758_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram31_run0 0 0 4 6 (-130084915540919) false).map Grid.toRows)
private def box27758_11_gram31_left : Option (Grid 12) := box27758_11_gram31_leftRows.map Grid.ofRows
private theorem box27758_11_gram31_left_eq : splitChild? row27758Orientation.signs box27758_11_gram31_run0 0 0 4 6 (-130084915540919) false = box27758_11_gram31_left := by decide +kernel

private def box27758_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram31_run0 0 0 4 6 (-130084915540919) true).map Grid.toRows)
private def box27758_11_gram31_right : Option (Grid 12) := box27758_11_gram31_rightRows.map Grid.ofRows
private theorem box27758_11_gram31_right_eq : splitChild? row27758Orientation.signs box27758_11_gram31_run0 0 0 4 6 (-130084915540919) true = box27758_11_gram31_right := by decide +kernel

private def box27758_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram31_left.bind (run row27758Orientation.signs 30 0x85bab574b48075949764b0828261a8418231762121803210a1848261a841823121303210326121808261864182302130a465a1656594619432644260))).map Grid.toRows)
private def box27758_11_gram32_run0 : Option (Grid 12) := box27758_11_gram32_run0Rows.map Grid.ofRows
private theorem box27758_11_gram32_run0_eq : (box27758_11_gram31_left.bind (run row27758Orientation.signs 30 0x85bab574b48075949764b0828261a8418231762121803210a1848261a841823121303210326121808261864182302130a465a1656594619432644260)) = box27758_11_gram32_run0 := by decide +kernel

private theorem box27758_11_gram32_run : box27758_11_gram31_left.bind (run row27758Orientation.signs 30 0x85bab574b48075949764b0828261a8418231762121803210a1848261a841823121303210326121808261864182302130a465a1656594619432644260) = box27758_11_gram32_run0 :=
  box27758_11_gram32_run0_eq

def box27758_11_gram32 : Tree 12 := .close 30 0x85bab574b48075949764b0828261a8418231762121803210a1848261a841823121303210326121808261864182302130a465a1656594619432644260
private theorem box27758_11_gram32_checked : box27758_11_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram32_run (by decide +kernel)

private def box27758_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram31_right.bind (run row27758Orientation.signs 32 0x845185bab574a861a821b48075949764b083b082a26182618231762121803210b398b287b9848764826182317621b48021803210b082826186412180a1656594619482644281826186414260))).map Grid.toRows)
private def box27758_11_gram33_run0 : Option (Grid 12) := box27758_11_gram33_run0Rows.map Grid.ofRows
private theorem box27758_11_gram33_run0_eq : (box27758_11_gram31_right.bind (run row27758Orientation.signs 32 0x845185bab574a861a821b48075949764b083b082a26182618231762121803210b398b287b9848764826182317621b48021803210b082826186412180a1656594619482644281826186414260)) = box27758_11_gram33_run0 := by decide +kernel

private def box27758_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram33_run0.bind (run row27758Orientation.signs 6 0x845185bab574a861a821b480))).map Grid.toRows)
private def box27758_11_gram33_run32 : Option (Grid 12) := box27758_11_gram33_run32Rows.map Grid.ofRows
private theorem box27758_11_gram33_run32_eq : (box27758_11_gram33_run0.bind (run row27758Orientation.signs 6 0x845185bab574a861a821b480)) = box27758_11_gram33_run32 := by decide +kernel

private theorem box27758_11_gram33_run : box27758_11_gram31_right.bind (run row27758Orientation.signs 38 0x845185bab574a861a821b48075949764b083b082a26182618231762121803210b398b287b9848764826182317621b48021803210b082826186412180a1656594619482644281826186414260) = box27758_11_gram33_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x845185bab574a861a821b48075949764b083b082a26182618231762121803210b398b287b9848764826182317621b48021803210b082826186412180a1656594619482644281826186414260 box27758_11_gram33_run0_eq (box27758_11_gram33_run32_eq)

def box27758_11_gram33 : Tree 12 := .close 38 0x845185bab574a861a821b48075949764b083b082a26182618231762121803210b398b287b9848764826182317621b48021803210b082826186412180a1656594619482644281826186414260
private theorem box27758_11_gram33_checked : box27758_11_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram33_run (by decide +kernel)

def box27758_11_gram31 : Tree 12 := .split 24 0xb083b398b984214082303210609443814281408182618541803184904260216086406194609481938093439195419031 4 6 (-130084915540919) box27758_11_gram32 box27758_11_gram33
private theorem box27758_11_gram31_checked : box27758_11_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram31_run box27758_11_gram31_left_eq box27758_11_gram31_right_eq box27758_11_gram32_checked box27758_11_gram33_checked

def box27758_11_gram27 : Tree 12 := .split 0 0x0 1 9 (188985872544159) box27758_11_gram28 box27758_11_gram31
private theorem box27758_11_gram27_checked : box27758_11_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram27_run box27758_11_gram27_left_eq box27758_11_gram27_right_eq box27758_11_gram28_checked box27758_11_gram31_checked

def box27758_11_gram23 : Tree 12 := .split 8 0x40818490738040818031819380919541 4 6 (-141247229609603) box27758_11_gram24 box27758_11_gram27
private theorem box27758_11_gram23_checked : box27758_11_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram23_run box27758_11_gram23_left_eq box27758_11_gram23_right_eq box27758_11_gram24_checked box27758_11_gram27_checked

def box27758_11_gram13 : Tree 12 := .split 0 0x0 1 9 (169750631066612) box27758_11_gram14 box27758_11_gram23
private theorem box27758_11_gram13_checked : box27758_11_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram13_run box27758_11_gram13_left_eq box27758_11_gram13_right_eq box27758_11_gram14_checked box27758_11_gram23_checked

def box27758_11_gram9 : Tree 12 := .split 0 0x0 4 6 (-163571857746971) box27758_11_gram10 box27758_11_gram13
private theorem box27758_11_gram9_checked : box27758_11_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram9_run box27758_11_gram9_left_eq box27758_11_gram9_right_eq box27758_11_gram10_checked box27758_11_gram13_checked

def box27758_11_gram1 : Tree 12 := .split 0 0x0 1 9 (131280148111517) box27758_11_gram2 box27758_11_gram9
theorem box27758_11_gram1_checked : box27758_11_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram1_run box27758_11_gram1_left_eq box27758_11_gram1_right_eq box27758_11_gram2_checked box27758_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
