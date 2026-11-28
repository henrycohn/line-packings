module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

/-! # Gram checks for row 21932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram0_left.bind (run row21932Orientation.signs 17 0x21303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21932_12_gram1_run0 : Option (Grid 12) := box21932_12_gram1_run0Rows.map Grid.ofRows
private theorem box21932_12_gram1_run0_eq : (box21932_12_gram0_left.bind (run row21932Orientation.signs 17 0x21303210215321303210215321303210215321303210215321303210215321303210)) = box21932_12_gram1_run0 := by decide +kernel

private theorem box21932_12_gram1_run : box21932_12_gram0_left.bind (run row21932Orientation.signs 17 0x21303210215321303210215321303210215321303210215321303210215321303210) = box21932_12_gram1_run0 :=
  box21932_12_gram1_run0_eq

private def box21932_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram1_run0 0 0 1 2 (86088202525086) false).map Grid.toRows)
private def box21932_12_gram1_left : Option (Grid 12) := box21932_12_gram1_leftRows.map Grid.ofRows
private theorem box21932_12_gram1_left_eq : splitChild? row21932Orientation.signs box21932_12_gram1_run0 0 0 1 2 (86088202525086) false = box21932_12_gram1_left := by decide +kernel

private def box21932_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram1_run0 0 0 1 2 (86088202525086) true).map Grid.toRows)
private def box21932_12_gram1_right : Option (Grid 12) := box21932_12_gram1_rightRows.map Grid.ofRows
private theorem box21932_12_gram1_right_eq : splitChild? row21932Orientation.signs box21932_12_gram1_run0 0 0 1 2 (86088202525086) true = box21932_12_gram1_right := by decide +kernel

private def box21932_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram1_left.bind (run row21932Orientation.signs 19 0x43a24231a24343a23210a2742153a743a2434351423154215321321021533210215353213210))).map Grid.toRows)
private def box21932_12_gram2_run0 : Option (Grid 12) := box21932_12_gram2_run0Rows.map Grid.ofRows
private theorem box21932_12_gram2_run0_eq : (box21932_12_gram1_left.bind (run row21932Orientation.signs 19 0x43a24231a24343a23210a2742153a743a2434351423154215321321021533210215353213210)) = box21932_12_gram2_run0 := by decide +kernel

private theorem box21932_12_gram2_run : box21932_12_gram1_left.bind (run row21932Orientation.signs 19 0x43a24231a24343a23210a2742153a743a2434351423154215321321021533210215353213210) = box21932_12_gram2_run0 :=
  box21932_12_gram2_run0_eq

private def box21932_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram2_run0 0 0 2 4 (-130672301735889) false).map Grid.toRows)
private def box21932_12_gram2_left : Option (Grid 12) := box21932_12_gram2_leftRows.map Grid.ofRows
private theorem box21932_12_gram2_left_eq : splitChild? row21932Orientation.signs box21932_12_gram2_run0 0 0 2 4 (-130672301735889) false = box21932_12_gram2_left := by decide +kernel

private def box21932_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram2_run0 0 0 2 4 (-130672301735889) true).map Grid.toRows)
private def box21932_12_gram2_right : Option (Grid 12) := box21932_12_gram2_rightRows.map Grid.ofRows
private theorem box21932_12_gram2_right_eq : splitChild? row21932Orientation.signs box21932_12_gram2_run0 0 0 2 4 (-130672301735889) true = box21932_12_gram2_right := by decide +kernel

private def box21932_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram2_left.bind (run row21932Orientation.signs 12 0x5042543143a24231a274a743a24343a24351a24142315421))).map Grid.toRows)
private def box21932_12_gram3_run0 : Option (Grid 12) := box21932_12_gram3_run0Rows.map Grid.ofRows
private theorem box21932_12_gram3_run0_eq : (box21932_12_gram2_left.bind (run row21932Orientation.signs 12 0x5042543143a24231a274a743a24343a24351a24142315421)) = box21932_12_gram3_run0 := by decide +kernel

private theorem box21932_12_gram3_run : box21932_12_gram2_left.bind (run row21932Orientation.signs 12 0x5042543143a24231a274a743a24343a24351a24142315421) = box21932_12_gram3_run0 :=
  box21932_12_gram3_run0_eq

def box21932_12_gram3 : Tree 12 := .close 12 0x5042543143a24231a274a743a24343a24351a24142315421
private theorem box21932_12_gram3_checked : box21932_12_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram3_run (by decide +kernel)

private theorem box21932_12_gram4_run : box21932_12_gram2_right.bind (run row21932Orientation.signs 0 0x0) = box21932_12_gram2_right :=
  run_from_zero row21932Orientation.signs 0 box21932_12_gram2_right

private def box21932_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram2_right 0 0 1 2 (70848703931598) false).map Grid.toRows)
private def box21932_12_gram4_left : Option (Grid 12) := box21932_12_gram4_leftRows.map Grid.ofRows
private theorem box21932_12_gram4_left_eq : splitChild? row21932Orientation.signs box21932_12_gram2_right 0 0 1 2 (70848703931598) false = box21932_12_gram4_left := by decide +kernel

private def box21932_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram2_right 0 0 1 2 (70848703931598) true).map Grid.toRows)
private def box21932_12_gram4_right : Option (Grid 12) := box21932_12_gram4_rightRows.map Grid.ofRows
private theorem box21932_12_gram4_right_eq : splitChild? row21932Orientation.signs box21932_12_gram2_right 0 0 1 2 (70848703931598) true = box21932_12_gram4_right := by decide +kernel

private def box21932_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram4_left.bind (run row21932Orientation.signs 2 0x52105021))).map Grid.toRows)
private def box21932_12_gram5_run0 : Option (Grid 12) := box21932_12_gram5_run0Rows.map Grid.ofRows
private theorem box21932_12_gram5_run0_eq : (box21932_12_gram4_left.bind (run row21932Orientation.signs 2 0x52105021)) = box21932_12_gram5_run0 := by decide +kernel

private theorem box21932_12_gram5_run : box21932_12_gram4_left.bind (run row21932Orientation.signs 2 0x52105021) = box21932_12_gram5_run0 :=
  box21932_12_gram5_run0_eq

def box21932_12_gram5 : Tree 12 := .close 2 0x52105021
private theorem box21932_12_gram5_checked : box21932_12_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram5_run (by decide +kernel)

private def box21932_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram4_right.bind (run row21932Orientation.signs 14 0x43a2a132a24343a2a342a274a743a243703273215321432194603210))).map Grid.toRows)
private def box21932_12_gram6_run0 : Option (Grid 12) := box21932_12_gram6_run0Rows.map Grid.ofRows
private theorem box21932_12_gram6_run0_eq : (box21932_12_gram4_right.bind (run row21932Orientation.signs 14 0x43a2a132a24343a2a342a274a743a243703273215321432194603210)) = box21932_12_gram6_run0 := by decide +kernel

private theorem box21932_12_gram6_run : box21932_12_gram4_right.bind (run row21932Orientation.signs 14 0x43a2a132a24343a2a342a274a743a243703273215321432194603210) = box21932_12_gram6_run0 :=
  box21932_12_gram6_run0_eq

private def box21932_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram6_run0 0 0 2 4 (-118586548542171) false).map Grid.toRows)
private def box21932_12_gram6_left : Option (Grid 12) := box21932_12_gram6_leftRows.map Grid.ofRows
private theorem box21932_12_gram6_left_eq : splitChild? row21932Orientation.signs box21932_12_gram6_run0 0 0 2 4 (-118586548542171) false = box21932_12_gram6_left := by decide +kernel

private def box21932_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram6_run0 0 0 2 4 (-118586548542171) true).map Grid.toRows)
private def box21932_12_gram6_right : Option (Grid 12) := box21932_12_gram6_rightRows.map Grid.ofRows
private theorem box21932_12_gram6_right_eq : splitChild? row21932Orientation.signs box21932_12_gram6_run0 0 0 2 4 (-118586548542171) true = box21932_12_gram6_right := by decide +kernel

private def box21932_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram6_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674954363a243a2a732a53295715431a9609760946071a4a674a27497647064a243a04343a2637260727642a342a142a0427042a732a132a241403154214321))).map Grid.toRows)
private def box21932_12_gram7_run0 : Option (Grid 12) := box21932_12_gram7_run0Rows.map Grid.ofRows
private theorem box21932_12_gram7_run0_eq : (box21932_12_gram6_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674954363a243a2a732a53295715431a9609760946071a4a674a27497647064a243a04343a2637260727642a342a142a0427042a732a132a241403154214321)) = box21932_12_gram7_run0 := by decide +kernel

private def box21932_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram7_run0.bind (run row21932Orientation.signs 5 0x53baa5b9b3a9a396a9b5))).map Grid.toRows)
private def box21932_12_gram7_run32 : Option (Grid 12) := box21932_12_gram7_run32Rows.map Grid.ofRows
private theorem box21932_12_gram7_run32_eq : (box21932_12_gram7_run0.bind (run row21932Orientation.signs 5 0x53baa5b9b3a9a396a9b5)) = box21932_12_gram7_run32 := by decide +kernel

private theorem box21932_12_gram7_run : box21932_12_gram6_left.bind (run row21932Orientation.signs 37 0x53baa5b9b3a9a396a9b5a674954363a243a2a732a53295715431a9609760946071a4a674a27497647064a243a04343a2637260727642a342a142a0427042a732a132a241403154214321) = box21932_12_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x53baa5b9b3a9a396a9b5a674954363a243a2a732a53295715431a9609760946071a4a674a27497647064a243a04343a2637260727642a342a142a0427042a732a132a241403154214321 box21932_12_gram7_run0_eq (box21932_12_gram7_run32_eq)

def box21932_12_gram7 : Tree 12 := .close 37 0x53baa5b9b3a9a396a9b5a674954363a243a2a732a53295715431a9609760946071a4a674a27497647064a243a04343a2637260727642a342a142a0427042a732a132a241403154214321
private theorem box21932_12_gram7_checked : box21932_12_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram7_run (by decide +kernel)

private def box21932_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram6_right.bind (run row21932Orientation.signs 18 0x9764a960976094609764706460727042a132a0324031a24343a2a142a042a674a2747642))).map Grid.toRows)
private def box21932_12_gram8_run0 : Option (Grid 12) := box21932_12_gram8_run0Rows.map Grid.ofRows
private theorem box21932_12_gram8_run0_eq : (box21932_12_gram6_right.bind (run row21932Orientation.signs 18 0x9764a960976094609764706460727042a132a0324031a24343a2a142a042a674a2747642)) = box21932_12_gram8_run0 := by decide +kernel

private theorem box21932_12_gram8_run : box21932_12_gram6_right.bind (run row21932Orientation.signs 18 0x9764a960976094609764706460727042a132a0324031a24343a2a142a042a674a2747642) = box21932_12_gram8_run0 :=
  box21932_12_gram8_run0_eq

private def box21932_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram8_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21932_12_gram8_left : Option (Grid 12) := box21932_12_gram8_leftRows.map Grid.ofRows
private theorem box21932_12_gram8_left_eq : splitChild? row21932Orientation.signs box21932_12_gram8_run0 0 0 1 2 (78468453228342) false = box21932_12_gram8_left := by decide +kernel

private def box21932_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram8_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21932_12_gram8_right : Option (Grid 12) := box21932_12_gram8_rightRows.map Grid.ofRows
private theorem box21932_12_gram8_right_eq : splitChild? row21932Orientation.signs box21932_12_gram8_run0 0 0 1 2 (78468453228342) true = box21932_12_gram8_right := by decide +kernel

private def box21932_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram8_left.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a470649573916363a261726072a532a1328132a0328271a9609760951071a47064a24363726072a342a1427042a7327532a1328132a03282718231403173215321432150213210))).map Grid.toRows)
private def box21932_12_gram9_run0 : Option (Grid 12) := box21932_12_gram9_run0Rows.map Grid.ofRows
private theorem box21932_12_gram9_run0_eq : (box21932_12_gram8_left.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a470649573916363a261726072a532a1328132a0328271a9609760951071a47064a24363726072a342a1427042a7327532a1328132a03282718231403173215321432150213210)) = box21932_12_gram9_run0 := by decide +kernel

private def box21932_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram9_run0.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a4706495739163))).map Grid.toRows)
private def box21932_12_gram9_run32 : Option (Grid 12) := box21932_12_gram9_run32Rows.map Grid.ofRows
private theorem box21932_12_gram9_run32_eq : (box21932_12_gram9_run0.bind (run row21932Orientation.signs 32 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a4706495739163)) = box21932_12_gram9_run32 := by decide +kernel

private theorem box21932_12_gram9_run : box21932_12_gram8_left.bind (run row21932Orientation.signs 64 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a470649573916363a261726072a532a1328132a0328271a9609760951071a47064a24363726072a342a1427042a7327532a1328132a03282718231403173215321432150213210) = box21932_12_gram9_run32 :=
  run_from_eq row21932Orientation.signs 32 32 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a470649573916363a261726072a532a1328132a0328271a9609760951071a47064a24363726072a342a1427042a7327532a1328132a03282718231403173215321432150213210 box21932_12_gram9_run0_eq (box21932_12_gram9_run32_eq)

def box21932_12_gram9 : Tree 12 := .close 64 0xa396a9b595baa5b9a9b595baa5b9a9b5957397819871a960976095baa5b9a9b5706495739163617260728132978198718271a9609760a5b971a470649573916363a261726072a532a1328132a0328271a9609760951071a47064a24363726072a342a1427042a7327532a1328132a03282718231403173215321432150213210
private theorem box21932_12_gram9_checked : box21932_12_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram9_run (by decide +kernel)

private def box21932_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram8_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a2439143a04343a26072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210))).map Grid.toRows)
private def box21932_12_gram10_run0 : Option (Grid 12) := box21932_12_gram10_run0Rows.map Grid.ofRows
private theorem box21932_12_gram10_run0_eq : (box21932_12_gram8_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a2439143a04343a26072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210)) = box21932_12_gram10_run0 := by decide +kernel

private def box21932_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram10_run0.bind (run row21932Orientation.signs 5 0x95baa5b9a9b59573a532))).map Grid.toRows)
private def box21932_12_gram10_run32 : Option (Grid 12) := box21932_12_gram10_run32Rows.map Grid.ofRows
private theorem box21932_12_gram10_run32_eq : (box21932_12_gram10_run0.bind (run row21932Orientation.signs 5 0x95baa5b9a9b59573a532)) = box21932_12_gram10_run32 := by decide +kernel

private theorem box21932_12_gram10_run : box21932_12_gram8_right.bind (run row21932Orientation.signs 37 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a2439143a04343a26072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210) = box21932_12_gram10_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a2439143a04343a26072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210 box21932_12_gram10_run0_eq (box21932_12_gram10_run32_eq)

def box21932_12_gram10 : Tree 12 := .close 37 0x95baa5b9a9b59573a53297819871a960976095baa5b9a9b571a470649573a2439143a04343a26072a342a1427042a732a5327532a13281328271a341a241823140317321532143213210
private theorem box21932_12_gram10_checked : box21932_12_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram10_run (by decide +kernel)

def box21932_12_gram8 : Tree 12 := .split 18 0x9764a960976094609764706460727042a132a0324031a24343a2a142a042a674a2747642 1 2 (78468453228342) box21932_12_gram9 box21932_12_gram10
private theorem box21932_12_gram8_checked : box21932_12_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram8_run box21932_12_gram8_left_eq box21932_12_gram8_right_eq box21932_12_gram9_checked box21932_12_gram10_checked

def box21932_12_gram6 : Tree 12 := .split 14 0x43a2a132a24343a2a342a274a743a243703273215321432194603210 2 4 (-118586548542171) box21932_12_gram7 box21932_12_gram8
private theorem box21932_12_gram6_checked : box21932_12_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram6_run box21932_12_gram6_left_eq box21932_12_gram6_right_eq box21932_12_gram7_checked box21932_12_gram8_checked

def box21932_12_gram4 : Tree 12 := .split 0 0x0 1 2 (70848703931598) box21932_12_gram5 box21932_12_gram6
private theorem box21932_12_gram4_checked : box21932_12_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram4_run box21932_12_gram4_left_eq box21932_12_gram4_right_eq box21932_12_gram5_checked box21932_12_gram6_checked

def box21932_12_gram2 : Tree 12 := .split 19 0x43a24231a24343a23210a2742153a743a2434351423154215321321021533210215353213210 2 4 (-130672301735889) box21932_12_gram3 box21932_12_gram4
private theorem box21932_12_gram2_checked : box21932_12_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram2_run box21932_12_gram2_left_eq box21932_12_gram2_right_eq box21932_12_gram3_checked box21932_12_gram4_checked

private def box21932_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram1_right.bind (run row21932Orientation.signs 32 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a04343a2617260727642a142a0427532a1327132703253714231403173214321946021303210a274a743a24343726072764271327032423140317321432121303210))).map Grid.toRows)
private def box21932_12_gram11_run0 : Option (Grid 12) := box21932_12_gram11_run0Rows.map Grid.ofRows
private theorem box21932_12_gram11_run0_eq : (box21932_12_gram1_right.bind (run row21932Orientation.signs 32 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a04343a2617260727642a142a0427532a1327132703253714231403173214321946021303210a274a743a24343726072764271327032423140317321432121303210)) = box21932_12_gram11_run0 := by decide +kernel

private def box21932_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram11_run0.bind (run row21932Orientation.signs 32 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a043))).map Grid.toRows)
private def box21932_12_gram11_run32 : Option (Grid 12) := box21932_12_gram11_run32Rows.map Grid.ofRows
private theorem box21932_12_gram11_run32_eq : (box21932_12_gram11_run0.bind (run row21932Orientation.signs 32 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a043)) = box21932_12_gram11_run32 := by decide +kernel

private def box21932_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram11_run32.bind (run row21932Orientation.signs 30 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a274))).map Grid.toRows)
private def box21932_12_gram11_run64 : Option (Grid 12) := box21932_12_gram11_run64Rows.map Grid.ofRows
private theorem box21932_12_gram11_run64_eq : (box21932_12_gram11_run32.bind (run row21932Orientation.signs 30 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a274)) = box21932_12_gram11_run64 := by decide +kernel

private theorem box21932_12_gram11_run : box21932_12_gram1_right.bind (run row21932Orientation.signs 94 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a04343a2617260727642a142a0427532a1327132703253714231403173214321946021303210a274a743a24343726072764271327032423140317321432121303210) = box21932_12_gram11_run64 :=
  run_from_eq row21932Orientation.signs 32 62 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a04343a2617260727642a142a0427532a1327132703253714231403173214321946021303210a274a743a24343726072764271327032423140317321432121303210 box21932_12_gram11_run0_eq (run_from_eq row21932Orientation.signs 32 30 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a043 box21932_12_gram11_run32_eq (box21932_12_gram11_run64_eq))

def box21932_12_gram11 : Tree 12 := .close 94 0x97b59754b7a395739453954343a2a762a34275329781987197615341542173215321432194609160321095baa5b9b3a9a9b571a461a421a4a674a2749543a24343a260727642a34261427042a532a132957153719761a34154314231403154214321a96094602130321071a461a421a4a674a2749764a2439143a04343a2617260727642a142a0427532a1327132703253714231403173214321946021303210a274a743a24343726072764271327032423140317321432121303210
private theorem box21932_12_gram11_checked : box21932_12_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram11_run (by decide +kernel)

def box21932_12_gram1 : Tree 12 := .split 17 0x21303210215321303210215321303210215321303210215321303210215321303210 1 2 (86088202525086) box21932_12_gram2 box21932_12_gram11
theorem box21932_12_gram1_checked : box21932_12_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram1_run box21932_12_gram1_left_eq box21932_12_gram1_right_eq box21932_12_gram2_checked box21932_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
