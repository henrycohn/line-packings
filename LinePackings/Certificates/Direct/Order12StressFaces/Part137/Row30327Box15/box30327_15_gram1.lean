module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

/-! # Gram checks for row 30327 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram0_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_15_gram1_run0 : Option (Grid 12) := box30327_15_gram1_run0Rows.map Grid.ofRows
private theorem box30327_15_gram1_run0_eq : (box30327_15_gram0_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_15_gram1_run0 := by decide +kernel

private theorem box30327_15_gram1_run : box30327_15_gram0_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_15_gram1_run0 :=
  box30327_15_gram1_run0_eq

private def box30327_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram1_run0 0 0 0 8 (119787614801520) false).map Grid.toRows)
private def box30327_15_gram1_left : Option (Grid 12) := box30327_15_gram1_leftRows.map Grid.ofRows
private theorem box30327_15_gram1_left_eq : splitChild? row30327Orientation.signs box30327_15_gram1_run0 0 0 0 8 (119787614801520) false = box30327_15_gram1_left := by decide +kernel

private def box30327_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram1_run0 0 0 0 8 (119787614801520) true).map Grid.toRows)
private def box30327_15_gram1_right : Option (Grid 12) := box30327_15_gram1_rightRows.map Grid.ofRows
private theorem box30327_15_gram1_right_eq : splitChild? row30327Orientation.signs box30327_15_gram1_run0 0 0 0 8 (119787614801520) true = box30327_15_gram1_right := by decide +kernel

private theorem box30327_15_gram2_run : box30327_15_gram1_left.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram1_left :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram1_left

private def box30327_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram1_left 0 0 0 8 (74831993377561) false).map Grid.toRows)
private def box30327_15_gram2_left : Option (Grid 12) := box30327_15_gram2_leftRows.map Grid.ofRows
private theorem box30327_15_gram2_left_eq : splitChild? row30327Orientation.signs box30327_15_gram1_left 0 0 0 8 (74831993377561) false = box30327_15_gram2_left := by decide +kernel

private def box30327_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram1_left 0 0 0 8 (74831993377561) true).map Grid.toRows)
private def box30327_15_gram2_right : Option (Grid 12) := box30327_15_gram2_rightRows.map Grid.ofRows
private theorem box30327_15_gram2_right_eq : splitChild? row30327Orientation.signs box30327_15_gram1_left 0 0 0 8 (74831993377561) true = box30327_15_gram2_right := by decide +kernel

private def box30327_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210))).map Grid.toRows)
private def box30327_15_gram3_run0 : Option (Grid 12) := box30327_15_gram3_run0Rows.map Grid.ofRows
private theorem box30327_15_gram3_run0_eq : (box30327_15_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210)) = box30327_15_gram3_run0 := by decide +kernel

private theorem box30327_15_gram3_run : box30327_15_gram2_left.bind (run row30327Orientation.signs 3 0x805181208210) = box30327_15_gram3_run0 :=
  box30327_15_gram3_run0_eq

def box30327_15_gram3 : Tree 12 := .close 3 0x805181208210
private theorem box30327_15_gram3_checked : box30327_15_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram3_run (by decide +kernel)

private def box30327_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210))).map Grid.toRows)
private def box30327_15_gram4_run0 : Option (Grid 12) := box30327_15_gram4_run0Rows.map Grid.ofRows
private theorem box30327_15_gram4_run0_eq : (box30327_15_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210)) = box30327_15_gram4_run0 := by decide +kernel

private theorem box30327_15_gram4_run : box30327_15_gram2_right.bind (run row30327Orientation.signs 7 0x8530532032105082318081208210) = box30327_15_gram4_run0 :=
  box30327_15_gram4_run0_eq

def box30327_15_gram4 : Tree 12 := .close 7 0x8530532032105082318081208210
private theorem box30327_15_gram4_checked : box30327_15_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram4_run (by decide +kernel)

def box30327_15_gram2 : Tree 12 := .split 0 0x0 0 8 (74831993377561) box30327_15_gram3 box30327_15_gram4
private theorem box30327_15_gram2_checked : box30327_15_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram2_run box30327_15_gram2_left_eq box30327_15_gram2_right_eq box30327_15_gram3_checked box30327_15_gram4_checked

private theorem box30327_15_gram5_run : box30327_15_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram1_right

private def box30327_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram1_right 0 0 0 8 (164743236225479) false).map Grid.toRows)
private def box30327_15_gram5_left : Option (Grid 12) := box30327_15_gram5_leftRows.map Grid.ofRows
private theorem box30327_15_gram5_left_eq : splitChild? row30327Orientation.signs box30327_15_gram1_right 0 0 0 8 (164743236225479) false = box30327_15_gram5_left := by decide +kernel

private def box30327_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram1_right 0 0 0 8 (164743236225479) true).map Grid.toRows)
private def box30327_15_gram5_right : Option (Grid 12) := box30327_15_gram5_rightRows.map Grid.ofRows
private theorem box30327_15_gram5_right_eq : splitChild? row30327Orientation.signs box30327_15_gram1_right 0 0 0 8 (164743236225479) true = box30327_15_gram5_right := by decide +kernel

private def box30327_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram5_left.bind (run row30327Orientation.signs 2 0x31808210))).map Grid.toRows)
private def box30327_15_gram6_run0 : Option (Grid 12) := box30327_15_gram6_run0Rows.map Grid.ofRows
private theorem box30327_15_gram6_run0_eq : (box30327_15_gram5_left.bind (run row30327Orientation.signs 2 0x31808210)) = box30327_15_gram6_run0 := by decide +kernel

private theorem box30327_15_gram6_run : box30327_15_gram5_left.bind (run row30327Orientation.signs 2 0x31808210) = box30327_15_gram6_run0 :=
  box30327_15_gram6_run0_eq

private def box30327_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram6_run0 0 0 0 5 (93181192683740) false).map Grid.toRows)
private def box30327_15_gram6_left : Option (Grid 12) := box30327_15_gram6_leftRows.map Grid.ofRows
private theorem box30327_15_gram6_left_eq : splitChild? row30327Orientation.signs box30327_15_gram6_run0 0 0 0 5 (93181192683740) false = box30327_15_gram6_left := by decide +kernel

private def box30327_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram6_run0 0 0 0 5 (93181192683740) true).map Grid.toRows)
private def box30327_15_gram6_right : Option (Grid 12) := box30327_15_gram6_rightRows.map Grid.ofRows
private theorem box30327_15_gram6_right_eq : splitChild? row30327Orientation.signs box30327_15_gram6_run0 0 0 0 5 (93181192683740) true = box30327_15_gram6_right := by decide +kernel

private def box30327_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram6_left.bind (run row30327Orientation.signs 2 0x80535310))).map Grid.toRows)
private def box30327_15_gram7_run0 : Option (Grid 12) := box30327_15_gram7_run0Rows.map Grid.ofRows
private theorem box30327_15_gram7_run0_eq : (box30327_15_gram6_left.bind (run row30327Orientation.signs 2 0x80535310)) = box30327_15_gram7_run0 := by decide +kernel

private theorem box30327_15_gram7_run : box30327_15_gram6_left.bind (run row30327Orientation.signs 2 0x80535310) = box30327_15_gram7_run0 :=
  box30327_15_gram7_run0_eq

def box30327_15_gram7 : Tree 12 := .close 2 0x80535310
private theorem box30327_15_gram7_checked : box30327_15_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram7_run (by decide +kernel)

private def box30327_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram6_right.bind (run row30327Orientation.signs 8 0x8053532032855320321032a882502150))).map Grid.toRows)
private def box30327_15_gram8_run0 : Option (Grid 12) := box30327_15_gram8_run0Rows.map Grid.ofRows
private theorem box30327_15_gram8_run0_eq : (box30327_15_gram6_right.bind (run row30327Orientation.signs 8 0x8053532032855320321032a882502150)) = box30327_15_gram8_run0 := by decide +kernel

private theorem box30327_15_gram8_run : box30327_15_gram6_right.bind (run row30327Orientation.signs 8 0x8053532032855320321032a882502150) = box30327_15_gram8_run0 :=
  box30327_15_gram8_run0_eq

def box30327_15_gram8 : Tree 12 := .close 8 0x8053532032855320321032a882502150
private theorem box30327_15_gram8_checked : box30327_15_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram8_run (by decide +kernel)

def box30327_15_gram6 : Tree 12 := .split 2 0x31808210 0 5 (93181192683740) box30327_15_gram7 box30327_15_gram8
private theorem box30327_15_gram6_checked : box30327_15_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram6_run box30327_15_gram6_left_eq box30327_15_gram6_right_eq box30327_15_gram7_checked box30327_15_gram8_checked

private def box30327_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram5_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_15_gram9_run0 : Option (Grid 12) := box30327_15_gram9_run0Rows.map Grid.ofRows
private theorem box30327_15_gram9_run0_eq : (box30327_15_gram5_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_15_gram9_run0 := by decide +kernel

private theorem box30327_15_gram9_run : box30327_15_gram5_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_15_gram9_run0 :=
  box30327_15_gram9_run0_eq

private def box30327_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram9_run0 0 0 0 5 (74831993377561) false).map Grid.toRows)
private def box30327_15_gram9_left : Option (Grid 12) := box30327_15_gram9_leftRows.map Grid.ofRows
private theorem box30327_15_gram9_left_eq : splitChild? row30327Orientation.signs box30327_15_gram9_run0 0 0 0 5 (74831993377561) false = box30327_15_gram9_left := by decide +kernel

private def box30327_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram9_run0 0 0 0 5 (74831993377561) true).map Grid.toRows)
private def box30327_15_gram9_right : Option (Grid 12) := box30327_15_gram9_rightRows.map Grid.ofRows
private theorem box30327_15_gram9_right_eq : splitChild? row30327Orientation.signs box30327_15_gram9_run0 0 0 0 5 (74831993377561) true = box30327_15_gram9_right := by decide +kernel

private def box30327_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram9_left.bind (run row30327Orientation.signs 11 0x31523251538031808150215032108053502121505310))).map Grid.toRows)
private def box30327_15_gram10_run0 : Option (Grid 12) := box30327_15_gram10_run0Rows.map Grid.ofRows
private theorem box30327_15_gram10_run0_eq : (box30327_15_gram9_left.bind (run row30327Orientation.signs 11 0x31523251538031808150215032108053502121505310)) = box30327_15_gram10_run0 := by decide +kernel

private theorem box30327_15_gram10_run : box30327_15_gram9_left.bind (run row30327Orientation.signs 11 0x31523251538031808150215032108053502121505310) = box30327_15_gram10_run0 :=
  box30327_15_gram10_run0_eq

def box30327_15_gram10 : Tree 12 := .close 11 0x31523251538031808150215032108053502121505310
private theorem box30327_15_gram10_checked : box30327_15_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram10_run (by decide +kernel)

private theorem box30327_15_gram11_run : box30327_15_gram9_right.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram9_right :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram9_right

private def box30327_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram9_right 0 0 0 8 (187221046937459) false).map Grid.toRows)
private def box30327_15_gram11_left : Option (Grid 12) := box30327_15_gram11_leftRows.map Grid.ofRows
private theorem box30327_15_gram11_left_eq : splitChild? row30327Orientation.signs box30327_15_gram9_right 0 0 0 8 (187221046937459) false = box30327_15_gram11_left := by decide +kernel

private def box30327_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram9_right 0 0 0 8 (187221046937459) true).map Grid.toRows)
private def box30327_15_gram11_right : Option (Grid 12) := box30327_15_gram11_rightRows.map Grid.ofRows
private theorem box30327_15_gram11_right_eq : splitChild? row30327Orientation.signs box30327_15_gram9_right 0 0 0 8 (187221046937459) true = box30327_15_gram11_right := by decide +kernel

private def box30327_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram11_left.bind (run row30327Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box30327_15_gram12_run0 : Option (Grid 12) := box30327_15_gram12_run0Rows.map Grid.ofRows
private theorem box30327_15_gram12_run0_eq : (box30327_15_gram11_left.bind (run row30327Orientation.signs 2 0x53103180)) = box30327_15_gram12_run0 := by decide +kernel

private theorem box30327_15_gram12_run : box30327_15_gram11_left.bind (run row30327Orientation.signs 2 0x53103180) = box30327_15_gram12_run0 :=
  box30327_15_gram12_run0_eq

private def box30327_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram12_run0 0 0 0 5 (97309804089540) false).map Grid.toRows)
private def box30327_15_gram12_left : Option (Grid 12) := box30327_15_gram12_leftRows.map Grid.ofRows
private theorem box30327_15_gram12_left_eq : splitChild? row30327Orientation.signs box30327_15_gram12_run0 0 0 0 5 (97309804089540) false = box30327_15_gram12_left := by decide +kernel

private def box30327_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram12_run0 0 0 0 5 (97309804089540) true).map Grid.toRows)
private def box30327_15_gram12_right : Option (Grid 12) := box30327_15_gram12_rightRows.map Grid.ofRows
private theorem box30327_15_gram12_right_eq : splitChild? row30327Orientation.signs box30327_15_gram12_run0 0 0 0 5 (97309804089540) true = box30327_15_gram12_right := by decide +kernel

private def box30327_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram12_left.bind (run row30327Orientation.signs 1 0x5380))).map Grid.toRows)
private def box30327_15_gram13_run0 : Option (Grid 12) := box30327_15_gram13_run0Rows.map Grid.ofRows
private theorem box30327_15_gram13_run0_eq : (box30327_15_gram12_left.bind (run row30327Orientation.signs 1 0x5380)) = box30327_15_gram13_run0 := by decide +kernel

private theorem box30327_15_gram13_run : box30327_15_gram12_left.bind (run row30327Orientation.signs 1 0x5380) = box30327_15_gram13_run0 :=
  box30327_15_gram13_run0_eq

def box30327_15_gram13 : Tree 12 := .close 1 0x5380
private theorem box30327_15_gram13_checked : box30327_15_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram13_run (by decide +kernel)

private def box30327_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram12_right.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_15_gram14_run0 : Option (Grid 12) := box30327_15_gram14_run0Rows.map Grid.ofRows
private theorem box30327_15_gram14_run0_eq : (box30327_15_gram12_right.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_15_gram14_run0 := by decide +kernel

private theorem box30327_15_gram14_run : box30327_15_gram12_right.bind (run row30327Orientation.signs 2 0x80535380) = box30327_15_gram14_run0 :=
  box30327_15_gram14_run0_eq

def box30327_15_gram14 : Tree 12 := .close 2 0x80535380
private theorem box30327_15_gram14_checked : box30327_15_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram14_run (by decide +kernel)

def box30327_15_gram12 : Tree 12 := .split 2 0x53103180 0 5 (97309804089540) box30327_15_gram13 box30327_15_gram14
private theorem box30327_15_gram12_checked : box30327_15_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram12_run box30327_15_gram12_left_eq box30327_15_gram12_right_eq box30327_15_gram13_checked box30327_15_gram14_checked

private def box30327_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram11_right.bind (run row30327Orientation.signs 4 0x54a1531031808130))).map Grid.toRows)
private def box30327_15_gram15_run0 : Option (Grid 12) := box30327_15_gram15_run0Rows.map Grid.ofRows
private theorem box30327_15_gram15_run0_eq : (box30327_15_gram11_right.bind (run row30327Orientation.signs 4 0x54a1531031808130)) = box30327_15_gram15_run0 := by decide +kernel

private theorem box30327_15_gram15_run : box30327_15_gram11_right.bind (run row30327Orientation.signs 4 0x54a1531031808130) = box30327_15_gram15_run0 :=
  box30327_15_gram15_run0_eq

private def box30327_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram15_run0 0 0 0 5 (97309804089540) false).map Grid.toRows)
private def box30327_15_gram15_left : Option (Grid 12) := box30327_15_gram15_leftRows.map Grid.ofRows
private theorem box30327_15_gram15_left_eq : splitChild? row30327Orientation.signs box30327_15_gram15_run0 0 0 0 5 (97309804089540) false = box30327_15_gram15_left := by decide +kernel

private def box30327_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram15_run0 0 0 0 5 (97309804089540) true).map Grid.toRows)
private def box30327_15_gram15_right : Option (Grid 12) := box30327_15_gram15_rightRows.map Grid.ofRows
private theorem box30327_15_gram15_right_eq : splitChild? row30327Orientation.signs box30327_15_gram15_run0 0 0 0 5 (97309804089540) true = box30327_15_gram15_right := by decide +kernel

private def box30327_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram15_left.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_15_gram16_run0 : Option (Grid 12) := box30327_15_gram16_run0Rows.map Grid.ofRows
private theorem box30327_15_gram16_run0_eq : (box30327_15_gram15_left.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_15_gram16_run0 := by decide +kernel

private theorem box30327_15_gram16_run : box30327_15_gram15_left.bind (run row30327Orientation.signs 2 0x80535380) = box30327_15_gram16_run0 :=
  box30327_15_gram16_run0_eq

def box30327_15_gram16 : Tree 12 := .close 2 0x80535380
private theorem box30327_15_gram16_checked : box30327_15_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram16_run (by decide +kernel)

private def box30327_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram15_right.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b2318230213053203120b3a8a3854385b4315431435032505320312043853251543131205310405332515320312053a8a3b54385325154314380315053103210b085408531502150))).map Grid.toRows)
private def box30327_15_gram17_run0 : Option (Grid 12) := box30327_15_gram17_run0Rows.map Grid.ofRows
private theorem box30327_15_gram17_run0_eq : (box30327_15_gram15_right.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b2318230213053203120b3a8a3854385b4315431435032505320312043853251543131205310405332515320312053a8a3b54385325154314380315053103210b085408531502150)) = box30327_15_gram17_run0 := by decide +kernel

private def box30327_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram17_run0.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b231823021305320))).map Grid.toRows)
private def box30327_15_gram17_run32 : Option (Grid 12) := box30327_15_gram17_run32Rows.map Grid.ofRows
private theorem box30327_15_gram17_run32_eq : (box30327_15_gram17_run0.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b231823021305320)) = box30327_15_gram17_run32 := by decide +kernel

private def box30327_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram17_run32.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b053))).map Grid.toRows)
private def box30327_15_gram17_run64 : Option (Grid 12) := box30327_15_gram17_run64Rows.map Grid.ofRows
private theorem box30327_15_gram17_run64_eq : (box30327_15_gram17_run32.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b053)) = box30327_15_gram17_run64 := by decide +kernel

private def box30327_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram17_run64.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031))).map Grid.toRows)
private def box30327_15_gram17_run96 : Option (Grid 12) := box30327_15_gram17_run96Rows.map Grid.ofRows
private theorem box30327_15_gram17_run96_eq : (box30327_15_gram17_run64.bind (run row30327Orientation.signs 32 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031)) = box30327_15_gram17_run96 := by decide +kernel

private def box30327_15_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram17_run96.bind (run row30327Orientation.signs 16 0xa074a05470b3a473b0534053b74374925431403192a072a07290a97031205310))).map Grid.toRows)
private def box30327_15_gram17_run128 : Option (Grid 12) := box30327_15_gram17_run128Rows.map Grid.ofRows
private theorem box30327_15_gram17_run128_eq : (box30327_15_gram17_run96.bind (run row30327Orientation.signs 16 0xa074a05470b3a473b0534053b74374925431403192a072a07290a97031205310)) = box30327_15_gram17_run128 := by decide +kernel

private theorem box30327_15_gram17_run : box30327_15_gram15_right.bind (run row30327Orientation.signs 144 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b2318230213053203120b3a8a3854385b4315431435032505320312043853251543131205310405332515320312053a8a3b54385325154314380315053103210b085408531502150) = box30327_15_gram17_run128 :=
  run_from_eq row30327Orientation.signs 32 112 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b2318230213053203120b3a8a3854385b4315431435032505320312043853251543131205310405332515320312053a8a3b54385325154314380315053103210b085408531502150 box30327_15_gram17_run0_eq (run_from_eq row30327Orientation.signs 32 80 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b231823021305320 box30327_15_gram17_run32_eq (run_from_eq row30327Orientation.signs 32 48 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b053 box30327_15_gram17_run64_eq (run_from_eq row30327Orientation.signs 32 16 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031 box30327_15_gram17_run96_eq (box30327_15_gram17_run128_eq))))

def box30327_15_gram17 : Tree 12 := .close 144 0xa074a05470b3a473b0534053b74374925431403192a072a07290a9703120531042103210a4b8b3a892b69076a2b5b485a3854385b2854285b9a490a47694a974a054905474b370b3a0835083b973b053405364a260a260529341904154314031b7a076a0325021508230723021303120531074a9a4b8b3a893a791a7a2b5b485a3854385b285428595a4a974a154a05474b371b370b3b083a0835083b153b0538053405365b260a2325154314031b7a08230712031205310421074a9a4b8b3a8a2b5b485a3854385b28570b3b083a083b0538053a9825431b2318230213053203120b3a8a3854385b4315431435032505320312043853251543131205310405332515320312053a8a3b54385325154314380315053103210b085408531502150
private theorem box30327_15_gram17_checked : box30327_15_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram17_run (by decide +kernel)

def box30327_15_gram15 : Tree 12 := .split 4 0x54a1531031808130 0 5 (97309804089540) box30327_15_gram16 box30327_15_gram17
private theorem box30327_15_gram15_checked : box30327_15_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram15_run box30327_15_gram15_left_eq box30327_15_gram15_right_eq box30327_15_gram16_checked box30327_15_gram17_checked

def box30327_15_gram11 : Tree 12 := .split 0 0x0 0 8 (187221046937459) box30327_15_gram12 box30327_15_gram15
private theorem box30327_15_gram11_checked : box30327_15_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram11_run box30327_15_gram11_left_eq box30327_15_gram11_right_eq box30327_15_gram12_checked box30327_15_gram15_checked

def box30327_15_gram9 : Tree 12 := .split 2 0x31808130 0 5 (74831993377561) box30327_15_gram10 box30327_15_gram11
private theorem box30327_15_gram9_checked : box30327_15_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram9_run box30327_15_gram9_left_eq box30327_15_gram9_right_eq box30327_15_gram10_checked box30327_15_gram11_checked

def box30327_15_gram5 : Tree 12 := .split 0 0x0 0 8 (164743236225479) box30327_15_gram6 box30327_15_gram9
private theorem box30327_15_gram5_checked : box30327_15_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram5_run box30327_15_gram5_left_eq box30327_15_gram5_right_eq box30327_15_gram6_checked box30327_15_gram9_checked

def box30327_15_gram1 : Tree 12 := .split 1 0x2150 0 8 (119787614801520) box30327_15_gram2 box30327_15_gram5
theorem box30327_15_gram1_checked : box30327_15_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram1_run box30327_15_gram1_left_eq box30327_15_gram1_right_eq box30327_15_gram2_checked box30327_15_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
