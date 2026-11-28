module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box12.Bounds

/-! # Gram checks for row 26369 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_12_gram22_run : box26369_12_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram0_right

private def box26369_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram0_right 0 0 4 7 (-117589355706549) false).map Grid.toRows)
private def box26369_12_gram22_left : Option (Grid 12) := box26369_12_gram22_leftRows.map Grid.ofRows
private theorem box26369_12_gram22_left_eq : splitChild? row26369Orientation.signs box26369_12_gram0_right 0 0 4 7 (-117589355706549) false = box26369_12_gram22_left := by decide +kernel

private def box26369_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram0_right 0 0 4 7 (-117589355706549) true).map Grid.toRows)
private def box26369_12_gram22_right : Option (Grid 12) := box26369_12_gram22_rightRows.map Grid.ofRows
private theorem box26369_12_gram22_right_eq : splitChild? row26369Orientation.signs box26369_12_gram0_right 0 0 4 7 (-117589355706549) true = box26369_12_gram22_right := by decide +kernel

private theorem box26369_12_gram23_run : box26369_12_gram22_left.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram22_left :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram22_left

private def box26369_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram22_left 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box26369_12_gram23_left : Option (Grid 12) := box26369_12_gram23_leftRows.map Grid.ofRows
private theorem box26369_12_gram23_left_eq : splitChild? row26369Orientation.signs box26369_12_gram22_left 0 0 0 7 (163089952817594) false = box26369_12_gram23_left := by decide +kernel

private def box26369_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram22_left 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box26369_12_gram23_right : Option (Grid 12) := box26369_12_gram23_rightRows.map Grid.ofRows
private theorem box26369_12_gram23_right_eq : splitChild? row26369Orientation.signs box26369_12_gram22_left 0 0 0 7 (163089952817594) true = box26369_12_gram23_right := by decide +kernel

private theorem box26369_12_gram24_run : box26369_12_gram23_left.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram23_left :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram23_left

private def box26369_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram23_left 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box26369_12_gram24_left : Option (Grid 12) := box26369_12_gram24_leftRows.map Grid.ofRows
private theorem box26369_12_gram24_left_eq : splitChild? row26369Orientation.signs box26369_12_gram23_left 0 0 4 7 (-163089952817595) false = box26369_12_gram24_left := by decide +kernel

private def box26369_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram23_left 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box26369_12_gram24_right : Option (Grid 12) := box26369_12_gram24_rightRows.map Grid.ofRows
private theorem box26369_12_gram24_right_eq : splitChild? row26369Orientation.signs box26369_12_gram23_left 0 0 4 7 (-163089952817595) true = box26369_12_gram24_right := by decide +kernel

private def box26369_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram24_left.bind (run row26369Orientation.signs 6 0x719591847593847371437340))).map Grid.toRows)
private def box26369_12_gram25_run0 : Option (Grid 12) := box26369_12_gram25_run0Rows.map Grid.ofRows
private theorem box26369_12_gram25_run0_eq : (box26369_12_gram24_left.bind (run row26369Orientation.signs 6 0x719591847593847371437340)) = box26369_12_gram25_run0 := by decide +kernel

private theorem box26369_12_gram25_run : box26369_12_gram24_left.bind (run row26369Orientation.signs 6 0x719591847593847371437340) = box26369_12_gram25_run0 :=
  box26369_12_gram25_run0_eq

def box26369_12_gram25 : Tree 12 := .close 6 0x719591847593847371437340
private theorem box26369_12_gram25_checked : box26369_12_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram25_run (by decide +kernel)

private theorem box26369_12_gram26_run : box26369_12_gram24_right.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram24_right :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram24_right

private def box26369_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram24_right 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box26369_12_gram26_left : Option (Grid 12) := box26369_12_gram26_leftRows.map Grid.ofRows
private theorem box26369_12_gram26_left_eq : splitChild? row26369Orientation.signs box26369_12_gram24_right 0 0 4 7 (-140339654262072) false = box26369_12_gram26_left := by decide +kernel

private def box26369_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram24_right 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box26369_12_gram26_right : Option (Grid 12) := box26369_12_gram26_rightRows.map Grid.ofRows
private theorem box26369_12_gram26_right_eq : splitChild? row26369Orientation.signs box26369_12_gram24_right 0 0 4 7 (-140339654262072) true = box26369_12_gram26_right := by decide +kernel

private def box26369_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram26_left.bind (run row26369Orientation.signs 21 0x609886978096769496846072968191408697769491649064908380439640849760949674908380737340))).map Grid.toRows)
private def box26369_12_gram27_run0 : Option (Grid 12) := box26369_12_gram27_run0Rows.map Grid.ofRows
private theorem box26369_12_gram27_run0_eq : (box26369_12_gram26_left.bind (run row26369Orientation.signs 21 0x609886978096769496846072968191408697769491649064908380439640849760949674908380737340)) = box26369_12_gram27_run0 := by decide +kernel

private theorem box26369_12_gram27_run : box26369_12_gram26_left.bind (run row26369Orientation.signs 21 0x609886978096769496846072968191408697769491649064908380439640849760949674908380737340) = box26369_12_gram27_run0 :=
  box26369_12_gram27_run0_eq

def box26369_12_gram27 : Tree 12 := .close 21 0x609886978096769496846072968191408697769491649064908380439640849760949674908380737340
private theorem box26369_12_gram27_checked : box26369_12_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram27_run (by decide +kernel)

private def box26369_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram26_right.bind (run row26369Orientation.signs 6 0x927442312160609496744270))).map Grid.toRows)
private def box26369_12_gram28_run0 : Option (Grid 12) := box26369_12_gram28_run0Rows.map Grid.ofRows
private theorem box26369_12_gram28_run0_eq : (box26369_12_gram26_right.bind (run row26369Orientation.signs 6 0x927442312160609496744270)) = box26369_12_gram28_run0 := by decide +kernel

private theorem box26369_12_gram28_run : box26369_12_gram26_right.bind (run row26369Orientation.signs 6 0x927442312160609496744270) = box26369_12_gram28_run0 :=
  box26369_12_gram28_run0_eq

private def box26369_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram28_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box26369_12_gram28_left : Option (Grid 12) := box26369_12_gram28_leftRows.map Grid.ofRows
private theorem box26369_12_gram28_left_eq : splitChild? row26369Orientation.signs box26369_12_gram28_run0 0 0 0 7 (140339654262071) false = box26369_12_gram28_left := by decide +kernel

private def box26369_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram28_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box26369_12_gram28_right : Option (Grid 12) := box26369_12_gram28_rightRows.map Grid.ofRows
private theorem box26369_12_gram28_right_eq : splitChild? row26369Orientation.signs box26369_12_gram28_run0 0 0 0 7 (140339654262071) true = box26369_12_gram28_right := by decide +kernel

private def box26369_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram28_left.bind (run row26369Orientation.signs 6 0x709490749083807390727340))).map Grid.toRows)
private def box26369_12_gram29_run0 : Option (Grid 12) := box26369_12_gram29_run0Rows.map Grid.ofRows
private theorem box26369_12_gram29_run0_eq : (box26369_12_gram28_left.bind (run row26369Orientation.signs 6 0x709490749083807390727340)) = box26369_12_gram29_run0 := by decide +kernel

private theorem box26369_12_gram29_run : box26369_12_gram28_left.bind (run row26369Orientation.signs 6 0x709490749083807390727340) = box26369_12_gram29_run0 :=
  box26369_12_gram29_run0_eq

def box26369_12_gram29 : Tree 12 := .close 6 0x709490749083807390727340
private theorem box26369_12_gram29_checked : box26369_12_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram29_run (by decide +kernel)

private def box26369_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram28_right.bind (run row26369Orientation.signs 12 0x924042303298328790748293908392738073827032707340))).map Grid.toRows)
private def box26369_12_gram30_run0 : Option (Grid 12) := box26369_12_gram30_run0Rows.map Grid.ofRows
private theorem box26369_12_gram30_run0_eq : (box26369_12_gram28_right.bind (run row26369Orientation.signs 12 0x924042303298328790748293908392738073827032707340)) = box26369_12_gram30_run0 := by decide +kernel

private theorem box26369_12_gram30_run : box26369_12_gram28_right.bind (run row26369Orientation.signs 12 0x924042303298328790748293908392738073827032707340) = box26369_12_gram30_run0 :=
  box26369_12_gram30_run0_eq

def box26369_12_gram30 : Tree 12 := .close 12 0x924042303298328790748293908392738073827032707340
private theorem box26369_12_gram30_checked : box26369_12_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram30_run (by decide +kernel)

def box26369_12_gram28 : Tree 12 := .split 6 0x927442312160609496744270 0 7 (140339654262071) box26369_12_gram29 box26369_12_gram30
private theorem box26369_12_gram28_checked : box26369_12_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram28_run box26369_12_gram28_left_eq box26369_12_gram28_right_eq box26369_12_gram29_checked box26369_12_gram30_checked

def box26369_12_gram26 : Tree 12 := .split 0 0x0 4 7 (-140339654262072) box26369_12_gram27 box26369_12_gram28
private theorem box26369_12_gram26_checked : box26369_12_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram26_run box26369_12_gram26_left_eq box26369_12_gram26_right_eq box26369_12_gram27_checked box26369_12_gram28_checked

def box26369_12_gram24 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box26369_12_gram25 box26369_12_gram26
private theorem box26369_12_gram24_checked : box26369_12_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram24_run box26369_12_gram24_left_eq box26369_12_gram24_right_eq box26369_12_gram25_checked box26369_12_gram26_checked

private def box26369_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram23_right.bind (run row26369Orientation.signs 17 0x60727620607276206072762060727620607276206310607276949640908380747320))).map Grid.toRows)
private def box26369_12_gram31_run0 : Option (Grid 12) := box26369_12_gram31_run0Rows.map Grid.ofRows
private theorem box26369_12_gram31_run0_eq : (box26369_12_gram23_right.bind (run row26369Orientation.signs 17 0x60727620607276206072762060727620607276206310607276949640908380747320)) = box26369_12_gram31_run0 := by decide +kernel

private theorem box26369_12_gram31_run : box26369_12_gram23_right.bind (run row26369Orientation.signs 17 0x60727620607276206072762060727620607276206310607276949640908380747320) = box26369_12_gram31_run0 :=
  box26369_12_gram31_run0_eq

private def box26369_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram31_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box26369_12_gram31_left : Option (Grid 12) := box26369_12_gram31_leftRows.map Grid.ofRows
private theorem box26369_12_gram31_left_eq : splitChild? row26369Orientation.signs box26369_12_gram31_run0 0 0 4 7 (-163089952817595) false = box26369_12_gram31_left := by decide +kernel

private def box26369_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram31_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box26369_12_gram31_right : Option (Grid 12) := box26369_12_gram31_rightRows.map Grid.ofRows
private theorem box26369_12_gram31_right_eq : splitChild? row26369Orientation.signs box26369_12_gram31_run0 0 0 4 7 (-163089952817595) true = box26369_12_gram31_right := by decide +kernel

private def box26369_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram31_left.bind (run row26369Orientation.signs 1 0x3074))).map Grid.toRows)
private def box26369_12_gram32_run0 : Option (Grid 12) := box26369_12_gram32_run0Rows.map Grid.ofRows
private theorem box26369_12_gram32_run0_eq : (box26369_12_gram31_left.bind (run row26369Orientation.signs 1 0x3074)) = box26369_12_gram32_run0 := by decide +kernel

private theorem box26369_12_gram32_run : box26369_12_gram31_left.bind (run row26369Orientation.signs 1 0x3074) = box26369_12_gram32_run0 :=
  box26369_12_gram32_run0_eq

def box26369_12_gram32 : Tree 12 := .close 1 0x3074
private theorem box26369_12_gram32_checked : box26369_12_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram32_run (by decide +kernel)

private def box26369_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram31_right.bind (run row26369Orientation.signs 32 0x706260988697769496749064968360727062869063407620869776949674936490649683607286906340762086977694967490649683607286906340762086979674906460727620967460727620769460727620))).map Grid.toRows)
private def box26369_12_gram33_run0 : Option (Grid 12) := box26369_12_gram33_run0Rows.map Grid.ofRows
private theorem box26369_12_gram33_run0_eq : (box26369_12_gram31_right.bind (run row26369Orientation.signs 32 0x706260988697769496749064968360727062869063407620869776949674936490649683607286906340762086977694967490649683607286906340762086979674906460727620967460727620769460727620)) = box26369_12_gram33_run0 := by decide +kernel

private def box26369_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram33_run0.bind (run row26369Orientation.signs 10 0x7062609886977694967490649683607270628690))).map Grid.toRows)
private def box26369_12_gram33_run32 : Option (Grid 12) := box26369_12_gram33_run32Rows.map Grid.ofRows
private theorem box26369_12_gram33_run32_eq : (box26369_12_gram33_run0.bind (run row26369Orientation.signs 10 0x7062609886977694967490649683607270628690)) = box26369_12_gram33_run32 := by decide +kernel

private theorem box26369_12_gram33_run : box26369_12_gram31_right.bind (run row26369Orientation.signs 42 0x706260988697769496749064968360727062869063407620869776949674936490649683607286906340762086977694967490649683607286906340762086979674906460727620967460727620769460727620) = box26369_12_gram33_run32 :=
  run_from_eq row26369Orientation.signs 32 10 0x706260988697769496749064968360727062869063407620869776949674936490649683607286906340762086977694967490649683607286906340762086979674906460727620967460727620769460727620 box26369_12_gram33_run0_eq (box26369_12_gram33_run32_eq)

def box26369_12_gram33 : Tree 12 := .close 42 0x706260988697769496749064968360727062869063407620869776949674936490649683607286906340762086977694967490649683607286906340762086979674906460727620967460727620769460727620
private theorem box26369_12_gram33_checked : box26369_12_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram33_run (by decide +kernel)

def box26369_12_gram31 : Tree 12 := .split 17 0x60727620607276206072762060727620607276206310607276949640908380747320 4 7 (-163089952817595) box26369_12_gram32 box26369_12_gram33
private theorem box26369_12_gram31_checked : box26369_12_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram31_run box26369_12_gram31_left_eq box26369_12_gram31_right_eq box26369_12_gram32_checked box26369_12_gram33_checked

def box26369_12_gram23 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box26369_12_gram24 box26369_12_gram31
private theorem box26369_12_gram23_checked : box26369_12_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram23_run box26369_12_gram23_left_eq box26369_12_gram23_right_eq box26369_12_gram24_checked box26369_12_gram31_checked

private theorem box26369_12_gram34_run : box26369_12_gram22_right.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram22_right :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram22_right

private def box26369_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram22_right 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box26369_12_gram34_left : Option (Grid 12) := box26369_12_gram34_leftRows.map Grid.ofRows
private theorem box26369_12_gram34_left_eq : splitChild? row26369Orientation.signs box26369_12_gram22_right 0 0 0 7 (163089952817594) false = box26369_12_gram34_left := by decide +kernel

private def box26369_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram22_right 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box26369_12_gram34_right : Option (Grid 12) := box26369_12_gram34_rightRows.map Grid.ofRows
private theorem box26369_12_gram34_right_eq : splitChild? row26369Orientation.signs box26369_12_gram22_right 0 0 0 7 (163089952817594) true = box26369_12_gram34_right := by decide +kernel

private def box26369_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram34_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_12_gram35_run0 : Option (Grid 12) := box26369_12_gram35_run0Rows.map Grid.ofRows
private theorem box26369_12_gram35_run0_eq : (box26369_12_gram34_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_12_gram35_run0 := by decide +kernel

private theorem box26369_12_gram35_run : box26369_12_gram34_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_12_gram35_run0 :=
  box26369_12_gram35_run0_eq

private def box26369_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram35_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box26369_12_gram35_left : Option (Grid 12) := box26369_12_gram35_leftRows.map Grid.ofRows
private theorem box26369_12_gram35_left_eq : splitChild? row26369Orientation.signs box26369_12_gram35_run0 0 0 4 7 (-72088758595504) false = box26369_12_gram35_left := by decide +kernel

private def box26369_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram35_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box26369_12_gram35_right : Option (Grid 12) := box26369_12_gram35_rightRows.map Grid.ofRows
private theorem box26369_12_gram35_right_eq : splitChild? row26369Orientation.signs box26369_12_gram35_run0 0 0 4 7 (-72088758595504) true = box26369_12_gram35_right := by decide +kernel

private def box26369_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram35_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_12_gram36_run0 : Option (Grid 12) := box26369_12_gram36_run0Rows.map Grid.ofRows
private theorem box26369_12_gram36_run0_eq : (box26369_12_gram35_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_12_gram36_run0 := by decide +kernel

private theorem box26369_12_gram36_run : box26369_12_gram35_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_12_gram36_run0 :=
  box26369_12_gram36_run0_eq

private def box26369_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram36_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box26369_12_gram36_left : Option (Grid 12) := box26369_12_gram36_leftRows.map Grid.ofRows
private theorem box26369_12_gram36_left_eq : splitChild? row26369Orientation.signs box26369_12_gram36_run0 0 0 0 7 (140339654262071) false = box26369_12_gram36_left := by decide +kernel

private def box26369_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram36_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box26369_12_gram36_right : Option (Grid 12) := box26369_12_gram36_rightRows.map Grid.ofRows
private theorem box26369_12_gram36_right_eq : splitChild? row26369Orientation.signs box26369_12_gram36_run0 0 0 0 7 (140339654262071) true = box26369_12_gram36_right := by decide +kernel

private theorem box26369_12_gram37_run : box26369_12_gram36_left.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram36_left :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram36_left

private def box26369_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram36_left 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box26369_12_gram37_left : Option (Grid 12) := box26369_12_gram37_leftRows.map Grid.ofRows
private theorem box26369_12_gram37_left_eq : splitChild? row26369Orientation.signs box26369_12_gram36_left 0 0 4 7 (-94839057151027) false = box26369_12_gram37_left := by decide +kernel

private def box26369_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram36_left 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box26369_12_gram37_right : Option (Grid 12) := box26369_12_gram37_rightRows.map Grid.ofRows
private theorem box26369_12_gram37_right_eq : splitChild? row26369Orientation.signs box26369_12_gram36_left 0 0 4 7 (-94839057151027) true = box26369_12_gram37_right := by decide +kernel

private def box26369_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram37_left.bind (run row26369Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box26369_12_gram38_run0 : Option (Grid 12) := box26369_12_gram38_run0Rows.map Grid.ofRows
private theorem box26369_12_gram38_run0_eq : (box26369_12_gram37_left.bind (run row26369Orientation.signs 5 0x70949074907292744270)) = box26369_12_gram38_run0 := by decide +kernel

private theorem box26369_12_gram38_run : box26369_12_gram37_left.bind (run row26369Orientation.signs 5 0x70949074907292744270) = box26369_12_gram38_run0 :=
  box26369_12_gram38_run0_eq

def box26369_12_gram38 : Tree 12 := .close 5 0x70949074907292744270
private theorem box26369_12_gram38_checked : box26369_12_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram38_run (by decide +kernel)

private def box26369_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram37_right.bind (run row26369Orientation.signs 6 0x409770949074907292744270))).map Grid.toRows)
private def box26369_12_gram39_run0 : Option (Grid 12) := box26369_12_gram39_run0Rows.map Grid.ofRows
private theorem box26369_12_gram39_run0_eq : (box26369_12_gram37_right.bind (run row26369Orientation.signs 6 0x409770949074907292744270)) = box26369_12_gram39_run0 := by decide +kernel

private theorem box26369_12_gram39_run : box26369_12_gram37_right.bind (run row26369Orientation.signs 6 0x409770949074907292744270) = box26369_12_gram39_run0 :=
  box26369_12_gram39_run0_eq

def box26369_12_gram39 : Tree 12 := .close 6 0x409770949074907292744270
private theorem box26369_12_gram39_checked : box26369_12_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram39_run (by decide +kernel)

def box26369_12_gram37 : Tree 12 := .split 0 0x0 4 7 (-94839057151027) box26369_12_gram38 box26369_12_gram39
private theorem box26369_12_gram37_checked : box26369_12_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram37_run box26369_12_gram37_left_eq box26369_12_gram37_right_eq box26369_12_gram38_checked box26369_12_gram39_checked

private def box26369_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram36_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_12_gram40_run0 : Option (Grid 12) := box26369_12_gram40_run0Rows.map Grid.ofRows
private theorem box26369_12_gram40_run0_eq : (box26369_12_gram36_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_12_gram40_run0 := by decide +kernel

private theorem box26369_12_gram40_run : box26369_12_gram36_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_12_gram40_run0 :=
  box26369_12_gram40_run0_eq

private def box26369_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram40_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box26369_12_gram40_left : Option (Grid 12) := box26369_12_gram40_leftRows.map Grid.ofRows
private theorem box26369_12_gram40_left_eq : splitChild? row26369Orientation.signs box26369_12_gram40_run0 0 0 4 7 (-94839057151027) false = box26369_12_gram40_left := by decide +kernel

private def box26369_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram40_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box26369_12_gram40_right : Option (Grid 12) := box26369_12_gram40_rightRows.map Grid.ofRows
private theorem box26369_12_gram40_right_eq : splitChild? row26369Orientation.signs box26369_12_gram40_run0 0 0 4 7 (-94839057151027) true = box26369_12_gram40_right := by decide +kernel

private def box26369_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram40_left.bind (run row26369Orientation.signs 28 0xa083a073a0438043a382a832849084708270a4978097a087a3957094907480939072a932a387a37492749283908382738073427032707340))).map Grid.toRows)
private def box26369_12_gram41_run0 : Option (Grid 12) := box26369_12_gram41_run0Rows.map Grid.ofRows
private theorem box26369_12_gram41_run0_eq : (box26369_12_gram40_left.bind (run row26369Orientation.signs 28 0xa083a073a0438043a382a832849084708270a4978097a087a3957094907480939072a932a387a37492749283908382738073427032707340)) = box26369_12_gram41_run0 := by decide +kernel

private theorem box26369_12_gram41_run : box26369_12_gram40_left.bind (run row26369Orientation.signs 28 0xa083a073a0438043a382a832849084708270a4978097a087a3957094907480939072a932a387a37492749283908382738073427032707340) = box26369_12_gram41_run0 :=
  box26369_12_gram41_run0_eq

def box26369_12_gram41 : Tree 12 := .close 28 0xa083a073a0438043a382a832849084708270a4978097a087a3957094907480939072a932a387a37492749283908382738073427032707340
private theorem box26369_12_gram41_checked : box26369_12_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram41_run (by decide +kernel)

private def box26369_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram40_right.bind (run row26369Orientation.signs 21 0x91a5a982a18221808270914091308097907480939072a876927492838273827176214270327073407140))).map Grid.toRows)
private def box26369_12_gram42_run0 : Option (Grid 12) := box26369_12_gram42_run0Rows.map Grid.ofRows
private theorem box26369_12_gram42_run0_eq : (box26369_12_gram40_right.bind (run row26369Orientation.signs 21 0x91a5a982a18221808270914091308097907480939072a876927492838273827176214270327073407140)) = box26369_12_gram42_run0 := by decide +kernel

private theorem box26369_12_gram42_run : box26369_12_gram40_right.bind (run row26369Orientation.signs 21 0x91a5a982a18221808270914091308097907480939072a876927492838273827176214270327073407140) = box26369_12_gram42_run0 :=
  box26369_12_gram42_run0_eq

def box26369_12_gram42 : Tree 12 := .close 21 0x91a5a982a18221808270914091308097907480939072a876927492838273827176214270327073407140
private theorem box26369_12_gram42_checked : box26369_12_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram42_run (by decide +kernel)

def box26369_12_gram40 : Tree 12 := .split 1 0x7130 4 7 (-94839057151027) box26369_12_gram41 box26369_12_gram42
private theorem box26369_12_gram40_checked : box26369_12_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram40_run box26369_12_gram40_left_eq box26369_12_gram40_right_eq box26369_12_gram41_checked box26369_12_gram42_checked

def box26369_12_gram36 : Tree 12 := .split 1 0xa497 0 7 (140339654262071) box26369_12_gram37 box26369_12_gram40
private theorem box26369_12_gram36_checked : box26369_12_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram36_run box26369_12_gram36_left_eq box26369_12_gram36_right_eq box26369_12_gram37_checked box26369_12_gram40_checked

private theorem box26369_12_gram43_run : box26369_12_gram35_right.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram35_right :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram35_right

private def box26369_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram35_right 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box26369_12_gram43_left : Option (Grid 12) := box26369_12_gram43_leftRows.map Grid.ofRows
private theorem box26369_12_gram43_left_eq : splitChild? row26369Orientation.signs box26369_12_gram35_right 0 0 4 7 (-49338460039981) false = box26369_12_gram43_left := by decide +kernel

private def box26369_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram35_right 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box26369_12_gram43_right : Option (Grid 12) := box26369_12_gram43_rightRows.map Grid.ofRows
private theorem box26369_12_gram43_right_eq : splitChild? row26369Orientation.signs box26369_12_gram35_right 0 0 4 7 (-49338460039981) true = box26369_12_gram43_right := by decide +kernel

private def box26369_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram43_left.bind (run row26369Orientation.signs 4 0xa497a08780737340))).map Grid.toRows)
private def box26369_12_gram44_run0 : Option (Grid 12) := box26369_12_gram44_run0Rows.map Grid.ofRows
private theorem box26369_12_gram44_run0_eq : (box26369_12_gram43_left.bind (run row26369Orientation.signs 4 0xa497a08780737340)) = box26369_12_gram44_run0 := by decide +kernel

private theorem box26369_12_gram44_run : box26369_12_gram43_left.bind (run row26369Orientation.signs 4 0xa497a08780737340) = box26369_12_gram44_run0 :=
  box26369_12_gram44_run0_eq

private def box26369_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram44_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box26369_12_gram44_left : Option (Grid 12) := box26369_12_gram44_leftRows.map Grid.ofRows
private theorem box26369_12_gram44_left_eq : splitChild? row26369Orientation.signs box26369_12_gram44_run0 0 0 0 7 (140339654262071) false = box26369_12_gram44_left := by decide +kernel

private def box26369_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram44_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box26369_12_gram44_right : Option (Grid 12) := box26369_12_gram44_rightRows.map Grid.ofRows
private theorem box26369_12_gram44_right_eq : splitChild? row26369Orientation.signs box26369_12_gram44_run0 0 0 0 7 (140339654262071) true = box26369_12_gram44_right := by decide +kernel

private def box26369_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram44_left.bind (run row26369Orientation.signs 31 0xa25152a0218082705210a187a08771948093509381438043a8908490847093409130a087a07490748093804390728470a876927480737621427073407140))).map Grid.toRows)
private def box26369_12_gram45_run0 : Option (Grid 12) := box26369_12_gram45_run0Rows.map Grid.ofRows
private theorem box26369_12_gram45_run0_eq : (box26369_12_gram44_left.bind (run row26369Orientation.signs 31 0xa25152a0218082705210a187a08771948093509381438043a8908490847093409130a087a07490748093804390728470a876927480737621427073407140)) = box26369_12_gram45_run0 := by decide +kernel

private theorem box26369_12_gram45_run : box26369_12_gram44_left.bind (run row26369Orientation.signs 31 0xa25152a0218082705210a187a08771948093509381438043a8908490847093409130a087a07490748093804390728470a876927480737621427073407140) = box26369_12_gram45_run0 :=
  box26369_12_gram45_run0_eq

def box26369_12_gram45 : Tree 12 := .close 31 0xa25152a0218082705210a187a08771948093509381438043a8908490847093409130a087a07490748093804390728470a876927480737621427073407140
private theorem box26369_12_gram45_checked : box26369_12_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram45_run (by decide +kernel)

private def box26369_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram44_right.bind (run row26369Orientation.signs 27 0xa195a982a182a951a821928021808270a187a1958093a890914091308097a07490748093a4739072a387a87692747621427073407140))).map Grid.toRows)
private def box26369_12_gram46_run0 : Option (Grid 12) := box26369_12_gram46_run0Rows.map Grid.ofRows
private theorem box26369_12_gram46_run0_eq : (box26369_12_gram44_right.bind (run row26369Orientation.signs 27 0xa195a982a182a951a821928021808270a187a1958093a890914091308097a07490748093a4739072a387a87692747621427073407140)) = box26369_12_gram46_run0 := by decide +kernel

private theorem box26369_12_gram46_run : box26369_12_gram44_right.bind (run row26369Orientation.signs 27 0xa195a982a182a951a821928021808270a187a1958093a890914091308097a07490748093a4739072a387a87692747621427073407140) = box26369_12_gram46_run0 :=
  box26369_12_gram46_run0_eq

def box26369_12_gram46 : Tree 12 := .close 27 0xa195a982a182a951a821928021808270a187a1958093a890914091308097a07490748093a4739072a387a87692747621427073407140
private theorem box26369_12_gram46_checked : box26369_12_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram46_run (by decide +kernel)

def box26369_12_gram44 : Tree 12 := .split 4 0xa497a08780737340 0 7 (140339654262071) box26369_12_gram45 box26369_12_gram46
private theorem box26369_12_gram44_checked : box26369_12_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram44_run box26369_12_gram44_left_eq box26369_12_gram44_right_eq box26369_12_gram45_checked box26369_12_gram46_checked

private def box26369_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram43_right.bind (run row26369Orientation.signs 8 0xa1959130907292744271217442707140))).map Grid.toRows)
private def box26369_12_gram47_run0 : Option (Grid 12) := box26369_12_gram47_run0Rows.map Grid.ofRows
private theorem box26369_12_gram47_run0_eq : (box26369_12_gram43_right.bind (run row26369Orientation.signs 8 0xa1959130907292744271217442707140)) = box26369_12_gram47_run0 := by decide +kernel

private theorem box26369_12_gram47_run : box26369_12_gram43_right.bind (run row26369Orientation.signs 8 0xa1959130907292744271217442707140) = box26369_12_gram47_run0 :=
  box26369_12_gram47_run0_eq

private def box26369_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram47_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box26369_12_gram47_left : Option (Grid 12) := box26369_12_gram47_leftRows.map Grid.ofRows
private theorem box26369_12_gram47_left_eq : splitChild? row26369Orientation.signs box26369_12_gram47_run0 0 0 0 7 (140339654262071) false = box26369_12_gram47_left := by decide +kernel

private def box26369_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram47_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box26369_12_gram47_right : Option (Grid 12) := box26369_12_gram47_rightRows.map Grid.ofRows
private theorem box26369_12_gram47_right_eq : splitChild? row26369Orientation.signs box26369_12_gram47_run0 0 0 0 7 (140339654262071) true = box26369_12_gram47_right := by decide +kernel

private def box26369_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram47_left.bind (run row26369Orientation.signs 29 0x90a880a7a097a093a953a871a951a821a321a310a387a187a087a195a9829072a821827091409130213092748073907282714270327073407140))).map Grid.toRows)
private def box26369_12_gram48_run0 : Option (Grid 12) := box26369_12_gram48_run0Rows.map Grid.ofRows
private theorem box26369_12_gram48_run0_eq : (box26369_12_gram47_left.bind (run row26369Orientation.signs 29 0x90a880a7a097a093a953a871a951a821a321a310a387a187a087a195a9829072a821827091409130213092748073907282714270327073407140)) = box26369_12_gram48_run0 := by decide +kernel

private theorem box26369_12_gram48_run : box26369_12_gram47_left.bind (run row26369Orientation.signs 29 0x90a880a7a097a093a953a871a951a821a321a310a387a187a087a195a9829072a821827091409130213092748073907282714270327073407140) = box26369_12_gram48_run0 :=
  box26369_12_gram48_run0_eq

def box26369_12_gram48 : Tree 12 := .close 29 0x90a880a7a097a093a953a871a951a821a321a310a387a187a087a195a9829072a821827091409130213092748073907282714270327073407140
private theorem box26369_12_gram48_checked : box26369_12_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram48_run (by decide +kernel)

private def box26369_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram47_right.bind (run row26369Orientation.signs 22 0xa187a195a9828271a82121809140913091a5a195a982a1829072827121808270927490748043847142707140))).map Grid.toRows)
private def box26369_12_gram49_run0 : Option (Grid 12) := box26369_12_gram49_run0Rows.map Grid.ofRows
private theorem box26369_12_gram49_run0_eq : (box26369_12_gram47_right.bind (run row26369Orientation.signs 22 0xa187a195a9828271a82121809140913091a5a195a982a1829072827121808270927490748043847142707140)) = box26369_12_gram49_run0 := by decide +kernel

private theorem box26369_12_gram49_run : box26369_12_gram47_right.bind (run row26369Orientation.signs 22 0xa187a195a9828271a82121809140913091a5a195a982a1829072827121808270927490748043847142707140) = box26369_12_gram49_run0 :=
  box26369_12_gram49_run0_eq

def box26369_12_gram49 : Tree 12 := .close 22 0xa187a195a9828271a82121809140913091a5a195a982a1829072827121808270927490748043847142707140
private theorem box26369_12_gram49_checked : box26369_12_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram49_run (by decide +kernel)

def box26369_12_gram47 : Tree 12 := .split 8 0xa1959130907292744271217442707140 0 7 (140339654262071) box26369_12_gram48 box26369_12_gram49
private theorem box26369_12_gram47_checked : box26369_12_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram47_run box26369_12_gram47_left_eq box26369_12_gram47_right_eq box26369_12_gram48_checked box26369_12_gram49_checked

def box26369_12_gram43 : Tree 12 := .split 0 0x0 4 7 (-49338460039981) box26369_12_gram44 box26369_12_gram47
private theorem box26369_12_gram43_checked : box26369_12_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram43_run box26369_12_gram43_left_eq box26369_12_gram43_right_eq box26369_12_gram44_checked box26369_12_gram47_checked

def box26369_12_gram35 : Tree 12 := .split 1 0x7130 4 7 (-72088758595504) box26369_12_gram36 box26369_12_gram43
private theorem box26369_12_gram35_checked : box26369_12_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram35_run box26369_12_gram35_left_eq box26369_12_gram35_right_eq box26369_12_gram36_checked box26369_12_gram43_checked

private def box26369_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram34_right.bind (run row26369Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26369_12_gram50_run0 : Option (Grid 12) := box26369_12_gram50_run0Rows.map Grid.ofRows
private theorem box26369_12_gram50_run0_eq : (box26369_12_gram34_right.bind (run row26369Orientation.signs 1 0x7320)) = box26369_12_gram50_run0 := by decide +kernel

private theorem box26369_12_gram50_run : box26369_12_gram34_right.bind (run row26369Orientation.signs 1 0x7320) = box26369_12_gram50_run0 :=
  box26369_12_gram50_run0_eq

private def box26369_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram50_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box26369_12_gram50_left : Option (Grid 12) := box26369_12_gram50_leftRows.map Grid.ofRows
private theorem box26369_12_gram50_left_eq : splitChild? row26369Orientation.signs box26369_12_gram50_run0 0 0 4 7 (-72088758595504) false = box26369_12_gram50_left := by decide +kernel

private def box26369_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram50_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box26369_12_gram50_right : Option (Grid 12) := box26369_12_gram50_rightRows.map Grid.ofRows
private theorem box26369_12_gram50_right_eq : splitChild? row26369Orientation.signs box26369_12_gram50_run0 0 0 4 7 (-72088758595504) true = box26369_12_gram50_right := by decide +kernel

private def box26369_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram50_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_12_gram51_run0 : Option (Grid 12) := box26369_12_gram51_run0Rows.map Grid.ofRows
private theorem box26369_12_gram51_run0_eq : (box26369_12_gram50_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_12_gram51_run0 := by decide +kernel

private theorem box26369_12_gram51_run : box26369_12_gram50_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_12_gram51_run0 :=
  box26369_12_gram51_run0_eq

private def box26369_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram51_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box26369_12_gram51_left : Option (Grid 12) := box26369_12_gram51_leftRows.map Grid.ofRows
private theorem box26369_12_gram51_left_eq : splitChild? row26369Orientation.signs box26369_12_gram51_run0 0 0 0 7 (185840251373117) false = box26369_12_gram51_left := by decide +kernel

private def box26369_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram51_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box26369_12_gram51_right : Option (Grid 12) := box26369_12_gram51_rightRows.map Grid.ofRows
private theorem box26369_12_gram51_right_eq : splitChild? row26369Orientation.signs box26369_12_gram51_run0 0 0 0 7 (185840251373117) true = box26369_12_gram51_right := by decide +kernel

private def box26369_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram51_left.bind (run row26369Orientation.signs 3 0x827071307340))).map Grid.toRows)
private def box26369_12_gram52_run0 : Option (Grid 12) := box26369_12_gram52_run0Rows.map Grid.ofRows
private theorem box26369_12_gram52_run0_eq : (box26369_12_gram51_left.bind (run row26369Orientation.signs 3 0x827071307340)) = box26369_12_gram52_run0 := by decide +kernel

private theorem box26369_12_gram52_run : box26369_12_gram51_left.bind (run row26369Orientation.signs 3 0x827071307340) = box26369_12_gram52_run0 :=
  box26369_12_gram52_run0_eq

private def box26369_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram52_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box26369_12_gram52_left : Option (Grid 12) := box26369_12_gram52_leftRows.map Grid.ofRows
private theorem box26369_12_gram52_left_eq : splitChild? row26369Orientation.signs box26369_12_gram52_run0 0 0 4 7 (-94839057151027) false = box26369_12_gram52_left := by decide +kernel

private def box26369_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram52_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box26369_12_gram52_right : Option (Grid 12) := box26369_12_gram52_rightRows.map Grid.ofRows
private theorem box26369_12_gram52_right_eq : splitChild? row26369Orientation.signs box26369_12_gram52_run0 0 0 4 7 (-94839057151027) true = box26369_12_gram52_right := by decide +kernel

private def box26369_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram52_left.bind (run row26369Orientation.signs 27 0xa951a1409140a9309130a387a187a087a07490749072a832a497a39592749283a932827142312130a387a37492744270327073407140))).map Grid.toRows)
private def box26369_12_gram53_run0 : Option (Grid 12) := box26369_12_gram53_run0Rows.map Grid.ofRows
private theorem box26369_12_gram53_run0_eq : (box26369_12_gram52_left.bind (run row26369Orientation.signs 27 0xa951a1409140a9309130a387a187a087a07490749072a832a497a39592749283a932827142312130a387a37492744270327073407140)) = box26369_12_gram53_run0 := by decide +kernel

private theorem box26369_12_gram53_run : box26369_12_gram52_left.bind (run row26369Orientation.signs 27 0xa951a1409140a9309130a387a187a087a07490749072a832a497a39592749283a932827142312130a387a37492744270327073407140) = box26369_12_gram53_run0 :=
  box26369_12_gram53_run0_eq

def box26369_12_gram53 : Tree 12 := .close 27 0xa951a1409140a9309130a387a187a087a07490749072a832a497a39592749283a932827142312130a387a37492744270327073407140
private theorem box26369_12_gram53_checked : box26369_12_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram53_run (by decide +kernel)

private def box26369_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram52_right.bind (run row26369Orientation.signs 20 0x803181a7a1958093a83291308097a395a37490749072a932a497a387a37492838273327073407140))).map Grid.toRows)
private def box26369_12_gram54_run0 : Option (Grid 12) := box26369_12_gram54_run0Rows.map Grid.ofRows
private theorem box26369_12_gram54_run0_eq : (box26369_12_gram52_right.bind (run row26369Orientation.signs 20 0x803181a7a1958093a83291308097a395a37490749072a932a497a387a37492838273327073407140)) = box26369_12_gram54_run0 := by decide +kernel

private theorem box26369_12_gram54_run : box26369_12_gram52_right.bind (run row26369Orientation.signs 20 0x803181a7a1958093a83291308097a395a37490749072a932a497a387a37492838273327073407140) = box26369_12_gram54_run0 :=
  box26369_12_gram54_run0_eq

def box26369_12_gram54 : Tree 12 := .close 20 0x803181a7a1958093a83291308097a395a37490749072a932a497a387a37492838273327073407140
private theorem box26369_12_gram54_checked : box26369_12_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram54_run (by decide +kernel)

def box26369_12_gram52 : Tree 12 := .split 3 0x827071307340 4 7 (-94839057151027) box26369_12_gram53 box26369_12_gram54
private theorem box26369_12_gram52_checked : box26369_12_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram52_run box26369_12_gram52_left_eq box26369_12_gram52_right_eq box26369_12_gram53_checked box26369_12_gram54_checked

private def box26369_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram51_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320))).map Grid.toRows)
private def box26369_12_gram55_run0 : Option (Grid 12) := box26369_12_gram55_run0Rows.map Grid.ofRows
private theorem box26369_12_gram55_run0_eq : (box26369_12_gram51_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320)) = box26369_12_gram55_run0 := by decide +kernel

private theorem box26369_12_gram55_run : box26369_12_gram51_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320) = box26369_12_gram55_run0 :=
  box26369_12_gram55_run0_eq

private def box26369_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram55_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box26369_12_gram55_left : Option (Grid 12) := box26369_12_gram55_leftRows.map Grid.ofRows
private theorem box26369_12_gram55_left_eq : splitChild? row26369Orientation.signs box26369_12_gram55_run0 0 0 4 7 (-94839057151027) false = box26369_12_gram55_left := by decide +kernel

private def box26369_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram55_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box26369_12_gram55_right : Option (Grid 12) := box26369_12_gram55_rightRows.map Grid.ofRows
private theorem box26369_12_gram55_right_eq : splitChild? row26369Orientation.signs box26369_12_gram55_run0 0 0 4 7 (-94839057151027) true = box26369_12_gram55_right := by decide +kernel

private def box26369_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram55_left.bind (run row26369Orientation.signs 32 0xa382a832827132a0214071307320329882974297a387a087a3959274a0749283a93282714231a8402140a4974297a08792749283a932a47184718271423121407130a3204297a387a8769274a0748074928382713270764073407140))).map Grid.toRows)
private def box26369_12_gram56_run0 : Option (Grid 12) := box26369_12_gram56_run0Rows.map Grid.ofRows
private theorem box26369_12_gram56_run0_eq : (box26369_12_gram55_left.bind (run row26369Orientation.signs 32 0xa382a832827132a0214071307320329882974297a387a087a3959274a0749283a93282714231a8402140a4974297a08792749283a932a47184718271423121407130a3204297a387a8769274a0748074928382713270764073407140)) = box26369_12_gram56_run0 := by decide +kernel

private def box26369_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram56_run0.bind (run row26369Orientation.signs 14 0xa382a832827132a0214071307320329882974297a387a087a3959274))).map Grid.toRows)
private def box26369_12_gram56_run32 : Option (Grid 12) := box26369_12_gram56_run32Rows.map Grid.ofRows
private theorem box26369_12_gram56_run32_eq : (box26369_12_gram56_run0.bind (run row26369Orientation.signs 14 0xa382a832827132a0214071307320329882974297a387a087a3959274)) = box26369_12_gram56_run32 := by decide +kernel

private theorem box26369_12_gram56_run : box26369_12_gram55_left.bind (run row26369Orientation.signs 46 0xa382a832827132a0214071307320329882974297a387a087a3959274a0749283a93282714231a8402140a4974297a08792749283a932a47184718271423121407130a3204297a387a8769274a0748074928382713270764073407140) = box26369_12_gram56_run32 :=
  run_from_eq row26369Orientation.signs 32 14 0xa382a832827132a0214071307320329882974297a387a087a3959274a0749283a93282714231a8402140a4974297a08792749283a932a47184718271423121407130a3204297a387a8769274a0748074928382713270764073407140 box26369_12_gram56_run0_eq (box26369_12_gram56_run32_eq)

def box26369_12_gram56 : Tree 12 := .close 46 0xa382a832827132a0214071307320329882974297a387a087a3959274a0749283a93282714231a8402140a4974297a08792749283a932a47184718271423121407130a3204297a387a8769274a0748074928382713270764073407140
private theorem box26369_12_gram56_checked : box26369_12_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram56_run (by decide +kernel)

private def box26369_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram55_right.bind (run row26369Orientation.signs 30 0x95a3a953a93232a0a340a387a0879274a0748072a832a47142312140a4974297a387a395a3749283a98282712130a4979283a9828271327073407140))).map Grid.toRows)
private def box26369_12_gram57_run0 : Option (Grid 12) := box26369_12_gram57_run0Rows.map Grid.ofRows
private theorem box26369_12_gram57_run0_eq : (box26369_12_gram55_right.bind (run row26369Orientation.signs 30 0x95a3a953a93232a0a340a387a0879274a0748072a832a47142312140a4974297a387a395a3749283a98282712130a4979283a9828271327073407140)) = box26369_12_gram57_run0 := by decide +kernel

private theorem box26369_12_gram57_run : box26369_12_gram55_right.bind (run row26369Orientation.signs 30 0x95a3a953a93232a0a340a387a0879274a0748072a832a47142312140a4974297a387a395a3749283a98282712130a4979283a9828271327073407140) = box26369_12_gram57_run0 :=
  box26369_12_gram57_run0_eq

def box26369_12_gram57 : Tree 12 := .close 30 0x95a3a953a93232a0a340a387a0879274a0748072a832a47142312140a4974297a387a395a3749283a98282712130a4979283a9828271327073407140
private theorem box26369_12_gram57_checked : box26369_12_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram57_run (by decide +kernel)

def box26369_12_gram55 : Tree 12 := .split 8 0x42318270713021308074327073407320 4 7 (-94839057151027) box26369_12_gram56 box26369_12_gram57
private theorem box26369_12_gram55_checked : box26369_12_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram55_run box26369_12_gram55_left_eq box26369_12_gram55_right_eq box26369_12_gram56_checked box26369_12_gram57_checked

def box26369_12_gram51 : Tree 12 := .split 1 0xa497 0 7 (185840251373117) box26369_12_gram52 box26369_12_gram55
private theorem box26369_12_gram51_checked : box26369_12_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram51_run box26369_12_gram51_left_eq box26369_12_gram51_right_eq box26369_12_gram52_checked box26369_12_gram55_checked

private theorem box26369_12_gram58_run : box26369_12_gram50_right.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram50_right :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram50_right

private def box26369_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram50_right 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box26369_12_gram58_left : Option (Grid 12) := box26369_12_gram58_leftRows.map Grid.ofRows
private theorem box26369_12_gram58_left_eq : splitChild? row26369Orientation.signs box26369_12_gram50_right 0 0 0 7 (185840251373117) false = box26369_12_gram58_left := by decide +kernel

private def box26369_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram50_right 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box26369_12_gram58_right : Option (Grid 12) := box26369_12_gram58_rightRows.map Grid.ofRows
private theorem box26369_12_gram58_right_eq : splitChild? row26369Orientation.signs box26369_12_gram50_right 0 0 0 7 (185840251373117) true = box26369_12_gram58_right := by decide +kernel

private def box26369_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram58_left.bind (run row26369Orientation.signs 6 0x213032707340734171407130))).map Grid.toRows)
private def box26369_12_gram59_run0 : Option (Grid 12) := box26369_12_gram59_run0Rows.map Grid.ofRows
private theorem box26369_12_gram59_run0_eq : (box26369_12_gram58_left.bind (run row26369Orientation.signs 6 0x213032707340734171407130)) = box26369_12_gram59_run0 := by decide +kernel

private theorem box26369_12_gram59_run : box26369_12_gram58_left.bind (run row26369Orientation.signs 6 0x213032707340734171407130) = box26369_12_gram59_run0 :=
  box26369_12_gram59_run0_eq

private def box26369_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram59_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box26369_12_gram59_left : Option (Grid 12) := box26369_12_gram59_leftRows.map Grid.ofRows
private theorem box26369_12_gram59_left_eq : splitChild? row26369Orientation.signs box26369_12_gram59_run0 0 0 4 7 (-49338460039981) false = box26369_12_gram59_left := by decide +kernel

private def box26369_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram59_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box26369_12_gram59_right : Option (Grid 12) := box26369_12_gram59_rightRows.map Grid.ofRows
private theorem box26369_12_gram59_right_eq : splitChild? row26369Orientation.signs box26369_12_gram59_run0 0 0 4 7 (-49338460039981) true = box26369_12_gram59_right := by decide +kernel

private def box26369_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram59_left.bind (run row26369Orientation.signs 20 0xa293a953a387a832a395a374a932a497a387a932a832a374928382712130a497a387327073407140))).map Grid.toRows)
private def box26369_12_gram60_run0 : Option (Grid 12) := box26369_12_gram60_run0Rows.map Grid.ofRows
private theorem box26369_12_gram60_run0_eq : (box26369_12_gram59_left.bind (run row26369Orientation.signs 20 0xa293a953a387a832a395a374a932a497a387a932a832a374928382712130a497a387327073407140)) = box26369_12_gram60_run0 := by decide +kernel

private theorem box26369_12_gram60_run : box26369_12_gram59_left.bind (run row26369Orientation.signs 20 0xa293a953a387a832a395a374a932a497a387a932a832a374928382712130a497a387327073407140) = box26369_12_gram60_run0 :=
  box26369_12_gram60_run0_eq

def box26369_12_gram60 : Tree 12 := .close 20 0xa293a953a387a832a395a374a932a497a387a932a832a374928382712130a497a387327073407140
private theorem box26369_12_gram60_checked : box26369_12_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram60_run (by decide +kernel)

private def box26369_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram59_right.bind (run row26369Orientation.signs 32 0x32919271934191409130213032a891a5a395a9829072a83292818271904121809130a387a18791a5a395a982a182a87290728072827121808270927490748043a3728072847182714271427073407140))).map Grid.toRows)
private def box26369_12_gram61_run0 : Option (Grid 12) := box26369_12_gram61_run0Rows.map Grid.ofRows
private theorem box26369_12_gram61_run0_eq : (box26369_12_gram59_right.bind (run row26369Orientation.signs 32 0x32919271934191409130213032a891a5a395a9829072a83292818271904121809130a387a18791a5a395a982a182a87290728072827121808270927490748043a3728072847182714271427073407140)) = box26369_12_gram61_run0 := by decide +kernel

private def box26369_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram61_run0.bind (run row26369Orientation.signs 8 0x32919271934191409130213032a891a5))).map Grid.toRows)
private def box26369_12_gram61_run32 : Option (Grid 12) := box26369_12_gram61_run32Rows.map Grid.ofRows
private theorem box26369_12_gram61_run32_eq : (box26369_12_gram61_run0.bind (run row26369Orientation.signs 8 0x32919271934191409130213032a891a5)) = box26369_12_gram61_run32 := by decide +kernel

private theorem box26369_12_gram61_run : box26369_12_gram59_right.bind (run row26369Orientation.signs 40 0x32919271934191409130213032a891a5a395a9829072a83292818271904121809130a387a18791a5a395a982a182a87290728072827121808270927490748043a3728072847182714271427073407140) = box26369_12_gram61_run32 :=
  run_from_eq row26369Orientation.signs 32 8 0x32919271934191409130213032a891a5a395a9829072a83292818271904121809130a387a18791a5a395a982a182a87290728072827121808270927490748043a3728072847182714271427073407140 box26369_12_gram61_run0_eq (box26369_12_gram61_run32_eq)

def box26369_12_gram61 : Tree 12 := .close 40 0x32919271934191409130213032a891a5a395a9829072a83292818271904121809130a387a18791a5a395a982a182a87290728072827121808270927490748043a3728072847182714271427073407140
private theorem box26369_12_gram61_checked : box26369_12_gram61.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram61_run (by decide +kernel)

def box26369_12_gram59 : Tree 12 := .split 6 0x213032707340734171407130 4 7 (-49338460039981) box26369_12_gram60 box26369_12_gram61
private theorem box26369_12_gram59_checked : box26369_12_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram59_run box26369_12_gram59_left_eq box26369_12_gram59_right_eq box26369_12_gram60_checked box26369_12_gram61_checked

private def box26369_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram58_right.bind (run row26369Orientation.signs 9 0x928382712130827332707340714071307320))).map Grid.toRows)
private def box26369_12_gram62_run0 : Option (Grid 12) := box26369_12_gram62_run0Rows.map Grid.ofRows
private theorem box26369_12_gram62_run0_eq : (box26369_12_gram58_right.bind (run row26369Orientation.signs 9 0x928382712130827332707340714071307320)) = box26369_12_gram62_run0 := by decide +kernel

private theorem box26369_12_gram62_run : box26369_12_gram58_right.bind (run row26369Orientation.signs 9 0x928382712130827332707340714071307320) = box26369_12_gram62_run0 :=
  box26369_12_gram62_run0_eq

private def box26369_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram62_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box26369_12_gram62_left : Option (Grid 12) := box26369_12_gram62_leftRows.map Grid.ofRows
private theorem box26369_12_gram62_left_eq : splitChild? row26369Orientation.signs box26369_12_gram62_run0 0 0 4 7 (-49338460039981) false = box26369_12_gram62_left := by decide +kernel

private def box26369_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram62_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box26369_12_gram62_right : Option (Grid 12) := box26369_12_gram62_rightRows.map Grid.ofRows
private theorem box26369_12_gram62_right_eq : splitChild? row26369Orientation.signs box26369_12_gram62_run0 0 0 4 7 (-49338460039981) true = box26369_12_gram62_right := by decide +kernel

private def box26369_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram62_left.bind (run row26369Orientation.signs 17 0xa293a953a387a395a982a83282712130a387a3959283a982a3728271327073407140))).map Grid.toRows)
private def box26369_12_gram63_run0 : Option (Grid 12) := box26369_12_gram63_run0Rows.map Grid.ofRows
private theorem box26369_12_gram63_run0_eq : (box26369_12_gram62_left.bind (run row26369Orientation.signs 17 0xa293a953a387a395a982a83282712130a387a3959283a982a3728271327073407140)) = box26369_12_gram63_run0 := by decide +kernel

private theorem box26369_12_gram63_run : box26369_12_gram62_left.bind (run row26369Orientation.signs 17 0xa293a953a387a395a982a83282712130a387a3959283a982a3728271327073407140) = box26369_12_gram63_run0 :=
  box26369_12_gram63_run0_eq

def box26369_12_gram63 : Tree 12 := .close 17 0xa293a953a387a395a982a83282712130a387a3959283a982a3728271327073407140
private theorem box26369_12_gram63_checked : box26369_12_gram63.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram63_run (by decide +kernel)

private def box26369_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram62_right.bind (run row26369Orientation.signs 24 0x93a5a98292818271218091a5804384a7a387a187a832a471a497a387a187a395a982a872a37280728471827173407140))).map Grid.toRows)
private def box26369_12_gram64_run0 : Option (Grid 12) := box26369_12_gram64_run0Rows.map Grid.ofRows
private theorem box26369_12_gram64_run0_eq : (box26369_12_gram62_right.bind (run row26369Orientation.signs 24 0x93a5a98292818271218091a5804384a7a387a187a832a471a497a387a187a395a982a872a37280728471827173407140)) = box26369_12_gram64_run0 := by decide +kernel

private theorem box26369_12_gram64_run : box26369_12_gram62_right.bind (run row26369Orientation.signs 24 0x93a5a98292818271218091a5804384a7a387a187a832a471a497a387a187a395a982a872a37280728471827173407140) = box26369_12_gram64_run0 :=
  box26369_12_gram64_run0_eq

def box26369_12_gram64 : Tree 12 := .close 24 0x93a5a98292818271218091a5804384a7a387a187a832a471a497a387a187a395a982a872a37280728471827173407140
private theorem box26369_12_gram64_checked : box26369_12_gram64.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram64_run (by decide +kernel)

def box26369_12_gram62 : Tree 12 := .split 9 0x928382712130827332707340714071307320 4 7 (-49338460039981) box26369_12_gram63 box26369_12_gram64
private theorem box26369_12_gram62_checked : box26369_12_gram62.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram62_run box26369_12_gram62_left_eq box26369_12_gram62_right_eq box26369_12_gram63_checked box26369_12_gram64_checked

def box26369_12_gram58 : Tree 12 := .split 0 0x0 0 7 (185840251373117) box26369_12_gram59 box26369_12_gram62
private theorem box26369_12_gram58_checked : box26369_12_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram58_run box26369_12_gram58_left_eq box26369_12_gram58_right_eq box26369_12_gram59_checked box26369_12_gram62_checked

def box26369_12_gram50 : Tree 12 := .split 1 0x7320 4 7 (-72088758595504) box26369_12_gram51 box26369_12_gram58
private theorem box26369_12_gram50_checked : box26369_12_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram50_run box26369_12_gram50_left_eq box26369_12_gram50_right_eq box26369_12_gram51_checked box26369_12_gram58_checked

def box26369_12_gram34 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box26369_12_gram35 box26369_12_gram50
private theorem box26369_12_gram34_checked : box26369_12_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram34_run box26369_12_gram34_left_eq box26369_12_gram34_right_eq box26369_12_gram35_checked box26369_12_gram50_checked

def box26369_12_gram22 : Tree 12 := .split 0 0x0 4 7 (-117589355706549) box26369_12_gram23 box26369_12_gram34
theorem box26369_12_gram22_checked : box26369_12_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram22_run box26369_12_gram22_left_eq box26369_12_gram22_right_eq box26369_12_gram23_checked box26369_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
