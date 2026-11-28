module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18116_7_start : Option (Grid 12) := box18116_7_startRows.map Grid.ofRows
private theorem box18116_7_start_eq : (some (angleStart row18116Pattern row18116Cuts (206373934487043, 206743370393976))) = box18116_7_start := by decide +kernel

private def box18116_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_start.bind (run row18116Orientation.signs 23 0x2130215332102153213032102153423121303210215354a142302130321064972153904374818041723021303210))).map Grid.toRows)
private def box18116_7_gram0_run0 : Option (Grid 12) := box18116_7_gram0_run0Rows.map Grid.ofRows
private theorem box18116_7_gram0_run0_eq : (box18116_7_start.bind (run row18116Orientation.signs 23 0x2130215332102153213032102153423121303210215354a142302130321064972153904374818041723021303210)) = box18116_7_gram0_run0 := by decide +kernel

private theorem box18116_7_gram0_run : box18116_7_start.bind (run row18116Orientation.signs 23 0x2130215332102153213032102153423121303210215354a142302130321064972153904374818041723021303210) = box18116_7_gram0_run0 :=
  box18116_7_gram0_run0_eq

private def box18116_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram0_run0 0 0 4 6 (-122592619270012) false).map Grid.toRows)
private def box18116_7_gram0_left : Option (Grid 12) := box18116_7_gram0_leftRows.map Grid.ofRows
private theorem box18116_7_gram0_left_eq : splitChild? row18116Orientation.signs box18116_7_gram0_run0 0 0 4 6 (-122592619270012) false = box18116_7_gram0_left := by decide +kernel

private def box18116_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram0_run0 0 0 4 6 (-122592619270012) true).map Grid.toRows)
private def box18116_7_gram0_right : Option (Grid 12) := box18116_7_gram0_rightRows.map Grid.ofRows
private theorem box18116_7_gram0_right_eq : splitChild? row18116Orientation.signs box18116_7_gram0_run0 0 0 4 6 (-122592619270012) true = box18116_7_gram0_right := by decide +kernel

private def box18116_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram0_left.bind (run row18116Orientation.signs 14 0x60525021213042103210215321303210215321303210215321303210))).map Grid.toRows)
private def box18116_7_gram1_run0 : Option (Grid 12) := box18116_7_gram1_run0Rows.map Grid.ofRows
private theorem box18116_7_gram1_run0_eq : (box18116_7_gram0_left.bind (run row18116Orientation.signs 14 0x60525021213042103210215321303210215321303210215321303210)) = box18116_7_gram1_run0 := by decide +kernel

private theorem box18116_7_gram1_run : box18116_7_gram0_left.bind (run row18116Orientation.signs 14 0x60525021213042103210215321303210215321303210215321303210) = box18116_7_gram1_run0 :=
  box18116_7_gram1_run0_eq

private def box18116_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram1_run0 0 0 0 6 (102203889705112) false).map Grid.toRows)
private def box18116_7_gram1_left : Option (Grid 12) := box18116_7_gram1_leftRows.map Grid.ofRows
private theorem box18116_7_gram1_left_eq : splitChild? row18116Orientation.signs box18116_7_gram1_run0 0 0 0 6 (102203889705112) false = box18116_7_gram1_left := by decide +kernel

private def box18116_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram1_run0 0 0 0 6 (102203889705112) true).map Grid.toRows)
private def box18116_7_gram1_right : Option (Grid 12) := box18116_7_gram1_rightRows.map Grid.ofRows
private theorem box18116_7_gram1_right_eq : splitChild? row18116Orientation.signs box18116_7_gram1_run0 0 0 0 6 (102203889705112) true = box18116_7_gram1_right := by decide +kernel

private theorem box18116_7_gram2_run : box18116_7_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_7_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_7_gram1_left

private def box18116_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram1_left 0 0 4 6 (-164667994831994) false).map Grid.toRows)
private def box18116_7_gram2_left : Option (Grid 12) := box18116_7_gram2_leftRows.map Grid.ofRows
private theorem box18116_7_gram2_left_eq : splitChild? row18116Orientation.signs box18116_7_gram1_left 0 0 4 6 (-164667994831994) false = box18116_7_gram2_left := by decide +kernel

private def box18116_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram1_left 0 0 4 6 (-164667994831994) true).map Grid.toRows)
private def box18116_7_gram2_right : Option (Grid 12) := box18116_7_gram2_rightRows.map Grid.ofRows
private theorem box18116_7_gram2_right_eq : splitChild? row18116Orientation.signs box18116_7_gram1_left 0 0 4 6 (-164667994831994) true = box18116_7_gram2_right := by decide +kernel

private def box18116_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864))).map Grid.toRows)
private def box18116_7_gram3_run0 : Option (Grid 12) := box18116_7_gram3_run0Rows.map Grid.ofRows
private theorem box18116_7_gram3_run0_eq : (box18116_7_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864)) = box18116_7_gram3_run0 := by decide +kernel

private theorem box18116_7_gram3_run : box18116_7_gram2_left.bind (run row18116Orientation.signs 5 0x63848394619491849864) = box18116_7_gram3_run0 :=
  box18116_7_gram3_run0_eq

private def box18116_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram3_run0 0 0 0 6 (61675245588946) false).map Grid.toRows)
private def box18116_7_gram3_left : Option (Grid 12) := box18116_7_gram3_leftRows.map Grid.ofRows
private theorem box18116_7_gram3_left_eq : splitChild? row18116Orientation.signs box18116_7_gram3_run0 0 0 0 6 (61675245588946) false = box18116_7_gram3_left := by decide +kernel

private def box18116_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram3_run0 0 0 0 6 (61675245588946) true).map Grid.toRows)
private def box18116_7_gram3_right : Option (Grid 12) := box18116_7_gram3_rightRows.map Grid.ofRows
private theorem box18116_7_gram3_right_eq : splitChild? row18116Orientation.signs box18116_7_gram3_run0 0 0 0 6 (61675245588946) true = box18116_7_gram3_right := by decide +kernel

private def box18116_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram3_left.bind (run row18116Orientation.signs 3 0x316063406140))).map Grid.toRows)
private def box18116_7_gram4_run0 : Option (Grid 12) := box18116_7_gram4_run0Rows.map Grid.ofRows
private theorem box18116_7_gram4_run0_eq : (box18116_7_gram3_left.bind (run row18116Orientation.signs 3 0x316063406140)) = box18116_7_gram4_run0 := by decide +kernel

private theorem box18116_7_gram4_run : box18116_7_gram3_left.bind (run row18116Orientation.signs 3 0x316063406140) = box18116_7_gram4_run0 :=
  box18116_7_gram4_run0_eq

def box18116_7_gram4 : Tree 12 := .close 3 0x316063406140
private theorem box18116_7_gram4_checked : box18116_7_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_7_gram4_run (by decide +kernel)

private theorem box18116_7_gram5_run : box18116_7_gram3_right.bind (run row18116Orientation.signs 0 0x0) = box18116_7_gram3_right :=
  run_from_zero row18116Orientation.signs 0 box18116_7_gram3_right

private def box18116_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram3_right 0 0 4 6 (-185705682612985) false).map Grid.toRows)
private def box18116_7_gram5_left : Option (Grid 12) := box18116_7_gram5_leftRows.map Grid.ofRows
private theorem box18116_7_gram5_left_eq : splitChild? row18116Orientation.signs box18116_7_gram3_right 0 0 4 6 (-185705682612985) false = box18116_7_gram5_left := by decide +kernel

private def box18116_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram3_right 0 0 4 6 (-185705682612985) true).map Grid.toRows)
private def box18116_7_gram5_right : Option (Grid 12) := box18116_7_gram5_rightRows.map Grid.ofRows
private theorem box18116_7_gram5_right_eq : splitChild? row18116Orientation.signs box18116_7_gram3_right 0 0 4 6 (-185705682612985) true = box18116_7_gram5_right := by decide +kernel

private def box18116_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_7_gram6_run0 : Option (Grid 12) := box18116_7_gram6_run0Rows.map Grid.ofRows
private theorem box18116_7_gram6_run0_eq : (box18116_7_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_7_gram6_run0 := by decide +kernel

private theorem box18116_7_gram6_run : box18116_7_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_7_gram6_run0 :=
  box18116_7_gram6_run0_eq

def box18116_7_gram6 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_7_gram6_checked : box18116_7_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_7_gram6_run (by decide +kernel)

private def box18116_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064))).map Grid.toRows)
private def box18116_7_gram7_run0 : Option (Grid 12) := box18116_7_gram7_run0Rows.map Grid.ofRows
private theorem box18116_7_gram7_run0_eq : (box18116_7_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064)) = box18116_7_gram7_run0 := by decide +kernel

private theorem box18116_7_gram7_run : box18116_7_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064) = box18116_7_gram7_run0 :=
  box18116_7_gram7_run0_eq

def box18116_7_gram7 : Tree 12 := .close 4 0x9084986490648064
private theorem box18116_7_gram7_checked : box18116_7_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_7_gram7_run (by decide +kernel)

def box18116_7_gram5 : Tree 12 := .split 0 0x0 4 6 (-185705682612985) box18116_7_gram6 box18116_7_gram7
private theorem box18116_7_gram5_checked : box18116_7_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box18116_7_gram5_run box18116_7_gram5_left_eq box18116_7_gram5_right_eq box18116_7_gram6_checked box18116_7_gram7_checked

def box18116_7_gram3 : Tree 12 := .split 5 0x63848394619491849864 0 6 (61675245588946) box18116_7_gram4 box18116_7_gram5
private theorem box18116_7_gram3_checked : box18116_7_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_7_gram3_run box18116_7_gram3_left_eq box18116_7_gram3_right_eq box18116_7_gram4_checked box18116_7_gram5_checked

private def box18116_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064))).map Grid.toRows)
private def box18116_7_gram8_run0 : Option (Grid 12) := box18116_7_gram8_run0Rows.map Grid.ofRows
private theorem box18116_7_gram8_run0_eq : (box18116_7_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064)) = box18116_7_gram8_run0 := by decide +kernel

private theorem box18116_7_gram8_run : box18116_7_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064) = box18116_7_gram8_run0 :=
  box18116_7_gram8_run0_eq

def box18116_7_gram8 : Tree 12 := .close 4 0x8096986490648064
private theorem box18116_7_gram8_checked : box18116_7_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_7_gram8_run (by decide +kernel)

def box18116_7_gram2 : Tree 12 := .split 0 0x0 4 6 (-164667994831994) box18116_7_gram3 box18116_7_gram8
private theorem box18116_7_gram2_checked : box18116_7_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_7_gram2_run box18116_7_gram2_left_eq box18116_7_gram2_right_eq box18116_7_gram3_checked box18116_7_gram8_checked

private def box18116_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram1_right.bind (run row18116Orientation.signs 6 0xa34154105062653263406320))).map Grid.toRows)
private def box18116_7_gram9_run0 : Option (Grid 12) := box18116_7_gram9_run0Rows.map Grid.ofRows
private theorem box18116_7_gram9_run0_eq : (box18116_7_gram1_right.bind (run row18116Orientation.signs 6 0xa34154105062653263406320)) = box18116_7_gram9_run0 := by decide +kernel

private theorem box18116_7_gram9_run : box18116_7_gram1_right.bind (run row18116Orientation.signs 6 0xa34154105062653263406320) = box18116_7_gram9_run0 :=
  box18116_7_gram9_run0_eq

private def box18116_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram9_run0 0 0 4 6 (-164667994831994) false).map Grid.toRows)
private def box18116_7_gram9_left : Option (Grid 12) := box18116_7_gram9_leftRows.map Grid.ofRows
private theorem box18116_7_gram9_left_eq : splitChild? row18116Orientation.signs box18116_7_gram9_run0 0 0 4 6 (-164667994831994) false = box18116_7_gram9_left := by decide +kernel

private def box18116_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram9_run0 0 0 4 6 (-164667994831994) true).map Grid.toRows)
private def box18116_7_gram9_right : Option (Grid 12) := box18116_7_gram9_rightRows.map Grid.ofRows
private theorem box18116_7_gram9_right_eq : splitChild? row18116Orientation.signs box18116_7_gram9_run0 0 0 4 6 (-164667994831994) true = box18116_7_gram9_right := by decide +kernel

private def box18116_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram9_left.bind (run row18116Orientation.signs 7 0x7681619491329263615265326394))).map Grid.toRows)
private def box18116_7_gram10_run0 : Option (Grid 12) := box18116_7_gram10_run0Rows.map Grid.ofRows
private theorem box18116_7_gram10_run0_eq : (box18116_7_gram9_left.bind (run row18116Orientation.signs 7 0x7681619491329263615265326394)) = box18116_7_gram10_run0 := by decide +kernel

private theorem box18116_7_gram10_run : box18116_7_gram9_left.bind (run row18116Orientation.signs 7 0x7681619491329263615265326394) = box18116_7_gram10_run0 :=
  box18116_7_gram10_run0_eq

private def box18116_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram10_run0 0 0 0 6 (142732533821278) false).map Grid.toRows)
private def box18116_7_gram10_left : Option (Grid 12) := box18116_7_gram10_leftRows.map Grid.ofRows
private theorem box18116_7_gram10_left_eq : splitChild? row18116Orientation.signs box18116_7_gram10_run0 0 0 0 6 (142732533821278) false = box18116_7_gram10_left := by decide +kernel

private def box18116_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram10_run0 0 0 0 6 (142732533821278) true).map Grid.toRows)
private def box18116_7_gram10_right : Option (Grid 12) := box18116_7_gram10_rightRows.map Grid.ofRows
private theorem box18116_7_gram10_right_eq : splitChild? row18116Orientation.signs box18116_7_gram10_run0 0 0 0 6 (142732533821278) true = box18116_7_gram10_right := by decide +kernel

private def box18116_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram10_left.bind (run row18116Orientation.signs 32 0x42104286824142313240214042862186827121304210827672632153768132402130421042868276726321536152653276813240213042104286827672632153615265327681324021306120421042868276726321537681324021306120421042868276726321533240428682767263768163406120))).map Grid.toRows)
private def box18116_7_gram11_run0 : Option (Grid 12) := box18116_7_gram11_run0Rows.map Grid.ofRows
private theorem box18116_7_gram11_run0_eq : (box18116_7_gram10_left.bind (run row18116Orientation.signs 32 0x42104286824142313240214042862186827121304210827672632153768132402130421042868276726321536152653276813240213042104286827672632153615265327681324021306120421042868276726321537681324021306120421042868276726321533240428682767263768163406120)) = box18116_7_gram11_run0 := by decide +kernel

private def box18116_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram11_run0.bind (run row18116Orientation.signs 27 0x421042868241423132402140428621868271213042108276726321537681324021304210428682767263215361526532768132402130))).map Grid.toRows)
private def box18116_7_gram11_run32 : Option (Grid 12) := box18116_7_gram11_run32Rows.map Grid.ofRows
private theorem box18116_7_gram11_run32_eq : (box18116_7_gram11_run0.bind (run row18116Orientation.signs 27 0x421042868241423132402140428621868271213042108276726321537681324021304210428682767263215361526532768132402130)) = box18116_7_gram11_run32 := by decide +kernel

private theorem box18116_7_gram11_run : box18116_7_gram10_left.bind (run row18116Orientation.signs 59 0x42104286824142313240214042862186827121304210827672632153768132402130421042868276726321536152653276813240213042104286827672632153615265327681324021306120421042868276726321537681324021306120421042868276726321533240428682767263768163406120) = box18116_7_gram11_run32 :=
  run_from_eq row18116Orientation.signs 32 27 0x42104286824142313240214042862186827121304210827672632153768132402130421042868276726321536152653276813240213042104286827672632153615265327681324021306120421042868276726321537681324021306120421042868276726321533240428682767263768163406120 box18116_7_gram11_run0_eq (box18116_7_gram11_run32_eq)

def box18116_7_gram11 : Tree 12 := .close 59 0x42104286824142313240214042862186827121304210827672632153768132402130421042868276726321536152653276813240213042104286827672632153615265327681324021306120421042868276726321537681324021306120421042868276726321533240428682767263768163406120
private theorem box18116_7_gram11_checked : box18116_7_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box18116_7_gram11_run (by decide +kernel)

private def box18116_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram10_right.bind (run row18116Orientation.signs 32 0x807474a37493a47374637063a74393628062a35260526342827142315321502132402140213042103210a3b7b39742862186b3768276a265a7b46194b69397637463726364536152653263406320))).map Grid.toRows)
private def box18116_7_gram12_run0 : Option (Grid 12) := box18116_7_gram12_run0Rows.map Grid.ofRows
private theorem box18116_7_gram12_run0_eq : (box18116_7_gram10_right.bind (run row18116Orientation.signs 32 0x807474a37493a47374637063a74393628062a35260526342827142315321502132402140213042103210a3b7b39742862186b3768276a265a7b46194b69397637463726364536152653263406320)) = box18116_7_gram12_run0 := by decide +kernel

private def box18116_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram12_run0.bind (run row18116Orientation.signs 7 0x807474a37493a47374637063a743))).map Grid.toRows)
private def box18116_7_gram12_run32 : Option (Grid 12) := box18116_7_gram12_run32Rows.map Grid.ofRows
private theorem box18116_7_gram12_run32_eq : (box18116_7_gram12_run0.bind (run row18116Orientation.signs 7 0x807474a37493a47374637063a743)) = box18116_7_gram12_run32 := by decide +kernel

private theorem box18116_7_gram12_run : box18116_7_gram10_right.bind (run row18116Orientation.signs 39 0x807474a37493a47374637063a74393628062a35260526342827142315321502132402140213042103210a3b7b39742862186b3768276a265a7b46194b69397637463726364536152653263406320) = box18116_7_gram12_run32 :=
  run_from_eq row18116Orientation.signs 32 7 0x807474a37493a47374637063a74393628062a35260526342827142315321502132402140213042103210a3b7b39742862186b3768276a265a7b46194b69397637463726364536152653263406320 box18116_7_gram12_run0_eq (box18116_7_gram12_run32_eq)

def box18116_7_gram12 : Tree 12 := .close 39 0x807474a37493a47374637063a74393628062a35260526342827142315321502132402140213042103210a3b7b39742862186b3768276a265a7b46194b69397637463726364536152653263406320
private theorem box18116_7_gram12_checked : box18116_7_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box18116_7_gram12_run (by decide +kernel)

def box18116_7_gram10 : Tree 12 := .split 7 0x7681619491329263615265326394 0 6 (142732533821278) box18116_7_gram11 box18116_7_gram12
private theorem box18116_7_gram10_checked : box18116_7_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box18116_7_gram10_run box18116_7_gram10_left_eq box18116_7_gram10_right_eq box18116_7_gram11_checked box18116_7_gram12_checked

private def box18116_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram9_right.bind (run row18116Orientation.signs 2 0x98646354))).map Grid.toRows)
private def box18116_7_gram13_run0 : Option (Grid 12) := box18116_7_gram13_run0Rows.map Grid.ofRows
private theorem box18116_7_gram13_run0_eq : (box18116_7_gram9_right.bind (run row18116Orientation.signs 2 0x98646354)) = box18116_7_gram13_run0 := by decide +kernel

private theorem box18116_7_gram13_run : box18116_7_gram9_right.bind (run row18116Orientation.signs 2 0x98646354) = box18116_7_gram13_run0 :=
  box18116_7_gram13_run0_eq

private def box18116_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram13_run0 0 0 0 6 (142732533821278) false).map Grid.toRows)
private def box18116_7_gram13_left : Option (Grid 12) := box18116_7_gram13_leftRows.map Grid.ofRows
private theorem box18116_7_gram13_left_eq : splitChild? row18116Orientation.signs box18116_7_gram13_run0 0 0 0 6 (142732533821278) false = box18116_7_gram13_left := by decide +kernel

private def box18116_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_7_gram13_run0 0 0 0 6 (142732533821278) true).map Grid.toRows)
private def box18116_7_gram13_right : Option (Grid 12) := box18116_7_gram13_rightRows.map Grid.ofRows
private theorem box18116_7_gram13_right_eq : splitChild? row18116Orientation.signs box18116_7_gram13_run0 0 0 0 6 (142732533821278) true = box18116_7_gram13_right := by decide +kernel

private def box18116_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram13_left.bind (run row18116Orientation.signs 10 0x6054605250425041546065404296926365326340))).map Grid.toRows)
private def box18116_7_gram14_run0 : Option (Grid 12) := box18116_7_gram14_run0Rows.map Grid.ofRows
private theorem box18116_7_gram14_run0_eq : (box18116_7_gram13_left.bind (run row18116Orientation.signs 10 0x6054605250425041546065404296926365326340)) = box18116_7_gram14_run0 := by decide +kernel

private theorem box18116_7_gram14_run : box18116_7_gram13_left.bind (run row18116Orientation.signs 10 0x6054605250425041546065404296926365326340) = box18116_7_gram14_run0 :=
  box18116_7_gram14_run0_eq

def box18116_7_gram14 : Tree 12 := .close 10 0x6054605250425041546065404296926365326340
private theorem box18116_7_gram14_checked : box18116_7_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box18116_7_gram14_run (by decide +kernel)

private def box18116_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram13_right.bind (run row18116Orientation.signs 12 0x428682944231215032404286827692637263506263406320))).map Grid.toRows)
private def box18116_7_gram15_run0 : Option (Grid 12) := box18116_7_gram15_run0Rows.map Grid.ofRows
private theorem box18116_7_gram15_run0_eq : (box18116_7_gram13_right.bind (run row18116Orientation.signs 12 0x428682944231215032404286827692637263506263406320)) = box18116_7_gram15_run0 := by decide +kernel

private theorem box18116_7_gram15_run : box18116_7_gram13_right.bind (run row18116Orientation.signs 12 0x428682944231215032404286827692637263506263406320) = box18116_7_gram15_run0 :=
  box18116_7_gram15_run0_eq

def box18116_7_gram15 : Tree 12 := .close 12 0x428682944231215032404286827692637263506263406320
private theorem box18116_7_gram15_checked : box18116_7_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box18116_7_gram15_run (by decide +kernel)

def box18116_7_gram13 : Tree 12 := .split 2 0x98646354 0 6 (142732533821278) box18116_7_gram14 box18116_7_gram15
private theorem box18116_7_gram13_checked : box18116_7_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box18116_7_gram13_run box18116_7_gram13_left_eq box18116_7_gram13_right_eq box18116_7_gram14_checked box18116_7_gram15_checked

def box18116_7_gram9 : Tree 12 := .split 6 0xa34154105062653263406320 4 6 (-164667994831994) box18116_7_gram10 box18116_7_gram13
private theorem box18116_7_gram9_checked : box18116_7_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_7_gram9_run box18116_7_gram9_left_eq box18116_7_gram9_right_eq box18116_7_gram10_checked box18116_7_gram13_checked

def box18116_7_gram1 : Tree 12 := .split 14 0x60525021213042103210215321303210215321303210215321303210 0 6 (102203889705112) box18116_7_gram2 box18116_7_gram9
private theorem box18116_7_gram1_checked : box18116_7_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_7_gram1_run box18116_7_gram1_left_eq box18116_7_gram1_right_eq box18116_7_gram2_checked box18116_7_gram9_checked

private def box18116_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram0_right.bind (run row18116Orientation.signs 32 0x42969286829482714231324042969286726382717230213063204210321060a470647263215360525021a64021306320321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694a68498642153502121303210))).map Grid.toRows)
private def box18116_7_gram16_run0 : Option (Grid 12) := box18116_7_gram16_run0Rows.map Grid.ofRows
private theorem box18116_7_gram16_run0_eq : (box18116_7_gram0_right.bind (run row18116Orientation.signs 32 0x42969286829482714231324042969286726382717230213063204210321060a470647263215360525021a64021306320321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694a68498642153502121303210)) = box18116_7_gram16_run0 := by decide +kernel

private def box18116_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_7_gram16_run0.bind (run row18116Orientation.signs 18 0x42969286829482714231324042969286726382717230213063204210321060a470647263))).map Grid.toRows)
private def box18116_7_gram16_run32 : Option (Grid 12) := box18116_7_gram16_run32Rows.map Grid.ofRows
private theorem box18116_7_gram16_run32_eq : (box18116_7_gram16_run0.bind (run row18116Orientation.signs 18 0x42969286829482714231324042969286726382717230213063204210321060a470647263)) = box18116_7_gram16_run32 := by decide +kernel

private theorem box18116_7_gram16_run : box18116_7_gram0_right.bind (run row18116Orientation.signs 50 0x42969286829482714231324042969286726382717230213063204210321060a470647263215360525021a64021306320321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694a68498642153502121303210) = box18116_7_gram16_run32 :=
  run_from_eq row18116Orientation.signs 32 18 0x42969286829482714231324042969286726382717230213063204210321060a470647263215360525021a64021306320321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694a68498642153502121303210 box18116_7_gram16_run0_eq (box18116_7_gram16_run32_eq)

def box18116_7_gram16 : Tree 12 := .close 50 0x42969286829482714231324042969286726382717230213063204210321060a470647263215360525021a64021306320321060a421536052a051a0415021213032106397a187a764a154215397812130541032107496a694a68498642153502121303210
private theorem box18116_7_gram16_checked : box18116_7_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_7_gram16_run (by decide +kernel)

def box18116_7_gram0 : Tree 12 := .split 23 0x2130215332102153213032102153423121303210215354a142302130321064972153904374818041723021303210 4 6 (-122592619270012) box18116_7_gram1 box18116_7_gram16
private theorem box18116_7_gram0_checked : box18116_7_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_7_start = true :=
  Tree.checkToFrom_split_eq box18116_7_gram0_run box18116_7_gram0_left_eq box18116_7_gram0_right_eq box18116_7_gram1_checked box18116_7_gram16_checked

def box18116_7 : CoherenceTree 12 := .box box18116_7_gram0

theorem box18116_7_checked : box18116_7.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18116_7_gram0)
    box18116_7_start_eq box18116_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
