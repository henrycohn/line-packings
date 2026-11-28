module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27825_12_start : Option (Grid 12) := box27825_12_startRows.map Grid.ofRows
private theorem box27825_12_start_eq : (some (angleStart row27825Pattern row27825Cuts (208221114021707, 208590549928640))) = box27825_12_start := by decide +kernel

private def box27825_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_start.bind (run row27825Orientation.signs 10 0x32102150a04150212150a984a184615270528271))).map Grid.toRows)
private def box27825_12_gram0_run0 : Option (Grid 12) := box27825_12_gram0_run0Rows.map Grid.ofRows
private theorem box27825_12_gram0_run0_eq : (box27825_12_start.bind (run row27825Orientation.signs 10 0x32102150a04150212150a984a184615270528271)) = box27825_12_gram0_run0 := by decide +kernel

private theorem box27825_12_gram0_run : box27825_12_start.bind (run row27825Orientation.signs 10 0x32102150a04150212150a984a184615270528271) = box27825_12_gram0_run0 :=
  box27825_12_gram0_run0_eq

private def box27825_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram0_run0 0 0 0 8 (119621583717204) false).map Grid.toRows)
private def box27825_12_gram0_left : Option (Grid 12) := box27825_12_gram0_leftRows.map Grid.ofRows
private theorem box27825_12_gram0_left_eq : splitChild? row27825Orientation.signs box27825_12_gram0_run0 0 0 0 8 (119621583717204) false = box27825_12_gram0_left := by decide +kernel

private def box27825_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram0_run0 0 0 0 8 (119621583717204) true).map Grid.toRows)
private def box27825_12_gram0_right : Option (Grid 12) := box27825_12_gram0_rightRows.map Grid.ofRows
private theorem box27825_12_gram0_right_eq : splitChild? row27825Orientation.signs box27825_12_gram0_run0 0 0 0 8 (119621583717204) true = box27825_12_gram0_right := by decide +kernel

private theorem box27825_12_gram1_run : box27825_12_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_12_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_12_gram0_left

private def box27825_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram0_left 0 0 0 7 (113718984572452) false).map Grid.toRows)
private def box27825_12_gram1_left : Option (Grid 12) := box27825_12_gram1_leftRows.map Grid.ofRows
private theorem box27825_12_gram1_left_eq : splitChild? row27825Orientation.signs box27825_12_gram0_left 0 0 0 7 (113718984572452) false = box27825_12_gram1_left := by decide +kernel

private def box27825_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram0_left 0 0 0 7 (113718984572452) true).map Grid.toRows)
private def box27825_12_gram1_right : Option (Grid 12) := box27825_12_gram1_rightRows.map Grid.ofRows
private theorem box27825_12_gram1_right_eq : splitChild? row27825Orientation.signs box27825_12_gram0_left 0 0 0 7 (113718984572452) true = box27825_12_gram1_right := by decide +kernel

private def box27825_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram1_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_12_gram2_run0 : Option (Grid 12) := box27825_12_gram2_run0Rows.map Grid.ofRows
private theorem box27825_12_gram2_run0_eq : (box27825_12_gram1_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_12_gram2_run0 := by decide +kernel

private theorem box27825_12_gram2_run : box27825_12_gram1_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_12_gram2_run0 :=
  box27825_12_gram2_run0_eq

private def box27825_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram2_run0 0 0 0 8 (75137100611486) false).map Grid.toRows)
private def box27825_12_gram2_left : Option (Grid 12) := box27825_12_gram2_leftRows.map Grid.ofRows
private theorem box27825_12_gram2_left_eq : splitChild? row27825Orientation.signs box27825_12_gram2_run0 0 0 0 8 (75137100611486) false = box27825_12_gram2_left := by decide +kernel

private def box27825_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram2_run0 0 0 0 8 (75137100611486) true).map Grid.toRows)
private def box27825_12_gram2_right : Option (Grid 12) := box27825_12_gram2_rightRows.map Grid.ofRows
private theorem box27825_12_gram2_right_eq : splitChild? row27825Orientation.signs box27825_12_gram2_run0 0 0 0 8 (75137100611486) true = box27825_12_gram2_right := by decide +kernel

private def box27825_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram2_left.bind (run row27825Orientation.signs 8 0x80a4a08282a1a2814081849021808230))).map Grid.toRows)
private def box27825_12_gram3_run0 : Option (Grid 12) := box27825_12_gram3_run0Rows.map Grid.ofRows
private theorem box27825_12_gram3_run0_eq : (box27825_12_gram2_left.bind (run row27825Orientation.signs 8 0x80a4a08282a1a2814081849021808230)) = box27825_12_gram3_run0 := by decide +kernel

private theorem box27825_12_gram3_run : box27825_12_gram2_left.bind (run row27825Orientation.signs 8 0x80a4a08282a1a2814081849021808230) = box27825_12_gram3_run0 :=
  box27825_12_gram3_run0_eq

def box27825_12_gram3 : Tree 12 := .close 8 0x80a4a08282a1a2814081849021808230
private theorem box27825_12_gram3_checked : box27825_12_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_12_gram3_run (by decide +kernel)

private def box27825_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram2_right.bind (run row27825Orientation.signs 32 0x812021a8a18481a282a1a281a821823021303210a184a821328082302130321082a1a2813280213082a1a281328021808230321082a1a28121808230321082a1218082303210218082303210218082303210a18421808130))).map Grid.toRows)
private def box27825_12_gram4_run0 : Option (Grid 12) := box27825_12_gram4_run0Rows.map Grid.ofRows
private theorem box27825_12_gram4_run0_eq : (box27825_12_gram2_right.bind (run row27825Orientation.signs 32 0x812021a8a18481a282a1a281a821823021303210a184a821328082302130321082a1a2813280213082a1a281328021808230321082a1a28121808230321082a1218082303210218082303210218082303210a18421808130)) = box27825_12_gram4_run0 := by decide +kernel

private def box27825_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram4_run0.bind (run row27825Orientation.signs 12 0x812021a8a18481a282a1a281a821823021303210a184a821))).map Grid.toRows)
private def box27825_12_gram4_run32 : Option (Grid 12) := box27825_12_gram4_run32Rows.map Grid.ofRows
private theorem box27825_12_gram4_run32_eq : (box27825_12_gram4_run0.bind (run row27825Orientation.signs 12 0x812021a8a18481a282a1a281a821823021303210a184a821)) = box27825_12_gram4_run32 := by decide +kernel

private theorem box27825_12_gram4_run : box27825_12_gram2_right.bind (run row27825Orientation.signs 44 0x812021a8a18481a282a1a281a821823021303210a184a821328082302130321082a1a2813280213082a1a281328021808230321082a1a28121808230321082a1218082303210218082303210218082303210a18421808130) = box27825_12_gram4_run32 :=
  run_from_eq row27825Orientation.signs 32 12 0x812021a8a18481a282a1a281a821823021303210a184a821328082302130321082a1a2813280213082a1a281328021808230321082a1a28121808230321082a1218082303210218082303210218082303210a18421808130 box27825_12_gram4_run0_eq (box27825_12_gram4_run32_eq)

def box27825_12_gram4 : Tree 12 := .close 44 0x812021a8a18481a282a1a281a821823021303210a184a821328082302130321082a1a2813280213082a1a281328021808230321082a1a28121808230321082a1218082303210218082303210218082303210a18421808130
private theorem box27825_12_gram4_checked : box27825_12_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_12_gram4_run (by decide +kernel)

def box27825_12_gram2 : Tree 12 := .split 1 0xa072 0 8 (75137100611486) box27825_12_gram3 box27825_12_gram4
private theorem box27825_12_gram2_checked : box27825_12_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_12_gram2_run box27825_12_gram2_left_eq box27825_12_gram2_right_eq box27825_12_gram3_checked box27825_12_gram4_checked

private def box27825_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram1_right.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_12_gram5_run0 : Option (Grid 12) := box27825_12_gram5_run0Rows.map Grid.ofRows
private theorem box27825_12_gram5_run0_eq : (box27825_12_gram1_right.bind (run row27825Orientation.signs 1 0xa081)) = box27825_12_gram5_run0 := by decide +kernel

private theorem box27825_12_gram5_run : box27825_12_gram1_right.bind (run row27825Orientation.signs 1 0xa081) = box27825_12_gram5_run0 :=
  box27825_12_gram5_run0_eq

private def box27825_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram5_run0 0 0 0 7 (157284396116449) false).map Grid.toRows)
private def box27825_12_gram5_left : Option (Grid 12) := box27825_12_gram5_leftRows.map Grid.ofRows
private theorem box27825_12_gram5_left_eq : splitChild? row27825Orientation.signs box27825_12_gram5_run0 0 0 0 7 (157284396116449) false = box27825_12_gram5_left := by decide +kernel

private def box27825_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram5_run0 0 0 0 7 (157284396116449) true).map Grid.toRows)
private def box27825_12_gram5_right : Option (Grid 12) := box27825_12_gram5_rightRows.map Grid.ofRows
private theorem box27825_12_gram5_right_eq : splitChild? row27825Orientation.signs box27825_12_gram5_run0 0 0 0 7 (157284396116449) true = box27825_12_gram5_right := by decide +kernel

private def box27825_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram5_left.bind (run row27825Orientation.signs 3 0xa072a2818270))).map Grid.toRows)
private def box27825_12_gram6_run0 : Option (Grid 12) := box27825_12_gram6_run0Rows.map Grid.ofRows
private theorem box27825_12_gram6_run0_eq : (box27825_12_gram5_left.bind (run row27825Orientation.signs 3 0xa072a2818270)) = box27825_12_gram6_run0 := by decide +kernel

private theorem box27825_12_gram6_run : box27825_12_gram5_left.bind (run row27825Orientation.signs 3 0xa072a2818270) = box27825_12_gram6_run0 :=
  box27825_12_gram6_run0_eq

def box27825_12_gram6 : Tree 12 := .close 3 0xa072a2818270
private theorem box27825_12_gram6_checked : box27825_12_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27825_12_gram6_run (by decide +kernel)

private def box27825_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram5_right.bind (run row27825Orientation.signs 7 0xa072a281a0817081807182708170))).map Grid.toRows)
private def box27825_12_gram7_run0 : Option (Grid 12) := box27825_12_gram7_run0Rows.map Grid.ofRows
private theorem box27825_12_gram7_run0_eq : (box27825_12_gram5_right.bind (run row27825Orientation.signs 7 0xa072a281a0817081807182708170)) = box27825_12_gram7_run0 := by decide +kernel

private theorem box27825_12_gram7_run : box27825_12_gram5_right.bind (run row27825Orientation.signs 7 0xa072a281a0817081807182708170) = box27825_12_gram7_run0 :=
  box27825_12_gram7_run0_eq

def box27825_12_gram7 : Tree 12 := .close 7 0xa072a281a0817081807182708170
private theorem box27825_12_gram7_checked : box27825_12_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_12_gram7_run (by decide +kernel)

def box27825_12_gram5 : Tree 12 := .split 1 0xa081 0 7 (157284396116449) box27825_12_gram6 box27825_12_gram7
private theorem box27825_12_gram5_checked : box27825_12_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_12_gram5_run box27825_12_gram5_left_eq box27825_12_gram5_right_eq box27825_12_gram6_checked box27825_12_gram7_checked

def box27825_12_gram1 : Tree 12 := .split 0 0x0 0 7 (113718984572452) box27825_12_gram2 box27825_12_gram5
private theorem box27825_12_gram1_checked : box27825_12_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_12_gram1_run box27825_12_gram1_left_eq box27825_12_gram1_right_eq box27825_12_gram2_checked box27825_12_gram5_checked

private theorem box27825_12_gram8_run : box27825_12_gram0_right.bind (run row27825Orientation.signs 0 0x0) = box27825_12_gram0_right :=
  run_from_zero row27825Orientation.signs 0 box27825_12_gram0_right

private def box27825_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram0_right 0 0 0 7 (113718984572452) false).map Grid.toRows)
private def box27825_12_gram8_left : Option (Grid 12) := box27825_12_gram8_leftRows.map Grid.ofRows
private theorem box27825_12_gram8_left_eq : splitChild? row27825Orientation.signs box27825_12_gram0_right 0 0 0 7 (113718984572452) false = box27825_12_gram8_left := by decide +kernel

private def box27825_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram0_right 0 0 0 7 (113718984572452) true).map Grid.toRows)
private def box27825_12_gram8_right : Option (Grid 12) := box27825_12_gram8_rightRows.map Grid.ofRows
private theorem box27825_12_gram8_right_eq : splitChild? row27825Orientation.signs box27825_12_gram0_right 0 0 0 7 (113718984572452) true = box27825_12_gram8_right := by decide +kernel

private def box27825_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram8_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_12_gram9_run0 : Option (Grid 12) := box27825_12_gram9_run0Rows.map Grid.ofRows
private theorem box27825_12_gram9_run0_eq : (box27825_12_gram8_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_12_gram9_run0 := by decide +kernel

private theorem box27825_12_gram9_run : box27825_12_gram8_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_12_gram9_run0 :=
  box27825_12_gram9_run0_eq

private def box27825_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram9_run0 0 0 0 8 (164106066822922) false).map Grid.toRows)
private def box27825_12_gram9_left : Option (Grid 12) := box27825_12_gram9_leftRows.map Grid.ofRows
private theorem box27825_12_gram9_left_eq : splitChild? row27825Orientation.signs box27825_12_gram9_run0 0 0 0 8 (164106066822922) false = box27825_12_gram9_left := by decide +kernel

private def box27825_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram9_run0 0 0 0 8 (164106066822922) true).map Grid.toRows)
private def box27825_12_gram9_right : Option (Grid 12) := box27825_12_gram9_rightRows.map Grid.ofRows
private theorem box27825_12_gram9_right_eq : splitChild? row27825Orientation.signs box27825_12_gram9_run0 0 0 0 8 (164106066822922) true = box27825_12_gram9_right := by decide +kernel

private def box27825_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram9_left.bind (run row27825Orientation.signs 6 0xa184a0849083a281a0818130))).map Grid.toRows)
private def box27825_12_gram10_run0 : Option (Grid 12) := box27825_12_gram10_run0Rows.map Grid.ofRows
private theorem box27825_12_gram10_run0_eq : (box27825_12_gram9_left.bind (run row27825Orientation.signs 6 0xa184a0849083a281a0818130)) = box27825_12_gram10_run0 := by decide +kernel

private theorem box27825_12_gram10_run : box27825_12_gram9_left.bind (run row27825Orientation.signs 6 0xa184a0849083a281a0818130) = box27825_12_gram10_run0 :=
  box27825_12_gram10_run0_eq

private def box27825_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram10_run0 0 0 0 7 (70153573028455) false).map Grid.toRows)
private def box27825_12_gram10_left : Option (Grid 12) := box27825_12_gram10_leftRows.map Grid.ofRows
private theorem box27825_12_gram10_left_eq : splitChild? row27825Orientation.signs box27825_12_gram10_run0 0 0 0 7 (70153573028455) false = box27825_12_gram10_left := by decide +kernel

private def box27825_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram10_run0 0 0 0 7 (70153573028455) true).map Grid.toRows)
private def box27825_12_gram10_right : Option (Grid 12) := box27825_12_gram10_rightRows.map Grid.ofRows
private theorem box27825_12_gram10_right_eq : splitChild? row27825Orientation.signs box27825_12_gram10_run0 0 0 0 7 (70153573028455) true = box27825_12_gram10_right := by decide +kernel

private def box27825_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram10_left.bind (run row27825Orientation.signs 16 0x6120321082a1a281213032102130321082a121303210213032102130a0723270))).map Grid.toRows)
private def box27825_12_gram11_run0 : Option (Grid 12) := box27825_12_gram11_run0Rows.map Grid.ofRows
private theorem box27825_12_gram11_run0_eq : (box27825_12_gram10_left.bind (run row27825Orientation.signs 16 0x6120321082a1a281213032102130321082a121303210213032102130a0723270)) = box27825_12_gram11_run0 := by decide +kernel

private theorem box27825_12_gram11_run : box27825_12_gram10_left.bind (run row27825Orientation.signs 16 0x6120321082a1a281213032102130321082a121303210213032102130a0723270) = box27825_12_gram11_run0 :=
  box27825_12_gram11_run0_eq

private def box27825_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram11_run0 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box27825_12_gram11_left : Option (Grid 12) := box27825_12_gram11_leftRows.map Grid.ofRows
private theorem box27825_12_gram11_left_eq : splitChild? row27825Orientation.signs box27825_12_gram11_run0 0 0 0 8 (141863825270063) false = box27825_12_gram11_left := by decide +kernel

private def box27825_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram11_run0 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box27825_12_gram11_right : Option (Grid 12) := box27825_12_gram11_rightRows.map Grid.ofRows
private theorem box27825_12_gram11_right_eq : splitChild? row27825Orientation.signs box27825_12_gram11_run0 0 0 0 8 (141863825270063) true = box27825_12_gram11_right := by decide +kernel

private def box27825_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram11_left.bind (run row27825Orientation.signs 32 0xa062a281a82182a0a180a840213060a886a7a094a18476a26072a981a2814081a821862184903280a1809180914061a886a7a094a184908376a282a1a981a2814081a8218621a180918082308130))).map Grid.toRows)
private def box27825_12_gram12_run0 : Option (Grid 12) := box27825_12_gram12_run0Rows.map Grid.ofRows
private theorem box27825_12_gram12_run0_eq : (box27825_12_gram11_left.bind (run row27825Orientation.signs 32 0xa062a281a82182a0a180a840213060a886a7a094a18476a26072a981a2814081a821862184903280a1809180914061a886a7a094a184908376a282a1a981a2814081a8218621a180918082308130)) = box27825_12_gram12_run0 := by decide +kernel

private def box27825_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram12_run0.bind (run row27825Orientation.signs 7 0xa062a281a82182a0a180a8402130))).map Grid.toRows)
private def box27825_12_gram12_run32 : Option (Grid 12) := box27825_12_gram12_run32Rows.map Grid.ofRows
private theorem box27825_12_gram12_run32_eq : (box27825_12_gram12_run0.bind (run row27825Orientation.signs 7 0xa062a281a82182a0a180a8402130)) = box27825_12_gram12_run32 := by decide +kernel

private theorem box27825_12_gram12_run : box27825_12_gram11_left.bind (run row27825Orientation.signs 39 0xa062a281a82182a0a180a840213060a886a7a094a18476a26072a981a2814081a821862184903280a1809180914061a886a7a094a184908376a282a1a981a2814081a8218621a180918082308130) = box27825_12_gram12_run32 :=
  run_from_eq row27825Orientation.signs 32 7 0xa062a281a82182a0a180a840213060a886a7a094a18476a26072a981a2814081a821862184903280a1809180914061a886a7a094a184908376a282a1a981a2814081a8218621a180918082308130 box27825_12_gram12_run0_eq (box27825_12_gram12_run32_eq)

def box27825_12_gram12 : Tree 12 := .close 39 0xa062a281a82182a0a180a840213060a886a7a094a18476a26072a981a2814081a821862184903280a1809180914061a886a7a094a184908376a282a1a981a2814081a8218621a180918082308130
private theorem box27825_12_gram12_checked : box27825_12_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27825_12_gram12_run (by decide +kernel)

private def box27825_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram11_right.bind (run row27825Orientation.signs 21 0xa840a82080a7a08780a4a094a984849343914091a981a87091409130a0949083a9814081849091808130))).map Grid.toRows)
private def box27825_12_gram13_run0 : Option (Grid 12) := box27825_12_gram13_run0Rows.map Grid.ofRows
private theorem box27825_12_gram13_run0_eq : (box27825_12_gram11_right.bind (run row27825Orientation.signs 21 0xa840a82080a7a08780a4a094a984849343914091a981a87091409130a0949083a9814081849091808130)) = box27825_12_gram13_run0 := by decide +kernel

private theorem box27825_12_gram13_run : box27825_12_gram11_right.bind (run row27825Orientation.signs 21 0xa840a82080a7a08780a4a094a984849343914091a981a87091409130a0949083a9814081849091808130) = box27825_12_gram13_run0 :=
  box27825_12_gram13_run0_eq

def box27825_12_gram13 : Tree 12 := .close 21 0xa840a82080a7a08780a4a094a984849343914091a981a87091409130a0949083a9814081849091808130
private theorem box27825_12_gram13_checked : box27825_12_gram13.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27825_12_gram13_run (by decide +kernel)

def box27825_12_gram11 : Tree 12 := .split 16 0x6120321082a1a281213032102130321082a121303210213032102130a0723270 0 8 (141863825270063) box27825_12_gram12 box27825_12_gram13
private theorem box27825_12_gram11_checked : box27825_12_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27825_12_gram11_run box27825_12_gram11_left_eq box27825_12_gram11_right_eq box27825_12_gram12_checked box27825_12_gram13_checked

private def box27825_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram10_right.bind (run row27825Orientation.signs 2 0xa072a280))).map Grid.toRows)
private def box27825_12_gram14_run0 : Option (Grid 12) := box27825_12_gram14_run0Rows.map Grid.ofRows
private theorem box27825_12_gram14_run0_eq : (box27825_12_gram10_right.bind (run row27825Orientation.signs 2 0xa072a280)) = box27825_12_gram14_run0 := by decide +kernel

private theorem box27825_12_gram14_run : box27825_12_gram10_right.bind (run row27825Orientation.signs 2 0xa072a280) = box27825_12_gram14_run0 :=
  box27825_12_gram14_run0_eq

def box27825_12_gram14 : Tree 12 := .close 2 0xa072a280
private theorem box27825_12_gram14_checked : box27825_12_gram14.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27825_12_gram14_run (by decide +kernel)

def box27825_12_gram10 : Tree 12 := .split 6 0xa184a0849083a281a0818130 0 7 (70153573028455) box27825_12_gram11 box27825_12_gram14
private theorem box27825_12_gram10_checked : box27825_12_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27825_12_gram10_run box27825_12_gram10_left_eq box27825_12_gram10_right_eq box27825_12_gram11_checked box27825_12_gram14_checked

private def box27825_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram9_right.bind (run row27825Orientation.signs 6 0xa18491849083a38191808130))).map Grid.toRows)
private def box27825_12_gram15_run0 : Option (Grid 12) := box27825_12_gram15_run0Rows.map Grid.ofRows
private theorem box27825_12_gram15_run0_eq : (box27825_12_gram9_right.bind (run row27825Orientation.signs 6 0xa18491849083a38191808130)) = box27825_12_gram15_run0 := by decide +kernel

private theorem box27825_12_gram15_run : box27825_12_gram9_right.bind (run row27825Orientation.signs 6 0xa18491849083a38191808130) = box27825_12_gram15_run0 :=
  box27825_12_gram15_run0_eq

private def box27825_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram15_run0 0 0 0 7 (70153573028455) false).map Grid.toRows)
private def box27825_12_gram15_left : Option (Grid 12) := box27825_12_gram15_leftRows.map Grid.ofRows
private theorem box27825_12_gram15_left_eq : splitChild? row27825Orientation.signs box27825_12_gram15_run0 0 0 0 7 (70153573028455) false = box27825_12_gram15_left := by decide +kernel

private def box27825_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram15_run0 0 0 0 7 (70153573028455) true).map Grid.toRows)
private def box27825_12_gram15_right : Option (Grid 12) := box27825_12_gram15_rightRows.map Grid.ofRows
private theorem box27825_12_gram15_right_eq : splitChild? row27825Orientation.signs box27825_12_gram15_run0 0 0 0 7 (70153573028455) true = box27825_12_gram15_right := by decide +kernel

private def box27825_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram15_left.bind (run row27825Orientation.signs 6 0x904191309180908380737320))).map Grid.toRows)
private def box27825_12_gram16_run0 : Option (Grid 12) := box27825_12_gram16_run0Rows.map Grid.ofRows
private theorem box27825_12_gram16_run0_eq : (box27825_12_gram15_left.bind (run row27825Orientation.signs 6 0x904191309180908380737320)) = box27825_12_gram16_run0 := by decide +kernel

private theorem box27825_12_gram16_run : box27825_12_gram15_left.bind (run row27825Orientation.signs 6 0x904191309180908380737320) = box27825_12_gram16_run0 :=
  box27825_12_gram16_run0_eq

def box27825_12_gram16 : Tree 12 := .close 6 0x904191309180908380737320
private theorem box27825_12_gram16_checked : box27825_12_gram16.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27825_12_gram16_run (by decide +kernel)

private def box27825_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram15_right.bind (run row27825Orientation.signs 9 0xa084a031a890a390a940a910a072a2818270))).map Grid.toRows)
private def box27825_12_gram17_run0 : Option (Grid 12) := box27825_12_gram17_run0Rows.map Grid.ofRows
private theorem box27825_12_gram17_run0_eq : (box27825_12_gram15_right.bind (run row27825Orientation.signs 9 0xa084a031a890a390a940a910a072a2818270)) = box27825_12_gram17_run0 := by decide +kernel

private theorem box27825_12_gram17_run : box27825_12_gram15_right.bind (run row27825Orientation.signs 9 0xa084a031a890a390a940a910a072a2818270) = box27825_12_gram17_run0 :=
  box27825_12_gram17_run0_eq

def box27825_12_gram17 : Tree 12 := .close 9 0xa084a031a890a390a940a910a072a2818270
private theorem box27825_12_gram17_checked : box27825_12_gram17.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27825_12_gram17_run (by decide +kernel)

def box27825_12_gram15 : Tree 12 := .split 6 0xa18491849083a38191808130 0 7 (70153573028455) box27825_12_gram16 box27825_12_gram17
private theorem box27825_12_gram15_checked : box27825_12_gram15.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27825_12_gram15_run box27825_12_gram15_left_eq box27825_12_gram15_right_eq box27825_12_gram16_checked box27825_12_gram17_checked

def box27825_12_gram9 : Tree 12 := .split 1 0xa072 0 8 (164106066822922) box27825_12_gram10 box27825_12_gram15
private theorem box27825_12_gram9_checked : box27825_12_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27825_12_gram9_run box27825_12_gram9_left_eq box27825_12_gram9_right_eq box27825_12_gram10_checked box27825_12_gram15_checked

private theorem box27825_12_gram18_run : box27825_12_gram8_right.bind (run row27825Orientation.signs 0 0x0) = box27825_12_gram8_right :=
  run_from_zero row27825Orientation.signs 0 box27825_12_gram8_right

private def box27825_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram8_right 0 0 0 8 (164106066822922) false).map Grid.toRows)
private def box27825_12_gram18_left : Option (Grid 12) := box27825_12_gram18_leftRows.map Grid.ofRows
private theorem box27825_12_gram18_left_eq : splitChild? row27825Orientation.signs box27825_12_gram8_right 0 0 0 8 (164106066822922) false = box27825_12_gram18_left := by decide +kernel

private def box27825_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram8_right 0 0 0 8 (164106066822922) true).map Grid.toRows)
private def box27825_12_gram18_right : Option (Grid 12) := box27825_12_gram18_rightRows.map Grid.ofRows
private theorem box27825_12_gram18_right_eq : splitChild? row27825Orientation.signs box27825_12_gram8_right 0 0 0 8 (164106066822922) true = box27825_12_gram18_right := by decide +kernel

private def box27825_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram18_left.bind (run row27825Orientation.signs 13 0xa084a07284a0a280a84040a880a4a072a280a084a072a281a081))).map Grid.toRows)
private def box27825_12_gram19_run0 : Option (Grid 12) := box27825_12_gram19_run0Rows.map Grid.ofRows
private theorem box27825_12_gram19_run0_eq : (box27825_12_gram18_left.bind (run row27825Orientation.signs 13 0xa084a07284a0a280a84040a880a4a072a280a084a072a281a081)) = box27825_12_gram19_run0 := by decide +kernel

private theorem box27825_12_gram19_run : box27825_12_gram18_left.bind (run row27825Orientation.signs 13 0xa084a07284a0a280a84040a880a4a072a280a084a072a281a081) = box27825_12_gram19_run0 :=
  box27825_12_gram19_run0_eq

def box27825_12_gram19 : Tree 12 := .close 13 0xa084a07284a0a280a84040a880a4a072a280a084a072a281a081
private theorem box27825_12_gram19_checked : box27825_12_gram19.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27825_12_gram19_run (by decide +kernel)

private def box27825_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram18_right.bind (run row27825Orientation.signs 6 0xa041a1849184908391808130))).map Grid.toRows)
private def box27825_12_gram20_run0 : Option (Grid 12) := box27825_12_gram20_run0Rows.map Grid.ofRows
private theorem box27825_12_gram20_run0_eq : (box27825_12_gram18_right.bind (run row27825Orientation.signs 6 0xa041a1849184908391808130)) = box27825_12_gram20_run0 := by decide +kernel

private theorem box27825_12_gram20_run : box27825_12_gram18_right.bind (run row27825Orientation.signs 6 0xa041a1849184908391808130) = box27825_12_gram20_run0 :=
  box27825_12_gram20_run0_eq

private def box27825_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram20_run0 0 0 0 7 (157284396116449) false).map Grid.toRows)
private def box27825_12_gram20_left : Option (Grid 12) := box27825_12_gram20_leftRows.map Grid.ofRows
private theorem box27825_12_gram20_left_eq : splitChild? row27825Orientation.signs box27825_12_gram20_run0 0 0 0 7 (157284396116449) false = box27825_12_gram20_left := by decide +kernel

private def box27825_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_12_gram20_run0 0 0 0 7 (157284396116449) true).map Grid.toRows)
private def box27825_12_gram20_right : Option (Grid 12) := box27825_12_gram20_rightRows.map Grid.ofRows
private theorem box27825_12_gram20_right_eq : splitChild? row27825Orientation.signs box27825_12_gram20_run0 0 0 0 7 (157284396116449) true = box27825_12_gram20_right := by decide +kernel

private def box27825_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram20_left.bind (run row27825Orientation.signs 6 0xa490a940a910a072a2818270))).map Grid.toRows)
private def box27825_12_gram21_run0 : Option (Grid 12) := box27825_12_gram21_run0Rows.map Grid.ofRows
private theorem box27825_12_gram21_run0_eq : (box27825_12_gram20_left.bind (run row27825Orientation.signs 6 0xa490a940a910a072a2818270)) = box27825_12_gram21_run0 := by decide +kernel

private theorem box27825_12_gram21_run : box27825_12_gram20_left.bind (run row27825Orientation.signs 6 0xa490a940a910a072a2818270) = box27825_12_gram21_run0 :=
  box27825_12_gram21_run0_eq

def box27825_12_gram21 : Tree 12 := .close 6 0xa490a940a910a072a2818270
private theorem box27825_12_gram21_checked : box27825_12_gram21.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box27825_12_gram21_run (by decide +kernel)

private def box27825_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_12_gram20_right.bind (run row27825Orientation.signs 13 0x1093913292719150914092302130321021a7a281507171908270))).map Grid.toRows)
private def box27825_12_gram22_run0 : Option (Grid 12) := box27825_12_gram22_run0Rows.map Grid.ofRows
private theorem box27825_12_gram22_run0_eq : (box27825_12_gram20_right.bind (run row27825Orientation.signs 13 0x1093913292719150914092302130321021a7a281507171908270)) = box27825_12_gram22_run0 := by decide +kernel

private theorem box27825_12_gram22_run : box27825_12_gram20_right.bind (run row27825Orientation.signs 13 0x1093913292719150914092302130321021a7a281507171908270) = box27825_12_gram22_run0 :=
  box27825_12_gram22_run0_eq

def box27825_12_gram22 : Tree 12 := .close 13 0x1093913292719150914092302130321021a7a281507171908270
private theorem box27825_12_gram22_checked : box27825_12_gram22.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27825_12_gram22_run (by decide +kernel)

def box27825_12_gram20 : Tree 12 := .split 6 0xa041a1849184908391808130 0 7 (157284396116449) box27825_12_gram21 box27825_12_gram22
private theorem box27825_12_gram20_checked : box27825_12_gram20.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27825_12_gram20_run box27825_12_gram20_left_eq box27825_12_gram20_right_eq box27825_12_gram21_checked box27825_12_gram22_checked

def box27825_12_gram18 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box27825_12_gram19 box27825_12_gram20
private theorem box27825_12_gram18_checked : box27825_12_gram18.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27825_12_gram18_run box27825_12_gram18_left_eq box27825_12_gram18_right_eq box27825_12_gram19_checked box27825_12_gram20_checked

def box27825_12_gram8 : Tree 12 := .split 0 0x0 0 7 (113718984572452) box27825_12_gram9 box27825_12_gram18
private theorem box27825_12_gram8_checked : box27825_12_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_12_gram8_run box27825_12_gram8_left_eq box27825_12_gram8_right_eq box27825_12_gram9_checked box27825_12_gram18_checked

def box27825_12_gram0 : Tree 12 := .split 10 0x32102150a04150212150a984a184615270528271 0 8 (119621583717204) box27825_12_gram1 box27825_12_gram8
private theorem box27825_12_gram0_checked : box27825_12_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_12_start = true :=
  Tree.checkToFrom_split_eq box27825_12_gram0_run box27825_12_gram0_left_eq box27825_12_gram0_right_eq box27825_12_gram1_checked box27825_12_gram8_checked

def box27825_12 : CoherenceTree 12 := .box box27825_12_gram0

theorem box27825_12_checked : box27825_12.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27825_12_gram0)
    box27825_12_start_eq box27825_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
