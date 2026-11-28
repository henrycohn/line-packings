module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27759_5_start : Option (Grid 12) := box27759_5_startRows.map Grid.ofRows
private theorem box27759_5_start_eq : (some (angleStart row27759Pattern row27759Cuts (205635062673177, 206004498580110))) = box27759_5_start := by decide +kernel

private def box27759_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_start.bind (run row27759Orientation.signs 8 0x321021303210ba828271a05143902130))).map Grid.toRows)
private def box27759_5_gram0_run0 : Option (Grid 12) := box27759_5_gram0_run0Rows.map Grid.ofRows
private theorem box27759_5_gram0_run0_eq : (box27759_5_start.bind (run row27759Orientation.signs 8 0x321021303210ba828271a05143902130)) = box27759_5_gram0_run0 := by decide +kernel

private theorem box27759_5_gram0_run : box27759_5_start.bind (run row27759Orientation.signs 8 0x321021303210ba828271a05143902130) = box27759_5_gram0_run0 :=
  box27759_5_gram0_run0_eq

private def box27759_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram0_run0 0 0 8 9 (114756288986714) false).map Grid.toRows)
private def box27759_5_gram0_left : Option (Grid 12) := box27759_5_gram0_leftRows.map Grid.ofRows
private theorem box27759_5_gram0_left_eq : splitChild? row27759Orientation.signs box27759_5_gram0_run0 0 0 8 9 (114756288986714) false = box27759_5_gram0_left := by decide +kernel

private def box27759_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram0_run0 0 0 8 9 (114756288986714) true).map Grid.toRows)
private def box27759_5_gram0_right : Option (Grid 12) := box27759_5_gram0_rightRows.map Grid.ofRows
private theorem box27759_5_gram0_right_eq : splitChild? row27759Orientation.signs box27759_5_gram0_run0 0 0 8 9 (114756288986714) true = box27759_5_gram0_right := by decide +kernel

private def box27759_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram0_left.bind (run row27759Orientation.signs 2 0xa9839183))).map Grid.toRows)
private def box27759_5_gram1_run0 : Option (Grid 12) := box27759_5_gram1_run0Rows.map Grid.ofRows
private theorem box27759_5_gram1_run0_eq : (box27759_5_gram0_left.bind (run row27759Orientation.signs 2 0xa9839183)) = box27759_5_gram1_run0 := by decide +kernel

private theorem box27759_5_gram1_run : box27759_5_gram0_left.bind (run row27759Orientation.signs 2 0xa9839183) = box27759_5_gram1_run0 :=
  box27759_5_gram1_run0_eq

private def box27759_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram1_run0 0 0 1 9 (140491635750668) false).map Grid.toRows)
private def box27759_5_gram1_left : Option (Grid 12) := box27759_5_gram1_leftRows.map Grid.ofRows
private theorem box27759_5_gram1_left_eq : splitChild? row27759Orientation.signs box27759_5_gram1_run0 0 0 1 9 (140491635750668) false = box27759_5_gram1_left := by decide +kernel

private def box27759_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram1_run0 0 0 1 9 (140491635750668) true).map Grid.toRows)
private def box27759_5_gram1_right : Option (Grid 12) := box27759_5_gram1_rightRows.map Grid.ofRows
private theorem box27759_5_gram1_right_eq : splitChild? row27759Orientation.signs box27759_5_gram1_run0 0 0 1 9 (140491635750668) true = box27759_5_gram1_right := by decide +kernel

private def box27759_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091))).map Grid.toRows)
private def box27759_5_gram2_run0 : Option (Grid 12) := box27759_5_gram2_run0Rows.map Grid.ofRows
private theorem box27759_5_gram2_run0_eq : (box27759_5_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091)) = box27759_5_gram2_run0 := by decide +kernel

private theorem box27759_5_gram2_run : box27759_5_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091) = box27759_5_gram2_run0 :=
  box27759_5_gram2_run0_eq

private def box27759_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram2_run0 0 0 8 9 (71798332291011) false).map Grid.toRows)
private def box27759_5_gram2_left : Option (Grid 12) := box27759_5_gram2_leftRows.map Grid.ofRows
private theorem box27759_5_gram2_left_eq : splitChild? row27759Orientation.signs box27759_5_gram2_run0 0 0 8 9 (71798332291011) false = box27759_5_gram2_left := by decide +kernel

private def box27759_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram2_run0 0 0 8 9 (71798332291011) true).map Grid.toRows)
private def box27759_5_gram2_right : Option (Grid 12) := box27759_5_gram2_rightRows.map Grid.ofRows
private theorem box27759_5_gram2_right_eq : splitChild? row27759Orientation.signs box27759_5_gram2_run0 0 0 8 9 (71798332291011) true = box27759_5_gram2_right := by decide +kernel

private def box27759_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183))).map Grid.toRows)
private def box27759_5_gram3_run0 : Option (Grid 12) := box27759_5_gram3_run0Rows.map Grid.ofRows
private theorem box27759_5_gram3_run0_eq : (box27759_5_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183)) = box27759_5_gram3_run0 := by decide +kernel

private theorem box27759_5_gram3_run : box27759_5_gram2_left.bind (run row27759Orientation.signs 7 0x41a5a495a195a9539541a9839183) = box27759_5_gram3_run0 :=
  box27759_5_gram3_run0_eq

def box27759_5_gram3 : Tree 12 := .close 7 0x41a5a495a195a9539541a9839183
private theorem box27759_5_gram3_checked : box27759_5_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram3_run (by decide +kernel)

private def box27759_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram2_right.bind (run row27759Orientation.signs 2 0xb083b398))).map Grid.toRows)
private def box27759_5_gram4_run0 : Option (Grid 12) := box27759_5_gram4_run0Rows.map Grid.ofRows
private theorem box27759_5_gram4_run0_eq : (box27759_5_gram2_right.bind (run row27759Orientation.signs 2 0xb083b398)) = box27759_5_gram4_run0 := by decide +kernel

private theorem box27759_5_gram4_run : box27759_5_gram2_right.bind (run row27759Orientation.signs 2 0xb083b398) = box27759_5_gram4_run0 :=
  box27759_5_gram4_run0_eq

private def box27759_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram4_run0 0 0 1 9 (107735204335947) false).map Grid.toRows)
private def box27759_5_gram4_left : Option (Grid 12) := box27759_5_gram4_leftRows.map Grid.ofRows
private theorem box27759_5_gram4_left_eq : splitChild? row27759Orientation.signs box27759_5_gram4_run0 0 0 1 9 (107735204335947) false = box27759_5_gram4_left := by decide +kernel

private def box27759_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram4_run0 0 0 1 9 (107735204335947) true).map Grid.toRows)
private def box27759_5_gram4_right : Option (Grid 12) := box27759_5_gram4_rightRows.map Grid.ofRows
private theorem box27759_5_gram4_right_eq : splitChild? row27759Orientation.signs box27759_5_gram4_run0 0 0 1 9 (107735204335947) true = box27759_5_gram4_right := by decide +kernel

private def box27759_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541))).map Grid.toRows)
private def box27759_5_gram5_run0 : Option (Grid 12) := box27759_5_gram5_run0Rows.map Grid.ofRows
private theorem box27759_5_gram5_run0_eq : (box27759_5_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541)) = box27759_5_gram5_run0 := by decide +kernel

private theorem box27759_5_gram5_run : box27759_5_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541) = box27759_5_gram5_run0 :=
  box27759_5_gram5_run0_eq

def box27759_5_gram5 : Tree 12 := .close 12 0x50b9b5a88593b083ba739053859173918091509197419541
private theorem box27759_5_gram5_checked : box27759_5_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram5_run (by decide +kernel)

private def box27759_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram4_right.bind (run row27759Orientation.signs 13 0xba828271719497b4b490a098a953534140314391509195419031))).map Grid.toRows)
private def box27759_5_gram6_run0 : Option (Grid 12) := box27759_5_gram6_run0Rows.map Grid.ofRows
private theorem box27759_5_gram6_run0_eq : (box27759_5_gram4_right.bind (run row27759Orientation.signs 13 0xba828271719497b4b490a098a953534140314391509195419031)) = box27759_5_gram6_run0 := by decide +kernel

private theorem box27759_5_gram6_run : box27759_5_gram4_right.bind (run row27759Orientation.signs 13 0xba828271719497b4b490a098a953534140314391509195419031) = box27759_5_gram6_run0 :=
  box27759_5_gram6_run0_eq

private def box27759_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram6_run0 0 0 8 9 (93277310638862) false).map Grid.toRows)
private def box27759_5_gram6_left : Option (Grid 12) := box27759_5_gram6_leftRows.map Grid.ofRows
private theorem box27759_5_gram6_left_eq : splitChild? row27759Orientation.signs box27759_5_gram6_run0 0 0 8 9 (93277310638862) false = box27759_5_gram6_left := by decide +kernel

private def box27759_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram6_run0 0 0 8 9 (93277310638862) true).map Grid.toRows)
private def box27759_5_gram6_right : Option (Grid 12) := box27759_5_gram6_rightRows.map Grid.ofRows
private theorem box27759_5_gram6_right_eq : splitChild? row27759Orientation.signs box27759_5_gram6_run0 0 0 8 9 (93277310638862) true = box27759_5_gram6_right := by decide +kernel

private def box27759_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram6_left.bind (run row27759Orientation.signs 17 0x40a3a453a053a051534150414031a430a320a21043b9b398a095a48585938493a983))).map Grid.toRows)
private def box27759_5_gram7_run0 : Option (Grid 12) := box27759_5_gram7_run0Rows.map Grid.ofRows
private theorem box27759_5_gram7_run0_eq : (box27759_5_gram6_left.bind (run row27759Orientation.signs 17 0x40a3a453a053a051534150414031a430a320a21043b9b398a095a48585938493a983)) = box27759_5_gram7_run0 := by decide +kernel

private theorem box27759_5_gram7_run : box27759_5_gram6_left.bind (run row27759Orientation.signs 17 0x40a3a453a053a051534150414031a430a320a21043b9b398a095a48585938493a983) = box27759_5_gram7_run0 :=
  box27759_5_gram7_run0_eq

def box27759_5_gram7 : Tree 12 := .close 17 0x40a3a453a053a051534150414031a430a320a21043b9b398a095a48585938493a983
private theorem box27759_5_gram7_checked : box27759_5_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram7_run (by decide +kernel)

private def box27759_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram6_right.bind (run row27759Orientation.signs 4 0x53b9b5a8b3988593))).map Grid.toRows)
private def box27759_5_gram8_run0 : Option (Grid 12) := box27759_5_gram8_run0Rows.map Grid.ofRows
private theorem box27759_5_gram8_run0_eq : (box27759_5_gram6_right.bind (run row27759Orientation.signs 4 0x53b9b5a8b3988593)) = box27759_5_gram8_run0 := by decide +kernel

private theorem box27759_5_gram8_run : box27759_5_gram6_right.bind (run row27759Orientation.signs 4 0x53b9b5a8b3988593) = box27759_5_gram8_run0 :=
  box27759_5_gram8_run0_eq

def box27759_5_gram8 : Tree 12 := .close 4 0x53b9b5a8b3988593
private theorem box27759_5_gram8_checked : box27759_5_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram8_run (by decide +kernel)

def box27759_5_gram6 : Tree 12 := .split 13 0xba828271719497b4b490a098a953534140314391509195419031 8 9 (93277310638862) box27759_5_gram7 box27759_5_gram8
private theorem box27759_5_gram6_checked : box27759_5_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram6_run box27759_5_gram6_left_eq box27759_5_gram6_right_eq box27759_5_gram7_checked box27759_5_gram8_checked

def box27759_5_gram4 : Tree 12 := .split 2 0xb083b398 1 9 (107735204335947) box27759_5_gram5 box27759_5_gram6
private theorem box27759_5_gram4_checked : box27759_5_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram4_run box27759_5_gram4_left_eq box27759_5_gram4_right_eq box27759_5_gram5_checked box27759_5_gram6_checked

def box27759_5_gram2 : Tree 12 := .split 3 0x803181938091 8 9 (71798332291011) box27759_5_gram3 box27759_5_gram4
private theorem box27759_5_gram2_checked : box27759_5_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram2_run box27759_5_gram2_left_eq box27759_5_gram2_right_eq box27759_5_gram3_checked box27759_5_gram4_checked

private theorem box27759_5_gram9_run : box27759_5_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_5_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_5_gram1_right

private def box27759_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram1_right 0 0 8 9 (69132184190016) false).map Grid.toRows)
private def box27759_5_gram9_left : Option (Grid 12) := box27759_5_gram9_leftRows.map Grid.ofRows
private theorem box27759_5_gram9_left_eq : splitChild? row27759Orientation.signs box27759_5_gram1_right 0 0 8 9 (69132184190016) false = box27759_5_gram9_left := by decide +kernel

private def box27759_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram1_right 0 0 8 9 (69132184190016) true).map Grid.toRows)
private def box27759_5_gram9_right : Option (Grid 12) := box27759_5_gram9_rightRows.map Grid.ofRows
private theorem box27759_5_gram9_right_eq : splitChild? row27759Orientation.signs box27759_5_gram1_right 0 0 8 9 (69132184190016) true = box27759_5_gram9_right := by decide +kernel

private def box27759_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram9_left.bind (run row27759Orientation.signs 13 0xa154a451a1b8ba71a154a798a49598b3b193a953b398a9839781))).map Grid.toRows)
private def box27759_5_gram10_run0 : Option (Grid 12) := box27759_5_gram10_run0Rows.map Grid.ofRows
private theorem box27759_5_gram10_run0_eq : (box27759_5_gram9_left.bind (run row27759Orientation.signs 13 0xa154a451a1b8ba71a154a798a49598b3b193a953b398a9839781)) = box27759_5_gram10_run0 := by decide +kernel

private theorem box27759_5_gram10_run : box27759_5_gram9_left.bind (run row27759Orientation.signs 13 0xa154a451a1b8ba71a154a798a49598b3b193a953b398a9839781) = box27759_5_gram10_run0 :=
  box27759_5_gram10_run0_eq

def box27759_5_gram10 : Tree 12 := .close 13 0xa154a451a1b8ba71a154a798a49598b3b193a953b398a9839781
private theorem box27759_5_gram10_checked : box27759_5_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram10_run (by decide +kernel)

private def box27759_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram9_right.bind (run row27759Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27759_5_gram11_run0 : Option (Grid 12) := box27759_5_gram11_run0Rows.map Grid.ofRows
private theorem box27759_5_gram11_run0_eq : (box27759_5_gram9_right.bind (run row27759Orientation.signs 1 0xb398)) = box27759_5_gram11_run0 := by decide +kernel

private theorem box27759_5_gram11_run : box27759_5_gram9_right.bind (run row27759Orientation.signs 1 0xb398) = box27759_5_gram11_run0 :=
  box27759_5_gram11_run0_eq

private def box27759_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram11_run0 0 0 1 9 (173248067165389) false).map Grid.toRows)
private def box27759_5_gram11_left : Option (Grid 12) := box27759_5_gram11_leftRows.map Grid.ofRows
private theorem box27759_5_gram11_left_eq : splitChild? row27759Orientation.signs box27759_5_gram11_run0 0 0 1 9 (173248067165389) false = box27759_5_gram11_left := by decide +kernel

private def box27759_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram11_run0 0 0 1 9 (173248067165389) true).map Grid.toRows)
private def box27759_5_gram11_right : Option (Grid 12) := box27759_5_gram11_rightRows.map Grid.ofRows
private theorem box27759_5_gram11_right_eq : splitChild? row27759Orientation.signs box27759_5_gram11_run0 0 0 1 9 (173248067165389) true = box27759_5_gram11_right := by decide +kernel

private def box27759_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram11_left.bind (run row27759Orientation.signs 6 0x5341b1938093439195419031))).map Grid.toRows)
private def box27759_5_gram12_run0 : Option (Grid 12) := box27759_5_gram12_run0Rows.map Grid.ofRows
private theorem box27759_5_gram12_run0_eq : (box27759_5_gram11_left.bind (run row27759Orientation.signs 6 0x5341b1938093439195419031)) = box27759_5_gram12_run0 := by decide +kernel

private theorem box27759_5_gram12_run : box27759_5_gram11_left.bind (run row27759Orientation.signs 6 0x5341b1938093439195419031) = box27759_5_gram12_run0 :=
  box27759_5_gram12_run0_eq

private def box27759_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram12_run0 0 0 8 9 (91944236588365) false).map Grid.toRows)
private def box27759_5_gram12_left : Option (Grid 12) := box27759_5_gram12_leftRows.map Grid.ofRows
private theorem box27759_5_gram12_left_eq : splitChild? row27759Orientation.signs box27759_5_gram12_run0 0 0 8 9 (91944236588365) false = box27759_5_gram12_left := by decide +kernel

private def box27759_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram12_run0 0 0 8 9 (91944236588365) true).map Grid.toRows)
private def box27759_5_gram12_right : Option (Grid 12) := box27759_5_gram12_rightRows.map Grid.ofRows
private theorem box27759_5_gram12_right_eq : splitChild? row27759Orientation.signs box27759_5_gram12_run0 0 0 8 9 (91944236588365) true = box27759_5_gram12_right := by decide +kernel

private def box27759_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983))).map Grid.toRows)
private def box27759_5_gram13_run0 : Option (Grid 12) := box27759_5_gram13_run0Rows.map Grid.ofRows
private theorem box27759_5_gram13_run0_eq : (box27759_5_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983)) = box27759_5_gram13_run0 := by decide +kernel

private theorem box27759_5_gram13_run : box27759_5_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983) = box27759_5_gram13_run0 :=
  box27759_5_gram13_run0_eq

def box27759_5_gram13 : Tree 12 := .close 5 0x41a5a495a195a953a983
private theorem box27759_5_gram13_checked : box27759_5_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram13_run (by decide +kernel)

private def box27759_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram12_right.bind (run row27759Orientation.signs 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193))).map Grid.toRows)
private def box27759_5_gram14_run0 : Option (Grid 12) := box27759_5_gram14_run0Rows.map Grid.ofRows
private theorem box27759_5_gram14_run0_eq : (box27759_5_gram12_right.bind (run row27759Orientation.signs 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193)) = box27759_5_gram14_run0 := by decide +kernel

private theorem box27759_5_gram14_run : box27759_5_gram12_right.bind (run row27759Orientation.signs 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193) = box27759_5_gram14_run0 :=
  box27759_5_gram14_run0_eq

def box27759_5_gram14 : Tree 12 := .close 12 0x53b9b5a8ba43b490a485b08384b18031b398b19885938193
private theorem box27759_5_gram14_checked : box27759_5_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram14_run (by decide +kernel)

def box27759_5_gram12 : Tree 12 := .split 6 0x5341b1938093439195419031 8 9 (91944236588365) box27759_5_gram13 box27759_5_gram14
private theorem box27759_5_gram12_checked : box27759_5_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram12_run box27759_5_gram12_left_eq box27759_5_gram12_right_eq box27759_5_gram13_checked box27759_5_gram14_checked

private def box27759_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram11_right.bind (run row27759Orientation.signs 4 0xb493504343919031))).map Grid.toRows)
private def box27759_5_gram15_run0 : Option (Grid 12) := box27759_5_gram15_run0Rows.map Grid.ofRows
private theorem box27759_5_gram15_run0_eq : (box27759_5_gram11_right.bind (run row27759Orientation.signs 4 0xb493504343919031)) = box27759_5_gram15_run0 := by decide +kernel

private theorem box27759_5_gram15_run : box27759_5_gram11_right.bind (run row27759Orientation.signs 4 0xb493504343919031) = box27759_5_gram15_run0 :=
  box27759_5_gram15_run0_eq

private def box27759_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram15_run0 0 0 8 9 (91944236588365) false).map Grid.toRows)
private def box27759_5_gram15_left : Option (Grid 12) := box27759_5_gram15_leftRows.map Grid.ofRows
private theorem box27759_5_gram15_left_eq : splitChild? row27759Orientation.signs box27759_5_gram15_run0 0 0 8 9 (91944236588365) false = box27759_5_gram15_left := by decide +kernel

private def box27759_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram15_run0 0 0 8 9 (91944236588365) true).map Grid.toRows)
private def box27759_5_gram15_right : Option (Grid 12) := box27759_5_gram15_rightRows.map Grid.ofRows
private theorem box27759_5_gram15_right_eq : splitChild? row27759Orientation.signs box27759_5_gram15_run0 0 0 8 9 (91944236588365) true = box27759_5_gram15_right := by decide +kernel

private def box27759_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram15_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_5_gram16_run0 : Option (Grid 12) := box27759_5_gram16_run0Rows.map Grid.ofRows
private theorem box27759_5_gram16_run0_eq : (box27759_5_gram15_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_5_gram16_run0 := by decide +kernel

private theorem box27759_5_gram16_run : box27759_5_gram15_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_5_gram16_run0 :=
  box27759_5_gram16_run0_eq

private def box27759_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram16_run0 0 0 1 9 (189626282872749) false).map Grid.toRows)
private def box27759_5_gram16_left : Option (Grid 12) := box27759_5_gram16_leftRows.map Grid.ofRows
private theorem box27759_5_gram16_left_eq : splitChild? row27759Orientation.signs box27759_5_gram16_run0 0 0 1 9 (189626282872749) false = box27759_5_gram16_left := by decide +kernel

private def box27759_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram16_run0 0 0 1 9 (189626282872749) true).map Grid.toRows)
private def box27759_5_gram16_right : Option (Grid 12) := box27759_5_gram16_rightRows.map Grid.ofRows
private theorem box27759_5_gram16_right_eq : splitChild? row27759Orientation.signs box27759_5_gram16_run0 0 0 1 9 (189626282872749) true = box27759_5_gram16_right := by decide +kernel

private def box27759_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_5_gram17_run0 : Option (Grid 12) := box27759_5_gram17_run0Rows.map Grid.ofRows
private theorem box27759_5_gram17_run0_eq : (box27759_5_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_5_gram17_run0 := by decide +kernel

private theorem box27759_5_gram17_run : box27759_5_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_5_gram17_run0 :=
  box27759_5_gram17_run0_eq

def box27759_5_gram17 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_5_gram17_checked : box27759_5_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram17_run (by decide +kernel)

private def box27759_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram16_right.bind (run row27759Orientation.signs 9 0x40a3a093a953a453a0515341439543919541))).map Grid.toRows)
private def box27759_5_gram18_run0 : Option (Grid 12) := box27759_5_gram18_run0Rows.map Grid.ofRows
private theorem box27759_5_gram18_run0_eq : (box27759_5_gram16_right.bind (run row27759Orientation.signs 9 0x40a3a093a953a453a0515341439543919541)) = box27759_5_gram18_run0 := by decide +kernel

private theorem box27759_5_gram18_run : box27759_5_gram16_right.bind (run row27759Orientation.signs 9 0x40a3a093a953a453a0515341439543919541) = box27759_5_gram18_run0 :=
  box27759_5_gram18_run0_eq

def box27759_5_gram18 : Tree 12 := .close 9 0x40a3a093a953a453a0515341439543919541
private theorem box27759_5_gram18_checked : box27759_5_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram18_run (by decide +kernel)

def box27759_5_gram16 : Tree 12 := .split 1 0xa983 1 9 (189626282872749) box27759_5_gram17 box27759_5_gram18
private theorem box27759_5_gram16_checked : box27759_5_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram16_run box27759_5_gram16_left_eq box27759_5_gram16_right_eq box27759_5_gram17_checked box27759_5_gram18_checked

private def box27759_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram15_right.bind (run row27759Orientation.signs 8 0xa451a051b490a183b083b39881938093))).map Grid.toRows)
private def box27759_5_gram19_run0 : Option (Grid 12) := box27759_5_gram19_run0Rows.map Grid.ofRows
private theorem box27759_5_gram19_run0_eq : (box27759_5_gram15_right.bind (run row27759Orientation.signs 8 0xa451a051b490a183b083b39881938093)) = box27759_5_gram19_run0 := by decide +kernel

private theorem box27759_5_gram19_run : box27759_5_gram15_right.bind (run row27759Orientation.signs 8 0xa451a051b490a183b083b39881938093) = box27759_5_gram19_run0 :=
  box27759_5_gram19_run0_eq

private def box27759_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram19_run0 0 0 1 9 (189626282872749) false).map Grid.toRows)
private def box27759_5_gram19_left : Option (Grid 12) := box27759_5_gram19_leftRows.map Grid.ofRows
private theorem box27759_5_gram19_left_eq : splitChild? row27759Orientation.signs box27759_5_gram19_run0 0 0 1 9 (189626282872749) false = box27759_5_gram19_left := by decide +kernel

private def box27759_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram19_run0 0 0 1 9 (189626282872749) true).map Grid.toRows)
private def box27759_5_gram19_right : Option (Grid 12) := box27759_5_gram19_rightRows.map Grid.ofRows
private theorem box27759_5_gram19_right_eq : splitChild? row27759Orientation.signs box27759_5_gram19_run0 0 0 1 9 (189626282872749) true = box27759_5_gram19_right := by decide +kernel

private def box27759_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram19_left.bind (run row27759Orientation.signs 12 0x50a9a9b8a098a094a954a453ba4353914391509195419031))).map Grid.toRows)
private def box27759_5_gram20_run0 : Option (Grid 12) := box27759_5_gram20_run0Rows.map Grid.ofRows
private theorem box27759_5_gram20_run0_eq : (box27759_5_gram19_left.bind (run row27759Orientation.signs 12 0x50a9a9b8a098a094a954a453ba4353914391509195419031)) = box27759_5_gram20_run0 := by decide +kernel

private theorem box27759_5_gram20_run : box27759_5_gram19_left.bind (run row27759Orientation.signs 12 0x50a9a9b8a098a094a954a453ba4353914391509195419031) = box27759_5_gram20_run0 :=
  box27759_5_gram20_run0_eq

def box27759_5_gram20 : Tree 12 := .close 12 0x50a9a9b8a098a094a954a453ba4353914391509195419031
private theorem box27759_5_gram20_checked : box27759_5_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram20_run (by decide +kernel)

private def box27759_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram19_right.bind (run row27759Orientation.signs 17 0x531053b950a9a9b8b5a8a098a095a094a95485935093a453ba434391509195419031))).map Grid.toRows)
private def box27759_5_gram21_run0 : Option (Grid 12) := box27759_5_gram21_run0Rows.map Grid.ofRows
private theorem box27759_5_gram21_run0_eq : (box27759_5_gram19_right.bind (run row27759Orientation.signs 17 0x531053b950a9a9b8b5a8a098a095a094a95485935093a453ba434391509195419031)) = box27759_5_gram21_run0 := by decide +kernel

private theorem box27759_5_gram21_run : box27759_5_gram19_right.bind (run row27759Orientation.signs 17 0x531053b950a9a9b8b5a8a098a095a094a95485935093a453ba434391509195419031) = box27759_5_gram21_run0 :=
  box27759_5_gram21_run0_eq

def box27759_5_gram21 : Tree 12 := .close 17 0x531053b950a9a9b8b5a8a098a095a094a95485935093a453ba434391509195419031
private theorem box27759_5_gram21_checked : box27759_5_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram21_run (by decide +kernel)

def box27759_5_gram19 : Tree 12 := .split 8 0xa451a051b490a183b083b39881938093 1 9 (189626282872749) box27759_5_gram20 box27759_5_gram21
private theorem box27759_5_gram19_checked : box27759_5_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram19_run box27759_5_gram19_left_eq box27759_5_gram19_right_eq box27759_5_gram20_checked box27759_5_gram21_checked

def box27759_5_gram15 : Tree 12 := .split 4 0xb493504343919031 8 9 (91944236588365) box27759_5_gram16 box27759_5_gram19
private theorem box27759_5_gram15_checked : box27759_5_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram15_run box27759_5_gram15_left_eq box27759_5_gram15_right_eq box27759_5_gram16_checked box27759_5_gram19_checked

def box27759_5_gram11 : Tree 12 := .split 1 0xb398 1 9 (173248067165389) box27759_5_gram12 box27759_5_gram15
private theorem box27759_5_gram11_checked : box27759_5_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram11_run box27759_5_gram11_left_eq box27759_5_gram11_right_eq box27759_5_gram12_checked box27759_5_gram15_checked

def box27759_5_gram9 : Tree 12 := .split 0 0x0 8 9 (69132184190016) box27759_5_gram10 box27759_5_gram11
private theorem box27759_5_gram9_checked : box27759_5_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram9_run box27759_5_gram9_left_eq box27759_5_gram9_right_eq box27759_5_gram10_checked box27759_5_gram11_checked

def box27759_5_gram1 : Tree 12 := .split 2 0xa9839183 1 9 (140491635750668) box27759_5_gram2 box27759_5_gram9
private theorem box27759_5_gram1_checked : box27759_5_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram1_run box27759_5_gram1_left_eq box27759_5_gram1_right_eq box27759_5_gram2_checked box27759_5_gram9_checked

private theorem box27759_5_gram22_run : box27759_5_gram0_right.bind (run row27759Orientation.signs 0 0x0) = box27759_5_gram0_right :=
  run_from_zero row27759Orientation.signs 0 box27759_5_gram0_right

private def box27759_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram0_right 0 0 1 9 (130332745306884) false).map Grid.toRows)
private def box27759_5_gram22_left : Option (Grid 12) := box27759_5_gram22_leftRows.map Grid.ofRows
private theorem box27759_5_gram22_left_eq : splitChild? row27759Orientation.signs box27759_5_gram0_right 0 0 1 9 (130332745306884) false = box27759_5_gram22_left := by decide +kernel

private def box27759_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram0_right 0 0 1 9 (130332745306884) true).map Grid.toRows)
private def box27759_5_gram22_right : Option (Grid 12) := box27759_5_gram22_rightRows.map Grid.ofRows
private theorem box27759_5_gram22_right_eq : splitChild? row27759Orientation.signs box27759_5_gram0_right 0 0 1 9 (130332745306884) true = box27759_5_gram22_right := by decide +kernel

private def box27759_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram22_left.bind (run row27759Orientation.signs 12 0x4391b5819540b1939053b384918485938493439150919841))).map Grid.toRows)
private def box27759_5_gram23_run0 : Option (Grid 12) := box27759_5_gram23_run0Rows.map Grid.ofRows
private theorem box27759_5_gram23_run0_eq : (box27759_5_gram22_left.bind (run row27759Orientation.signs 12 0x4391b5819540b1939053b384918485938493439150919841)) = box27759_5_gram23_run0 := by decide +kernel

private theorem box27759_5_gram23_run : box27759_5_gram22_left.bind (run row27759Orientation.signs 12 0x4391b5819540b1939053b384918485938493439150919841) = box27759_5_gram23_run0 :=
  box27759_5_gram23_run0_eq

private def box27759_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram23_run0 0 0 8 9 (152736128785182) false).map Grid.toRows)
private def box27759_5_gram23_left : Option (Grid 12) := box27759_5_gram23_leftRows.map Grid.ofRows
private theorem box27759_5_gram23_left_eq : splitChild? row27759Orientation.signs box27759_5_gram23_run0 0 0 8 9 (152736128785182) false = box27759_5_gram23_left := by decide +kernel

private def box27759_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram23_run0 0 0 8 9 (152736128785182) true).map Grid.toRows)
private def box27759_5_gram23_right : Option (Grid 12) := box27759_5_gram23_rightRows.map Grid.ofRows
private theorem box27759_5_gram23_right_eq : splitChild? row27759Orientation.signs box27759_5_gram23_run0 0 0 8 9 (152736128785182) true = box27759_5_gram23_right := by decide +kernel

private def box27759_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram23_left.bind (run row27759Orientation.signs 12 0xa4858593954071949053534197b4b481437173b8b398b198))).map Grid.toRows)
private def box27759_5_gram24_run0 : Option (Grid 12) := box27759_5_gram24_run0Rows.map Grid.ofRows
private theorem box27759_5_gram24_run0_eq : (box27759_5_gram23_left.bind (run row27759Orientation.signs 12 0xa4858593954071949053534197b4b481437173b8b398b198)) = box27759_5_gram24_run0 := by decide +kernel

private theorem box27759_5_gram24_run : box27759_5_gram23_left.bind (run row27759Orientation.signs 12 0xa4858593954071949053534197b4b481437173b8b398b198) = box27759_5_gram24_run0 :=
  box27759_5_gram24_run0_eq

private def box27759_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram24_run0 0 0 1 9 (94900082274031) false).map Grid.toRows)
private def box27759_5_gram24_left : Option (Grid 12) := box27759_5_gram24_leftRows.map Grid.ofRows
private theorem box27759_5_gram24_left_eq : splitChild? row27759Orientation.signs box27759_5_gram24_run0 0 0 1 9 (94900082274031) false = box27759_5_gram24_left := by decide +kernel

private def box27759_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram24_run0 0 0 1 9 (94900082274031) true).map Grid.toRows)
private def box27759_5_gram24_right : Option (Grid 12) := box27759_5_gram24_rightRows.map Grid.ofRows
private theorem box27759_5_gram24_right_eq : splitChild? row27759Orientation.signs box27759_5_gram24_run0 0 0 1 9 (94900082274031) true = box27759_5_gram24_right := by decide +kernel

private def box27759_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram24_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391))).map Grid.toRows)
private def box27759_5_gram25_run0 : Option (Grid 12) := box27759_5_gram25_run0Rows.map Grid.ofRows
private theorem box27759_5_gram25_run0_eq : (box27759_5_gram24_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391)) = box27759_5_gram25_run0 := by decide +kernel

private theorem box27759_5_gram25_run : box27759_5_gram24_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391) = box27759_5_gram25_run0 :=
  box27759_5_gram25_run0_eq

def box27759_5_gram25 : Tree 12 := .close 5 0x41a5a1848493a4834391
private theorem box27759_5_gram25_checked : box27759_5_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram25_run (by decide +kernel)

private def box27759_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram24_right.bind (run row27759Orientation.signs 14 0xa493a953a453435153b9a9b8b5a8a954b593ba737391439197419541))).map Grid.toRows)
private def box27759_5_gram26_run0 : Option (Grid 12) := box27759_5_gram26_run0Rows.map Grid.ofRows
private theorem box27759_5_gram26_run0_eq : (box27759_5_gram24_right.bind (run row27759Orientation.signs 14 0xa493a953a453435153b9a9b8b5a8a954b593ba737391439197419541)) = box27759_5_gram26_run0 := by decide +kernel

private theorem box27759_5_gram26_run : box27759_5_gram24_right.bind (run row27759Orientation.signs 14 0xa493a953a453435153b9a9b8b5a8a954b593ba737391439197419541) = box27759_5_gram26_run0 :=
  box27759_5_gram26_run0_eq

def box27759_5_gram26 : Tree 12 := .close 14 0xa493a953a453435153b9a9b8b5a8a954b593ba737391439197419541
private theorem box27759_5_gram26_checked : box27759_5_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram26_run (by decide +kernel)

def box27759_5_gram24 : Tree 12 := .split 12 0xa4858593954071949053534197b4b481437173b8b398b198 1 9 (94900082274031) box27759_5_gram25 box27759_5_gram26
private theorem box27759_5_gram24_checked : box27759_5_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram24_run box27759_5_gram24_left_eq box27759_5_gram24_right_eq box27759_5_gram25_checked box27759_5_gram26_checked

private def box27759_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram23_right.bind (run row27759Orientation.signs 25 0xb3a5b395ba84b5938493ba73a4534391b781b481437195417341534173b843b8b5a8b398b197a48571949784918485938493))).map Grid.toRows)
private def box27759_5_gram27_run0 : Option (Grid 12) := box27759_5_gram27_run0Rows.map Grid.ofRows
private theorem box27759_5_gram27_run0_eq : (box27759_5_gram23_right.bind (run row27759Orientation.signs 25 0xb3a5b395ba84b5938493ba73a4534391b781b481437195417341534173b843b8b5a8b398b197a48571949784918485938493)) = box27759_5_gram27_run0 := by decide +kernel

private theorem box27759_5_gram27_run : box27759_5_gram23_right.bind (run row27759Orientation.signs 25 0xb3a5b395ba84b5938493ba73a4534391b781b481437195417341534173b843b8b5a8b398b197a48571949784918485938493) = box27759_5_gram27_run0 :=
  box27759_5_gram27_run0_eq

def box27759_5_gram27 : Tree 12 := .close 25 0xb3a5b395ba84b5938493ba73a4534391b781b481437195417341534173b843b8b5a8b398b197a48571949784918485938493
private theorem box27759_5_gram27_checked : box27759_5_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram27_run (by decide +kernel)

def box27759_5_gram23 : Tree 12 := .split 12 0x4391b5819540b1939053b384918485938493439150919841 8 9 (152736128785182) box27759_5_gram24 box27759_5_gram27
private theorem box27759_5_gram23_checked : box27759_5_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram23_run box27759_5_gram23_left_eq box27759_5_gram23_right_eq box27759_5_gram24_checked box27759_5_gram27_checked

private theorem box27759_5_gram28_run : box27759_5_gram22_right.bind (run row27759Orientation.signs 0 0x0) = box27759_5_gram22_right :=
  run_from_zero row27759Orientation.signs 0 box27759_5_gram22_right

private def box27759_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram22_right 0 0 8 9 (160380393783412) false).map Grid.toRows)
private def box27759_5_gram28_left : Option (Grid 12) := box27759_5_gram28_leftRows.map Grid.ofRows
private theorem box27759_5_gram28_left_eq : splitChild? row27759Orientation.signs box27759_5_gram22_right 0 0 8 9 (160380393783412) false = box27759_5_gram28_left := by decide +kernel

private def box27759_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram22_right 0 0 8 9 (160380393783412) true).map Grid.toRows)
private def box27759_5_gram28_right : Option (Grid 12) := box27759_5_gram28_rightRows.map Grid.ofRows
private theorem box27759_5_gram28_right_eq : splitChild? row27759Orientation.signs box27759_5_gram22_right 0 0 8 9 (160380393783412) true = box27759_5_gram28_right := by decide +kernel

private def box27759_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram28_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593))).map Grid.toRows)
private def box27759_5_gram29_run0 : Option (Grid 12) := box27759_5_gram29_run0Rows.map Grid.ofRows
private theorem box27759_5_gram29_run0_eq : (box27759_5_gram28_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593)) = box27759_5_gram29_run0 := by decide +kernel

private theorem box27759_5_gram29_run : box27759_5_gram28_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593) = box27759_5_gram29_run0 :=
  box27759_5_gram29_run0_eq

private def box27759_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram29_run0 0 0 1 9 (168168621943497) false).map Grid.toRows)
private def box27759_5_gram29_left : Option (Grid 12) := box27759_5_gram29_leftRows.map Grid.ofRows
private theorem box27759_5_gram29_left_eq : splitChild? row27759Orientation.signs box27759_5_gram29_run0 0 0 1 9 (168168621943497) false = box27759_5_gram29_left := by decide +kernel

private def box27759_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram29_run0 0 0 1 9 (168168621943497) true).map Grid.toRows)
private def box27759_5_gram29_right : Option (Grid 12) := box27759_5_gram29_rightRows.map Grid.ofRows
private theorem box27759_5_gram29_right_eq : splitChild? row27759Orientation.signs box27759_5_gram29_run0 0 0 1 9 (168168621943497) true = box27759_5_gram29_right := by decide +kernel

private def box27759_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram29_left.bind (run row27759Orientation.signs 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541))).map Grid.toRows)
private def box27759_5_gram30_run0 : Option (Grid 12) := box27759_5_gram30_run0Rows.map Grid.ofRows
private theorem box27759_5_gram30_run0_eq : (box27759_5_gram29_left.bind (run row27759Orientation.signs 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541)) = box27759_5_gram30_run0 := by decide +kernel

private theorem box27759_5_gram30_run : box27759_5_gram29_left.bind (run row27759Orientation.signs 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541) = box27759_5_gram30_run0 :=
  box27759_5_gram30_run0_eq

def box27759_5_gram30 : Tree 12 := .close 15 0x41a5a195a193a953a941a954a154a183a453a48585938493819343919541
private theorem box27759_5_gram30_checked : box27759_5_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram30_run (by decide +kernel)

private def box27759_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram29_right.bind (run row27759Orientation.signs 13 0xa395a953a941a9b8a193ba71b198a954a154b1938193a4534391))).map Grid.toRows)
private def box27759_5_gram31_run0 : Option (Grid 12) := box27759_5_gram31_run0Rows.map Grid.ofRows
private theorem box27759_5_gram31_run0_eq : (box27759_5_gram29_right.bind (run row27759Orientation.signs 13 0xa395a953a941a9b8a193ba71b198a954a154b1938193a4534391)) = box27759_5_gram31_run0 := by decide +kernel

private theorem box27759_5_gram31_run : box27759_5_gram29_right.bind (run row27759Orientation.signs 13 0xa395a953a941a9b8a193ba71b198a954a154b1938193a4534391) = box27759_5_gram31_run0 :=
  box27759_5_gram31_run0_eq

def box27759_5_gram31 : Tree 12 := .close 13 0xa395a953a941a9b8a193ba71b198a954a154b1938193a4534391
private theorem box27759_5_gram31_checked : box27759_5_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram31_run (by decide +kernel)

def box27759_5_gram29 : Tree 12 := .split 5 0xa4858490a9b8b3988593 1 9 (168168621943497) box27759_5_gram30 box27759_5_gram31
private theorem box27759_5_gram29_checked : box27759_5_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box27759_5_gram29_run box27759_5_gram29_left_eq box27759_5_gram29_right_eq box27759_5_gram30_checked box27759_5_gram31_checked

private def box27759_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram28_right.bind (run row27759Orientation.signs 10 0xa7b373b997b873b8b398b497a485978485938490))).map Grid.toRows)
private def box27759_5_gram32_run0 : Option (Grid 12) := box27759_5_gram32_run0Rows.map Grid.ofRows
private theorem box27759_5_gram32_run0_eq : (box27759_5_gram28_right.bind (run row27759Orientation.signs 10 0xa7b373b997b873b8b398b497a485978485938490)) = box27759_5_gram32_run0 := by decide +kernel

private theorem box27759_5_gram32_run : box27759_5_gram28_right.bind (run row27759Orientation.signs 10 0xa7b373b997b873b8b398b497a485978485938490) = box27759_5_gram32_run0 :=
  box27759_5_gram32_run0_eq

private def box27759_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram32_run0 0 0 1 9 (168168621943497) false).map Grid.toRows)
private def box27759_5_gram32_left : Option (Grid 12) := box27759_5_gram32_leftRows.map Grid.ofRows
private theorem box27759_5_gram32_left_eq : splitChild? row27759Orientation.signs box27759_5_gram32_run0 0 0 1 9 (168168621943497) false = box27759_5_gram32_left := by decide +kernel

private def box27759_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_5_gram32_run0 0 0 1 9 (168168621943497) true).map Grid.toRows)
private def box27759_5_gram32_right : Option (Grid 12) := box27759_5_gram32_rightRows.map Grid.ofRows
private theorem box27759_5_gram32_right_eq : splitChild? row27759Orientation.signs box27759_5_gram32_run0 0 0 1 9 (168168621943497) true = box27759_5_gram32_right := by decide +kernel

private def box27759_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram32_left.bind (run row27759Orientation.signs 26 0xb9a8ba98ba53a953ba719841a9b8b5a8b398a984a15485938193a453b581984185415341b197a48585938493b193819343919541))).map Grid.toRows)
private def box27759_5_gram33_run0 : Option (Grid 12) := box27759_5_gram33_run0Rows.map Grid.ofRows
private theorem box27759_5_gram33_run0_eq : (box27759_5_gram32_left.bind (run row27759Orientation.signs 26 0xb9a8ba98ba53a953ba719841a9b8b5a8b398a984a15485938193a453b581984185415341b197a48585938493b193819343919541)) = box27759_5_gram33_run0 := by decide +kernel

private theorem box27759_5_gram33_run : box27759_5_gram32_left.bind (run row27759Orientation.signs 26 0xb9a8ba98ba53a953ba719841a9b8b5a8b398a984a15485938193a453b581984185415341b197a48585938493b193819343919541) = box27759_5_gram33_run0 :=
  box27759_5_gram33_run0_eq

def box27759_5_gram33 : Tree 12 := .close 26 0xb9a8ba98ba53a953ba719841a9b8b5a8b398a984a15485938193a453b581984185415341b197a48585938493b193819343919541
private theorem box27759_5_gram33_checked : box27759_5_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27759_5_gram33_run (by decide +kernel)

private def box27759_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_5_gram32_right.bind (run row27759Orientation.signs 26 0xb395b384b5a3b4a3a453b5434351b3a953a9a9b8b5a8b4a8a953b581ba718490b197a984a1548593b1938193a453439180919541))).map Grid.toRows)
private def box27759_5_gram34_run0 : Option (Grid 12) := box27759_5_gram34_run0Rows.map Grid.ofRows
private theorem box27759_5_gram34_run0_eq : (box27759_5_gram32_right.bind (run row27759Orientation.signs 26 0xb395b384b5a3b4a3a453b5434351b3a953a9a9b8b5a8b4a8a953b581ba718490b197a984a1548593b1938193a453439180919541)) = box27759_5_gram34_run0 := by decide +kernel

private theorem box27759_5_gram34_run : box27759_5_gram32_right.bind (run row27759Orientation.signs 26 0xb395b384b5a3b4a3a453b5434351b3a953a9a9b8b5a8b4a8a953b581ba718490b197a984a1548593b1938193a453439180919541) = box27759_5_gram34_run0 :=
  box27759_5_gram34_run0_eq

def box27759_5_gram34 : Tree 12 := .close 26 0xb395b384b5a3b4a3a453b5434351b3a953a9a9b8b5a8b4a8a953b581ba718490b197a984a1548593b1938193a453439180919541
private theorem box27759_5_gram34_checked : box27759_5_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27759_5_gram34_run (by decide +kernel)

def box27759_5_gram32 : Tree 12 := .split 10 0xa7b373b997b873b8b398b497a485978485938490 1 9 (168168621943497) box27759_5_gram33 box27759_5_gram34
private theorem box27759_5_gram32_checked : box27759_5_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram32_run box27759_5_gram32_left_eq box27759_5_gram32_right_eq box27759_5_gram33_checked box27759_5_gram34_checked

def box27759_5_gram28 : Tree 12 := .split 0 0x0 8 9 (160380393783412) box27759_5_gram29 box27759_5_gram32
private theorem box27759_5_gram28_checked : box27759_5_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram28_run box27759_5_gram28_left_eq box27759_5_gram28_right_eq box27759_5_gram29_checked box27759_5_gram32_checked

def box27759_5_gram22 : Tree 12 := .split 0 0x0 1 9 (130332745306884) box27759_5_gram23 box27759_5_gram28
private theorem box27759_5_gram22_checked : box27759_5_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_5_gram22_run box27759_5_gram22_left_eq box27759_5_gram22_right_eq box27759_5_gram23_checked box27759_5_gram28_checked

def box27759_5_gram0 : Tree 12 := .split 8 0x321021303210ba828271a05143902130 8 9 (114756288986714) box27759_5_gram1 box27759_5_gram22
private theorem box27759_5_gram0_checked : box27759_5_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_5_start = true :=
  Tree.checkToFrom_split_eq box27759_5_gram0_run box27759_5_gram0_left_eq box27759_5_gram0_right_eq box27759_5_gram1_checked box27759_5_gram22_checked

def box27759_5 : CoherenceTree 12 := .box box27759_5_gram0

theorem box27759_5_checked : box27759_5.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27759_5_gram0)
    box27759_5_start_eq box27759_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
