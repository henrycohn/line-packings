module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27759_15_start : Option (Grid 12) := box27759_15_startRows.map Grid.ofRows
private theorem box27759_15_start_eq : (some (angleStart row27759Pattern row27759Cuts (209329421742506, 209698857649439))) = box27759_15_start := by decide +kernel

private def box27759_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_start.bind (run row27759Orientation.signs 2 0xba828271))).map Grid.toRows)
private def box27759_15_gram0_run0 : Option (Grid 12) := box27759_15_gram0_run0Rows.map Grid.ofRows
private theorem box27759_15_gram0_run0_eq : (box27759_15_start.bind (run row27759Orientation.signs 2 0xba828271)) = box27759_15_gram0_run0 := by decide +kernel

private theorem box27759_15_gram0_run : box27759_15_start.bind (run row27759Orientation.signs 2 0xba828271) = box27759_15_gram0_run0 :=
  box27759_15_gram0_run0_eq

private def box27759_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram0_run0 0 0 8 9 (121726370613165) false).map Grid.toRows)
private def box27759_15_gram0_left : Option (Grid 12) := box27759_15_gram0_leftRows.map Grid.ofRows
private theorem box27759_15_gram0_left_eq : splitChild? row27759Orientation.signs box27759_15_gram0_run0 0 0 8 9 (121726370613165) false = box27759_15_gram0_left := by decide +kernel

private def box27759_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram0_run0 0 0 8 9 (121726370613165) true).map Grid.toRows)
private def box27759_15_gram0_right : Option (Grid 12) := box27759_15_gram0_rightRows.map Grid.ofRows
private theorem box27759_15_gram0_right_eq : splitChild? row27759Orientation.signs box27759_15_gram0_run0 0 0 8 9 (121726370613165) true = box27759_15_gram0_right := by decide +kernel

private def box27759_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183))).map Grid.toRows)
private def box27759_15_gram1_run0 : Option (Grid 12) := box27759_15_gram1_run0Rows.map Grid.ofRows
private theorem box27759_15_gram1_run0_eq : (box27759_15_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183)) = box27759_15_gram1_run0 := by decide +kernel

private theorem box27759_15_gram1_run : box27759_15_gram0_left.bind (run row27759Orientation.signs 2 0xb3989183) = box27759_15_gram1_run0 :=
  box27759_15_gram1_run0_eq

private def box27759_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram1_run0 0 0 1 9 (146074159556653) false).map Grid.toRows)
private def box27759_15_gram1_left : Option (Grid 12) := box27759_15_gram1_leftRows.map Grid.ofRows
private theorem box27759_15_gram1_left_eq : splitChild? row27759Orientation.signs box27759_15_gram1_run0 0 0 1 9 (146074159556653) false = box27759_15_gram1_left := by decide +kernel

private def box27759_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram1_run0 0 0 1 9 (146074159556653) true).map Grid.toRows)
private def box27759_15_gram1_right : Option (Grid 12) := box27759_15_gram1_rightRows.map Grid.ofRows
private theorem box27759_15_gram1_right_eq : splitChild? row27759Orientation.signs box27759_15_gram1_run0 0 0 1 9 (146074159556653) true = box27759_15_gram1_right := by decide +kernel

private def box27759_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram1_left.bind (run row27759Orientation.signs 7 0x80318091b581b481b19381934391))).map Grid.toRows)
private def box27759_15_gram2_run0 : Option (Grid 12) := box27759_15_gram2_run0Rows.map Grid.ofRows
private theorem box27759_15_gram2_run0_eq : (box27759_15_gram1_left.bind (run row27759Orientation.signs 7 0x80318091b581b481b19381934391)) = box27759_15_gram2_run0 := by decide +kernel

private theorem box27759_15_gram2_run : box27759_15_gram1_left.bind (run row27759Orientation.signs 7 0x80318091b581b481b19381934391) = box27759_15_gram2_run0 :=
  box27759_15_gram2_run0_eq

private def box27759_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram2_run0 0 0 8 9 (78299142825449) false).map Grid.toRows)
private def box27759_15_gram2_left : Option (Grid 12) := box27759_15_gram2_leftRows.map Grid.ofRows
private theorem box27759_15_gram2_left_eq : splitChild? row27759Orientation.signs box27759_15_gram2_run0 0 0 8 9 (78299142825449) false = box27759_15_gram2_left := by decide +kernel

private def box27759_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram2_run0 0 0 8 9 (78299142825449) true).map Grid.toRows)
private def box27759_15_gram2_right : Option (Grid 12) := box27759_15_gram2_rightRows.map Grid.ofRows
private theorem box27759_15_gram2_right_eq : splitChild? row27759Orientation.signs box27759_15_gram2_run0 0 0 8 9 (78299142825449) true = box27759_15_gram2_right := by decide +kernel

private def box27759_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram2_left.bind (run row27759Orientation.signs 10 0x41a5a495a195a9539541534143b9b398a9839183))).map Grid.toRows)
private def box27759_15_gram3_run0 : Option (Grid 12) := box27759_15_gram3_run0Rows.map Grid.ofRows
private theorem box27759_15_gram3_run0_eq : (box27759_15_gram2_left.bind (run row27759Orientation.signs 10 0x41a5a495a195a9539541534143b9b398a9839183)) = box27759_15_gram3_run0 := by decide +kernel

private theorem box27759_15_gram3_run : box27759_15_gram2_left.bind (run row27759Orientation.signs 10 0x41a5a495a195a9539541534143b9b398a9839183) = box27759_15_gram3_run0 :=
  box27759_15_gram3_run0_eq

def box27759_15_gram3 : Tree 12 := .close 10 0x41a5a495a195a9539541534143b9b398a9839183
private theorem box27759_15_gram3_checked : box27759_15_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram3_run (by decide +kernel)

private def box27759_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram2_right.bind (run row27759Orientation.signs 10 0xa9b8ba828271719497b4b0835341403143b9b398))).map Grid.toRows)
private def box27759_15_gram4_run0 : Option (Grid 12) := box27759_15_gram4_run0Rows.map Grid.ofRows
private theorem box27759_15_gram4_run0_eq : (box27759_15_gram2_right.bind (run row27759Orientation.signs 10 0xa9b8ba828271719497b4b0835341403143b9b398)) = box27759_15_gram4_run0 := by decide +kernel

private theorem box27759_15_gram4_run : box27759_15_gram2_right.bind (run row27759Orientation.signs 10 0xa9b8ba828271719497b4b0835341403143b9b398) = box27759_15_gram4_run0 :=
  box27759_15_gram4_run0_eq

private def box27759_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram4_run0 0 0 1 9 (114261810510260) false).map Grid.toRows)
private def box27759_15_gram4_left : Option (Grid 12) := box27759_15_gram4_leftRows.map Grid.ofRows
private theorem box27759_15_gram4_left_eq : splitChild? row27759Orientation.signs box27759_15_gram4_run0 0 0 1 9 (114261810510260) false = box27759_15_gram4_left := by decide +kernel

private def box27759_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram4_run0 0 0 1 9 (114261810510260) true).map Grid.toRows)
private def box27759_15_gram4_right : Option (Grid 12) := box27759_15_gram4_rightRows.map Grid.ofRows
private theorem box27759_15_gram4_right_eq : splitChild? row27759Orientation.signs box27759_15_gram4_run0 0 0 1 9 (114261810510260) true = box27759_15_gram4_right := by decide +kernel

private def box27759_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram4_left.bind (run row27759Orientation.signs 14 0xa953a971974153419731a1957194a754a154a483a953759143919541))).map Grid.toRows)
private def box27759_15_gram5_run0 : Option (Grid 12) := box27759_15_gram5_run0Rows.map Grid.ofRows
private theorem box27759_15_gram5_run0_eq : (box27759_15_gram4_left.bind (run row27759Orientation.signs 14 0xa953a971974153419731a1957194a754a154a483a953759143919541)) = box27759_15_gram5_run0 := by decide +kernel

private theorem box27759_15_gram5_run : box27759_15_gram4_left.bind (run row27759Orientation.signs 14 0xa953a971974153419731a1957194a754a154a483a953759143919541) = box27759_15_gram5_run0 :=
  box27759_15_gram5_run0_eq

def box27759_15_gram5 : Tree 12 := .close 14 0xa953a971974153419731a1957194a754a154a483a953759143919541
private theorem box27759_15_gram5_checked : box27759_15_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram5_run (by decide +kernel)

private def box27759_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram4_right.bind (run row27759Orientation.signs 15 0x41a5a495a195a953534143b9b395b5935341b490b5a88593439195419031))).map Grid.toRows)
private def box27759_15_gram6_run0 : Option (Grid 12) := box27759_15_gram6_run0Rows.map Grid.ofRows
private theorem box27759_15_gram6_run0_eq : (box27759_15_gram4_right.bind (run row27759Orientation.signs 15 0x41a5a495a195a953534143b9b395b5935341b490b5a88593439195419031)) = box27759_15_gram6_run0 := by decide +kernel

private theorem box27759_15_gram6_run : box27759_15_gram4_right.bind (run row27759Orientation.signs 15 0x41a5a495a195a953534143b9b395b5935341b490b5a88593439195419031) = box27759_15_gram6_run0 :=
  box27759_15_gram6_run0_eq

def box27759_15_gram6 : Tree 12 := .close 15 0x41a5a495a195a953534143b9b395b5935341b490b5a88593439195419031
private theorem box27759_15_gram6_checked : box27759_15_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram6_run (by decide +kernel)

def box27759_15_gram4 : Tree 12 := .split 10 0xa9b8ba828271719497b4b0835341403143b9b398 1 9 (114261810510260) box27759_15_gram5 box27759_15_gram6
private theorem box27759_15_gram4_checked : box27759_15_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram4_run box27759_15_gram4_left_eq box27759_15_gram4_right_eq box27759_15_gram5_checked box27759_15_gram6_checked

def box27759_15_gram2 : Tree 12 := .split 7 0x80318091b581b481b19381934391 8 9 (78299142825449) box27759_15_gram3 box27759_15_gram4
private theorem box27759_15_gram2_checked : box27759_15_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram2_run box27759_15_gram2_left_eq box27759_15_gram2_right_eq box27759_15_gram3_checked box27759_15_gram4_checked

private theorem box27759_15_gram7_run : box27759_15_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_15_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_15_gram1_right

private def box27759_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram1_right 0 0 8 9 (77740127095028) false).map Grid.toRows)
private def box27759_15_gram7_left : Option (Grid 12) := box27759_15_gram7_leftRows.map Grid.ofRows
private theorem box27759_15_gram7_left_eq : splitChild? row27759Orientation.signs box27759_15_gram1_right 0 0 8 9 (77740127095028) false = box27759_15_gram7_left := by decide +kernel

private def box27759_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram1_right 0 0 8 9 (77740127095028) true).map Grid.toRows)
private def box27759_15_gram7_right : Option (Grid 12) := box27759_15_gram7_rightRows.map Grid.ofRows
private theorem box27759_15_gram7_right_eq : splitChild? row27759Orientation.signs box27759_15_gram1_right 0 0 8 9 (77740127095028) true = box27759_15_gram7_right := by decide +kernel

private def box27759_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram7_left.bind (run row27759Orientation.signs 26 0x98b3504340b1b490439043b9a1b8ba98b39898b3b19340b1b490b39898b3b193b083b39898b3b39898b3a083a953b3988093a983))).map Grid.toRows)
private def box27759_15_gram8_run0 : Option (Grid 12) := box27759_15_gram8_run0Rows.map Grid.ofRows
private theorem box27759_15_gram8_run0_eq : (box27759_15_gram7_left.bind (run row27759Orientation.signs 26 0x98b3504340b1b490439043b9a1b8ba98b39898b3b19340b1b490b39898b3b193b083b39898b3b39898b3a083a953b3988093a983)) = box27759_15_gram8_run0 := by decide +kernel

private theorem box27759_15_gram8_run : box27759_15_gram7_left.bind (run row27759Orientation.signs 26 0x98b3504340b1b490439043b9a1b8ba98b39898b3b19340b1b490b39898b3b193b083b39898b3b39898b3a083a953b3988093a983) = box27759_15_gram8_run0 :=
  box27759_15_gram8_run0_eq

private def box27759_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram8_run0 0 0 1 9 (177886508603046) false).map Grid.toRows)
private def box27759_15_gram8_left : Option (Grid 12) := box27759_15_gram8_leftRows.map Grid.ofRows
private theorem box27759_15_gram8_left_eq : splitChild? row27759Orientation.signs box27759_15_gram8_run0 0 0 1 9 (177886508603046) false = box27759_15_gram8_left := by decide +kernel

private def box27759_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram8_run0 0 0 1 9 (177886508603046) true).map Grid.toRows)
private def box27759_15_gram8_right : Option (Grid 12) := box27759_15_gram8_rightRows.map Grid.ofRows
private theorem box27759_15_gram8_right_eq : splitChild? row27759Orientation.signs box27759_15_gram8_run0 0 0 1 9 (177886508603046) true = box27759_15_gram8_right := by decide +kernel

private def box27759_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram8_left.bind (run row27759Orientation.signs 15 0xa45343b1a4515341a49043b9a1b8a095b1938193a95343915091a0519541))).map Grid.toRows)
private def box27759_15_gram9_run0 : Option (Grid 12) := box27759_15_gram9_run0Rows.map Grid.ofRows
private theorem box27759_15_gram9_run0_eq : (box27759_15_gram8_left.bind (run row27759Orientation.signs 15 0xa45343b1a4515341a49043b9a1b8a095b1938193a95343915091a0519541)) = box27759_15_gram9_run0 := by decide +kernel

private theorem box27759_15_gram9_run : box27759_15_gram8_left.bind (run row27759Orientation.signs 15 0xa45343b1a4515341a49043b9a1b8a095b1938193a95343915091a0519541) = box27759_15_gram9_run0 :=
  box27759_15_gram9_run0_eq

def box27759_15_gram9 : Tree 12 := .close 15 0xa45343b1a4515341a49043b9a1b8a095b1938193a95343915091a0519541
private theorem box27759_15_gram9_checked : box27759_15_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram9_run (by decide +kernel)

private def box27759_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram8_right.bind (run row27759Orientation.signs 31 0xa095a0945094a9b3a953ba43a043504340b1a451a0515341b490a490439043b9a1b8ba98b398a495a095b1938193b093a95340b1a051954150419031b490))).map Grid.toRows)
private def box27759_15_gram10_run0 : Option (Grid 12) := box27759_15_gram10_run0Rows.map Grid.ofRows
private theorem box27759_15_gram10_run0_eq : (box27759_15_gram8_right.bind (run row27759Orientation.signs 31 0xa095a0945094a9b3a953ba43a043504340b1a451a0515341b490a490439043b9a1b8ba98b398a495a095b1938193b093a95340b1a051954150419031b490)) = box27759_15_gram10_run0 := by decide +kernel

private theorem box27759_15_gram10_run : box27759_15_gram8_right.bind (run row27759Orientation.signs 31 0xa095a0945094a9b3a953ba43a043504340b1a451a0515341b490a490439043b9a1b8ba98b398a495a095b1938193b093a95340b1a051954150419031b490) = box27759_15_gram10_run0 :=
  box27759_15_gram10_run0_eq

def box27759_15_gram10 : Tree 12 := .close 31 0xa095a0945094a9b3a953ba43a043504340b1a451a0515341b490a490439043b9a1b8ba98b398a495a095b1938193b093a95340b1a051954150419031b490
private theorem box27759_15_gram10_checked : box27759_15_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram10_run (by decide +kernel)

def box27759_15_gram8 : Tree 12 := .split 26 0x98b3504340b1b490439043b9a1b8ba98b39898b3b19340b1b490b39898b3b193b083b39898b3b39898b3a083a953b3988093a983 1 9 (177886508603046) box27759_15_gram9 box27759_15_gram10
private theorem box27759_15_gram8_checked : box27759_15_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram8_run box27759_15_gram8_left_eq box27759_15_gram8_right_eq box27759_15_gram9_checked box27759_15_gram10_checked

private theorem box27759_15_gram11_run : box27759_15_gram7_right.bind (run row27759Orientation.signs 0 0x0) = box27759_15_gram7_right :=
  run_from_zero row27759Orientation.signs 0 box27759_15_gram7_right

private def box27759_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram7_right 0 0 1 9 (177886508603046) false).map Grid.toRows)
private def box27759_15_gram11_left : Option (Grid 12) := box27759_15_gram11_leftRows.map Grid.ofRows
private theorem box27759_15_gram11_left_eq : splitChild? row27759Orientation.signs box27759_15_gram7_right 0 0 1 9 (177886508603046) false = box27759_15_gram11_left := by decide +kernel

private def box27759_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram7_right 0 0 1 9 (177886508603046) true).map Grid.toRows)
private def box27759_15_gram11_right : Option (Grid 12) := box27759_15_gram11_rightRows.map Grid.ofRows
private theorem box27759_15_gram11_right_eq : splitChild? row27759Orientation.signs box27759_15_gram7_right 0 0 1 9 (177886508603046) true = box27759_15_gram11_right := by decide +kernel

private def box27759_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541))).map Grid.toRows)
private def box27759_15_gram12_run0 : Option (Grid 12) := box27759_15_gram12_run0Rows.map Grid.ofRows
private theorem box27759_15_gram12_run0_eq : (box27759_15_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541)) = box27759_15_gram12_run0 := by decide +kernel

private theorem box27759_15_gram12_run : box27759_15_gram11_left.bind (run row27759Orientation.signs 3 0x534143919541) = box27759_15_gram12_run0 :=
  box27759_15_gram12_run0_eq

private def box27759_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram12_run0 0 0 8 9 (99733248854096) false).map Grid.toRows)
private def box27759_15_gram12_left : Option (Grid 12) := box27759_15_gram12_leftRows.map Grid.ofRows
private theorem box27759_15_gram12_left_eq : splitChild? row27759Orientation.signs box27759_15_gram12_run0 0 0 8 9 (99733248854096) false = box27759_15_gram12_left := by decide +kernel

private def box27759_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram12_run0 0 0 8 9 (99733248854096) true).map Grid.toRows)
private def box27759_15_gram12_right : Option (Grid 12) := box27759_15_gram12_rightRows.map Grid.ofRows
private theorem box27759_15_gram12_right_eq : splitChild? row27759Orientation.signs box27759_15_gram12_run0 0 0 8 9 (99733248854096) true = box27759_15_gram12_right := by decide +kernel

private def box27759_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram12_left.bind (run row27759Orientation.signs 1 0xa9b8))).map Grid.toRows)
private def box27759_15_gram13_run0 : Option (Grid 12) := box27759_15_gram13_run0Rows.map Grid.ofRows
private theorem box27759_15_gram13_run0_eq : (box27759_15_gram12_left.bind (run row27759Orientation.signs 1 0xa9b8)) = box27759_15_gram13_run0 := by decide +kernel

private theorem box27759_15_gram13_run : box27759_15_gram12_left.bind (run row27759Orientation.signs 1 0xa9b8) = box27759_15_gram13_run0 :=
  box27759_15_gram13_run0_eq

private def box27759_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram13_run0 0 0 1 9 (161980334079849) false).map Grid.toRows)
private def box27759_15_gram13_left : Option (Grid 12) := box27759_15_gram13_leftRows.map Grid.ofRows
private theorem box27759_15_gram13_left_eq : splitChild? row27759Orientation.signs box27759_15_gram13_run0 0 0 1 9 (161980334079849) false = box27759_15_gram13_left := by decide +kernel

private def box27759_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram13_run0 0 0 1 9 (161980334079849) true).map Grid.toRows)
private def box27759_15_gram13_right : Option (Grid 12) := box27759_15_gram13_rightRows.map Grid.ofRows
private theorem box27759_15_gram13_right_eq : splitChild? row27759Orientation.signs box27759_15_gram13_run0 0 0 1 9 (161980334079849) true = box27759_15_gram13_right := by decide +kernel

private def box27759_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_15_gram14_run0 : Option (Grid 12) := box27759_15_gram14_run0Rows.map Grid.ofRows
private theorem box27759_15_gram14_run0_eq : (box27759_15_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_15_gram14_run0 := by decide +kernel

private theorem box27759_15_gram14_run : box27759_15_gram13_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_15_gram14_run0 :=
  box27759_15_gram14_run0_eq

def box27759_15_gram14 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_15_gram14_checked : box27759_15_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram14_run (by decide +kernel)

private def box27759_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541))).map Grid.toRows)
private def box27759_15_gram15_run0 : Option (Grid 12) := box27759_15_gram15_run0Rows.map Grid.ofRows
private theorem box27759_15_gram15_run0_eq : (box27759_15_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541)) = box27759_15_gram15_run0 := by decide +kernel

private theorem box27759_15_gram15_run : box27759_15_gram13_right.bind (run row27759Orientation.signs 6 0x41a5a495a195a95353919541) = box27759_15_gram15_run0 :=
  box27759_15_gram15_run0_eq

def box27759_15_gram15 : Tree 12 := .close 6 0x41a5a495a195a95353919541
private theorem box27759_15_gram15_checked : box27759_15_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram15_run (by decide +kernel)

def box27759_15_gram13 : Tree 12 := .split 1 0xa9b8 1 9 (161980334079849) box27759_15_gram14 box27759_15_gram15
private theorem box27759_15_gram13_checked : box27759_15_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram13_run box27759_15_gram13_left_eq box27759_15_gram13_right_eq box27759_15_gram14_checked box27759_15_gram15_checked

private def box27759_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram12_right.bind (run row27759Orientation.signs 8 0x543153b9b5a8859353b9b5a8b3988593))).map Grid.toRows)
private def box27759_15_gram16_run0 : Option (Grid 12) := box27759_15_gram16_run0Rows.map Grid.ofRows
private theorem box27759_15_gram16_run0_eq : (box27759_15_gram12_right.bind (run row27759Orientation.signs 8 0x543153b9b5a8859353b9b5a8b3988593)) = box27759_15_gram16_run0 := by decide +kernel

private theorem box27759_15_gram16_run : box27759_15_gram12_right.bind (run row27759Orientation.signs 8 0x543153b9b5a8859353b9b5a8b3988593) = box27759_15_gram16_run0 :=
  box27759_15_gram16_run0_eq

def box27759_15_gram16 : Tree 12 := .close 8 0x543153b9b5a8859353b9b5a8b3988593
private theorem box27759_15_gram16_checked : box27759_15_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram16_run (by decide +kernel)

def box27759_15_gram12 : Tree 12 := .split 3 0x534143919541 8 9 (99733248854096) box27759_15_gram13 box27759_15_gram16
private theorem box27759_15_gram12_checked : box27759_15_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram12_run box27759_15_gram12_left_eq box27759_15_gram12_right_eq box27759_15_gram13_checked box27759_15_gram16_checked

private def box27759_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram11_right.bind (run row27759Orientation.signs 3 0x504343954391))).map Grid.toRows)
private def box27759_15_gram17_run0 : Option (Grid 12) := box27759_15_gram17_run0Rows.map Grid.ofRows
private theorem box27759_15_gram17_run0_eq : (box27759_15_gram11_right.bind (run row27759Orientation.signs 3 0x504343954391)) = box27759_15_gram17_run0 := by decide +kernel

private theorem box27759_15_gram17_run : box27759_15_gram11_right.bind (run row27759Orientation.signs 3 0x504343954391) = box27759_15_gram17_run0 :=
  box27759_15_gram17_run0_eq

private def box27759_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram17_run0 0 0 8 9 (99733248854096) false).map Grid.toRows)
private def box27759_15_gram17_left : Option (Grid 12) := box27759_15_gram17_leftRows.map Grid.ofRows
private theorem box27759_15_gram17_left_eq : splitChild? row27759Orientation.signs box27759_15_gram17_run0 0 0 8 9 (99733248854096) false = box27759_15_gram17_left := by decide +kernel

private def box27759_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram17_run0 0 0 8 9 (99733248854096) true).map Grid.toRows)
private def box27759_15_gram17_right : Option (Grid 12) := box27759_15_gram17_rightRows.map Grid.ofRows
private theorem box27759_15_gram17_right_eq : splitChild? row27759Orientation.signs box27759_15_gram17_run0 0 0 8 9 (99733248854096) true = box27759_15_gram17_right := by decide +kernel

private def box27759_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983))).map Grid.toRows)
private def box27759_15_gram18_run0 : Option (Grid 12) := box27759_15_gram18_run0Rows.map Grid.ofRows
private theorem box27759_15_gram18_run0_eq : (box27759_15_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983)) = box27759_15_gram18_run0 := by decide +kernel

private theorem box27759_15_gram18_run : box27759_15_gram17_left.bind (run row27759Orientation.signs 2 0xb398a983) = box27759_15_gram18_run0 :=
  box27759_15_gram18_run0_eq

private def box27759_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram18_run0 0 0 1 9 (193792683126242) false).map Grid.toRows)
private def box27759_15_gram18_left : Option (Grid 12) := box27759_15_gram18_leftRows.map Grid.ofRows
private theorem box27759_15_gram18_left_eq : splitChild? row27759Orientation.signs box27759_15_gram18_run0 0 0 1 9 (193792683126242) false = box27759_15_gram18_left := by decide +kernel

private def box27759_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram18_run0 0 0 1 9 (193792683126242) true).map Grid.toRows)
private def box27759_15_gram18_right : Option (Grid 12) := box27759_15_gram18_rightRows.map Grid.ofRows
private theorem box27759_15_gram18_right_eq : splitChild? row27759Orientation.signs box27759_15_gram18_run0 0 0 1 9 (193792683126242) true = box27759_15_gram18_right := by decide +kernel

private def box27759_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram18_left.bind (run row27759Orientation.signs 17 0x90a5a095a094a954a453a451a051a1b8a098b1938193809350434391509195419031))).map Grid.toRows)
private def box27759_15_gram19_run0 : Option (Grid 12) := box27759_15_gram19_run0Rows.map Grid.ofRows
private theorem box27759_15_gram19_run0_eq : (box27759_15_gram18_left.bind (run row27759Orientation.signs 17 0x90a5a095a094a954a453a451a051a1b8a098b1938193809350434391509195419031)) = box27759_15_gram19_run0 := by decide +kernel

private theorem box27759_15_gram19_run : box27759_15_gram18_left.bind (run row27759Orientation.signs 17 0x90a5a095a094a954a453a451a051a1b8a098b1938193809350434391509195419031) = box27759_15_gram19_run0 :=
  box27759_15_gram19_run0_eq

def box27759_15_gram19 : Tree 12 := .close 17 0x90a5a095a094a954a453a451a051a1b8a098b1938193809350434391509195419031
private theorem box27759_15_gram19_checked : box27759_15_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram19_run (by decide +kernel)

private def box27759_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a095a094a9545093a453a451a0515341a1b84395b19381938093439195419031))).map Grid.toRows)
private def box27759_15_gram20_run0 : Option (Grid 12) := box27759_15_gram20_run0Rows.map Grid.ofRows
private theorem box27759_15_gram20_run0_eq : (box27759_15_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a095a094a9545093a453a451a0515341a1b84395b19381938093439195419031)) = box27759_15_gram20_run0 := by decide +kernel

private theorem box27759_15_gram20_run : box27759_15_gram18_right.bind (run row27759Orientation.signs 17 0x10a8a095a094a9545093a453a451a0515341a1b84395b19381938093439195419031) = box27759_15_gram20_run0 :=
  box27759_15_gram20_run0_eq

def box27759_15_gram20 : Tree 12 := .close 17 0x10a8a095a094a9545093a453a451a0515341a1b84395b19381938093439195419031
private theorem box27759_15_gram20_checked : box27759_15_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram20_run (by decide +kernel)

def box27759_15_gram18 : Tree 12 := .split 2 0xb398a983 1 9 (193792683126242) box27759_15_gram19 box27759_15_gram20
private theorem box27759_15_gram18_checked : box27759_15_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram18_run box27759_15_gram18_left_eq box27759_15_gram18_right_eq box27759_15_gram19_checked box27759_15_gram20_checked

private def box27759_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram17_right.bind (run row27759Orientation.signs 7 0xa451a051a1b8b193a9b8b3988193))).map Grid.toRows)
private def box27759_15_gram21_run0 : Option (Grid 12) := box27759_15_gram21_run0Rows.map Grid.ofRows
private theorem box27759_15_gram21_run0_eq : (box27759_15_gram17_right.bind (run row27759Orientation.signs 7 0xa451a051a1b8b193a9b8b3988193)) = box27759_15_gram21_run0 := by decide +kernel

private theorem box27759_15_gram21_run : box27759_15_gram17_right.bind (run row27759Orientation.signs 7 0xa451a051a1b8b193a9b8b3988193) = box27759_15_gram21_run0 :=
  box27759_15_gram21_run0_eq

private def box27759_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram21_run0 0 0 1 9 (193792683126242) false).map Grid.toRows)
private def box27759_15_gram21_left : Option (Grid 12) := box27759_15_gram21_leftRows.map Grid.ofRows
private theorem box27759_15_gram21_left_eq : splitChild? row27759Orientation.signs box27759_15_gram21_run0 0 0 1 9 (193792683126242) false = box27759_15_gram21_left := by decide +kernel

private def box27759_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram21_run0 0 0 1 9 (193792683126242) true).map Grid.toRows)
private def box27759_15_gram21_right : Option (Grid 12) := box27759_15_gram21_rightRows.map Grid.ofRows
private theorem box27759_15_gram21_right_eq : splitChild? row27759Orientation.signs box27759_15_gram21_run0 0 0 1 9 (193792683126242) true = box27759_15_gram21_right := by decide +kernel

private def box27759_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram21_left.bind (run row27759Orientation.signs 11 0x10a8a095a094a9548093a45353914391509195419031))).map Grid.toRows)
private def box27759_15_gram22_run0 : Option (Grid 12) := box27759_15_gram22_run0Rows.map Grid.ofRows
private theorem box27759_15_gram22_run0_eq : (box27759_15_gram21_left.bind (run row27759Orientation.signs 11 0x10a8a095a094a9548093a45353914391509195419031)) = box27759_15_gram22_run0 := by decide +kernel

private theorem box27759_15_gram22_run : box27759_15_gram21_left.bind (run row27759Orientation.signs 11 0x10a8a095a094a9548093a45353914391509195419031) = box27759_15_gram22_run0 :=
  box27759_15_gram22_run0_eq

def box27759_15_gram22 : Tree 12 := .close 11 0x10a8a095a094a9548093a45353914391509195419031
private theorem box27759_15_gram22_checked : box27759_15_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram22_run (by decide +kernel)

private def box27759_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram21_right.bind (run row27759Orientation.signs 12 0x10a8a095a094a95480935093a453a0434391509195419031))).map Grid.toRows)
private def box27759_15_gram23_run0 : Option (Grid 12) := box27759_15_gram23_run0Rows.map Grid.ofRows
private theorem box27759_15_gram23_run0_eq : (box27759_15_gram21_right.bind (run row27759Orientation.signs 12 0x10a8a095a094a95480935093a453a0434391509195419031)) = box27759_15_gram23_run0 := by decide +kernel

private theorem box27759_15_gram23_run : box27759_15_gram21_right.bind (run row27759Orientation.signs 12 0x10a8a095a094a95480935093a453a0434391509195419031) = box27759_15_gram23_run0 :=
  box27759_15_gram23_run0_eq

def box27759_15_gram23 : Tree 12 := .close 12 0x10a8a095a094a95480935093a453a0434391509195419031
private theorem box27759_15_gram23_checked : box27759_15_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram23_run (by decide +kernel)

def box27759_15_gram21 : Tree 12 := .split 7 0xa451a051a1b8b193a9b8b3988193 1 9 (193792683126242) box27759_15_gram22 box27759_15_gram23
private theorem box27759_15_gram21_checked : box27759_15_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram21_run box27759_15_gram21_left_eq box27759_15_gram21_right_eq box27759_15_gram22_checked box27759_15_gram23_checked

def box27759_15_gram17 : Tree 12 := .split 3 0x504343954391 8 9 (99733248854096) box27759_15_gram18 box27759_15_gram21
private theorem box27759_15_gram17_checked : box27759_15_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram17_run box27759_15_gram17_left_eq box27759_15_gram17_right_eq box27759_15_gram18_checked box27759_15_gram21_checked

def box27759_15_gram11 : Tree 12 := .split 0 0x0 1 9 (177886508603046) box27759_15_gram12 box27759_15_gram17
private theorem box27759_15_gram11_checked : box27759_15_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram11_run box27759_15_gram11_left_eq box27759_15_gram11_right_eq box27759_15_gram12_checked box27759_15_gram17_checked

def box27759_15_gram7 : Tree 12 := .split 0 0x0 8 9 (77740127095028) box27759_15_gram8 box27759_15_gram11
private theorem box27759_15_gram7_checked : box27759_15_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram7_run box27759_15_gram7_left_eq box27759_15_gram7_right_eq box27759_15_gram8_checked box27759_15_gram11_checked

def box27759_15_gram1 : Tree 12 := .split 2 0xb3989183 1 9 (146074159556653) box27759_15_gram2 box27759_15_gram7
private theorem box27759_15_gram1_checked : box27759_15_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram1_run box27759_15_gram1_left_eq box27759_15_gram1_right_eq box27759_15_gram2_checked box27759_15_gram7_checked

private def box27759_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram0_right.bind (run row27759Orientation.signs 3 0x97b891848490))).map Grid.toRows)
private def box27759_15_gram24_run0 : Option (Grid 12) := box27759_15_gram24_run0Rows.map Grid.ofRows
private theorem box27759_15_gram24_run0_eq : (box27759_15_gram0_right.bind (run row27759Orientation.signs 3 0x97b891848490)) = box27759_15_gram24_run0 := by decide +kernel

private theorem box27759_15_gram24_run : box27759_15_gram0_right.bind (run row27759Orientation.signs 3 0x97b891848490) = box27759_15_gram24_run0 :=
  box27759_15_gram24_run0_eq

private def box27759_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram24_run0 0 0 1 9 (150995985533672) false).map Grid.toRows)
private def box27759_15_gram24_left : Option (Grid 12) := box27759_15_gram24_leftRows.map Grid.ofRows
private theorem box27759_15_gram24_left_eq : splitChild? row27759Orientation.signs box27759_15_gram24_run0 0 0 1 9 (150995985533672) false = box27759_15_gram24_left := by decide +kernel

private def box27759_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram24_run0 0 0 1 9 (150995985533672) true).map Grid.toRows)
private def box27759_15_gram24_right : Option (Grid 12) := box27759_15_gram24_rightRows.map Grid.ofRows
private theorem box27759_15_gram24_right_eq : splitChild? row27759Orientation.signs box27759_15_gram24_run0 0 0 1 9 (150995985533672) true = box27759_15_gram24_right := by decide +kernel

private def box27759_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram24_left.bind (run row27759Orientation.signs 20 0xb5939841954153414381a485b3848193ba824391b58182717194918485938493b193819343919841))).map Grid.toRows)
private def box27759_15_gram25_run0 : Option (Grid 12) := box27759_15_gram25_run0Rows.map Grid.ofRows
private theorem box27759_15_gram25_run0_eq : (box27759_15_gram24_left.bind (run row27759Orientation.signs 20 0xb5939841954153414381a485b3848193ba824391b58182717194918485938493b193819343919841)) = box27759_15_gram25_run0 := by decide +kernel

private theorem box27759_15_gram25_run : box27759_15_gram24_left.bind (run row27759Orientation.signs 20 0xb5939841954153414381a485b3848193ba824391b58182717194918485938493b193819343919841) = box27759_15_gram25_run0 :=
  box27759_15_gram25_run0_eq

private def box27759_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram25_run0 0 0 8 9 (148275601898449) false).map Grid.toRows)
private def box27759_15_gram25_left : Option (Grid 12) := box27759_15_gram25_leftRows.map Grid.ofRows
private theorem box27759_15_gram25_left_eq : splitChild? row27759Orientation.signs box27759_15_gram25_run0 0 0 8 9 (148275601898449) false = box27759_15_gram25_left := by decide +kernel

private def box27759_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram25_run0 0 0 8 9 (148275601898449) true).map Grid.toRows)
private def box27759_15_gram25_right : Option (Grid 12) := box27759_15_gram25_rightRows.map Grid.ofRows
private theorem box27759_15_gram25_right_eq : splitChild? row27759Orientation.signs box27759_15_gram25_run0 0 0 8 9 (148275601898449) true = box27759_15_gram25_right := by decide +kernel

private def box27759_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram25_left.bind (run row27759Orientation.signs 10 0xb5a3ba93b593ba53a95353b9a9b8b5a8b3988593))).map Grid.toRows)
private def box27759_15_gram26_run0 : Option (Grid 12) := box27759_15_gram26_run0Rows.map Grid.ofRows
private theorem box27759_15_gram26_run0_eq : (box27759_15_gram25_left.bind (run row27759Orientation.signs 10 0xb5a3ba93b593ba53a95353b9a9b8b5a8b3988593)) = box27759_15_gram26_run0 := by decide +kernel

private theorem box27759_15_gram26_run : box27759_15_gram25_left.bind (run row27759Orientation.signs 10 0xb5a3ba93b593ba53a95353b9a9b8b5a8b3988593) = box27759_15_gram26_run0 :=
  box27759_15_gram26_run0_eq

def box27759_15_gram26 : Tree 12 := .close 10 0xb5a3ba93b593ba53a95353b9a9b8b5a8b3988593
private theorem box27759_15_gram26_checked : box27759_15_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram26_run (by decide +kernel)

private def box27759_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram25_right.bind (run row27759Orientation.signs 10 0xa493a953a45395415341a9b843b8b398a9849184))).map Grid.toRows)
private def box27759_15_gram27_run0 : Option (Grid 12) := box27759_15_gram27_run0Rows.map Grid.ofRows
private theorem box27759_15_gram27_run0_eq : (box27759_15_gram25_right.bind (run row27759Orientation.signs 10 0xa493a953a45395415341a9b843b8b398a9849184)) = box27759_15_gram27_run0 := by decide +kernel

private theorem box27759_15_gram27_run : box27759_15_gram25_right.bind (run row27759Orientation.signs 10 0xa493a953a45395415341a9b843b8b398a9849184) = box27759_15_gram27_run0 :=
  box27759_15_gram27_run0_eq

def box27759_15_gram27 : Tree 12 := .close 10 0xa493a953a45395415341a9b843b8b398a9849184
private theorem box27759_15_gram27_checked : box27759_15_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram27_run (by decide +kernel)

def box27759_15_gram25 : Tree 12 := .split 20 0xb5939841954153414381a485b3848193ba824391b58182717194918485938493b193819343919841 8 9 (148275601898449) box27759_15_gram26 box27759_15_gram27
private theorem box27759_15_gram25_checked : box27759_15_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram25_run box27759_15_gram25_left_eq box27759_15_gram25_right_eq box27759_15_gram26_checked box27759_15_gram27_checked

private theorem box27759_15_gram28_run : box27759_15_gram24_right.bind (run row27759Orientation.signs 0 0x0) = box27759_15_gram24_right :=
  run_from_zero row27759Orientation.signs 0 box27759_15_gram24_right

private def box27759_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram24_right 0 0 8 9 (165712614131302) false).map Grid.toRows)
private def box27759_15_gram28_left : Option (Grid 12) := box27759_15_gram28_leftRows.map Grid.ofRows
private theorem box27759_15_gram28_left_eq : splitChild? row27759Orientation.signs box27759_15_gram24_right 0 0 8 9 (165712614131302) false = box27759_15_gram28_left := by decide +kernel

private def box27759_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram24_right 0 0 8 9 (165712614131302) true).map Grid.toRows)
private def box27759_15_gram28_right : Option (Grid 12) := box27759_15_gram28_rightRows.map Grid.ofRows
private theorem box27759_15_gram28_right_eq : splitChild? row27759Orientation.signs box27759_15_gram24_right 0 0 8 9 (165712614131302) true = box27759_15_gram28_right := by decide +kernel

private def box27759_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram28_left.bind (run row27759Orientation.signs 4 0xb583a9b8b3988593))).map Grid.toRows)
private def box27759_15_gram29_run0 : Option (Grid 12) := box27759_15_gram29_run0Rows.map Grid.ofRows
private theorem box27759_15_gram29_run0_eq : (box27759_15_gram28_left.bind (run row27759Orientation.signs 4 0xb583a9b8b3988593)) = box27759_15_gram29_run0 := by decide +kernel

private theorem box27759_15_gram29_run : box27759_15_gram28_left.bind (run row27759Orientation.signs 4 0xb583a9b8b3988593) = box27759_15_gram29_run0 :=
  box27759_15_gram29_run0_eq

private def box27759_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram29_run0 0 0 1 9 (180347421591555) false).map Grid.toRows)
private def box27759_15_gram29_left : Option (Grid 12) := box27759_15_gram29_leftRows.map Grid.ofRows
private theorem box27759_15_gram29_left_eq : splitChild? row27759Orientation.signs box27759_15_gram29_run0 0 0 1 9 (180347421591555) false = box27759_15_gram29_left := by decide +kernel

private def box27759_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram29_run0 0 0 1 9 (180347421591555) true).map Grid.toRows)
private def box27759_15_gram29_right : Option (Grid 12) := box27759_15_gram29_rightRows.map Grid.ofRows
private theorem box27759_15_gram29_right_eq : splitChild? row27759Orientation.signs box27759_15_gram29_run0 0 0 1 9 (180347421591555) true = box27759_15_gram29_right := by decide +kernel

private def box27759_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram29_left.bind (run row27759Orientation.signs 15 0xa395a953a941a193a941a193a954a154a4535341a4858593849343919541))).map Grid.toRows)
private def box27759_15_gram30_run0 : Option (Grid 12) := box27759_15_gram30_run0Rows.map Grid.ofRows
private theorem box27759_15_gram30_run0_eq : (box27759_15_gram29_left.bind (run row27759Orientation.signs 15 0xa395a953a941a193a941a193a954a154a4535341a4858593849343919541)) = box27759_15_gram30_run0 := by decide +kernel

private theorem box27759_15_gram30_run : box27759_15_gram29_left.bind (run row27759Orientation.signs 15 0xa395a953a941a193a941a193a954a154a4535341a4858593849343919541) = box27759_15_gram30_run0 :=
  box27759_15_gram30_run0_eq

def box27759_15_gram30 : Tree 12 := .close 15 0xa395a953a941a193a941a193a954a154a4535341a4858593849343919541
private theorem box27759_15_gram30_checked : box27759_15_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram30_run (by decide +kernel)

private def box27759_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram29_right.bind (run row27759Orientation.signs 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541))).map Grid.toRows)
private def box27759_15_gram31_run0 : Option (Grid 12) := box27759_15_gram31_run0Rows.map Grid.ofRows
private theorem box27759_15_gram31_run0_eq : (box27759_15_gram29_right.bind (run row27759Orientation.signs 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541)) = box27759_15_gram31_run0 := by decide +kernel

private theorem box27759_15_gram31_run : box27759_15_gram29_right.bind (run row27759Orientation.signs 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541) = box27759_15_gram31_run0 :=
  box27759_15_gram31_run0_eq

private def box27759_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram31_run0 0 0 8 9 (143719492372233) false).map Grid.toRows)
private def box27759_15_gram31_left : Option (Grid 12) := box27759_15_gram31_leftRows.map Grid.ofRows
private theorem box27759_15_gram31_left_eq : splitChild? row27759Orientation.signs box27759_15_gram31_run0 0 0 8 9 (143719492372233) false = box27759_15_gram31_left := by decide +kernel

private def box27759_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_15_gram31_run0 0 0 8 9 (143719492372233) true).map Grid.toRows)
private def box27759_15_gram31_right : Option (Grid 12) := box27759_15_gram31_rightRows.map Grid.ofRows
private theorem box27759_15_gram31_right_eq : splitChild? row27759Orientation.signs box27759_15_gram31_run0 0 0 8 9 (143719492372233) true = box27759_15_gram31_right := by decide +kernel

private def box27759_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba93a940b398a0988093))).map Grid.toRows)
private def box27759_15_gram32_run0 : Option (Grid 12) := box27759_15_gram32_run0Rows.map Grid.ofRows
private theorem box27759_15_gram32_run0_eq : (box27759_15_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba93a940b398a0988093)) = box27759_15_gram32_run0 := by decide +kernel

private theorem box27759_15_gram32_run : box27759_15_gram31_left.bind (run row27759Orientation.signs 7 0x53b9b5a8ba93a940b398a0988093) = box27759_15_gram32_run0 :=
  box27759_15_gram32_run0_eq

def box27759_15_gram32 : Tree 12 := .close 7 0x53b9b5a8ba93a940b398a0988093
private theorem box27759_15_gram32_checked : box27759_15_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27759_15_gram32_run (by decide +kernel)

private def box27759_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram31_right.bind (run row27759Orientation.signs 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193))).map Grid.toRows)
private def box27759_15_gram33_run0 : Option (Grid 12) := box27759_15_gram33_run0Rows.map Grid.ofRows
private theorem box27759_15_gram33_run0_eq : (box27759_15_gram31_right.bind (run row27759Orientation.signs 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193)) = box27759_15_gram33_run0 := by decide +kernel

private theorem box27759_15_gram33_run : box27759_15_gram31_right.bind (run row27759Orientation.signs 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193) = box27759_15_gram33_run0 :=
  box27759_15_gram33_run0_eq

def box27759_15_gram33 : Tree 12 := .close 11 0x53b9b5a8ba53ba43b48153b9b5a8b398b19885938193
private theorem box27759_15_gram33_checked : box27759_15_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram33_run (by decide +kernel)

def box27759_15_gram31 : Tree 12 := .split 17 0xa043a051a193a941a984a154a453504384904395a485b5938593b193809343919541 8 9 (143719492372233) box27759_15_gram32 box27759_15_gram33
private theorem box27759_15_gram31_checked : box27759_15_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram31_run box27759_15_gram31_left_eq box27759_15_gram31_right_eq box27759_15_gram32_checked box27759_15_gram33_checked

def box27759_15_gram29 : Tree 12 := .split 4 0xb583a9b8b3988593 1 9 (180347421591555) box27759_15_gram30 box27759_15_gram31
private theorem box27759_15_gram29_checked : box27759_15_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27759_15_gram29_run box27759_15_gram29_left_eq box27759_15_gram29_right_eq box27759_15_gram30_checked box27759_15_gram31_checked

private def box27759_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_15_gram28_right.bind (run row27759Orientation.signs 1 0x9084))).map Grid.toRows)
private def box27759_15_gram34_run0 : Option (Grid 12) := box27759_15_gram34_run0Rows.map Grid.ofRows
private theorem box27759_15_gram34_run0_eq : (box27759_15_gram28_right.bind (run row27759Orientation.signs 1 0x9084)) = box27759_15_gram34_run0 := by decide +kernel

private theorem box27759_15_gram34_run : box27759_15_gram28_right.bind (run row27759Orientation.signs 1 0x9084) = box27759_15_gram34_run0 :=
  box27759_15_gram34_run0_eq

def box27759_15_gram34 : Tree 12 := .close 1 0x9084
private theorem box27759_15_gram34_checked : box27759_15_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27759_15_gram34_run (by decide +kernel)

def box27759_15_gram28 : Tree 12 := .split 0 0x0 8 9 (165712614131302) box27759_15_gram29 box27759_15_gram34
private theorem box27759_15_gram28_checked : box27759_15_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram28_run box27759_15_gram28_left_eq box27759_15_gram28_right_eq box27759_15_gram29_checked box27759_15_gram34_checked

def box27759_15_gram24 : Tree 12 := .split 3 0x97b891848490 1 9 (150995985533672) box27759_15_gram25 box27759_15_gram28
private theorem box27759_15_gram24_checked : box27759_15_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_15_gram24_run box27759_15_gram24_left_eq box27759_15_gram24_right_eq box27759_15_gram25_checked box27759_15_gram28_checked

def box27759_15_gram0 : Tree 12 := .split 2 0xba828271 8 9 (121726370613165) box27759_15_gram1 box27759_15_gram24
private theorem box27759_15_gram0_checked : box27759_15_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_15_start = true :=
  Tree.checkToFrom_split_eq box27759_15_gram0_run box27759_15_gram0_left_eq box27759_15_gram0_right_eq box27759_15_gram1_checked box27759_15_gram24_checked

def box27759_15 : CoherenceTree 12 := .box box27759_15_gram0

theorem box27759_15_checked : box27759_15.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27759_15_gram0)
    box27759_15_start_eq box27759_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
