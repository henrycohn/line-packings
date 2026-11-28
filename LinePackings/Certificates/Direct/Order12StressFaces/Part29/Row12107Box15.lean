module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12107_15_start : Option (Grid 12) := box12107_15_startRows.map Grid.ofRows
private theorem box12107_15_start_eq : (some (angleStart row12107Pattern row12107Cuts (209329421742506, 209698857649439))) = box12107_15_start := by decide +kernel

private def box12107_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_start.bind (run row12107Orientation.signs 15 0xb2962130321092b6b2962130321092b6b2962130321092b6b29682b5b083))).map Grid.toRows)
private def box12107_15_gram0_run0 : Option (Grid 12) := box12107_15_gram0_run0Rows.map Grid.ofRows
private theorem box12107_15_gram0_run0_eq : (box12107_15_start.bind (run row12107Orientation.signs 15 0xb2962130321092b6b2962130321092b6b2962130321092b6b29682b5b083)) = box12107_15_gram0_run0 := by decide +kernel

private theorem box12107_15_gram0_run : box12107_15_start.bind (run row12107Orientation.signs 15 0xb2962130321092b6b2962130321092b6b2962130321092b6b29682b5b083) = box12107_15_gram0_run0 :=
  box12107_15_gram0_run0_eq

private def box12107_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram0_run0 0 0 4 8 (121726370613165) false).map Grid.toRows)
private def box12107_15_gram0_left : Option (Grid 12) := box12107_15_gram0_leftRows.map Grid.ofRows
private theorem box12107_15_gram0_left_eq : splitChild? row12107Orientation.signs box12107_15_gram0_run0 0 0 4 8 (121726370613165) false = box12107_15_gram0_left := by decide +kernel

private def box12107_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram0_run0 0 0 4 8 (121726370613165) true).map Grid.toRows)
private def box12107_15_gram0_right : Option (Grid 12) := box12107_15_gram0_rightRows.map Grid.ofRows
private theorem box12107_15_gram0_right_eq : splitChild? row12107Orientation.signs box12107_15_gram0_run0 0 0 4 8 (121726370613165) true = box12107_15_gram0_right := by decide +kernel

private theorem box12107_15_gram1_run : box12107_15_gram0_left.bind (run row12107Orientation.signs 0 0x0) = box12107_15_gram0_left :=
  run_from_zero row12107Orientation.signs 0 box12107_15_gram0_left

private def box12107_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram0_left 0 0 4 11 (-131310585979411) false).map Grid.toRows)
private def box12107_15_gram1_left : Option (Grid 12) := box12107_15_gram1_leftRows.map Grid.ofRows
private theorem box12107_15_gram1_left_eq : splitChild? row12107Orientation.signs box12107_15_gram0_left 0 0 4 11 (-131310585979411) false = box12107_15_gram1_left := by decide +kernel

private def box12107_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram0_left 0 0 4 11 (-131310585979411) true).map Grid.toRows)
private def box12107_15_gram1_right : Option (Grid 12) := box12107_15_gram1_rightRows.map Grid.ofRows
private theorem box12107_15_gram1_right_eq : splitChild? row12107Orientation.signs box12107_15_gram0_left 0 0 4 11 (-131310585979411) true = box12107_15_gram1_right := by decide +kernel

private theorem box12107_15_gram2_run : box12107_15_gram1_left.bind (run row12107Orientation.signs 0 0x0) = box12107_15_gram1_left :=
  run_from_zero row12107Orientation.signs 0 box12107_15_gram1_left

private def box12107_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram1_left 0 0 4 8 (77740127095028) false).map Grid.toRows)
private def box12107_15_gram2_left : Option (Grid 12) := box12107_15_gram2_leftRows.map Grid.ofRows
private theorem box12107_15_gram2_left_eq : splitChild? row12107Orientation.signs box12107_15_gram1_left 0 0 4 8 (77740127095028) false = box12107_15_gram2_left := by decide +kernel

private def box12107_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram1_left 0 0 4 8 (77740127095028) true).map Grid.toRows)
private def box12107_15_gram2_right : Option (Grid 12) := box12107_15_gram2_rightRows.map Grid.ofRows
private theorem box12107_15_gram2_right_eq : splitChild? row12107Orientation.signs box12107_15_gram1_left 0 0 4 8 (77740127095028) true = box12107_15_gram2_right := by decide +kernel

private def box12107_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram2_left.bind (run row12107Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12107_15_gram3_run0 : Option (Grid 12) := box12107_15_gram3_run0Rows.map Grid.ofRows
private theorem box12107_15_gram3_run0_eq : (box12107_15_gram2_left.bind (run row12107Orientation.signs 1 0x9184)) = box12107_15_gram3_run0 := by decide +kernel

private theorem box12107_15_gram3_run : box12107_15_gram2_left.bind (run row12107Orientation.signs 1 0x9184) = box12107_15_gram3_run0 :=
  box12107_15_gram3_run0_eq

private def box12107_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram3_run0 0 0 4 11 (-170504721814425) false).map Grid.toRows)
private def box12107_15_gram3_left : Option (Grid 12) := box12107_15_gram3_leftRows.map Grid.ofRows
private theorem box12107_15_gram3_left_eq : splitChild? row12107Orientation.signs box12107_15_gram3_run0 0 0 4 11 (-170504721814425) false = box12107_15_gram3_left := by decide +kernel

private def box12107_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram3_run0 0 0 4 11 (-170504721814425) true).map Grid.toRows)
private def box12107_15_gram3_right : Option (Grid 12) := box12107_15_gram3_rightRows.map Grid.ofRows
private theorem box12107_15_gram3_right_eq : splitChild? row12107Orientation.signs box12107_15_gram3_run0 0 0 4 11 (-170504721814425) true = box12107_15_gram3_right := by decide +kernel

private def box12107_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram3_left.bind (run row12107Orientation.signs 32 0xa09660a4a974a074748360324081a041904180418731403184903260634043106398a1b7869470946094b1849084608490747183849143919381408180419031879481949174403174ba64b9a9b4))).map Grid.toRows)
private def box12107_15_gram4_run0 : Option (Grid 12) := box12107_15_gram4_run0Rows.map Grid.ofRows
private theorem box12107_15_gram4_run0_eq : (box12107_15_gram3_left.bind (run row12107Orientation.signs 32 0xa09660a4a974a074748360324081a041904180418731403184903260634043106398a1b7869470946094b1849084608490747183849143919381408180419031879481949174403174ba64b9a9b4)) = box12107_15_gram4_run0 := by decide +kernel

private def box12107_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram4_run0.bind (run row12107Orientation.signs 7 0xa09660a4a974a074748360324081))).map Grid.toRows)
private def box12107_15_gram4_run32 : Option (Grid 12) := box12107_15_gram4_run32Rows.map Grid.ofRows
private theorem box12107_15_gram4_run32_eq : (box12107_15_gram4_run0.bind (run row12107Orientation.signs 7 0xa09660a4a974a074748360324081)) = box12107_15_gram4_run32 := by decide +kernel

private theorem box12107_15_gram4_run : box12107_15_gram3_left.bind (run row12107Orientation.signs 39 0xa09660a4a974a074748360324081a041904180418731403184903260634043106398a1b7869470946094b1849084608490747183849143919381408180419031879481949174403174ba64b9a9b4) = box12107_15_gram4_run32 :=
  run_from_eq row12107Orientation.signs 32 7 0xa09660a4a974a074748360324081a041904180418731403184903260634043106398a1b7869470946094b1849084608490747183849143919381408180419031879481949174403174ba64b9a9b4 box12107_15_gram4_run0_eq (box12107_15_gram4_run32_eq)

def box12107_15_gram4 : Tree 12 := .close 39 0xa09660a4a974a074748360324081a041904180418731403184903260634043106398a1b7869470946094b1849084608490747183849143919381408180419031879481949174403174ba64b9a9b4
private theorem box12107_15_gram4_checked : box12107_15_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12107_15_gram4_run (by decide +kernel)

private def box12107_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba))).map Grid.toRows)
private def box12107_15_gram5_run0 : Option (Grid 12) := box12107_15_gram5_run0Rows.map Grid.ofRows
private theorem box12107_15_gram5_run0_eq : (box12107_15_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba)) = box12107_15_gram5_run0 := by decide +kernel

private theorem box12107_15_gram5_run : box12107_15_gram3_right.bind (run row12107Orientation.signs 3 0x8194917474ba) = box12107_15_gram5_run0 :=
  box12107_15_gram5_run0_eq

def box12107_15_gram5 : Tree 12 := .close 3 0x8194917474ba
private theorem box12107_15_gram5_checked : box12107_15_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram5_run (by decide +kernel)

def box12107_15_gram3 : Tree 12 := .split 1 0x9184 4 11 (-170504721814425) box12107_15_gram4 box12107_15_gram5
private theorem box12107_15_gram3_checked : box12107_15_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram3_run box12107_15_gram3_left_eq box12107_15_gram3_right_eq box12107_15_gram4_checked box12107_15_gram5_checked

private theorem box12107_15_gram6_run : box12107_15_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_15_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_15_gram2_right

private def box12107_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram2_right 0 0 4 11 (-170504721814425) false).map Grid.toRows)
private def box12107_15_gram6_left : Option (Grid 12) := box12107_15_gram6_leftRows.map Grid.ofRows
private theorem box12107_15_gram6_left_eq : splitChild? row12107Orientation.signs box12107_15_gram2_right 0 0 4 11 (-170504721814425) false = box12107_15_gram6_left := by decide +kernel

private def box12107_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram2_right 0 0 4 11 (-170504721814425) true).map Grid.toRows)
private def box12107_15_gram6_right : Option (Grid 12) := box12107_15_gram6_rightRows.map Grid.ofRows
private theorem box12107_15_gram6_right_eq : splitChild? row12107Orientation.signs box12107_15_gram2_right 0 0 4 11 (-170504721814425) true = box12107_15_gram6_right := by decide +kernel

private def box12107_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram6_left.bind (run row12107Orientation.signs 4 0x40316194917474ba))).map Grid.toRows)
private def box12107_15_gram7_run0 : Option (Grid 12) := box12107_15_gram7_run0Rows.map Grid.ofRows
private theorem box12107_15_gram7_run0_eq : (box12107_15_gram6_left.bind (run row12107Orientation.signs 4 0x40316194917474ba)) = box12107_15_gram7_run0 := by decide +kernel

private theorem box12107_15_gram7_run : box12107_15_gram6_left.bind (run row12107Orientation.signs 4 0x40316194917474ba) = box12107_15_gram7_run0 :=
  box12107_15_gram7_run0_eq

private def box12107_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram7_run0 0 0 4 8 (99733248854096) false).map Grid.toRows)
private def box12107_15_gram7_left : Option (Grid 12) := box12107_15_gram7_leftRows.map Grid.ofRows
private theorem box12107_15_gram7_left_eq : splitChild? row12107Orientation.signs box12107_15_gram7_run0 0 0 4 8 (99733248854096) false = box12107_15_gram7_left := by decide +kernel

private def box12107_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram7_run0 0 0 4 8 (99733248854096) true).map Grid.toRows)
private def box12107_15_gram7_right : Option (Grid 12) := box12107_15_gram7_rightRows.map Grid.ofRows
private theorem box12107_15_gram7_right_eq : splitChild? row12107Orientation.signs box12107_15_gram7_run0 0 0 4 8 (99733248854096) true = box12107_15_gram7_right := by decide +kernel

private def box12107_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram7_left.bind (run row12107Orientation.signs 10 0x9041723070844081804140818741519887948194))).map Grid.toRows)
private def box12107_15_gram8_run0 : Option (Grid 12) := box12107_15_gram8_run0Rows.map Grid.ofRows
private theorem box12107_15_gram8_run0_eq : (box12107_15_gram7_left.bind (run row12107Orientation.signs 10 0x9041723070844081804140818741519887948194)) = box12107_15_gram8_run0 := by decide +kernel

private theorem box12107_15_gram8_run : box12107_15_gram7_left.bind (run row12107Orientation.signs 10 0x9041723070844081804140818741519887948194) = box12107_15_gram8_run0 :=
  box12107_15_gram8_run0_eq

private def box12107_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram8_run0 0 0 4 11 (-190101789731932) false).map Grid.toRows)
private def box12107_15_gram8_left : Option (Grid 12) := box12107_15_gram8_leftRows.map Grid.ofRows
private theorem box12107_15_gram8_left_eq : splitChild? row12107Orientation.signs box12107_15_gram8_run0 0 0 4 11 (-190101789731932) false = box12107_15_gram8_left := by decide +kernel

private def box12107_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram8_run0 0 0 4 11 (-190101789731932) true).map Grid.toRows)
private def box12107_15_gram8_right : Option (Grid 12) := box12107_15_gram8_rightRows.map Grid.ofRows
private theorem box12107_15_gram8_right_eq : splitChild? row12107Orientation.signs box12107_15_gram8_run0 0 0 4 11 (-190101789731932) true = box12107_15_gram8_right := by decide +kernel

private def box12107_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram8_left.bind (run row12107Orientation.signs 32 0x3120219792b672b6b29676b192b1b26121306120321021a02130a09790a66084a0644081804132606340a0746310431061b9a1b76384b18490847084608443814081a0418041a1978794869481949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_15_gram9_run0 : Option (Grid 12) := box12107_15_gram9_run0Rows.map Grid.ofRows
private theorem box12107_15_gram9_run0_eq : (box12107_15_gram8_left.bind (run row12107Orientation.signs 32 0x3120219792b672b6b29676b192b1b26121306120321021a02130a09790a66084a0644081804132606340a0746310431061b9a1b76384b18490847084608443814081a0418041a1978794869481949174a96474ba64b9a9b4)) = box12107_15_gram9_run0 := by decide +kernel

private def box12107_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram9_run0.bind (run row12107Orientation.signs 12 0x3120219792b672b6b29676b192b1b26121306120321021a0))).map Grid.toRows)
private def box12107_15_gram9_run32 : Option (Grid 12) := box12107_15_gram9_run32Rows.map Grid.ofRows
private theorem box12107_15_gram9_run32_eq : (box12107_15_gram9_run0.bind (run row12107Orientation.signs 12 0x3120219792b672b6b29676b192b1b26121306120321021a0)) = box12107_15_gram9_run32 := by decide +kernel

private theorem box12107_15_gram9_run : box12107_15_gram8_left.bind (run row12107Orientation.signs 44 0x3120219792b672b6b29676b192b1b26121306120321021a02130a09790a66084a0644081804132606340a0746310431061b9a1b76384b18490847084608443814081a0418041a1978794869481949174a96474ba64b9a9b4) = box12107_15_gram9_run32 :=
  run_from_eq row12107Orientation.signs 32 12 0x3120219792b672b6b29676b192b1b26121306120321021a02130a09790a66084a0644081804132606340a0746310431061b9a1b76384b18490847084608443814081a0418041a1978794869481949174a96474ba64b9a9b4 box12107_15_gram9_run0_eq (box12107_15_gram9_run32_eq)

def box12107_15_gram9 : Tree 12 := .close 44 0x3120219792b672b6b29676b192b1b26121306120321021a02130a09790a66084a0644081804132606340a0746310431061b9a1b76384b18490847084608443814081a0418041a1978794869481949174a96474ba64b9a9b4
private theorem box12107_15_gram9_checked : box12107_15_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12107_15_gram9_run (by decide +kernel)

private def box12107_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram8_right.bind (run row12107Orientation.signs 25 0x7641612061b960a92197728597b476b4879476949084917475b182b18741a04174ba64b951b8a0b8a1b7a9b4b894b184b084))).map Grid.toRows)
private def box12107_15_gram10_run0 : Option (Grid 12) := box12107_15_gram10_run0Rows.map Grid.ofRows
private theorem box12107_15_gram10_run0_eq : (box12107_15_gram8_right.bind (run row12107Orientation.signs 25 0x7641612061b960a92197728597b476b4879476949084917475b182b18741a04174ba64b951b8a0b8a1b7a9b4b894b184b084)) = box12107_15_gram10_run0 := by decide +kernel

private theorem box12107_15_gram10_run : box12107_15_gram8_right.bind (run row12107Orientation.signs 25 0x7641612061b960a92197728597b476b4879476949084917475b182b18741a04174ba64b951b8a0b8a1b7a9b4b894b184b084) = box12107_15_gram10_run0 :=
  box12107_15_gram10_run0_eq

def box12107_15_gram10 : Tree 12 := .close 25 0x7641612061b960a92197728597b476b4879476949084917475b182b18741a04174ba64b951b8a0b8a1b7a9b4b894b184b084
private theorem box12107_15_gram10_checked : box12107_15_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram10_run (by decide +kernel)

def box12107_15_gram8 : Tree 12 := .split 10 0x9041723070844081804140818741519887948194 4 11 (-190101789731932) box12107_15_gram9 box12107_15_gram10
private theorem box12107_15_gram8_checked : box12107_15_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram8_run box12107_15_gram8_left_eq box12107_15_gram8_right_eq box12107_15_gram9_checked box12107_15_gram10_checked

private def box12107_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram7_right.bind (run row12107Orientation.signs 1 0x5194))).map Grid.toRows)
private def box12107_15_gram11_run0 : Option (Grid 12) := box12107_15_gram11_run0Rows.map Grid.ofRows
private theorem box12107_15_gram11_run0_eq : (box12107_15_gram7_right.bind (run row12107Orientation.signs 1 0x5194)) = box12107_15_gram11_run0 := by decide +kernel

private theorem box12107_15_gram11_run : box12107_15_gram7_right.bind (run row12107Orientation.signs 1 0x5194) = box12107_15_gram11_run0 :=
  box12107_15_gram11_run0_eq

private def box12107_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram11_run0 0 0 4 11 (-190101789731932) false).map Grid.toRows)
private def box12107_15_gram11_left : Option (Grid 12) := box12107_15_gram11_leftRows.map Grid.ofRows
private theorem box12107_15_gram11_left_eq : splitChild? row12107Orientation.signs box12107_15_gram11_run0 0 0 4 11 (-190101789731932) false = box12107_15_gram11_left := by decide +kernel

private def box12107_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram11_run0 0 0 4 11 (-190101789731932) true).map Grid.toRows)
private def box12107_15_gram11_right : Option (Grid 12) := box12107_15_gram11_rightRows.map Grid.ofRows
private theorem box12107_15_gram11_right_eq : splitChild? row12107Orientation.signs box12107_15_gram11_run0 0 0 4 11 (-190101789731932) true = box12107_15_gram11_right := by decide +kernel

private def box12107_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram11_left.bind (run row12107Orientation.signs 6 0x431040818194917474ba64b9))).map Grid.toRows)
private def box12107_15_gram12_run0 : Option (Grid 12) := box12107_15_gram12_run0Rows.map Grid.ofRows
private theorem box12107_15_gram12_run0_eq : (box12107_15_gram11_left.bind (run row12107Orientation.signs 6 0x431040818194917474ba64b9)) = box12107_15_gram12_run0 := by decide +kernel

private theorem box12107_15_gram12_run : box12107_15_gram11_left.bind (run row12107Orientation.signs 6 0x431040818194917474ba64b9) = box12107_15_gram12_run0 :=
  box12107_15_gram12_run0_eq

private def box12107_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram12_run0 0 0 4 8 (110729809733630) false).map Grid.toRows)
private def box12107_15_gram12_left : Option (Grid 12) := box12107_15_gram12_leftRows.map Grid.ofRows
private theorem box12107_15_gram12_left_eq : splitChild? row12107Orientation.signs box12107_15_gram12_run0 0 0 4 8 (110729809733630) false = box12107_15_gram12_left := by decide +kernel

private def box12107_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram12_run0 0 0 4 8 (110729809733630) true).map Grid.toRows)
private def box12107_15_gram12_right : Option (Grid 12) := box12107_15_gram12_rightRows.map Grid.ofRows
private theorem box12107_15_gram12_right_eq : splitChild? row12107Orientation.signs box12107_15_gram12_run0 0 0 4 8 (110729809733630) true = box12107_15_gram12_right := by decide +kernel

private def box12107_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram12_left.bind (run row12107Orientation.signs 21 0x6032326161522160613021306310326063206120631051b86384b18461846084408165b8b89486948194))).map Grid.toRows)
private def box12107_15_gram13_run0 : Option (Grid 12) := box12107_15_gram13_run0Rows.map Grid.ofRows
private theorem box12107_15_gram13_run0_eq : (box12107_15_gram12_left.bind (run row12107Orientation.signs 21 0x6032326161522160613021306310326063206120631051b86384b18461846084408165b8b89486948194)) = box12107_15_gram13_run0 := by decide +kernel

private theorem box12107_15_gram13_run : box12107_15_gram12_left.bind (run row12107Orientation.signs 21 0x6032326161522160613021306310326063206120631051b86384b18461846084408165b8b89486948194) = box12107_15_gram13_run0 :=
  box12107_15_gram13_run0_eq

def box12107_15_gram13 : Tree 12 := .close 21 0x6032326161522160613021306310326063206120631051b86384b18461846084408165b8b89486948194
private theorem box12107_15_gram13_checked : box12107_15_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box12107_15_gram13_run (by decide +kernel)

private def box12107_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram12_right.bind (run row12107Orientation.signs 10 0x6130213063103260613063106384618460848694))).map Grid.toRows)
private def box12107_15_gram14_run0 : Option (Grid 12) := box12107_15_gram14_run0Rows.map Grid.ofRows
private theorem box12107_15_gram14_run0_eq : (box12107_15_gram12_right.bind (run row12107Orientation.signs 10 0x6130213063103260613063106384618460848694)) = box12107_15_gram14_run0 := by decide +kernel

private theorem box12107_15_gram14_run : box12107_15_gram12_right.bind (run row12107Orientation.signs 10 0x6130213063103260613063106384618460848694) = box12107_15_gram14_run0 :=
  box12107_15_gram14_run0_eq

private def box12107_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram14_run0 0 0 4 11 (-199900323690686) false).map Grid.toRows)
private def box12107_15_gram14_left : Option (Grid 12) := box12107_15_gram14_leftRows.map Grid.ofRows
private theorem box12107_15_gram14_left_eq : splitChild? row12107Orientation.signs box12107_15_gram14_run0 0 0 4 11 (-199900323690686) false = box12107_15_gram14_left := by decide +kernel

private def box12107_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram14_run0 0 0 4 11 (-199900323690686) true).map Grid.toRows)
private def box12107_15_gram14_right : Option (Grid 12) := box12107_15_gram14_rightRows.map Grid.ofRows
private theorem box12107_15_gram14_right_eq : splitChild? row12107Orientation.signs box12107_15_gram14_run0 0 0 4 11 (-199900323690686) true = box12107_15_gram14_right := by decide +kernel

private def box12107_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram14_left.bind (run row12107Orientation.signs 7 0x612021b992b6b2868694b18464b9))).map Grid.toRows)
private def box12107_15_gram15_run0 : Option (Grid 12) := box12107_15_gram15_run0Rows.map Grid.ofRows
private theorem box12107_15_gram15_run0_eq : (box12107_15_gram14_left.bind (run row12107Orientation.signs 7 0x612021b992b6b2868694b18464b9)) = box12107_15_gram15_run0 := by decide +kernel

private theorem box12107_15_gram15_run : box12107_15_gram14_left.bind (run row12107Orientation.signs 7 0x612021b992b6b2868694b18464b9) = box12107_15_gram15_run0 :=
  box12107_15_gram15_run0_eq

def box12107_15_gram15 : Tree 12 := .close 7 0x612021b992b6b2868694b18464b9
private theorem box12107_15_gram15_checked : box12107_15_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box12107_15_gram15_run (by decide +kernel)

private def box12107_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram14_right.bind (run row12107Orientation.signs 19 0x621021b992b6b286b1a461a486946084a174917482b174ba64b9a197a9b497b4a6b4b894b184))).map Grid.toRows)
private def box12107_15_gram16_run0 : Option (Grid 12) := box12107_15_gram16_run0Rows.map Grid.ofRows
private theorem box12107_15_gram16_run0_eq : (box12107_15_gram14_right.bind (run row12107Orientation.signs 19 0x621021b992b6b286b1a461a486946084a174917482b174ba64b9a197a9b497b4a6b4b894b184)) = box12107_15_gram16_run0 := by decide +kernel

private theorem box12107_15_gram16_run : box12107_15_gram14_right.bind (run row12107Orientation.signs 19 0x621021b992b6b286b1a461a486946084a174917482b174ba64b9a197a9b497b4a6b4b894b184) = box12107_15_gram16_run0 :=
  box12107_15_gram16_run0_eq

def box12107_15_gram16 : Tree 12 := .close 19 0x621021b992b6b286b1a461a486946084a174917482b174ba64b9a197a9b497b4a6b4b894b184
private theorem box12107_15_gram16_checked : box12107_15_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram16_run (by decide +kernel)

def box12107_15_gram14 : Tree 12 := .split 10 0x6130213063103260613063106384618460848694 4 11 (-199900323690686) box12107_15_gram15 box12107_15_gram16
private theorem box12107_15_gram14_checked : box12107_15_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box12107_15_gram14_run box12107_15_gram14_left_eq box12107_15_gram14_right_eq box12107_15_gram15_checked box12107_15_gram16_checked

def box12107_15_gram12 : Tree 12 := .split 6 0x431040818194917474ba64b9 4 8 (110729809733630) box12107_15_gram13 box12107_15_gram14
private theorem box12107_15_gram12_checked : box12107_15_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram12_run box12107_15_gram12_left_eq box12107_15_gram12_right_eq box12107_15_gram13_checked box12107_15_gram14_checked

private def box12107_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram11_right.bind (run row12107Orientation.signs 32 0x9210219792b672b690a6b296a06492b1927190414031216072306130213063104310908460847064a041804140313260613063104310a0b861a47694a19481946384b184b084608491744381408197baa6b476b4869481949174a96474ba64b9a9b4b894))).map Grid.toRows)
private def box12107_15_gram17_run0 : Option (Grid 12) := box12107_15_gram17_run0Rows.map Grid.ofRows
private theorem box12107_15_gram17_run0_eq : (box12107_15_gram11_right.bind (run row12107Orientation.signs 32 0x9210219792b672b690a6b296a06492b1927190414031216072306130213063104310908460847064a041804140313260613063104310a0b861a47694a19481946384b184b084608491744381408197baa6b476b4869481949174a96474ba64b9a9b4b894)) = box12107_15_gram17_run0 := by decide +kernel

private def box12107_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram17_run0.bind (run row12107Orientation.signs 18 0x9210219792b672b690a6b296a06492b19271904140312160723061302130631043109084))).map Grid.toRows)
private def box12107_15_gram17_run32 : Option (Grid 12) := box12107_15_gram17_run32Rows.map Grid.ofRows
private theorem box12107_15_gram17_run32_eq : (box12107_15_gram17_run0.bind (run row12107Orientation.signs 18 0x9210219792b672b690a6b296a06492b19271904140312160723061302130631043109084)) = box12107_15_gram17_run32 := by decide +kernel

private theorem box12107_15_gram17_run : box12107_15_gram11_right.bind (run row12107Orientation.signs 50 0x9210219792b672b690a6b296a06492b1927190414031216072306130213063104310908460847064a041804140313260613063104310a0b861a47694a19481946384b184b084608491744381408197baa6b476b4869481949174a96474ba64b9a9b4b894) = box12107_15_gram17_run32 :=
  run_from_eq row12107Orientation.signs 32 18 0x9210219792b672b690a6b296a06492b1927190414031216072306130213063104310908460847064a041804140313260613063104310a0b861a47694a19481946384b184b084608491744381408197baa6b476b4869481949174a96474ba64b9a9b4b894 box12107_15_gram17_run0_eq (box12107_15_gram17_run32_eq)

def box12107_15_gram17 : Tree 12 := .close 50 0x9210219792b672b690a6b296a06492b1927190414031216072306130213063104310908460847064a041804140313260613063104310a0b861a47694a19481946384b184b084608491744381408197baa6b476b4869481949174a96474ba64b9a9b4b894
private theorem box12107_15_gram17_checked : box12107_15_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram17_run (by decide +kernel)

def box12107_15_gram11 : Tree 12 := .split 1 0x5194 4 11 (-190101789731932) box12107_15_gram12 box12107_15_gram17
private theorem box12107_15_gram11_checked : box12107_15_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12107_15_gram11_run box12107_15_gram11_left_eq box12107_15_gram11_right_eq box12107_15_gram12_checked box12107_15_gram17_checked

def box12107_15_gram7 : Tree 12 := .split 4 0x40316194917474ba 4 8 (99733248854096) box12107_15_gram8 box12107_15_gram11
private theorem box12107_15_gram7_checked : box12107_15_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram7_run box12107_15_gram7_left_eq box12107_15_gram7_right_eq box12107_15_gram8_checked box12107_15_gram11_checked

private def box12107_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram6_right.bind (run row12107Orientation.signs 30 0x6120219792b6b2307230b3a7b0847064a391804140314310a1b7b184b1746174607443917081408172a676b47694819461949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_15_gram18_run0 : Option (Grid 12) := box12107_15_gram18_run0Rows.map Grid.ofRows
private theorem box12107_15_gram18_run0_eq : (box12107_15_gram6_right.bind (run row12107Orientation.signs 30 0x6120219792b6b2307230b3a7b0847064a391804140314310a1b7b184b1746174607443917081408172a676b47694819461949174a96474ba64b9a9b4)) = box12107_15_gram18_run0 := by decide +kernel

private theorem box12107_15_gram18_run : box12107_15_gram6_right.bind (run row12107Orientation.signs 30 0x6120219792b6b2307230b3a7b0847064a391804140314310a1b7b184b1746174607443917081408172a676b47694819461949174a96474ba64b9a9b4) = box12107_15_gram18_run0 :=
  box12107_15_gram18_run0_eq

def box12107_15_gram18 : Tree 12 := .close 30 0x6120219792b6b2307230b3a7b0847064a391804140314310a1b7b184b1746174607443917081408172a676b47694819461949174a96474ba64b9a9b4
private theorem box12107_15_gram18_checked : box12107_15_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram18_run (by decide +kernel)

def box12107_15_gram6 : Tree 12 := .split 0 0x0 4 11 (-170504721814425) box12107_15_gram7 box12107_15_gram18
private theorem box12107_15_gram6_checked : box12107_15_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_15_gram6_run box12107_15_gram6_left_eq box12107_15_gram6_right_eq box12107_15_gram7_checked box12107_15_gram18_checked

def box12107_15_gram2 : Tree 12 := .split 0 0x0 4 8 (77740127095028) box12107_15_gram3 box12107_15_gram6
private theorem box12107_15_gram2_checked : box12107_15_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram2_run box12107_15_gram2_left_eq box12107_15_gram2_right_eq box12107_15_gram3_checked box12107_15_gram6_checked

private def box12107_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram1_right.bind (run row12107Orientation.signs 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba))).map Grid.toRows)
private def box12107_15_gram19_run0 : Option (Grid 12) := box12107_15_gram19_run0Rows.map Grid.ofRows
private theorem box12107_15_gram19_run0_eq : (box12107_15_gram1_right.bind (run row12107Orientation.signs 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba)) = box12107_15_gram19_run0 := by decide +kernel

private theorem box12107_15_gram19_run : box12107_15_gram1_right.bind (run row12107Orientation.signs 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba) = box12107_15_gram19_run0 :=
  box12107_15_gram19_run0_eq

def box12107_15_gram19 : Tree 12 := .close 17 0x3120219772b6b2969276927172307064408172a676b48194917474ba64b9b49554ba
private theorem box12107_15_gram19_checked : box12107_15_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram19_run (by decide +kernel)

def box12107_15_gram1 : Tree 12 := .split 0 0x0 4 11 (-131310585979411) box12107_15_gram2 box12107_15_gram19
private theorem box12107_15_gram1_checked : box12107_15_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram1_run box12107_15_gram1_left_eq box12107_15_gram1_right_eq box12107_15_gram2_checked box12107_15_gram19_checked

private def box12107_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12107_15_gram20_run0 : Option (Grid 12) := box12107_15_gram20_run0Rows.map Grid.ofRows
private theorem box12107_15_gram20_run0_eq : (box12107_15_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8)) = box12107_15_gram20_run0 := by decide +kernel

private theorem box12107_15_gram20_run : box12107_15_gram0_right.bind (run row12107Orientation.signs 1 0xb4a8) = box12107_15_gram20_run0 :=
  box12107_15_gram20_run0_eq

private def box12107_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram20_run0 0 0 4 11 (-157563072026653) false).map Grid.toRows)
private def box12107_15_gram20_left : Option (Grid 12) := box12107_15_gram20_leftRows.map Grid.ofRows
private theorem box12107_15_gram20_left_eq : splitChild? row12107Orientation.signs box12107_15_gram20_run0 0 0 4 11 (-157563072026653) false = box12107_15_gram20_left := by decide +kernel

private def box12107_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram20_run0 0 0 4 11 (-157563072026653) true).map Grid.toRows)
private def box12107_15_gram20_right : Option (Grid 12) := box12107_15_gram20_rightRows.map Grid.ofRows
private theorem box12107_15_gram20_right_eq : splitChild? row12107Orientation.signs box12107_15_gram20_run0 0 0 4 11 (-157563072026653) true = box12107_15_gram20_right := by decide +kernel

private theorem box12107_15_gram21_run : box12107_15_gram20_left.bind (run row12107Orientation.signs 0 0x0) = box12107_15_gram20_left :=
  run_from_zero row12107Orientation.signs 0 box12107_15_gram20_left

private def box12107_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram20_left 0 0 4 8 (165712614131302) false).map Grid.toRows)
private def box12107_15_gram21_left : Option (Grid 12) := box12107_15_gram21_leftRows.map Grid.ofRows
private theorem box12107_15_gram21_left_eq : splitChild? row12107Orientation.signs box12107_15_gram20_left 0 0 4 8 (165712614131302) false = box12107_15_gram21_left := by decide +kernel

private def box12107_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram20_left 0 0 4 8 (165712614131302) true).map Grid.toRows)
private def box12107_15_gram21_right : Option (Grid 12) := box12107_15_gram21_rightRows.map Grid.ofRows
private theorem box12107_15_gram21_right_eq : splitChild? row12107Orientation.signs box12107_15_gram20_left 0 0 4 8 (165712614131302) true = box12107_15_gram21_right := by decide +kernel

private theorem box12107_15_gram22_run : box12107_15_gram21_left.bind (run row12107Orientation.signs 0 0x0) = box12107_15_gram21_left :=
  run_from_zero row12107Orientation.signs 0 box12107_15_gram21_left

private def box12107_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram21_left 0 0 4 11 (-183630964838046) false).map Grid.toRows)
private def box12107_15_gram22_left : Option (Grid 12) := box12107_15_gram22_leftRows.map Grid.ofRows
private theorem box12107_15_gram22_left_eq : splitChild? row12107Orientation.signs box12107_15_gram21_left 0 0 4 11 (-183630964838046) false = box12107_15_gram22_left := by decide +kernel

private def box12107_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram21_left 0 0 4 11 (-183630964838046) true).map Grid.toRows)
private def box12107_15_gram22_right : Option (Grid 12) := box12107_15_gram22_rightRows.map Grid.ofRows
private theorem box12107_15_gram22_right_eq : splitChild? row12107Orientation.signs box12107_15_gram21_left 0 0 4 11 (-183630964838046) true = box12107_15_gram22_right := by decide +kernel

private def box12107_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram22_left.bind (run row12107Orientation.signs 6 0x9174437174ba64b963b776b4))).map Grid.toRows)
private def box12107_15_gram23_run0 : Option (Grid 12) := box12107_15_gram23_run0Rows.map Grid.ofRows
private theorem box12107_15_gram23_run0_eq : (box12107_15_gram22_left.bind (run row12107Orientation.signs 6 0x9174437174ba64b963b776b4)) = box12107_15_gram23_run0 := by decide +kernel

private theorem box12107_15_gram23_run : box12107_15_gram22_left.bind (run row12107Orientation.signs 6 0x9174437174ba64b963b776b4) = box12107_15_gram23_run0 :=
  box12107_15_gram23_run0_eq

private def box12107_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram23_run0 0 0 4 8 (143719492372233) false).map Grid.toRows)
private def box12107_15_gram23_left : Option (Grid 12) := box12107_15_gram23_leftRows.map Grid.ofRows
private theorem box12107_15_gram23_left_eq : splitChild? row12107Orientation.signs box12107_15_gram23_run0 0 0 4 8 (143719492372233) false = box12107_15_gram23_left := by decide +kernel

private def box12107_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram23_run0 0 0 4 8 (143719492372233) true).map Grid.toRows)
private def box12107_15_gram23_right : Option (Grid 12) := box12107_15_gram23_rightRows.map Grid.ofRows
private theorem box12107_15_gram23_right_eq : splitChild? row12107Orientation.signs box12107_15_gram23_run0 0 0 4 8 (143719492372233) true = box12107_15_gram23_right := by decide +kernel

private def box12107_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram23_left.bind (run row12107Orientation.signs 4 0x6120608486944031))).map Grid.toRows)
private def box12107_15_gram24_run0 : Option (Grid 12) := box12107_15_gram24_run0Rows.map Grid.ofRows
private theorem box12107_15_gram24_run0_eq : (box12107_15_gram23_left.bind (run row12107Orientation.signs 4 0x6120608486944031)) = box12107_15_gram24_run0 := by decide +kernel

private theorem box12107_15_gram24_run : box12107_15_gram23_left.bind (run row12107Orientation.signs 4 0x6120608486944031) = box12107_15_gram24_run0 :=
  box12107_15_gram24_run0_eq

private def box12107_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram24_run0 0 0 4 11 (-196664911243743) false).map Grid.toRows)
private def box12107_15_gram24_left : Option (Grid 12) := box12107_15_gram24_leftRows.map Grid.ofRows
private theorem box12107_15_gram24_left_eq : splitChild? row12107Orientation.signs box12107_15_gram24_run0 0 0 4 11 (-196664911243743) false = box12107_15_gram24_left := by decide +kernel

private def box12107_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram24_run0 0 0 4 11 (-196664911243743) true).map Grid.toRows)
private def box12107_15_gram24_right : Option (Grid 12) := box12107_15_gram24_rightRows.map Grid.ofRows
private theorem box12107_15_gram24_right_eq : splitChild? row12107Orientation.signs box12107_15_gram24_run0 0 0 4 11 (-196664911243743) true = box12107_15_gram24_right := by decide +kernel

private def box12107_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram24_left.bind (run row12107Orientation.signs 14 0x612021b992b6b2868296b1a461a48694a17474ba64b9a197a9b4b894))).map Grid.toRows)
private def box12107_15_gram25_run0 : Option (Grid 12) := box12107_15_gram25_run0Rows.map Grid.ofRows
private theorem box12107_15_gram25_run0_eq : (box12107_15_gram24_left.bind (run row12107Orientation.signs 14 0x612021b992b6b2868296b1a461a48694a17474ba64b9a197a9b4b894)) = box12107_15_gram25_run0 := by decide +kernel

private theorem box12107_15_gram25_run : box12107_15_gram24_left.bind (run row12107Orientation.signs 14 0x612021b992b6b2868296b1a461a48694a17474ba64b9a197a9b4b894) = box12107_15_gram25_run0 :=
  box12107_15_gram25_run0_eq

def box12107_15_gram25 : Tree 12 := .close 14 0x612021b992b6b2868296b1a461a48694a17474ba64b9a197a9b4b894
private theorem box12107_15_gram25_checked : box12107_15_gram25.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box12107_15_gram25_run (by decide +kernel)

private def box12107_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram24_right.bind (run row12107Orientation.signs 25 0x612021b9b286b1a486a3a3616130631061a463846084a86443914081a6b986948194a1749174a96474ba64b9a197a9b497b4))).map Grid.toRows)
private def box12107_15_gram26_run0 : Option (Grid 12) := box12107_15_gram26_run0Rows.map Grid.ofRows
private theorem box12107_15_gram26_run0_eq : (box12107_15_gram24_right.bind (run row12107Orientation.signs 25 0x612021b9b286b1a486a3a3616130631061a463846084a86443914081a6b986948194a1749174a96474ba64b9a197a9b497b4)) = box12107_15_gram26_run0 := by decide +kernel

private theorem box12107_15_gram26_run : box12107_15_gram24_right.bind (run row12107Orientation.signs 25 0x612021b9b286b1a486a3a3616130631061a463846084a86443914081a6b986948194a1749174a96474ba64b9a197a9b497b4) = box12107_15_gram26_run0 :=
  box12107_15_gram26_run0_eq

def box12107_15_gram26 : Tree 12 := .close 25 0x612021b9b286b1a486a3a3616130631061a463846084a86443914081a6b986948194a1749174a96474ba64b9a197a9b497b4
private theorem box12107_15_gram26_checked : box12107_15_gram26.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram26_run (by decide +kernel)

def box12107_15_gram24 : Tree 12 := .split 4 0x6120608486944031 4 11 (-196664911243743) box12107_15_gram25 box12107_15_gram26
private theorem box12107_15_gram24_checked : box12107_15_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram24_run box12107_15_gram24_left_eq box12107_15_gram24_right_eq box12107_15_gram25_checked box12107_15_gram26_checked

private def box12107_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram23_right.bind (run row12107Orientation.signs 10 0x72a5612075a86084a8648694403186b4b8948794))).map Grid.toRows)
private def box12107_15_gram27_run0 : Option (Grid 12) := box12107_15_gram27_run0Rows.map Grid.ofRows
private theorem box12107_15_gram27_run0_eq : (box12107_15_gram23_right.bind (run row12107Orientation.signs 10 0x72a5612075a86084a8648694403186b4b8948794)) = box12107_15_gram27_run0 := by decide +kernel

private theorem box12107_15_gram27_run : box12107_15_gram23_right.bind (run row12107Orientation.signs 10 0x72a5612075a86084a8648694403186b4b8948794) = box12107_15_gram27_run0 :=
  box12107_15_gram27_run0_eq

private def box12107_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram27_run0 0 0 4 11 (-196664911243743) false).map Grid.toRows)
private def box12107_15_gram27_left : Option (Grid 12) := box12107_15_gram27_leftRows.map Grid.ofRows
private theorem box12107_15_gram27_left_eq : splitChild? row12107Orientation.signs box12107_15_gram27_run0 0 0 4 11 (-196664911243743) false = box12107_15_gram27_left := by decide +kernel

private def box12107_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_15_gram27_run0 0 0 4 11 (-196664911243743) true).map Grid.toRows)
private def box12107_15_gram27_right : Option (Grid 12) := box12107_15_gram27_rightRows.map Grid.ofRows
private theorem box12107_15_gram27_right_eq : splitChild? row12107Orientation.signs box12107_15_gram27_run0 0 0 4 11 (-196664911243743) true = box12107_15_gram27_right := by decide +kernel

private def box12107_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram27_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_15_gram28_run0 : Option (Grid 12) := box12107_15_gram28_run0Rows.map Grid.ofRows
private theorem box12107_15_gram28_run0_eq : (box12107_15_gram27_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4)) = box12107_15_gram28_run0 := by decide +kernel

private theorem box12107_15_gram28_run : box12107_15_gram27_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4) = box12107_15_gram28_run0 :=
  box12107_15_gram28_run0_eq

def box12107_15_gram28 : Tree 12 := .close 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4
private theorem box12107_15_gram28_checked : box12107_15_gram28.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12107_15_gram28_run (by decide +kernel)

private def box12107_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram27_right.bind (run row12107Orientation.signs 15 0x6120219772b697b461a476946084a174917474ba64b9a197a9b497b4a6b4))).map Grid.toRows)
private def box12107_15_gram29_run0 : Option (Grid 12) := box12107_15_gram29_run0Rows.map Grid.ofRows
private theorem box12107_15_gram29_run0_eq : (box12107_15_gram27_right.bind (run row12107Orientation.signs 15 0x6120219772b697b461a476946084a174917474ba64b9a197a9b497b4a6b4)) = box12107_15_gram29_run0 := by decide +kernel

private theorem box12107_15_gram29_run : box12107_15_gram27_right.bind (run row12107Orientation.signs 15 0x6120219772b697b461a476946084a174917474ba64b9a197a9b497b4a6b4) = box12107_15_gram29_run0 :=
  box12107_15_gram29_run0_eq

def box12107_15_gram29 : Tree 12 := .close 15 0x6120219772b697b461a476946084a174917474ba64b9a197a9b497b4a6b4
private theorem box12107_15_gram29_checked : box12107_15_gram29.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram29_run (by decide +kernel)

def box12107_15_gram27 : Tree 12 := .split 10 0x72a5612075a86084a8648694403186b4b8948794 4 11 (-196664911243743) box12107_15_gram28 box12107_15_gram29
private theorem box12107_15_gram27_checked : box12107_15_gram27.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box12107_15_gram27_run box12107_15_gram27_left_eq box12107_15_gram27_right_eq box12107_15_gram28_checked box12107_15_gram29_checked

def box12107_15_gram23 : Tree 12 := .split 6 0x9174437174ba64b963b776b4 4 8 (143719492372233) box12107_15_gram24 box12107_15_gram27
private theorem box12107_15_gram23_checked : box12107_15_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram23_run box12107_15_gram23_left_eq box12107_15_gram23_right_eq box12107_15_gram24_checked box12107_15_gram27_checked

private def box12107_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram22_right.bind (run row12107Orientation.signs 24 0x7641612021a0a06440314310a0746074706440314310403161744391a08576b4a19461949174a86474ba43ba64b9a9b4))).map Grid.toRows)
private def box12107_15_gram30_run0 : Option (Grid 12) := box12107_15_gram30_run0Rows.map Grid.ofRows
private theorem box12107_15_gram30_run0_eq : (box12107_15_gram22_right.bind (run row12107Orientation.signs 24 0x7641612021a0a06440314310a0746074706440314310403161744391a08576b4a19461949174a86474ba43ba64b9a9b4)) = box12107_15_gram30_run0 := by decide +kernel

private theorem box12107_15_gram30_run : box12107_15_gram22_right.bind (run row12107Orientation.signs 24 0x7641612021a0a06440314310a0746074706440314310403161744391a08576b4a19461949174a86474ba43ba64b9a9b4) = box12107_15_gram30_run0 :=
  box12107_15_gram30_run0_eq

def box12107_15_gram30 : Tree 12 := .close 24 0x7641612021a0a06440314310a0746074706440314310403161744391a08576b4a19461949174a86474ba43ba64b9a9b4
private theorem box12107_15_gram30_checked : box12107_15_gram30.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram30_run (by decide +kernel)

def box12107_15_gram22 : Tree 12 := .split 0 0x0 4 11 (-183630964838046) box12107_15_gram23 box12107_15_gram30
private theorem box12107_15_gram22_checked : box12107_15_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram22_run box12107_15_gram22_left_eq box12107_15_gram22_right_eq box12107_15_gram23_checked box12107_15_gram30_checked

private def box12107_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram21_right.bind (run row12107Orientation.signs 1 0x8054))).map Grid.toRows)
private def box12107_15_gram31_run0 : Option (Grid 12) := box12107_15_gram31_run0Rows.map Grid.ofRows
private theorem box12107_15_gram31_run0_eq : (box12107_15_gram21_right.bind (run row12107Orientation.signs 1 0x8054)) = box12107_15_gram31_run0 := by decide +kernel

private theorem box12107_15_gram31_run : box12107_15_gram21_right.bind (run row12107Orientation.signs 1 0x8054) = box12107_15_gram31_run0 :=
  box12107_15_gram31_run0_eq

def box12107_15_gram31 : Tree 12 := .close 1 0x8054
private theorem box12107_15_gram31_checked : box12107_15_gram31.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram31_run (by decide +kernel)

def box12107_15_gram21 : Tree 12 := .split 0 0x0 4 8 (165712614131302) box12107_15_gram22 box12107_15_gram31
private theorem box12107_15_gram21_checked : box12107_15_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box12107_15_gram21_run box12107_15_gram21_left_eq box12107_15_gram21_right_eq box12107_15_gram22_checked box12107_15_gram31_checked

private def box12107_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_15_gram20_right.bind (run row12107Orientation.signs 20 0x6120219792b6b29661746074927172307064403143104031439172a676b476946194917474ba64b9))).map Grid.toRows)
private def box12107_15_gram32_run0 : Option (Grid 12) := box12107_15_gram32_run0Rows.map Grid.ofRows
private theorem box12107_15_gram32_run0_eq : (box12107_15_gram20_right.bind (run row12107Orientation.signs 20 0x6120219792b6b29661746074927172307064403143104031439172a676b476946194917474ba64b9)) = box12107_15_gram32_run0 := by decide +kernel

private theorem box12107_15_gram32_run : box12107_15_gram20_right.bind (run row12107Orientation.signs 20 0x6120219792b6b29661746074927172307064403143104031439172a676b476946194917474ba64b9) = box12107_15_gram32_run0 :=
  box12107_15_gram32_run0_eq

def box12107_15_gram32 : Tree 12 := .close 20 0x6120219792b6b29661746074927172307064403143104031439172a676b476946194917474ba64b9
private theorem box12107_15_gram32_checked : box12107_15_gram32.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box12107_15_gram32_run (by decide +kernel)

def box12107_15_gram20 : Tree 12 := .split 1 0xb4a8 4 11 (-157563072026653) box12107_15_gram21 box12107_15_gram32
private theorem box12107_15_gram20_checked : box12107_15_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_15_gram20_run box12107_15_gram20_left_eq box12107_15_gram20_right_eq box12107_15_gram21_checked box12107_15_gram32_checked

def box12107_15_gram0 : Tree 12 := .split 15 0xb2962130321092b6b2962130321092b6b2962130321092b6b29682b5b083 4 8 (121726370613165) box12107_15_gram1 box12107_15_gram20
private theorem box12107_15_gram0_checked : box12107_15_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_15_start = true :=
  Tree.checkToFrom_split_eq box12107_15_gram0_run box12107_15_gram0_left_eq box12107_15_gram0_right_eq box12107_15_gram1_checked box12107_15_gram20_checked

def box12107_15 : CoherenceTree 12 := .box box12107_15_gram0

theorem box12107_15_checked : box12107_15.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12107_15_gram0)
    box12107_15_start_eq box12107_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
