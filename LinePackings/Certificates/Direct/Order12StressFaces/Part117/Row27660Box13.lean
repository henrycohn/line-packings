module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27660_13_start : Option (Grid 12) := box27660_13_startRows.map Grid.ofRows
private theorem box27660_13_start_eq : (some (angleStart row27660Pattern row27660Cuts (208590549928640, 208959985835573))) = box27660_13_start := by decide +kernel

private def box27660_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_start.bind (run row27660Orientation.signs 8 0x5021b398b5a2a1526152a05243818531))).map Grid.toRows)
private def box27660_13_gram0_run0 : Option (Grid 12) := box27660_13_gram0_run0Rows.map Grid.ofRows
private theorem box27660_13_gram0_run0_eq : (box27660_13_start.bind (run row27660Orientation.signs 8 0x5021b398b5a2a1526152a05243818531)) = box27660_13_gram0_run0 := by decide +kernel

private theorem box27660_13_gram0_run : box27660_13_start.bind (run row27660Orientation.signs 8 0x5021b398b5a2a1526152a05243818531) = box27660_13_gram0_run0 :=
  box27660_13_gram0_run0_eq

private def box27660_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram0_run0 0 0 1 7 (-118321138968951) false).map Grid.toRows)
private def box27660_13_gram0_left : Option (Grid 12) := box27660_13_gram0_leftRows.map Grid.ofRows
private theorem box27660_13_gram0_left_eq : splitChild? row27660Orientation.signs box27660_13_gram0_run0 0 0 1 7 (-118321138968951) false = box27660_13_gram0_left := by decide +kernel

private def box27660_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram0_run0 0 0 1 7 (-118321138968951) true).map Grid.toRows)
private def box27660_13_gram0_right : Option (Grid 12) := box27660_13_gram0_rightRows.map Grid.ofRows
private theorem box27660_13_gram0_right_eq : splitChild? row27660Orientation.signs box27660_13_gram0_run0 0 0 1 7 (-118321138968951) true = box27660_13_gram0_right := by decide +kernel

private def box27660_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_13_gram1_run0 : Option (Grid 12) := box27660_13_gram1_run0Rows.map Grid.ofRows
private theorem box27660_13_gram1_run0_eq : (box27660_13_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_13_gram1_run0 := by decide +kernel

private theorem box27660_13_gram1_run : box27660_13_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_13_gram1_run0 :=
  box27660_13_gram1_run0_eq

private def box27660_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram1_run0 0 0 3 4 (132560542895746) false).map Grid.toRows)
private def box27660_13_gram1_left : Option (Grid 12) := box27660_13_gram1_leftRows.map Grid.ofRows
private theorem box27660_13_gram1_left_eq : splitChild? row27660Orientation.signs box27660_13_gram1_run0 0 0 3 4 (132560542895746) false = box27660_13_gram1_left := by decide +kernel

private def box27660_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram1_run0 0 0 3 4 (132560542895746) true).map Grid.toRows)
private def box27660_13_gram1_right : Option (Grid 12) := box27660_13_gram1_rightRows.map Grid.ofRows
private theorem box27660_13_gram1_right_eq : splitChild? row27660Orientation.signs box27660_13_gram1_run0 0 0 3 4 (132560542895746) true = box27660_13_gram1_right := by decide +kernel

private def box27660_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram1_left.bind (run row27660Orientation.signs 14 0x502121808230321082b7874184905043408171948193914380432150))).map Grid.toRows)
private def box27660_13_gram2_run0 : Option (Grid 12) := box27660_13_gram2_run0Rows.map Grid.ofRows
private theorem box27660_13_gram2_run0_eq : (box27660_13_gram1_left.bind (run row27660Orientation.signs 14 0x502121808230321082b7874184905043408171948193914380432150)) = box27660_13_gram2_run0 := by decide +kernel

private theorem box27660_13_gram2_run : box27660_13_gram1_left.bind (run row27660Orientation.signs 14 0x502121808230321082b7874184905043408171948193914380432150) = box27660_13_gram2_run0 :=
  box27660_13_gram2_run0_eq

private def box27660_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram2_run0 0 0 1 7 (-157981231818033) false).map Grid.toRows)
private def box27660_13_gram2_left : Option (Grid 12) := box27660_13_gram2_leftRows.map Grid.ofRows
private theorem box27660_13_gram2_left_eq : splitChild? row27660Orientation.signs box27660_13_gram2_run0 0 0 1 7 (-157981231818033) false = box27660_13_gram2_left := by decide +kernel

private def box27660_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram2_run0 0 0 1 7 (-157981231818033) true).map Grid.toRows)
private def box27660_13_gram2_right : Option (Grid 12) := box27660_13_gram2_rightRows.map Grid.ofRows
private theorem box27660_13_gram2_right_eq : splitChild? row27660Orientation.signs box27660_13_gram2_run0 0 0 1 7 (-157981231818033) true = box27660_13_gram2_right := by decide +kernel

private def box27660_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430))).map Grid.toRows)
private def box27660_13_gram3_run0 : Option (Grid 12) := box27660_13_gram3_run0Rows.map Grid.ofRows
private theorem box27660_13_gram3_run0_eq : (box27660_13_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430)) = box27660_13_gram3_run0 := by decide +kernel

private theorem box27660_13_gram3_run : box27660_13_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430) = box27660_13_gram3_run0 :=
  box27660_13_gram3_run0_eq

def box27660_13_gram3 : Tree 12 := .close 4 0x5174715454715430
private theorem box27660_13_gram3_checked : box27660_13_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram3_run (by decide +kernel)

private def box27660_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram2_right.bind (run row27660Orientation.signs 32 0xb398b984504350218490218043508230321081939143804350434031502121804350823032108043504350212180435082303210819391438043502121804350823032105043547182718741218082303210))).map Grid.toRows)
private def box27660_13_gram4_run0 : Option (Grid 12) := box27660_13_gram4_run0Rows.map Grid.ofRows
private theorem box27660_13_gram4_run0_eq : (box27660_13_gram2_right.bind (run row27660Orientation.signs 32 0xb398b984504350218490218043508230321081939143804350434031502121804350823032108043504350212180435082303210819391438043502121804350823032105043547182718741218082303210)) = box27660_13_gram4_run0 := by decide +kernel

private def box27660_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram4_run0.bind (run row27660Orientation.signs 9 0xb398b9845043502184902180435082303210))).map Grid.toRows)
private def box27660_13_gram4_run32 : Option (Grid 12) := box27660_13_gram4_run32Rows.map Grid.ofRows
private theorem box27660_13_gram4_run32_eq : (box27660_13_gram4_run0.bind (run row27660Orientation.signs 9 0xb398b9845043502184902180435082303210)) = box27660_13_gram4_run32 := by decide +kernel

private theorem box27660_13_gram4_run : box27660_13_gram2_right.bind (run row27660Orientation.signs 41 0xb398b984504350218490218043508230321081939143804350434031502121804350823032108043504350212180435082303210819391438043502121804350823032105043547182718741218082303210) = box27660_13_gram4_run32 :=
  run_from_eq row27660Orientation.signs 32 9 0xb398b984504350218490218043508230321081939143804350434031502121804350823032108043504350212180435082303210819391438043502121804350823032105043547182718741218082303210 box27660_13_gram4_run0_eq (box27660_13_gram4_run32_eq)

private def box27660_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram4_run32 0 0 3 4 (107395097552243) false).map Grid.toRows)
private def box27660_13_gram4_left : Option (Grid 12) := box27660_13_gram4_leftRows.map Grid.ofRows
private theorem box27660_13_gram4_left_eq : splitChild? row27660Orientation.signs box27660_13_gram4_run32 0 0 3 4 (107395097552243) false = box27660_13_gram4_left := by decide +kernel

private def box27660_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram4_run32 0 0 3 4 (107395097552243) true).map Grid.toRows)
private def box27660_13_gram4_right : Option (Grid 12) := box27660_13_gram4_rightRows.map Grid.ofRows
private theorem box27660_13_gram4_right_eq : splitChild? row27660Orientation.signs box27660_13_gram4_run32 0 0 3 4 (107395097552243) true = box27660_13_gram4_right := by decide +kernel

private def box27660_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram4_left.bind (run row27660Orientation.signs 2 0x75415430))).map Grid.toRows)
private def box27660_13_gram5_run0 : Option (Grid 12) := box27660_13_gram5_run0Rows.map Grid.ofRows
private theorem box27660_13_gram5_run0_eq : (box27660_13_gram4_left.bind (run row27660Orientation.signs 2 0x75415430)) = box27660_13_gram5_run0 := by decide +kernel

private theorem box27660_13_gram5_run : box27660_13_gram4_left.bind (run row27660Orientation.signs 2 0x75415430) = box27660_13_gram5_run0 :=
  box27660_13_gram5_run0_eq

def box27660_13_gram5 : Tree 12 := .close 2 0x75415430
private theorem box27660_13_gram5_checked : box27660_13_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram5_run (by decide +kernel)

private def box27660_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram4_right.bind (run row27660Orientation.signs 9 0x53b7b375b384b3548493b543734153415430))).map Grid.toRows)
private def box27660_13_gram6_run0 : Option (Grid 12) := box27660_13_gram6_run0Rows.map Grid.ofRows
private theorem box27660_13_gram6_run0_eq : (box27660_13_gram4_right.bind (run row27660Orientation.signs 9 0x53b7b375b384b3548493b543734153415430)) = box27660_13_gram6_run0 := by decide +kernel

private theorem box27660_13_gram6_run : box27660_13_gram4_right.bind (run row27660Orientation.signs 9 0x53b7b375b384b3548493b543734153415430) = box27660_13_gram6_run0 :=
  box27660_13_gram6_run0_eq

def box27660_13_gram6 : Tree 12 := .close 9 0x53b7b375b384b3548493b543734153415430
private theorem box27660_13_gram6_checked : box27660_13_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram6_run (by decide +kernel)

def box27660_13_gram4 : Tree 12 := .split 41 0xb398b984504350218490218043508230321081939143804350434031502121804350823032108043504350212180435082303210819391438043502121804350823032105043547182718741218082303210 3 4 (107395097552243) box27660_13_gram5 box27660_13_gram6
private theorem box27660_13_gram4_checked : box27660_13_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram4_run box27660_13_gram4_left_eq box27660_13_gram4_right_eq box27660_13_gram5_checked box27660_13_gram6_checked

def box27660_13_gram2 : Tree 12 := .split 14 0x502121808230321082b7874184905043408171948193914380432150 1 7 (-157981231818033) box27660_13_gram3 box27660_13_gram4
private theorem box27660_13_gram2_checked : box27660_13_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram2_run box27660_13_gram2_left_eq box27660_13_gram2_right_eq box27660_13_gram3_checked box27660_13_gram4_checked

private theorem box27660_13_gram7_run : box27660_13_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_13_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_13_gram1_right

private def box27660_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram1_right 0 0 1 7 (-163640562402262) false).map Grid.toRows)
private def box27660_13_gram7_left : Option (Grid 12) := box27660_13_gram7_leftRows.map Grid.ofRows
private theorem box27660_13_gram7_left_eq : splitChild? row27660Orientation.signs box27660_13_gram1_right 0 0 1 7 (-163640562402262) false = box27660_13_gram7_left := by decide +kernel

private def box27660_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram1_right 0 0 1 7 (-163640562402262) true).map Grid.toRows)
private def box27660_13_gram7_right : Option (Grid 12) := box27660_13_gram7_rightRows.map Grid.ofRows
private theorem box27660_13_gram7_right_eq : splitChild? row27660Orientation.signs box27660_13_gram1_right 0 0 1 7 (-163640562402262) true = box27660_13_gram7_right := by decide +kernel

private def box27660_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram7_left.bind (run row27660Orientation.signs 28 0xb1a5a1759174b5a2b2717041a7217321217097403210b1a5a175b5a2b271405173417041a72150212170b1a5a17540517041502121705471))).map Grid.toRows)
private def box27660_13_gram8_run0 : Option (Grid 12) := box27660_13_gram8_run0Rows.map Grid.ofRows
private theorem box27660_13_gram8_run0_eq : (box27660_13_gram7_left.bind (run row27660Orientation.signs 28 0xb1a5a1759174b5a2b2717041a7217321217097403210b1a5a175b5a2b271405173417041a72150212170b1a5a17540517041502121705471)) = box27660_13_gram8_run0 := by decide +kernel

private theorem box27660_13_gram8_run : box27660_13_gram7_left.bind (run row27660Orientation.signs 28 0xb1a5a1759174b5a2b2717041a7217321217097403210b1a5a175b5a2b271405173417041a72150212170b1a5a17540517041502121705471) = box27660_13_gram8_run0 :=
  box27660_13_gram8_run0_eq

private def box27660_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram8_run0 0 0 3 4 (170760264365659) false).map Grid.toRows)
private def box27660_13_gram8_left : Option (Grid 12) := box27660_13_gram8_leftRows.map Grid.ofRows
private theorem box27660_13_gram8_left_eq : splitChild? row27660Orientation.signs box27660_13_gram8_run0 0 0 3 4 (170760264365659) false = box27660_13_gram8_left := by decide +kernel

private def box27660_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram8_run0 0 0 3 4 (170760264365659) true).map Grid.toRows)
private def box27660_13_gram8_right : Option (Grid 12) := box27660_13_gram8_rightRows.map Grid.ofRows
private theorem box27660_13_gram8_right_eq : splitChild? row27660Orientation.signs box27660_13_gram8_run0 0 0 3 4 (170760264365659) true = box27660_13_gram8_right := by decide +kernel

private def box27660_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram8_left.bind (run row27660Orientation.signs 14 0x10b4b184b084b0548493819391438043b172b072b271807187414031))).map Grid.toRows)
private def box27660_13_gram9_run0 : Option (Grid 12) := box27660_13_gram9_run0Rows.map Grid.ofRows
private theorem box27660_13_gram9_run0_eq : (box27660_13_gram8_left.bind (run row27660Orientation.signs 14 0x10b4b184b084b0548493819391438043b172b072b271807187414031)) = box27660_13_gram9_run0 := by decide +kernel

private theorem box27660_13_gram9_run : box27660_13_gram8_left.bind (run row27660Orientation.signs 14 0x10b4b184b084b0548493819391438043b172b072b271807187414031) = box27660_13_gram9_run0 :=
  box27660_13_gram9_run0_eq

def box27660_13_gram9 : Tree 12 := .close 14 0x10b4b184b084b0548493819391438043b172b072b271807187414031
private theorem box27660_13_gram9_checked : box27660_13_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram9_run (by decide +kernel)

private def box27660_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram8_right.bind (run row27660Orientation.signs 28 0x73b8b341732132102197b1a5a175b184b5a2b172b2718741a7219270217097407140b1a5a17584939143b5a2b27170414031a72121707130))).map Grid.toRows)
private def box27660_13_gram10_run0 : Option (Grid 12) := box27660_13_gram10_run0Rows.map Grid.ofRows
private theorem box27660_13_gram10_run0_eq : (box27660_13_gram8_right.bind (run row27660Orientation.signs 28 0x73b8b341732132102197b1a5a175b184b5a2b172b2718741a7219270217097407140b1a5a17584939143b5a2b27170414031a72121707130)) = box27660_13_gram10_run0 := by decide +kernel

private theorem box27660_13_gram10_run : box27660_13_gram8_right.bind (run row27660Orientation.signs 28 0x73b8b341732132102197b1a5a175b184b5a2b172b2718741a7219270217097407140b1a5a17584939143b5a2b27170414031a72121707130) = box27660_13_gram10_run0 :=
  box27660_13_gram10_run0_eq

def box27660_13_gram10 : Tree 12 := .close 28 0x73b8b341732132102197b1a5a175b184b5a2b172b2718741a7219270217097407140b1a5a17584939143b5a2b27170414031a72121707130
private theorem box27660_13_gram10_checked : box27660_13_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram10_run (by decide +kernel)

def box27660_13_gram8 : Tree 12 := .split 28 0xb1a5a1759174b5a2b2717041a7217321217097403210b1a5a175b5a2b271405173417041a72150212170b1a5a17540517041502121705471 3 4 (170760264365659) box27660_13_gram9 box27660_13_gram10
private theorem box27660_13_gram8_checked : box27660_13_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram8_run box27660_13_gram8_left_eq box27660_13_gram8_right_eq box27660_13_gram9_checked box27660_13_gram10_checked

private def box27660_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram7_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_13_gram11_run0 : Option (Grid 12) := box27660_13_gram11_run0Rows.map Grid.ofRows
private theorem box27660_13_gram11_run0_eq : (box27660_13_gram7_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_13_gram11_run0 := by decide +kernel

private theorem box27660_13_gram11_run : box27660_13_gram7_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_13_gram11_run0 :=
  box27660_13_gram11_run0_eq

private def box27660_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram11_run0 0 0 3 4 (170760264365659) false).map Grid.toRows)
private def box27660_13_gram11_left : Option (Grid 12) := box27660_13_gram11_leftRows.map Grid.ofRows
private theorem box27660_13_gram11_left_eq : splitChild? row27660Orientation.signs box27660_13_gram11_run0 0 0 3 4 (170760264365659) false = box27660_13_gram11_left := by decide +kernel

private def box27660_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram11_run0 0 0 3 4 (170760264365659) true).map Grid.toRows)
private def box27660_13_gram11_right : Option (Grid 12) := box27660_13_gram11_rightRows.map Grid.ofRows
private theorem box27660_13_gram11_right_eq : splitChild? row27660Orientation.signs box27660_13_gram11_run0 0 0 3 4 (170760264365659) true = box27660_13_gram11_right := by decide +kernel

private def box27660_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram11_left.bind (run row27660Orientation.signs 7 0x50212150b398b984849380434031))).map Grid.toRows)
private def box27660_13_gram12_run0 : Option (Grid 12) := box27660_13_gram12_run0Rows.map Grid.ofRows
private theorem box27660_13_gram12_run0_eq : (box27660_13_gram11_left.bind (run row27660Orientation.signs 7 0x50212150b398b984849380434031)) = box27660_13_gram12_run0 := by decide +kernel

private theorem box27660_13_gram12_run : box27660_13_gram11_left.bind (run row27660Orientation.signs 7 0x50212150b398b984849380434031) = box27660_13_gram12_run0 :=
  box27660_13_gram12_run0_eq

private def box27660_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram12_run0 0 0 1 7 (-140980850685607) false).map Grid.toRows)
private def box27660_13_gram12_left : Option (Grid 12) := box27660_13_gram12_leftRows.map Grid.ofRows
private theorem box27660_13_gram12_left_eq : splitChild? row27660Orientation.signs box27660_13_gram12_run0 0 0 1 7 (-140980850685607) false = box27660_13_gram12_left := by decide +kernel

private def box27660_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram12_run0 0 0 1 7 (-140980850685607) true).map Grid.toRows)
private def box27660_13_gram12_right : Option (Grid 12) := box27660_13_gram12_rightRows.map Grid.ofRows
private theorem box27660_13_gram12_right_eq : splitChild? row27660Orientation.signs box27660_13_gram12_run0 0 0 1 7 (-140980850685607) true = box27660_13_gram12_right := by decide +kernel

private def box27660_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram12_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b054b0735471874173417041))).map Grid.toRows)
private def box27660_13_gram13_run0 : Option (Grid 12) := box27660_13_gram13_run0Rows.map Grid.ofRows
private theorem box27660_13_gram13_run0_eq : (box27660_13_gram12_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b054b0735471874173417041)) = box27660_13_gram13_run0 := by decide +kernel

private theorem box27660_13_gram13_run : box27660_13_gram12_left.bind (run row27660Orientation.signs 9 0x80b780b4b084b054b0735471874173417041) = box27660_13_gram13_run0 :=
  box27660_13_gram13_run0_eq

def box27660_13_gram13 : Tree 12 := .close 9 0x80b780b4b084b054b0735471874173417041
private theorem box27660_13_gram13_checked : box27660_13_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram13_run (by decide +kernel)

private def box27660_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram12_right.bind (run row27660Orientation.signs 12 0x73b8b375b540b073b398b983b35453415471874173417041))).map Grid.toRows)
private def box27660_13_gram14_run0 : Option (Grid 12) := box27660_13_gram14_run0Rows.map Grid.ofRows
private theorem box27660_13_gram14_run0_eq : (box27660_13_gram12_right.bind (run row27660Orientation.signs 12 0x73b8b375b540b073b398b983b35453415471874173417041)) = box27660_13_gram14_run0 := by decide +kernel

private theorem box27660_13_gram14_run : box27660_13_gram12_right.bind (run row27660Orientation.signs 12 0x73b8b375b540b073b398b983b35453415471874173417041) = box27660_13_gram14_run0 :=
  box27660_13_gram14_run0_eq

def box27660_13_gram14 : Tree 12 := .close 12 0x73b8b375b540b073b398b983b35453415471874173417041
private theorem box27660_13_gram14_checked : box27660_13_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram14_run (by decide +kernel)

def box27660_13_gram12 : Tree 12 := .split 7 0x50212150b398b984849380434031 1 7 (-140980850685607) box27660_13_gram13 box27660_13_gram14
private theorem box27660_13_gram12_checked : box27660_13_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram12_run box27660_13_gram12_left_eq box27660_13_gram12_right_eq box27660_13_gram13_checked box27660_13_gram14_checked

private def box27660_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram11_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_13_gram15_run0 : Option (Grid 12) := box27660_13_gram15_run0Rows.map Grid.ofRows
private theorem box27660_13_gram15_run0_eq : (box27660_13_gram11_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_13_gram15_run0 := by decide +kernel

private theorem box27660_13_gram15_run : box27660_13_gram11_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_13_gram15_run0 :=
  box27660_13_gram15_run0_eq

private def box27660_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram15_run0 0 0 1 7 (-140980850685607) false).map Grid.toRows)
private def box27660_13_gram15_left : Option (Grid 12) := box27660_13_gram15_leftRows.map Grid.ofRows
private theorem box27660_13_gram15_left_eq : splitChild? row27660Orientation.signs box27660_13_gram15_run0 0 0 1 7 (-140980850685607) false = box27660_13_gram15_left := by decide +kernel

private def box27660_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram15_run0 0 0 1 7 (-140980850685607) true).map Grid.toRows)
private def box27660_13_gram15_right : Option (Grid 12) := box27660_13_gram15_rightRows.map Grid.ofRows
private theorem box27660_13_gram15_right_eq : splitChild? row27660Orientation.signs box27660_13_gram15_run0 0 0 1 7 (-140980850685607) true = box27660_13_gram15_right := by decide +kernel

private def box27660_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram15_left.bind (run row27660Orientation.signs 12 0x85b7b5a29540b25442518541502121748793547187417341))).map Grid.toRows)
private def box27660_13_gram16_run0 : Option (Grid 12) := box27660_13_gram16_run0Rows.map Grid.ofRows
private theorem box27660_13_gram16_run0_eq : (box27660_13_gram15_left.bind (run row27660Orientation.signs 12 0x85b7b5a29540b25442518541502121748793547187417341)) = box27660_13_gram16_run0 := by decide +kernel

private theorem box27660_13_gram16_run : box27660_13_gram15_left.bind (run row27660Orientation.signs 12 0x85b7b5a29540b25442518541502121748793547187417341) = box27660_13_gram16_run0 :=
  box27660_13_gram16_run0_eq

private def box27660_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram16_run0 0 0 3 4 (189860125100616) false).map Grid.toRows)
private def box27660_13_gram16_left : Option (Grid 12) := box27660_13_gram16_leftRows.map Grid.ofRows
private theorem box27660_13_gram16_left_eq : splitChild? row27660Orientation.signs box27660_13_gram16_run0 0 0 3 4 (189860125100616) false = box27660_13_gram16_left := by decide +kernel

private def box27660_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram16_run0 0 0 3 4 (189860125100616) true).map Grid.toRows)
private def box27660_13_gram16_right : Option (Grid 12) := box27660_13_gram16_rightRows.map Grid.ofRows
private theorem box27660_13_gram16_right_eq : splitChild? row27660Orientation.signs box27660_13_gram16_run0 0 0 3 4 (189860125100616) true = box27660_13_gram16_right := by decide +kernel

private def box27660_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram16_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341))).map Grid.toRows)
private def box27660_13_gram17_run0 : Option (Grid 12) := box27660_13_gram17_run0Rows.map Grid.ofRows
private theorem box27660_13_gram17_run0_eq : (box27660_13_gram16_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341)) = box27660_13_gram17_run0 := by decide +kernel

private theorem box27660_13_gram17_run : box27660_13_gram16_left.bind (run row27660Orientation.signs 7 0x85b7879585939583957373415341) = box27660_13_gram17_run0 :=
  box27660_13_gram17_run0_eq

def box27660_13_gram17 : Tree 12 := .close 7 0x85b7879585939583957373415341
private theorem box27660_13_gram17_checked : box27660_13_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram17_run (by decide +kernel)

private def box27660_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram16_right.bind (run row27660Orientation.signs 15 0x51b4b584b184b57481935481854185b7b175918487938493819391437341))).map Grid.toRows)
private def box27660_13_gram18_run0 : Option (Grid 12) := box27660_13_gram18_run0Rows.map Grid.ofRows
private theorem box27660_13_gram18_run0_eq : (box27660_13_gram16_right.bind (run row27660Orientation.signs 15 0x51b4b584b184b57481935481854185b7b175918487938493819391437341)) = box27660_13_gram18_run0 := by decide +kernel

private theorem box27660_13_gram18_run : box27660_13_gram16_right.bind (run row27660Orientation.signs 15 0x51b4b584b184b57481935481854185b7b175918487938493819391437341) = box27660_13_gram18_run0 :=
  box27660_13_gram18_run0_eq

def box27660_13_gram18 : Tree 12 := .close 15 0x51b4b584b184b57481935481854185b7b175918487938493819391437341
private theorem box27660_13_gram18_checked : box27660_13_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram18_run (by decide +kernel)

def box27660_13_gram16 : Tree 12 := .split 12 0x85b7b5a29540b25442518541502121748793547187417341 3 4 (189860125100616) box27660_13_gram17 box27660_13_gram18
private theorem box27660_13_gram16_checked : box27660_13_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram16_run box27660_13_gram16_left_eq box27660_13_gram16_right_eq box27660_13_gram17_checked box27660_13_gram18_checked

private def box27660_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram15_right.bind (run row27660Orientation.signs 2 0x53415471))).map Grid.toRows)
private def box27660_13_gram19_run0 : Option (Grid 12) := box27660_13_gram19_run0Rows.map Grid.ofRows
private theorem box27660_13_gram19_run0_eq : (box27660_13_gram15_right.bind (run row27660Orientation.signs 2 0x53415471)) = box27660_13_gram19_run0 := by decide +kernel

private theorem box27660_13_gram19_run : box27660_13_gram15_right.bind (run row27660Orientation.signs 2 0x53415471) = box27660_13_gram19_run0 :=
  box27660_13_gram19_run0_eq

private def box27660_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram19_run0 0 0 3 4 (189860125100616) false).map Grid.toRows)
private def box27660_13_gram19_left : Option (Grid 12) := box27660_13_gram19_leftRows.map Grid.ofRows
private theorem box27660_13_gram19_left_eq : splitChild? row27660Orientation.signs box27660_13_gram19_run0 0 0 3 4 (189860125100616) false = box27660_13_gram19_left := by decide +kernel

private def box27660_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram19_run0 0 0 3 4 (189860125100616) true).map Grid.toRows)
private def box27660_13_gram19_right : Option (Grid 12) := box27660_13_gram19_rightRows.map Grid.ofRows
private theorem box27660_13_gram19_right_eq : splitChild? row27660Orientation.signs box27660_13_gram19_run0 0 0 3 4 (189860125100616) true = box27660_13_gram19_right := by decide +kernel

private def box27660_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram19_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341))).map Grid.toRows)
private def box27660_13_gram20_run0 : Option (Grid 12) := box27660_13_gram20_run0Rows.map Grid.ofRows
private theorem box27660_13_gram20_run0_eq : (box27660_13_gram19_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341)) = box27660_13_gram20_run0 := by decide +kernel

private theorem box27660_13_gram20_run : box27660_13_gram19_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341) = box27660_13_gram20_run0 :=
  box27660_13_gram20_run0_eq

def box27660_13_gram20 : Tree 12 := .close 8 0x73b8b375874184938193914373415341
private theorem box27660_13_gram20_checked : box27660_13_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram20_run (by decide +kernel)

private def box27660_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram19_right.bind (run row27660Orientation.signs 17 0x81948154918384535481845185b781758741854185b7819387419184849381939143))).map Grid.toRows)
private def box27660_13_gram21_run0 : Option (Grid 12) := box27660_13_gram21_run0Rows.map Grid.ofRows
private theorem box27660_13_gram21_run0_eq : (box27660_13_gram19_right.bind (run row27660Orientation.signs 17 0x81948154918384535481845185b781758741854185b7819387419184849381939143)) = box27660_13_gram21_run0 := by decide +kernel

private theorem box27660_13_gram21_run : box27660_13_gram19_right.bind (run row27660Orientation.signs 17 0x81948154918384535481845185b781758741854185b7819387419184849381939143) = box27660_13_gram21_run0 :=
  box27660_13_gram21_run0_eq

def box27660_13_gram21 : Tree 12 := .close 17 0x81948154918384535481845185b781758741854185b7819387419184849381939143
private theorem box27660_13_gram21_checked : box27660_13_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram21_run (by decide +kernel)

def box27660_13_gram19 : Tree 12 := .split 2 0x53415471 3 4 (189860125100616) box27660_13_gram20 box27660_13_gram21
private theorem box27660_13_gram19_checked : box27660_13_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram19_run box27660_13_gram19_left_eq box27660_13_gram19_right_eq box27660_13_gram20_checked box27660_13_gram21_checked

def box27660_13_gram15 : Tree 12 := .split 3 0x918484934031 1 7 (-140980850685607) box27660_13_gram16 box27660_13_gram19
private theorem box27660_13_gram15_checked : box27660_13_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram15_run box27660_13_gram15_left_eq box27660_13_gram15_right_eq box27660_13_gram16_checked box27660_13_gram19_checked

def box27660_13_gram11 : Tree 12 := .split 2 0x95415471 3 4 (170760264365659) box27660_13_gram12 box27660_13_gram15
private theorem box27660_13_gram11_checked : box27660_13_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram11_run box27660_13_gram11_left_eq box27660_13_gram11_right_eq box27660_13_gram12_checked box27660_13_gram15_checked

def box27660_13_gram7 : Tree 12 := .split 0 0x0 1 7 (-163640562402262) box27660_13_gram8 box27660_13_gram11
private theorem box27660_13_gram7_checked : box27660_13_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram7_run box27660_13_gram7_left_eq box27660_13_gram7_right_eq box27660_13_gram8_checked box27660_13_gram11_checked

def box27660_13_gram1 : Tree 12 := .split 1 0x9174 3 4 (132560542895746) box27660_13_gram2 box27660_13_gram7
private theorem box27660_13_gram1_checked : box27660_13_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram1_run box27660_13_gram1_left_eq box27660_13_gram1_right_eq box27660_13_gram2_checked box27660_13_gram7_checked

private theorem box27660_13_gram22_run : box27660_13_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_13_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_13_gram0_right

private def box27660_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram0_right 0 0 3 4 (132560542895746) false).map Grid.toRows)
private def box27660_13_gram22_left : Option (Grid 12) := box27660_13_gram22_leftRows.map Grid.ofRows
private theorem box27660_13_gram22_left_eq : splitChild? row27660Orientation.signs box27660_13_gram0_right 0 0 3 4 (132560542895746) false = box27660_13_gram22_left := by decide +kernel

private def box27660_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram0_right 0 0 3 4 (132560542895746) true).map Grid.toRows)
private def box27660_13_gram22_right : Option (Grid 12) := box27660_13_gram22_rightRows.map Grid.ofRows
private theorem box27660_13_gram22_right_eq : splitChild? row27660Orientation.signs box27660_13_gram0_right 0 0 3 4 (132560542895746) true = box27660_13_gram22_right := by decide +kernel

private def box27660_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram22_left.bind (run row27660Orientation.signs 8 0x84903210408150218490215040818043))).map Grid.toRows)
private def box27660_13_gram23_run0 : Option (Grid 12) := box27660_13_gram23_run0Rows.map Grid.ofRows
private theorem box27660_13_gram23_run0_eq : (box27660_13_gram22_left.bind (run row27660Orientation.signs 8 0x84903210408150218490215040818043)) = box27660_13_gram23_run0 := by decide +kernel

private theorem box27660_13_gram23_run : box27660_13_gram22_left.bind (run row27660Orientation.signs 8 0x84903210408150218490215040818043) = box27660_13_gram23_run0 :=
  box27660_13_gram23_run0_eq

private def box27660_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram23_run0 0 0 1 7 (-73001715535640) false).map Grid.toRows)
private def box27660_13_gram23_left : Option (Grid 12) := box27660_13_gram23_leftRows.map Grid.ofRows
private theorem box27660_13_gram23_left_eq : splitChild? row27660Orientation.signs box27660_13_gram23_run0 0 0 1 7 (-73001715535640) false = box27660_13_gram23_left := by decide +kernel

private def box27660_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram23_run0 0 0 1 7 (-73001715535640) true).map Grid.toRows)
private def box27660_13_gram23_right : Option (Grid 12) := box27660_13_gram23_rightRows.map Grid.ofRows
private theorem box27660_13_gram23_right_eq : splitChild? row27660Orientation.signs box27660_13_gram23_run0 0 0 1 7 (-73001715535640) true = box27660_13_gram23_right := by decide +kernel

private theorem box27660_13_gram24_run : box27660_13_gram23_left.bind (run row27660Orientation.signs 0 0x0) = box27660_13_gram23_left :=
  run_from_zero row27660Orientation.signs 0 box27660_13_gram23_left

private def box27660_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram23_left 0 0 3 4 (94360821425833) false).map Grid.toRows)
private def box27660_13_gram24_left : Option (Grid 12) := box27660_13_gram24_leftRows.map Grid.ofRows
private theorem box27660_13_gram24_left_eq : splitChild? row27660Orientation.signs box27660_13_gram23_left 0 0 3 4 (94360821425833) false = box27660_13_gram24_left := by decide +kernel

private def box27660_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram23_left 0 0 3 4 (94360821425833) true).map Grid.toRows)
private def box27660_13_gram24_right : Option (Grid 12) := box27660_13_gram24_rightRows.map Grid.ofRows
private theorem box27660_13_gram24_right_eq : splitChild? row27660Orientation.signs box27660_13_gram23_left 0 0 3 4 (94360821425833) true = box27660_13_gram24_right := by decide +kernel

private def box27660_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram24_left.bind (run row27660Orientation.signs 23 0x52b3b263b653b253b543b6316521218082508230b13085105310b175b384b0746193b083b5439143804350435430))).map Grid.toRows)
private def box27660_13_gram25_run0 : Option (Grid 12) := box27660_13_gram25_run0Rows.map Grid.ofRows
private theorem box27660_13_gram25_run0_eq : (box27660_13_gram24_left.bind (run row27660Orientation.signs 23 0x52b3b263b653b253b543b6316521218082508230b13085105310b175b384b0746193b083b5439143804350435430)) = box27660_13_gram25_run0 := by decide +kernel

private theorem box27660_13_gram25_run : box27660_13_gram24_left.bind (run row27660Orientation.signs 23 0x52b3b263b653b253b543b6316521218082508230b13085105310b175b384b0746193b083b5439143804350435430) = box27660_13_gram25_run0 :=
  box27660_13_gram25_run0_eq

def box27660_13_gram25 : Tree 12 := .close 23 0x52b3b263b653b253b543b6316521218082508230b13085105310b175b384b0746193b083b5439143804350435430
private theorem box27660_13_gram25_checked : box27660_13_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram25_run (by decide +kernel)

private def box27660_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram24_right.bind (run row27660Orientation.signs 11 0xb175b184b193b983b183b543b384b398b98484939143))).map Grid.toRows)
private def box27660_13_gram26_run0 : Option (Grid 12) := box27660_13_gram26_run0Rows.map Grid.ofRows
private theorem box27660_13_gram26_run0_eq : (box27660_13_gram24_right.bind (run row27660Orientation.signs 11 0xb175b184b193b983b183b543b384b398b98484939143)) = box27660_13_gram26_run0 := by decide +kernel

private theorem box27660_13_gram26_run : box27660_13_gram24_right.bind (run row27660Orientation.signs 11 0xb175b184b193b983b183b543b384b398b98484939143) = box27660_13_gram26_run0 :=
  box27660_13_gram26_run0_eq

def box27660_13_gram26 : Tree 12 := .close 11 0xb175b184b193b983b183b543b384b398b98484939143
private theorem box27660_13_gram26_checked : box27660_13_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram26_run (by decide +kernel)

def box27660_13_gram24 : Tree 12 := .split 0 0x0 3 4 (94360821425833) box27660_13_gram25 box27660_13_gram26
private theorem box27660_13_gram24_checked : box27660_13_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram24_run box27660_13_gram24_left_eq box27660_13_gram24_right_eq box27660_13_gram25_checked box27660_13_gram26_checked

private def box27660_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram23_right.bind (run row27660Orientation.signs 10 0x43b8b398b983b380b084b071b184b17471545471))).map Grid.toRows)
private def box27660_13_gram27_run0 : Option (Grid 12) := box27660_13_gram27_run0Rows.map Grid.ofRows
private theorem box27660_13_gram27_run0_eq : (box27660_13_gram23_right.bind (run row27660Orientation.signs 10 0x43b8b398b983b380b084b071b184b17471545471)) = box27660_13_gram27_run0 := by decide +kernel

private theorem box27660_13_gram27_run : box27660_13_gram23_right.bind (run row27660Orientation.signs 10 0x43b8b398b983b380b084b071b184b17471545471) = box27660_13_gram27_run0 :=
  box27660_13_gram27_run0_eq

def box27660_13_gram27 : Tree 12 := .close 10 0x43b8b398b983b380b084b071b184b17471545471
private theorem box27660_13_gram27_checked : box27660_13_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram27_run (by decide +kernel)

def box27660_13_gram23 : Tree 12 := .split 8 0x84903210408150218490215040818043 1 7 (-73001715535640) box27660_13_gram24 box27660_13_gram27
private theorem box27660_13_gram23_checked : box27660_13_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram23_run box27660_13_gram23_left_eq box27660_13_gram23_right_eq box27660_13_gram24_checked box27660_13_gram27_checked

private theorem box27660_13_gram28_run : box27660_13_gram22_right.bind (run row27660Orientation.signs 0 0x0) = box27660_13_gram22_right :=
  run_from_zero row27660Orientation.signs 0 box27660_13_gram22_right

private def box27660_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram22_right 0 0 1 7 (-73001715535640) false).map Grid.toRows)
private def box27660_13_gram28_left : Option (Grid 12) := box27660_13_gram28_leftRows.map Grid.ofRows
private theorem box27660_13_gram28_left_eq : splitChild? row27660Orientation.signs box27660_13_gram22_right 0 0 1 7 (-73001715535640) false = box27660_13_gram28_left := by decide +kernel

private def box27660_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram22_right 0 0 1 7 (-73001715535640) true).map Grid.toRows)
private def box27660_13_gram28_right : Option (Grid 12) := box27660_13_gram28_rightRows.map Grid.ofRows
private theorem box27660_13_gram28_right_eq : splitChild? row27660Orientation.signs box27660_13_gram22_right 0 0 1 7 (-73001715535640) true = box27660_13_gram28_right := by decide +kernel

private def box27660_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram28_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_13_gram29_run0 : Option (Grid 12) := box27660_13_gram29_run0Rows.map Grid.ofRows
private theorem box27660_13_gram29_run0_eq : (box27660_13_gram28_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_13_gram29_run0 := by decide +kernel

private theorem box27660_13_gram29_run : box27660_13_gram28_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_13_gram29_run0 :=
  box27660_13_gram29_run0_eq

private def box27660_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram29_run0 0 0 3 4 (170760264365659) false).map Grid.toRows)
private def box27660_13_gram29_left : Option (Grid 12) := box27660_13_gram29_leftRows.map Grid.ofRows
private theorem box27660_13_gram29_left_eq : splitChild? row27660Orientation.signs box27660_13_gram29_run0 0 0 3 4 (170760264365659) false = box27660_13_gram29_left := by decide +kernel

private def box27660_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram29_run0 0 0 3 4 (170760264365659) true).map Grid.toRows)
private def box27660_13_gram29_right : Option (Grid 12) := box27660_13_gram29_rightRows.map Grid.ofRows
private theorem box27660_13_gram29_right_eq : splitChild? row27660Orientation.signs box27660_13_gram29_run0 0 0 3 4 (170760264365659) true = box27660_13_gram29_right := by decide +kernel

private def box27660_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram29_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031))).map Grid.toRows)
private def box27660_13_gram30_run0 : Option (Grid 12) := box27660_13_gram30_run0Rows.map Grid.ofRows
private theorem box27660_13_gram30_run0_eq : (box27660_13_gram29_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031)) = box27660_13_gram30_run0 := by decide +kernel

private theorem box27660_13_gram30_run : box27660_13_gram29_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031) = box27660_13_gram30_run0 :=
  box27660_13_gram30_run0_eq

private def box27660_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram30_run0 0 0 1 7 (-95661427252296) false).map Grid.toRows)
private def box27660_13_gram30_left : Option (Grid 12) := box27660_13_gram30_leftRows.map Grid.ofRows
private theorem box27660_13_gram30_left_eq : splitChild? row27660Orientation.signs box27660_13_gram30_run0 0 0 1 7 (-95661427252296) false = box27660_13_gram30_left := by decide +kernel

private def box27660_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram30_run0 0 0 1 7 (-95661427252296) true).map Grid.toRows)
private def box27660_13_gram30_right : Option (Grid 12) := box27660_13_gram30_rightRows.map Grid.ofRows
private theorem box27660_13_gram30_right_eq : splitChild? row27660Orientation.signs box27660_13_gram30_run0 0 0 1 7 (-95661427252296) true = box27660_13_gram30_right := by decide +kernel

private def box27660_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram30_left.bind (run row27660Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27660_13_gram31_run0 : Option (Grid 12) := box27660_13_gram31_run0Rows.map Grid.ofRows
private theorem box27660_13_gram31_run0_eq : (box27660_13_gram30_left.bind (run row27660Orientation.signs 1 0xb175)) = box27660_13_gram31_run0 := by decide +kernel

private theorem box27660_13_gram31_run : box27660_13_gram30_left.bind (run row27660Orientation.signs 1 0xb175) = box27660_13_gram31_run0 :=
  box27660_13_gram31_run0_eq

private def box27660_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram31_run0 0 0 3 4 (151660403630702) false).map Grid.toRows)
private def box27660_13_gram31_left : Option (Grid 12) := box27660_13_gram31_leftRows.map Grid.ofRows
private theorem box27660_13_gram31_left_eq : splitChild? row27660Orientation.signs box27660_13_gram31_run0 0 0 3 4 (151660403630702) false = box27660_13_gram31_left := by decide +kernel

private def box27660_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram31_run0 0 0 3 4 (151660403630702) true).map Grid.toRows)
private def box27660_13_gram31_right : Option (Grid 12) := box27660_13_gram31_rightRows.map Grid.ofRows
private theorem box27660_13_gram31_right_eq : splitChild? row27660Orientation.signs box27660_13_gram31_run0 0 0 3 4 (151660403630702) true = box27660_13_gram31_right := by decide +kernel

private def box27660_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram31_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143))).map Grid.toRows)
private def box27660_13_gram32_run0 : Option (Grid 12) := box27660_13_gram32_run0Rows.map Grid.ofRows
private theorem box27660_13_gram32_run0_eq : (box27660_13_gram31_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143)) = box27660_13_gram32_run0 := by decide +kernel

private theorem box27660_13_gram32_run : box27660_13_gram31_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143) = box27660_13_gram32_run0 :=
  box27660_13_gram32_run0_eq

def box27660_13_gram32 : Tree 12 := .close 11 0xb174b193b983b483b381b398b984b184849381939143
private theorem box27660_13_gram32_checked : box27660_13_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram32_run (by decide +kernel)

private def box27660_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram31_right.bind (run row27660Orientation.signs 13 0x80b780b4b084b0718741b1848193b07391437341804170414031))).map Grid.toRows)
private def box27660_13_gram33_run0 : Option (Grid 12) := box27660_13_gram33_run0Rows.map Grid.ofRows
private theorem box27660_13_gram33_run0_eq : (box27660_13_gram31_right.bind (run row27660Orientation.signs 13 0x80b780b4b084b0718741b1848193b07391437341804170414031)) = box27660_13_gram33_run0 := by decide +kernel

private theorem box27660_13_gram33_run : box27660_13_gram31_right.bind (run row27660Orientation.signs 13 0x80b780b4b084b0718741b1848193b07391437341804170414031) = box27660_13_gram33_run0 :=
  box27660_13_gram33_run0_eq

def box27660_13_gram33 : Tree 12 := .close 13 0x80b780b4b084b0718741b1848193b07391437341804170414031
private theorem box27660_13_gram33_checked : box27660_13_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram33_run (by decide +kernel)

def box27660_13_gram31 : Tree 12 := .split 1 0xb175 3 4 (151660403630702) box27660_13_gram32 box27660_13_gram33
private theorem box27660_13_gram31_checked : box27660_13_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram31_run box27660_13_gram31_left_eq box27660_13_gram31_right_eq box27660_13_gram32_checked box27660_13_gram33_checked

private def box27660_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram30_right.bind (run row27660Orientation.signs 15 0xb193b94343b8b398b375b593b983b398b983b3819540b184b17454717341))).map Grid.toRows)
private def box27660_13_gram34_run0 : Option (Grid 12) := box27660_13_gram34_run0Rows.map Grid.ofRows
private theorem box27660_13_gram34_run0_eq : (box27660_13_gram30_right.bind (run row27660Orientation.signs 15 0xb193b94343b8b398b375b593b983b398b983b3819540b184b17454717341)) = box27660_13_gram34_run0 := by decide +kernel

private theorem box27660_13_gram34_run : box27660_13_gram30_right.bind (run row27660Orientation.signs 15 0xb193b94343b8b398b375b593b983b398b983b3819540b184b17454717341) = box27660_13_gram34_run0 :=
  box27660_13_gram34_run0_eq

def box27660_13_gram34 : Tree 12 := .close 15 0xb193b94343b8b398b375b593b983b398b983b3819540b184b17454717341
private theorem box27660_13_gram34_checked : box27660_13_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram34_run (by decide +kernel)

def box27660_13_gram30 : Tree 12 := .split 7 0x8193954191408493914353414031 1 7 (-95661427252296) box27660_13_gram31 box27660_13_gram34
private theorem box27660_13_gram30_checked : box27660_13_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram30_run box27660_13_gram30_left_eq box27660_13_gram30_right_eq box27660_13_gram31_checked box27660_13_gram34_checked

private def box27660_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram29_right.bind (run row27660Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box27660_13_gram35_run0 : Option (Grid 12) := box27660_13_gram35_run0Rows.map Grid.ofRows
private theorem box27660_13_gram35_run0_eq : (box27660_13_gram29_right.bind (run row27660Orientation.signs 2 0x91848493)) = box27660_13_gram35_run0 := by decide +kernel

private theorem box27660_13_gram35_run : box27660_13_gram29_right.bind (run row27660Orientation.signs 2 0x91848493) = box27660_13_gram35_run0 :=
  box27660_13_gram35_run0_eq

private def box27660_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram35_run0 0 0 1 7 (-95661427252296) false).map Grid.toRows)
private def box27660_13_gram35_left : Option (Grid 12) := box27660_13_gram35_leftRows.map Grid.ofRows
private theorem box27660_13_gram35_left_eq : splitChild? row27660Orientation.signs box27660_13_gram35_run0 0 0 1 7 (-95661427252296) false = box27660_13_gram35_left := by decide +kernel

private def box27660_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram35_run0 0 0 1 7 (-95661427252296) true).map Grid.toRows)
private def box27660_13_gram35_right : Option (Grid 12) := box27660_13_gram35_rightRows.map Grid.ofRows
private theorem box27660_13_gram35_right_eq : splitChild? row27660Orientation.signs box27660_13_gram35_run0 0 0 1 7 (-95661427252296) true = box27660_13_gram35_right := by decide +kernel

private def box27660_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram35_left.bind (run row27660Orientation.signs 3 0x5341b1755471))).map Grid.toRows)
private def box27660_13_gram36_run0 : Option (Grid 12) := box27660_13_gram36_run0Rows.map Grid.ofRows
private theorem box27660_13_gram36_run0_eq : (box27660_13_gram35_left.bind (run row27660Orientation.signs 3 0x5341b1755471)) = box27660_13_gram36_run0 := by decide +kernel

private theorem box27660_13_gram36_run : box27660_13_gram35_left.bind (run row27660Orientation.signs 3 0x5341b1755471) = box27660_13_gram36_run0 :=
  box27660_13_gram36_run0_eq

private def box27660_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram36_run0 0 0 3 4 (189860125100616) false).map Grid.toRows)
private def box27660_13_gram36_left : Option (Grid 12) := box27660_13_gram36_leftRows.map Grid.ofRows
private theorem box27660_13_gram36_left_eq : splitChild? row27660Orientation.signs box27660_13_gram36_run0 0 0 3 4 (189860125100616) false = box27660_13_gram36_left := by decide +kernel

private def box27660_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram36_run0 0 0 3 4 (189860125100616) true).map Grid.toRows)
private def box27660_13_gram36_right : Option (Grid 12) := box27660_13_gram36_rightRows.map Grid.ofRows
private theorem box27660_13_gram36_right_eq : splitChild? row27660Orientation.signs box27660_13_gram36_run0 0 0 3 4 (189860125100616) true = box27660_13_gram36_right := by decide +kernel

private def box27660_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram36_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031))).map Grid.toRows)
private def box27660_13_gram37_run0 : Option (Grid 12) := box27660_13_gram37_run0Rows.map Grid.ofRows
private theorem box27660_13_gram37_run0_eq : (box27660_13_gram36_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031)) = box27660_13_gram37_run0 := by decide +kernel

private theorem box27660_13_gram37_run : box27660_13_gram36_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031) = box27660_13_gram37_run0 :=
  box27660_13_gram37_run0_eq

def box27660_13_gram37 : Tree 12 := .close 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031
private theorem box27660_13_gram37_checked : box27660_13_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram37_run (by decide +kernel)

private def box27660_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram36_right.bind (run row27660Orientation.signs 25 0x82738751327073b870b885b782b7b375b084b5a2b091b981b271b071874185418041b1848193918484939143734170414031))).map Grid.toRows)
private def box27660_13_gram38_run0 : Option (Grid 12) := box27660_13_gram38_run0Rows.map Grid.ofRows
private theorem box27660_13_gram38_run0_eq : (box27660_13_gram36_right.bind (run row27660Orientation.signs 25 0x82738751327073b870b885b782b7b375b084b5a2b091b981b271b071874185418041b1848193918484939143734170414031)) = box27660_13_gram38_run0 := by decide +kernel

private theorem box27660_13_gram38_run : box27660_13_gram36_right.bind (run row27660Orientation.signs 25 0x82738751327073b870b885b782b7b375b084b5a2b091b981b271b071874185418041b1848193918484939143734170414031) = box27660_13_gram38_run0 :=
  box27660_13_gram38_run0_eq

def box27660_13_gram38 : Tree 12 := .close 25 0x82738751327073b870b885b782b7b375b084b5a2b091b981b271b071874185418041b1848193918484939143734170414031
private theorem box27660_13_gram38_checked : box27660_13_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram38_run (by decide +kernel)

def box27660_13_gram36 : Tree 12 := .split 3 0x5341b1755471 3 4 (189860125100616) box27660_13_gram37 box27660_13_gram38
private theorem box27660_13_gram36_checked : box27660_13_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram36_run box27660_13_gram36_left_eq box27660_13_gram36_right_eq box27660_13_gram37_checked box27660_13_gram38_checked

private def box27660_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram35_right.bind (run row27660Orientation.signs 4 0x7031b17454717341))).map Grid.toRows)
private def box27660_13_gram39_run0 : Option (Grid 12) := box27660_13_gram39_run0Rows.map Grid.ofRows
private theorem box27660_13_gram39_run0_eq : (box27660_13_gram35_right.bind (run row27660Orientation.signs 4 0x7031b17454717341)) = box27660_13_gram39_run0 := by decide +kernel

private theorem box27660_13_gram39_run : box27660_13_gram35_right.bind (run row27660Orientation.signs 4 0x7031b17454717341) = box27660_13_gram39_run0 :=
  box27660_13_gram39_run0_eq

private def box27660_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram39_run0 0 0 3 4 (189860125100616) false).map Grid.toRows)
private def box27660_13_gram39_left : Option (Grid 12) := box27660_13_gram39_leftRows.map Grid.ofRows
private theorem box27660_13_gram39_left_eq : splitChild? row27660Orientation.signs box27660_13_gram39_run0 0 0 3 4 (189860125100616) false = box27660_13_gram39_left := by decide +kernel

private def box27660_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_13_gram39_run0 0 0 3 4 (189860125100616) true).map Grid.toRows)
private def box27660_13_gram39_right : Option (Grid 12) := box27660_13_gram39_rightRows.map Grid.ofRows
private theorem box27660_13_gram39_right_eq : splitChild? row27660Orientation.signs box27660_13_gram39_run0 0 0 3 4 (189860125100616) true = box27660_13_gram39_right := by decide +kernel

private def box27660_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram39_left.bind (run row27660Orientation.signs 22 0x80b7b084874170b880b780b4b08481938043b091b981874180419140b984b184b07484938193914370414031))).map Grid.toRows)
private def box27660_13_gram40_run0 : Option (Grid 12) := box27660_13_gram40_run0Rows.map Grid.ofRows
private theorem box27660_13_gram40_run0_eq : (box27660_13_gram39_left.bind (run row27660Orientation.signs 22 0x80b7b084874170b880b780b4b08481938043b091b981874180419140b984b184b07484938193914370414031)) = box27660_13_gram40_run0 := by decide +kernel

private theorem box27660_13_gram40_run : box27660_13_gram39_left.bind (run row27660Orientation.signs 22 0x80b7b084874170b880b780b4b08481938043b091b981874180419140b984b184b07484938193914370414031) = box27660_13_gram40_run0 :=
  box27660_13_gram40_run0_eq

def box27660_13_gram40 : Tree 12 := .close 22 0x80b7b084874170b880b780b4b08481938043b091b981874180419140b984b184b07484938193914370414031
private theorem box27660_13_gram40_checked : box27660_13_gram40.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27660_13_gram40_run (by decide +kernel)

private def box27660_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram39_right.bind (run row27660Orientation.signs 32 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b5939053b981b381874185418041b19095402130b398a475b084819390538043a7b1b091b98132509540b984b1849184b07484938193914353418041704150414031))).map Grid.toRows)
private def box27660_13_gram41_run0 : Option (Grid 12) := box27660_13_gram41_run0Rows.map Grid.ofRows
private theorem box27660_13_gram41_run0_eq : (box27660_13_gram39_right.bind (run row27660Orientation.signs 32 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b5939053b981b381874185418041b19095402130b398a475b084819390538043a7b1b091b98132509540b984b1849184b07484938193914353418041704150414031)) = box27660_13_gram41_run0 := by decide +kernel

private def box27660_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram41_run0.bind (run row27660Orientation.signs 29 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b593))).map Grid.toRows)
private def box27660_13_gram41_run32 : Option (Grid 12) := box27660_13_gram41_run32Rows.map Grid.ofRows
private theorem box27660_13_gram41_run32_eq : (box27660_13_gram41_run0.bind (run row27660Orientation.signs 29 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b593)) = box27660_13_gram41_run32 := by decide +kernel

private theorem box27660_13_gram41_run : box27660_13_gram39_right.bind (run row27660Orientation.signs 61 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b5939053b981b381874185418041b19095402130b398a475b084819390538043a7b1b091b98132509540b984b1849184b07484938193914353418041704150414031) = box27660_13_gram41_run32 :=
  run_from_eq row27660Orientation.signs 32 29 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b5939053b981b381874185418041b19095402130b398a475b084819390538043a7b1b091b98132509540b984b1849184b07484938193914353418041704150414031 box27660_13_gram41_run0_eq (box27660_13_gram41_run32_eq)

def box27660_13_gram41 : Tree 12 := .close 61 0x80535382807287b182b1829121309210321085ba21b882b7a875b5938293b193b27387b1b981b231b1909250a8409540b39885b7a0b4b084b5939053b981b381874185418041b19095402130b398a475b084819390538043a7b1b091b98132509540b984b1849184b07484938193914353418041704150414031
private theorem box27660_13_gram41_checked : box27660_13_gram41.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram41_run (by decide +kernel)

def box27660_13_gram39 : Tree 12 := .split 4 0x7031b17454717341 3 4 (189860125100616) box27660_13_gram40 box27660_13_gram41
private theorem box27660_13_gram39_checked : box27660_13_gram39.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram39_run box27660_13_gram39_left_eq box27660_13_gram39_right_eq box27660_13_gram40_checked box27660_13_gram41_checked

def box27660_13_gram35 : Tree 12 := .split 2 0x91848493 1 7 (-95661427252296) box27660_13_gram36 box27660_13_gram39
private theorem box27660_13_gram35_checked : box27660_13_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram35_run box27660_13_gram35_left_eq box27660_13_gram35_right_eq box27660_13_gram36_checked box27660_13_gram39_checked

def box27660_13_gram29 : Tree 12 := .split 1 0x5471 3 4 (170760264365659) box27660_13_gram30 box27660_13_gram35
private theorem box27660_13_gram29_checked : box27660_13_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27660_13_gram29_run box27660_13_gram29_left_eq box27660_13_gram29_right_eq box27660_13_gram30_checked box27660_13_gram35_checked

private def box27660_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_13_gram28_right.bind (run row27660Orientation.signs 11 0x54717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27660_13_gram42_run0 : Option (Grid 12) := box27660_13_gram42_run0Rows.map Grid.ofRows
private theorem box27660_13_gram42_run0_eq : (box27660_13_gram28_right.bind (run row27660Orientation.signs 11 0x54717154547171545471715454717154547171545471)) = box27660_13_gram42_run0 := by decide +kernel

private theorem box27660_13_gram42_run : box27660_13_gram28_right.bind (run row27660Orientation.signs 11 0x54717154547171545471715454717154547171545471) = box27660_13_gram42_run0 :=
  box27660_13_gram42_run0_eq

def box27660_13_gram42 : Tree 12 := .close 11 0x54717154547171545471715454717154547171545471
private theorem box27660_13_gram42_checked : box27660_13_gram42.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27660_13_gram42_run (by decide +kernel)

def box27660_13_gram28 : Tree 12 := .split 0 0x0 1 7 (-73001715535640) box27660_13_gram29 box27660_13_gram42
private theorem box27660_13_gram28_checked : box27660_13_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram28_run box27660_13_gram28_left_eq box27660_13_gram28_right_eq box27660_13_gram29_checked box27660_13_gram42_checked

def box27660_13_gram22 : Tree 12 := .split 0 0x0 3 4 (132560542895746) box27660_13_gram23 box27660_13_gram28
private theorem box27660_13_gram22_checked : box27660_13_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_13_gram22_run box27660_13_gram22_left_eq box27660_13_gram22_right_eq box27660_13_gram23_checked box27660_13_gram28_checked

def box27660_13_gram0 : Tree 12 := .split 8 0x5021b398b5a2a1526152a05243818531 1 7 (-118321138968951) box27660_13_gram1 box27660_13_gram22
private theorem box27660_13_gram0_checked : box27660_13_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_13_start = true :=
  Tree.checkToFrom_split_eq box27660_13_gram0_run box27660_13_gram0_left_eq box27660_13_gram0_right_eq box27660_13_gram1_checked box27660_13_gram22_checked

def box27660_13 : CoherenceTree 12 := .box box27660_13_gram0

theorem box27660_13_checked : box27660_13.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27660_13_gram0)
    box27660_13_start_eq box27660_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
