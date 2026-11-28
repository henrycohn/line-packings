module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27660 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27660_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27660Pattern row27660Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27660_14_start : Option (Grid 12) := box27660_14_startRows.map Grid.ofRows
private theorem box27660_14_start_eq : (some (angleStart row27660Pattern row27660Cuts (208959985835573, 209329421742506))) = box27660_14_start := by decide +kernel

private def box27660_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531))).map Grid.toRows)
private def box27660_14_gram0_run0 : Option (Grid 12) := box27660_14_gram0_run0Rows.map Grid.ofRows
private theorem box27660_14_gram0_run0_eq : (box27660_14_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531)) = box27660_14_gram0_run0 := by decide +kernel

private theorem box27660_14_gram0_run : box27660_14_start.bind (run row27660Orientation.signs 6 0x5021b398b5a2a15243818531) = box27660_14_gram0_run0 :=
  box27660_14_gram0_run0_eq

private def box27660_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram0_run0 0 0 1 7 (-119053892000608) false).map Grid.toRows)
private def box27660_14_gram0_left : Option (Grid 12) := box27660_14_gram0_leftRows.map Grid.ofRows
private theorem box27660_14_gram0_left_eq : splitChild? row27660Orientation.signs box27660_14_gram0_run0 0 0 1 7 (-119053892000608) false = box27660_14_gram0_left := by decide +kernel

private def box27660_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram0_run0 0 0 1 7 (-119053892000608) true).map Grid.toRows)
private def box27660_14_gram0_right : Option (Grid 12) := box27660_14_gram0_rightRows.map Grid.ofRows
private theorem box27660_14_gram0_right_eq : splitChild? row27660Orientation.signs box27660_14_gram0_run0 0 0 1 7 (-119053892000608) true = box27660_14_gram0_right := by decide +kernel

private def box27660_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram0_left.bind (run row27660Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27660_14_gram1_run0 : Option (Grid 12) := box27660_14_gram1_run0Rows.map Grid.ofRows
private theorem box27660_14_gram1_run0_eq : (box27660_14_gram0_left.bind (run row27660Orientation.signs 1 0x9174)) = box27660_14_gram1_run0 := by decide +kernel

private theorem box27660_14_gram1_run : box27660_14_gram0_left.bind (run row27660Orientation.signs 1 0x9174) = box27660_14_gram1_run0 :=
  box27660_14_gram1_run0_eq

private def box27660_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram1_run0 0 0 3 4 (133202044065256) false).map Grid.toRows)
private def box27660_14_gram1_left : Option (Grid 12) := box27660_14_gram1_leftRows.map Grid.ofRows
private theorem box27660_14_gram1_left_eq : splitChild? row27660Orientation.signs box27660_14_gram1_run0 0 0 3 4 (133202044065256) false = box27660_14_gram1_left := by decide +kernel

private def box27660_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram1_run0 0 0 3 4 (133202044065256) true).map Grid.toRows)
private def box27660_14_gram1_right : Option (Grid 12) := box27660_14_gram1_rightRows.map Grid.ofRows
private theorem box27660_14_gram1_right_eq : splitChild? row27660Orientation.signs box27660_14_gram1_run0 0 0 3 4 (133202044065256) true = box27660_14_gram1_right := by decide +kernel

private def box27660_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram1_left.bind (run row27660Orientation.signs 13 0x5021218082718741849050434081829021507194819391438043))).map Grid.toRows)
private def box27660_14_gram2_run0 : Option (Grid 12) := box27660_14_gram2_run0Rows.map Grid.ofRows
private theorem box27660_14_gram2_run0_eq : (box27660_14_gram1_left.bind (run row27660Orientation.signs 13 0x5021218082718741849050434081829021507194819391438043)) = box27660_14_gram2_run0 := by decide +kernel

private theorem box27660_14_gram2_run : box27660_14_gram1_left.bind (run row27660Orientation.signs 13 0x5021218082718741849050434081829021507194819391438043) = box27660_14_gram2_run0 :=
  box27660_14_gram2_run0_eq

private def box27660_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram2_run0 0 0 1 7 (-158485408853665) false).map Grid.toRows)
private def box27660_14_gram2_left : Option (Grid 12) := box27660_14_gram2_leftRows.map Grid.ofRows
private theorem box27660_14_gram2_left_eq : splitChild? row27660Orientation.signs box27660_14_gram2_run0 0 0 1 7 (-158485408853665) false = box27660_14_gram2_left := by decide +kernel

private def box27660_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram2_run0 0 0 1 7 (-158485408853665) true).map Grid.toRows)
private def box27660_14_gram2_right : Option (Grid 12) := box27660_14_gram2_rightRows.map Grid.ofRows
private theorem box27660_14_gram2_right_eq : splitChild? row27660Orientation.signs box27660_14_gram2_run0 0 0 1 7 (-158485408853665) true = box27660_14_gram2_right := by decide +kernel

private def box27660_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430))).map Grid.toRows)
private def box27660_14_gram3_run0 : Option (Grid 12) := box27660_14_gram3_run0Rows.map Grid.ofRows
private theorem box27660_14_gram3_run0_eq : (box27660_14_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430)) = box27660_14_gram3_run0 := by decide +kernel

private theorem box27660_14_gram3_run : box27660_14_gram2_left.bind (run row27660Orientation.signs 4 0x5174715454715430) = box27660_14_gram3_run0 :=
  box27660_14_gram3_run0_eq

def box27660_14_gram3 : Tree 12 := .close 4 0x5174715454715430
private theorem box27660_14_gram3_checked : box27660_14_gram3.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram3_run (by decide +kernel)

private def box27660_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram2_right.bind (run row27660Orientation.signs 25 0x5021218082303210b398b9848193914380435043827187418490218043508230321080434031502121804350504354718271))).map Grid.toRows)
private def box27660_14_gram4_run0 : Option (Grid 12) := box27660_14_gram4_run0Rows.map Grid.ofRows
private theorem box27660_14_gram4_run0_eq : (box27660_14_gram2_right.bind (run row27660Orientation.signs 25 0x5021218082303210b398b9848193914380435043827187418490218043508230321080434031502121804350504354718271)) = box27660_14_gram4_run0 := by decide +kernel

private theorem box27660_14_gram4_run : box27660_14_gram2_right.bind (run row27660Orientation.signs 25 0x5021218082303210b398b9848193914380435043827187418490218043508230321080434031502121804350504354718271) = box27660_14_gram4_run0 :=
  box27660_14_gram4_run0_eq

private def box27660_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram4_run0 0 0 3 4 (108692352400157) false).map Grid.toRows)
private def box27660_14_gram4_left : Option (Grid 12) := box27660_14_gram4_leftRows.map Grid.ofRows
private theorem box27660_14_gram4_left_eq : splitChild? row27660Orientation.signs box27660_14_gram4_run0 0 0 3 4 (108692352400157) false = box27660_14_gram4_left := by decide +kernel

private def box27660_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram4_run0 0 0 3 4 (108692352400157) true).map Grid.toRows)
private def box27660_14_gram4_right : Option (Grid 12) := box27660_14_gram4_rightRows.map Grid.ofRows
private theorem box27660_14_gram4_right_eq : splitChild? row27660Orientation.signs box27660_14_gram4_run0 0 0 3 4 (108692352400157) true = box27660_14_gram4_right := by decide +kernel

private def box27660_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram4_left.bind (run row27660Orientation.signs 2 0x75415430))).map Grid.toRows)
private def box27660_14_gram5_run0 : Option (Grid 12) := box27660_14_gram5_run0Rows.map Grid.ofRows
private theorem box27660_14_gram5_run0_eq : (box27660_14_gram4_left.bind (run row27660Orientation.signs 2 0x75415430)) = box27660_14_gram5_run0 := by decide +kernel

private theorem box27660_14_gram5_run : box27660_14_gram4_left.bind (run row27660Orientation.signs 2 0x75415430) = box27660_14_gram5_run0 :=
  box27660_14_gram5_run0_eq

def box27660_14_gram5 : Tree 12 := .close 2 0x75415430
private theorem box27660_14_gram5_checked : box27660_14_gram5.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram5_run (by decide +kernel)

private def box27660_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram4_right.bind (run row27660Orientation.signs 9 0x503153b7b375b3848493b543734153415430))).map Grid.toRows)
private def box27660_14_gram6_run0 : Option (Grid 12) := box27660_14_gram6_run0Rows.map Grid.ofRows
private theorem box27660_14_gram6_run0_eq : (box27660_14_gram4_right.bind (run row27660Orientation.signs 9 0x503153b7b375b3848493b543734153415430)) = box27660_14_gram6_run0 := by decide +kernel

private theorem box27660_14_gram6_run : box27660_14_gram4_right.bind (run row27660Orientation.signs 9 0x503153b7b375b3848493b543734153415430) = box27660_14_gram6_run0 :=
  box27660_14_gram6_run0_eq

def box27660_14_gram6 : Tree 12 := .close 9 0x503153b7b375b3848493b543734153415430
private theorem box27660_14_gram6_checked : box27660_14_gram6.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram6_run (by decide +kernel)

def box27660_14_gram4 : Tree 12 := .split 25 0x5021218082303210b398b9848193914380435043827187418490218043508230321080434031502121804350504354718271 3 4 (108692352400157) box27660_14_gram5 box27660_14_gram6
private theorem box27660_14_gram4_checked : box27660_14_gram4.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram4_run box27660_14_gram4_left_eq box27660_14_gram4_right_eq box27660_14_gram5_checked box27660_14_gram6_checked

def box27660_14_gram2 : Tree 12 := .split 13 0x5021218082718741849050434081829021507194819391438043 1 7 (-158485408853665) box27660_14_gram3 box27660_14_gram4
private theorem box27660_14_gram2_checked : box27660_14_gram2.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram2_run box27660_14_gram2_left_eq box27660_14_gram2_right_eq box27660_14_gram3_checked box27660_14_gram4_checked

private theorem box27660_14_gram7_run : box27660_14_gram1_right.bind (run row27660Orientation.signs 0 0x0) = box27660_14_gram1_right :=
  run_from_zero row27660Orientation.signs 0 box27660_14_gram1_right

private def box27660_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram1_right 0 0 1 7 (-164191656871557) false).map Grid.toRows)
private def box27660_14_gram7_left : Option (Grid 12) := box27660_14_gram7_leftRows.map Grid.ofRows
private theorem box27660_14_gram7_left_eq : splitChild? row27660Orientation.signs box27660_14_gram1_right 0 0 1 7 (-164191656871557) false = box27660_14_gram7_left := by decide +kernel

private def box27660_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram1_right 0 0 1 7 (-164191656871557) true).map Grid.toRows)
private def box27660_14_gram7_right : Option (Grid 12) := box27660_14_gram7_rightRows.map Grid.ofRows
private theorem box27660_14_gram7_right_eq : splitChild? row27660Orientation.signs box27660_14_gram1_right 0 0 1 7 (-164191656871557) true = box27660_14_gram7_right := by decide +kernel

private def box27660_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram7_left.bind (run row27660Orientation.signs 26 0x73b88741b34173213210b1a5a175b541a7215470b1a5a175b184b5a2b172b2715041a721217071307310b1a5a175547173417041))).map Grid.toRows)
private def box27660_14_gram8_run0 : Option (Grid 12) := box27660_14_gram8_run0Rows.map Grid.ofRows
private theorem box27660_14_gram8_run0_eq : (box27660_14_gram7_left.bind (run row27660Orientation.signs 26 0x73b88741b34173213210b1a5a175b541a7215470b1a5a175b184b5a2b172b2715041a721217071307310b1a5a175547173417041)) = box27660_14_gram8_run0 := by decide +kernel

private theorem box27660_14_gram8_run : box27660_14_gram7_left.bind (run row27660Orientation.signs 26 0x73b88741b34173213210b1a5a175b541a7215470b1a5a175b184b5a2b172b2715041a721217071307310b1a5a175547173417041) = box27660_14_gram8_run0 :=
  box27660_14_gram8_run0_eq

def box27660_14_gram8 : Tree 12 := .close 26 0x73b88741b34173213210b1a5a175b541a7215470b1a5a175b184b5a2b172b2715041a721217071307310b1a5a175547173417041
private theorem box27660_14_gram8_checked : box27660_14_gram8.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram8_run (by decide +kernel)

private def box27660_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram7_right.bind (run row27660Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27660_14_gram9_run0 : Option (Grid 12) := box27660_14_gram9_run0Rows.map Grid.ofRows
private theorem box27660_14_gram9_run0_eq : (box27660_14_gram7_right.bind (run row27660Orientation.signs 2 0x95415471)) = box27660_14_gram9_run0 := by decide +kernel

private theorem box27660_14_gram9_run : box27660_14_gram7_right.bind (run row27660Orientation.signs 2 0x95415471) = box27660_14_gram9_run0 :=
  box27660_14_gram9_run0_eq

private def box27660_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram9_run0 0 0 3 4 (171265732903881) false).map Grid.toRows)
private def box27660_14_gram9_left : Option (Grid 12) := box27660_14_gram9_leftRows.map Grid.ofRows
private theorem box27660_14_gram9_left_eq : splitChild? row27660Orientation.signs box27660_14_gram9_run0 0 0 3 4 (171265732903881) false = box27660_14_gram9_left := by decide +kernel

private def box27660_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram9_run0 0 0 3 4 (171265732903881) true).map Grid.toRows)
private def box27660_14_gram9_right : Option (Grid 12) := box27660_14_gram9_rightRows.map Grid.ofRows
private theorem box27660_14_gram9_right_eq : splitChild? row27660Orientation.signs box27660_14_gram9_run0 0 0 3 4 (171265732903881) true = box27660_14_gram9_right := by decide +kernel

private def box27660_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram9_left.bind (run row27660Orientation.signs 7 0xb398b984b0748493804370414031))).map Grid.toRows)
private def box27660_14_gram10_run0 : Option (Grid 12) := box27660_14_gram10_run0Rows.map Grid.ofRows
private theorem box27660_14_gram10_run0_eq : (box27660_14_gram9_left.bind (run row27660Orientation.signs 7 0xb398b984b0748493804370414031)) = box27660_14_gram10_run0 := by decide +kernel

private theorem box27660_14_gram10_run : box27660_14_gram9_left.bind (run row27660Orientation.signs 7 0xb398b984b0748493804370414031) = box27660_14_gram10_run0 :=
  box27660_14_gram10_run0_eq

private def box27660_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram10_run0 0 0 1 7 (-141622774436083) false).map Grid.toRows)
private def box27660_14_gram10_left : Option (Grid 12) := box27660_14_gram10_leftRows.map Grid.ofRows
private theorem box27660_14_gram10_left_eq : splitChild? row27660Orientation.signs box27660_14_gram10_run0 0 0 1 7 (-141622774436083) false = box27660_14_gram10_left := by decide +kernel

private def box27660_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram10_run0 0 0 1 7 (-141622774436083) true).map Grid.toRows)
private def box27660_14_gram10_right : Option (Grid 12) := box27660_14_gram10_rightRows.map Grid.ofRows
private theorem box27660_14_gram10_right_eq : splitChild? row27660Orientation.signs box27660_14_gram10_run0 0 0 1 7 (-141622774436083) true = box27660_14_gram10_right := by decide +kernel

private def box27660_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram10_left.bind (run row27660Orientation.signs 11 0x80b780b4b084b054b073547187417341704150212170))).map Grid.toRows)
private def box27660_14_gram11_run0 : Option (Grid 12) := box27660_14_gram11_run0Rows.map Grid.ofRows
private theorem box27660_14_gram11_run0_eq : (box27660_14_gram10_left.bind (run row27660Orientation.signs 11 0x80b780b4b084b054b073547187417341704150212170)) = box27660_14_gram11_run0 := by decide +kernel

private theorem box27660_14_gram11_run : box27660_14_gram10_left.bind (run row27660Orientation.signs 11 0x80b780b4b084b054b073547187417341704150212170) = box27660_14_gram11_run0 :=
  box27660_14_gram11_run0_eq

def box27660_14_gram11 : Tree 12 := .close 11 0x80b780b4b084b054b073547187417341704150212170
private theorem box27660_14_gram11_checked : box27660_14_gram11.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram11_run (by decide +kernel)

private def box27660_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram10_right.bind (run row27660Orientation.signs 14 0x73b8b375b540b054b07350212150b398b983b3545341547187417341))).map Grid.toRows)
private def box27660_14_gram12_run0 : Option (Grid 12) := box27660_14_gram12_run0Rows.map Grid.ofRows
private theorem box27660_14_gram12_run0_eq : (box27660_14_gram10_right.bind (run row27660Orientation.signs 14 0x73b8b375b540b054b07350212150b398b983b3545341547187417341)) = box27660_14_gram12_run0 := by decide +kernel

private theorem box27660_14_gram12_run : box27660_14_gram10_right.bind (run row27660Orientation.signs 14 0x73b8b375b540b054b07350212150b398b983b3545341547187417341) = box27660_14_gram12_run0 :=
  box27660_14_gram12_run0_eq

def box27660_14_gram12 : Tree 12 := .close 14 0x73b8b375b540b054b07350212150b398b983b3545341547187417341
private theorem box27660_14_gram12_checked : box27660_14_gram12.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram12_run (by decide +kernel)

def box27660_14_gram10 : Tree 12 := .split 7 0xb398b984b0748493804370414031 1 7 (-141622774436083) box27660_14_gram11 box27660_14_gram12
private theorem box27660_14_gram10_checked : box27660_14_gram10.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram10_run box27660_14_gram10_left_eq box27660_14_gram10_right_eq box27660_14_gram11_checked box27660_14_gram12_checked

private def box27660_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031))).map Grid.toRows)
private def box27660_14_gram13_run0 : Option (Grid 12) := box27660_14_gram13_run0Rows.map Grid.ofRows
private theorem box27660_14_gram13_run0_eq : (box27660_14_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031)) = box27660_14_gram13_run0 := by decide +kernel

private theorem box27660_14_gram13_run : box27660_14_gram9_right.bind (run row27660Orientation.signs 3 0x918484934031) = box27660_14_gram13_run0 :=
  box27660_14_gram13_run0_eq

private def box27660_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram13_run0 0 0 1 7 (-141622774436083) false).map Grid.toRows)
private def box27660_14_gram13_left : Option (Grid 12) := box27660_14_gram13_leftRows.map Grid.ofRows
private theorem box27660_14_gram13_left_eq : splitChild? row27660Orientation.signs box27660_14_gram13_run0 0 0 1 7 (-141622774436083) false = box27660_14_gram13_left := by decide +kernel

private def box27660_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram13_run0 0 0 1 7 (-141622774436083) true).map Grid.toRows)
private def box27660_14_gram13_right : Option (Grid 12) := box27660_14_gram13_rightRows.map Grid.ofRows
private theorem box27660_14_gram13_right_eq : splitChild? row27660Orientation.signs box27660_14_gram13_run0 0 0 1 7 (-141622774436083) true = box27660_14_gram13_right := by decide +kernel

private def box27660_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram13_left.bind (run row27660Orientation.signs 28 0x504154315031539885b7879585939583957373b885b7b375b5a2b271b175b5a29540b2544251854153415041502121758793547187417341))).map Grid.toRows)
private def box27660_14_gram14_run0 : Option (Grid 12) := box27660_14_gram14_run0Rows.map Grid.ofRows
private theorem box27660_14_gram14_run0_eq : (box27660_14_gram13_left.bind (run row27660Orientation.signs 28 0x504154315031539885b7879585939583957373b885b7b375b5a2b271b175b5a29540b2544251854153415041502121758793547187417341)) = box27660_14_gram14_run0 := by decide +kernel

private theorem box27660_14_gram14_run : box27660_14_gram13_left.bind (run row27660Orientation.signs 28 0x504154315031539885b7879585939583957373b885b7b375b5a2b271b175b5a29540b2544251854153415041502121758793547187417341) = box27660_14_gram14_run0 :=
  box27660_14_gram14_run0_eq

def box27660_14_gram14 : Tree 12 := .close 28 0x504154315031539885b7879585939583957373b885b7b375b5a2b271b175b5a29540b2544251854153415041502121758793547187417341
private theorem box27660_14_gram14_checked : box27660_14_gram14.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram14_run (by decide +kernel)

private def box27660_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram13_right.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_14_gram15_run0 : Option (Grid 12) := box27660_14_gram15_run0Rows.map Grid.ofRows
private theorem box27660_14_gram15_run0_eq : (box27660_14_gram13_right.bind (run row27660Orientation.signs 1 0x5471)) = box27660_14_gram15_run0 := by decide +kernel

private theorem box27660_14_gram15_run : box27660_14_gram13_right.bind (run row27660Orientation.signs 1 0x5471) = box27660_14_gram15_run0 :=
  box27660_14_gram15_run0_eq

private def box27660_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram15_run0 0 0 3 4 (190297577323193) false).map Grid.toRows)
private def box27660_14_gram15_left : Option (Grid 12) := box27660_14_gram15_leftRows.map Grid.ofRows
private theorem box27660_14_gram15_left_eq : splitChild? row27660Orientation.signs box27660_14_gram15_run0 0 0 3 4 (190297577323193) false = box27660_14_gram15_left := by decide +kernel

private def box27660_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram15_run0 0 0 3 4 (190297577323193) true).map Grid.toRows)
private def box27660_14_gram15_right : Option (Grid 12) := box27660_14_gram15_rightRows.map Grid.ofRows
private theorem box27660_14_gram15_right_eq : splitChild? row27660Orientation.signs box27660_14_gram15_run0 0 0 3 4 (190297577323193) true = box27660_14_gram15_right := by decide +kernel

private def box27660_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram15_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341))).map Grid.toRows)
private def box27660_14_gram16_run0 : Option (Grid 12) := box27660_14_gram16_run0Rows.map Grid.ofRows
private theorem box27660_14_gram16_run0_eq : (box27660_14_gram15_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341)) = box27660_14_gram16_run0 := by decide +kernel

private theorem box27660_14_gram16_run : box27660_14_gram15_left.bind (run row27660Orientation.signs 8 0x73b8b375874184938193914373415341) = box27660_14_gram16_run0 :=
  box27660_14_gram16_run0_eq

def box27660_14_gram16 : Tree 12 := .close 8 0x73b8b375874184938193914373415341
private theorem box27660_14_gram16_checked : box27660_14_gram16.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram16_run (by decide +kernel)

private def box27660_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram15_right.bind (run row27660Orientation.signs 13 0x71858193918381758741854185b7819387419184849381939143))).map Grid.toRows)
private def box27660_14_gram17_run0 : Option (Grid 12) := box27660_14_gram17_run0Rows.map Grid.ofRows
private theorem box27660_14_gram17_run0_eq : (box27660_14_gram15_right.bind (run row27660Orientation.signs 13 0x71858193918381758741854185b7819387419184849381939143)) = box27660_14_gram17_run0 := by decide +kernel

private theorem box27660_14_gram17_run : box27660_14_gram15_right.bind (run row27660Orientation.signs 13 0x71858193918381758741854185b7819387419184849381939143) = box27660_14_gram17_run0 :=
  box27660_14_gram17_run0_eq

def box27660_14_gram17 : Tree 12 := .close 13 0x71858193918381758741854185b7819387419184849381939143
private theorem box27660_14_gram17_checked : box27660_14_gram17.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram17_run (by decide +kernel)

def box27660_14_gram15 : Tree 12 := .split 1 0x5471 3 4 (190297577323193) box27660_14_gram16 box27660_14_gram17
private theorem box27660_14_gram15_checked : box27660_14_gram15.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram15_run box27660_14_gram15_left_eq box27660_14_gram15_right_eq box27660_14_gram16_checked box27660_14_gram17_checked

def box27660_14_gram13 : Tree 12 := .split 3 0x918484934031 1 7 (-141622774436083) box27660_14_gram14 box27660_14_gram15
private theorem box27660_14_gram13_checked : box27660_14_gram13.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram13_run box27660_14_gram13_left_eq box27660_14_gram13_right_eq box27660_14_gram14_checked box27660_14_gram15_checked

def box27660_14_gram9 : Tree 12 := .split 2 0x95415471 3 4 (171265732903881) box27660_14_gram10 box27660_14_gram13
private theorem box27660_14_gram9_checked : box27660_14_gram9.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram9_run box27660_14_gram9_left_eq box27660_14_gram9_right_eq box27660_14_gram10_checked box27660_14_gram13_checked

def box27660_14_gram7 : Tree 12 := .split 0 0x0 1 7 (-164191656871557) box27660_14_gram8 box27660_14_gram9
private theorem box27660_14_gram7_checked : box27660_14_gram7.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram7_run box27660_14_gram7_left_eq box27660_14_gram7_right_eq box27660_14_gram8_checked box27660_14_gram9_checked

def box27660_14_gram1 : Tree 12 := .split 1 0x9174 3 4 (133202044065256) box27660_14_gram2 box27660_14_gram7
private theorem box27660_14_gram1_checked : box27660_14_gram1.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram1_run box27660_14_gram1_left_eq box27660_14_gram1_right_eq box27660_14_gram2_checked box27660_14_gram7_checked

private theorem box27660_14_gram18_run : box27660_14_gram0_right.bind (run row27660Orientation.signs 0 0x0) = box27660_14_gram0_right :=
  run_from_zero row27660Orientation.signs 0 box27660_14_gram0_right

private def box27660_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram0_right 0 0 3 4 (133202044065256) false).map Grid.toRows)
private def box27660_14_gram18_left : Option (Grid 12) := box27660_14_gram18_leftRows.map Grid.ofRows
private theorem box27660_14_gram18_left_eq : splitChild? row27660Orientation.signs box27660_14_gram0_right 0 0 3 4 (133202044065256) false = box27660_14_gram18_left := by decide +kernel

private def box27660_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram0_right 0 0 3 4 (133202044065256) true).map Grid.toRows)
private def box27660_14_gram18_right : Option (Grid 12) := box27660_14_gram18_rightRows.map Grid.ofRows
private theorem box27660_14_gram18_right_eq : splitChild? row27660Orientation.signs box27660_14_gram0_right 0 0 3 4 (133202044065256) true = box27660_14_gram18_right := by decide +kernel

private def box27660_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram18_left.bind (run row27660Orientation.signs 11 0x321050218490215040818490a0524081b08380435043))).map Grid.toRows)
private def box27660_14_gram19_run0 : Option (Grid 12) := box27660_14_gram19_run0Rows.map Grid.ofRows
private theorem box27660_14_gram19_run0_eq : (box27660_14_gram18_left.bind (run row27660Orientation.signs 11 0x321050218490215040818490a0524081b08380435043)) = box27660_14_gram19_run0 := by decide +kernel

private theorem box27660_14_gram19_run : box27660_14_gram18_left.bind (run row27660Orientation.signs 11 0x321050218490215040818490a0524081b08380435043) = box27660_14_gram19_run0 :=
  box27660_14_gram19_run0_eq

private def box27660_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram19_run0 0 0 1 7 (-73916127129659) false).map Grid.toRows)
private def box27660_14_gram19_left : Option (Grid 12) := box27660_14_gram19_leftRows.map Grid.ofRows
private theorem box27660_14_gram19_left_eq : splitChild? row27660Orientation.signs box27660_14_gram19_run0 0 0 1 7 (-73916127129659) false = box27660_14_gram19_left := by decide +kernel

private def box27660_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram19_run0 0 0 1 7 (-73916127129659) true).map Grid.toRows)
private def box27660_14_gram19_right : Option (Grid 12) := box27660_14_gram19_rightRows.map Grid.ofRows
private theorem box27660_14_gram19_right_eq : splitChild? row27660Orientation.signs box27660_14_gram19_run0 0 0 1 7 (-73916127129659) true = box27660_14_gram19_right := by decide +kernel

private theorem box27660_14_gram20_run : box27660_14_gram19_left.bind (run row27660Orientation.signs 0 0x0) = box27660_14_gram19_left :=
  run_from_zero row27660Orientation.signs 0 box27660_14_gram19_left

private def box27660_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram19_left 0 0 3 4 (95138355226631) false).map Grid.toRows)
private def box27660_14_gram20_left : Option (Grid 12) := box27660_14_gram20_leftRows.map Grid.ofRows
private theorem box27660_14_gram20_left_eq : splitChild? row27660Orientation.signs box27660_14_gram19_left 0 0 3 4 (95138355226631) false = box27660_14_gram20_left := by decide +kernel

private def box27660_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram19_left 0 0 3 4 (95138355226631) true).map Grid.toRows)
private def box27660_14_gram20_right : Option (Grid 12) := box27660_14_gram20_rightRows.map Grid.ofRows
private theorem box27660_14_gram20_right_eq : splitChild? row27660Orientation.signs box27660_14_gram19_left 0 0 3 4 (95138355226631) true = box27660_14_gram20_right := by decide +kernel

private def box27660_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram20_left.bind (run row27660Orientation.signs 16 0x52b3b263b653b253b643b54365212150531052106194b3846493914350435430))).map Grid.toRows)
private def box27660_14_gram21_run0 : Option (Grid 12) := box27660_14_gram21_run0Rows.map Grid.ofRows
private theorem box27660_14_gram21_run0_eq : (box27660_14_gram20_left.bind (run row27660Orientation.signs 16 0x52b3b263b653b253b643b54365212150531052106194b3846493914350435430)) = box27660_14_gram21_run0 := by decide +kernel

private theorem box27660_14_gram21_run : box27660_14_gram20_left.bind (run row27660Orientation.signs 16 0x52b3b263b653b253b643b54365212150531052106194b3846493914350435430) = box27660_14_gram21_run0 :=
  box27660_14_gram21_run0_eq

def box27660_14_gram21 : Tree 12 := .close 16 0x52b3b263b653b253b643b54365212150531052106194b3846493914350435430
private theorem box27660_14_gram21_checked : box27660_14_gram21.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram21_run (by decide +kernel)

private def box27660_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram20_right.bind (run row27660Orientation.signs 11 0xb175b184b193b983b183b543b384b398b98484939143))).map Grid.toRows)
private def box27660_14_gram22_run0 : Option (Grid 12) := box27660_14_gram22_run0Rows.map Grid.ofRows
private theorem box27660_14_gram22_run0_eq : (box27660_14_gram20_right.bind (run row27660Orientation.signs 11 0xb175b184b193b983b183b543b384b398b98484939143)) = box27660_14_gram22_run0 := by decide +kernel

private theorem box27660_14_gram22_run : box27660_14_gram20_right.bind (run row27660Orientation.signs 11 0xb175b184b193b983b183b543b384b398b98484939143) = box27660_14_gram22_run0 :=
  box27660_14_gram22_run0_eq

def box27660_14_gram22 : Tree 12 := .close 11 0xb175b184b193b983b183b543b384b398b98484939143
private theorem box27660_14_gram22_checked : box27660_14_gram22.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram22_run (by decide +kernel)

def box27660_14_gram20 : Tree 12 := .split 0 0x0 3 4 (95138355226631) box27660_14_gram21 box27660_14_gram22
private theorem box27660_14_gram20_checked : box27660_14_gram20.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram20_run box27660_14_gram20_left_eq box27660_14_gram20_right_eq box27660_14_gram21_checked box27660_14_gram22_checked

private def box27660_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram19_right.bind (run row27660Orientation.signs 32 0x843084baa4b880b7a475a8b4b0847054a7b1408154718741a84070b880b7a475a0b4b08471547054a7b170815471b0718741a4757154a7b15471b184b17471545471))).map Grid.toRows)
private def box27660_14_gram23_run0 : Option (Grid 12) := box27660_14_gram23_run0Rows.map Grid.ofRows
private theorem box27660_14_gram23_run0_eq : (box27660_14_gram19_right.bind (run row27660Orientation.signs 32 0x843084baa4b880b7a475a8b4b0847054a7b1408154718741a84070b880b7a475a0b4b08471547054a7b170815471b0718741a4757154a7b15471b184b17471545471)) = box27660_14_gram23_run0 := by decide +kernel

private def box27660_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram23_run0.bind (run row27660Orientation.signs 1 0x8430))).map Grid.toRows)
private def box27660_14_gram23_run32 : Option (Grid 12) := box27660_14_gram23_run32Rows.map Grid.ofRows
private theorem box27660_14_gram23_run32_eq : (box27660_14_gram23_run0.bind (run row27660Orientation.signs 1 0x8430)) = box27660_14_gram23_run32 := by decide +kernel

private theorem box27660_14_gram23_run : box27660_14_gram19_right.bind (run row27660Orientation.signs 33 0x843084baa4b880b7a475a8b4b0847054a7b1408154718741a84070b880b7a475a0b4b08471547054a7b170815471b0718741a4757154a7b15471b184b17471545471) = box27660_14_gram23_run32 :=
  run_from_eq row27660Orientation.signs 32 1 0x843084baa4b880b7a475a8b4b0847054a7b1408154718741a84070b880b7a475a0b4b08471547054a7b170815471b0718741a4757154a7b15471b184b17471545471 box27660_14_gram23_run0_eq (box27660_14_gram23_run32_eq)

def box27660_14_gram23 : Tree 12 := .close 33 0x843084baa4b880b7a475a8b4b0847054a7b1408154718741a84070b880b7a475a0b4b08471547054a7b170815471b0718741a4757154a7b15471b184b17471545471
private theorem box27660_14_gram23_checked : box27660_14_gram23.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram23_run (by decide +kernel)

def box27660_14_gram19 : Tree 12 := .split 11 0x321050218490215040818490a0524081b08380435043 1 7 (-73916127129659) box27660_14_gram20 box27660_14_gram23
private theorem box27660_14_gram19_checked : box27660_14_gram19.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram19_run box27660_14_gram19_left_eq box27660_14_gram19_right_eq box27660_14_gram20_checked box27660_14_gram23_checked

private theorem box27660_14_gram24_run : box27660_14_gram18_right.bind (run row27660Orientation.signs 0 0x0) = box27660_14_gram18_right :=
  run_from_zero row27660Orientation.signs 0 box27660_14_gram18_right

private def box27660_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram18_right 0 0 1 7 (-73916127129659) false).map Grid.toRows)
private def box27660_14_gram24_left : Option (Grid 12) := box27660_14_gram24_leftRows.map Grid.ofRows
private theorem box27660_14_gram24_left_eq : splitChild? row27660Orientation.signs box27660_14_gram18_right 0 0 1 7 (-73916127129659) false = box27660_14_gram24_left := by decide +kernel

private def box27660_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram18_right 0 0 1 7 (-73916127129659) true).map Grid.toRows)
private def box27660_14_gram24_right : Option (Grid 12) := box27660_14_gram24_rightRows.map Grid.ofRows
private theorem box27660_14_gram24_right_eq : splitChild? row27660Orientation.signs box27660_14_gram18_right 0 0 1 7 (-73916127129659) true = box27660_14_gram24_right := by decide +kernel

private def box27660_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram24_left.bind (run row27660Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27660_14_gram25_run0 : Option (Grid 12) := box27660_14_gram25_run0Rows.map Grid.ofRows
private theorem box27660_14_gram25_run0_eq : (box27660_14_gram24_left.bind (run row27660Orientation.signs 1 0x5471)) = box27660_14_gram25_run0 := by decide +kernel

private theorem box27660_14_gram25_run : box27660_14_gram24_left.bind (run row27660Orientation.signs 1 0x5471) = box27660_14_gram25_run0 :=
  box27660_14_gram25_run0_eq

private def box27660_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram25_run0 0 0 3 4 (171265732903881) false).map Grid.toRows)
private def box27660_14_gram25_left : Option (Grid 12) := box27660_14_gram25_leftRows.map Grid.ofRows
private theorem box27660_14_gram25_left_eq : splitChild? row27660Orientation.signs box27660_14_gram25_run0 0 0 3 4 (171265732903881) false = box27660_14_gram25_left := by decide +kernel

private def box27660_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram25_run0 0 0 3 4 (171265732903881) true).map Grid.toRows)
private def box27660_14_gram25_right : Option (Grid 12) := box27660_14_gram25_rightRows.map Grid.ofRows
private theorem box27660_14_gram25_right_eq : splitChild? row27660Orientation.signs box27660_14_gram25_run0 0 0 3 4 (171265732903881) true = box27660_14_gram25_right := by decide +kernel

private def box27660_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram25_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031))).map Grid.toRows)
private def box27660_14_gram26_run0 : Option (Grid 12) := box27660_14_gram26_run0Rows.map Grid.ofRows
private theorem box27660_14_gram26_run0_eq : (box27660_14_gram25_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031)) = box27660_14_gram26_run0 := by decide +kernel

private theorem box27660_14_gram26_run : box27660_14_gram25_left.bind (run row27660Orientation.signs 7 0x8193954191408493914353414031) = box27660_14_gram26_run0 :=
  box27660_14_gram26_run0_eq

private def box27660_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram26_run0 0 0 1 7 (-96485009565134) false).map Grid.toRows)
private def box27660_14_gram26_left : Option (Grid 12) := box27660_14_gram26_leftRows.map Grid.ofRows
private theorem box27660_14_gram26_left_eq : splitChild? row27660Orientation.signs box27660_14_gram26_run0 0 0 1 7 (-96485009565134) false = box27660_14_gram26_left := by decide +kernel

private def box27660_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram26_run0 0 0 1 7 (-96485009565134) true).map Grid.toRows)
private def box27660_14_gram26_right : Option (Grid 12) := box27660_14_gram26_rightRows.map Grid.ofRows
private theorem box27660_14_gram26_right_eq : splitChild? row27660Orientation.signs box27660_14_gram26_run0 0 0 1 7 (-96485009565134) true = box27660_14_gram26_right := by decide +kernel

private def box27660_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram26_left.bind (run row27660Orientation.signs 3 0xb17554718741))).map Grid.toRows)
private def box27660_14_gram27_run0 : Option (Grid 12) := box27660_14_gram27_run0Rows.map Grid.ofRows
private theorem box27660_14_gram27_run0_eq : (box27660_14_gram26_left.bind (run row27660Orientation.signs 3 0xb17554718741)) = box27660_14_gram27_run0 := by decide +kernel

private theorem box27660_14_gram27_run : box27660_14_gram26_left.bind (run row27660Orientation.signs 3 0xb17554718741) = box27660_14_gram27_run0 :=
  box27660_14_gram27_run0_eq

private def box27660_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram27_run0 0 0 3 4 (152233888484568) false).map Grid.toRows)
private def box27660_14_gram27_left : Option (Grid 12) := box27660_14_gram27_leftRows.map Grid.ofRows
private theorem box27660_14_gram27_left_eq : splitChild? row27660Orientation.signs box27660_14_gram27_run0 0 0 3 4 (152233888484568) false = box27660_14_gram27_left := by decide +kernel

private def box27660_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram27_run0 0 0 3 4 (152233888484568) true).map Grid.toRows)
private def box27660_14_gram27_right : Option (Grid 12) := box27660_14_gram27_rightRows.map Grid.ofRows
private theorem box27660_14_gram27_right_eq : splitChild? row27660Orientation.signs box27660_14_gram27_run0 0 0 3 4 (152233888484568) true = box27660_14_gram27_right := by decide +kernel

private def box27660_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram27_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143))).map Grid.toRows)
private def box27660_14_gram28_run0 : Option (Grid 12) := box27660_14_gram28_run0Rows.map Grid.ofRows
private theorem box27660_14_gram28_run0_eq : (box27660_14_gram27_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143)) = box27660_14_gram28_run0 := by decide +kernel

private theorem box27660_14_gram28_run : box27660_14_gram27_left.bind (run row27660Orientation.signs 11 0xb174b193b983b483b381b398b984b184849381939143) = box27660_14_gram28_run0 :=
  box27660_14_gram28_run0_eq

def box27660_14_gram28 : Tree 12 := .close 11 0xb174b193b983b483b381b398b984b184849381939143
private theorem box27660_14_gram28_checked : box27660_14_gram28.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram28_run (by decide +kernel)

private def box27660_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram27_right.bind (run row27660Orientation.signs 17 0x80b4b084b073b381b0718041703173b8b398b375b984b18484938193914373415341))).map Grid.toRows)
private def box27660_14_gram29_run0 : Option (Grid 12) := box27660_14_gram29_run0Rows.map Grid.ofRows
private theorem box27660_14_gram29_run0_eq : (box27660_14_gram27_right.bind (run row27660Orientation.signs 17 0x80b4b084b073b381b0718041703173b8b398b375b984b18484938193914373415341)) = box27660_14_gram29_run0 := by decide +kernel

private theorem box27660_14_gram29_run : box27660_14_gram27_right.bind (run row27660Orientation.signs 17 0x80b4b084b073b381b0718041703173b8b398b375b984b18484938193914373415341) = box27660_14_gram29_run0 :=
  box27660_14_gram29_run0_eq

def box27660_14_gram29 : Tree 12 := .close 17 0x80b4b084b073b381b0718041703173b8b398b375b984b18484938193914373415341
private theorem box27660_14_gram29_checked : box27660_14_gram29.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram29_run (by decide +kernel)

def box27660_14_gram27 : Tree 12 := .split 3 0xb17554718741 3 4 (152233888484568) box27660_14_gram28 box27660_14_gram29
private theorem box27660_14_gram27_checked : box27660_14_gram27.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram27_run box27660_14_gram27_left_eq box27660_14_gram27_right_eq box27660_14_gram28_checked box27660_14_gram29_checked

private def box27660_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram26_right.bind (run row27660Orientation.signs 27 0x80b780b4b094b983b073804370919741734173b843b8b398b37591b3b593b983b183b398b983b3819540b184b1745471874173417041))).map Grid.toRows)
private def box27660_14_gram30_run0 : Option (Grid 12) := box27660_14_gram30_run0Rows.map Grid.ofRows
private theorem box27660_14_gram30_run0_eq : (box27660_14_gram26_right.bind (run row27660Orientation.signs 27 0x80b780b4b094b983b073804370919741734173b843b8b398b37591b3b593b983b183b398b983b3819540b184b1745471874173417041)) = box27660_14_gram30_run0 := by decide +kernel

private theorem box27660_14_gram30_run : box27660_14_gram26_right.bind (run row27660Orientation.signs 27 0x80b780b4b094b983b073804370919741734173b843b8b398b37591b3b593b983b183b398b983b3819540b184b1745471874173417041) = box27660_14_gram30_run0 :=
  box27660_14_gram30_run0_eq

def box27660_14_gram30 : Tree 12 := .close 27 0x80b780b4b094b983b073804370919741734173b843b8b398b37591b3b593b983b183b398b983b3819540b184b1745471874173417041
private theorem box27660_14_gram30_checked : box27660_14_gram30.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram30_run (by decide +kernel)

def box27660_14_gram26 : Tree 12 := .split 7 0x8193954191408493914353414031 1 7 (-96485009565134) box27660_14_gram27 box27660_14_gram30
private theorem box27660_14_gram26_checked : box27660_14_gram26.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram26_run box27660_14_gram26_left_eq box27660_14_gram26_right_eq box27660_14_gram27_checked box27660_14_gram30_checked

private def box27660_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram25_right.bind (run row27660Orientation.signs 4 0x3210918484934031))).map Grid.toRows)
private def box27660_14_gram31_run0 : Option (Grid 12) := box27660_14_gram31_run0Rows.map Grid.ofRows
private theorem box27660_14_gram31_run0_eq : (box27660_14_gram25_right.bind (run row27660Orientation.signs 4 0x3210918484934031)) = box27660_14_gram31_run0 := by decide +kernel

private theorem box27660_14_gram31_run : box27660_14_gram25_right.bind (run row27660Orientation.signs 4 0x3210918484934031) = box27660_14_gram31_run0 :=
  box27660_14_gram31_run0_eq

private def box27660_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram31_run0 0 0 1 7 (-96485009565134) false).map Grid.toRows)
private def box27660_14_gram31_left : Option (Grid 12) := box27660_14_gram31_leftRows.map Grid.ofRows
private theorem box27660_14_gram31_left_eq : splitChild? row27660Orientation.signs box27660_14_gram31_run0 0 0 1 7 (-96485009565134) false = box27660_14_gram31_left := by decide +kernel

private def box27660_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram31_run0 0 0 1 7 (-96485009565134) true).map Grid.toRows)
private def box27660_14_gram31_right : Option (Grid 12) := box27660_14_gram31_rightRows.map Grid.ofRows
private theorem box27660_14_gram31_right_eq : splitChild? row27660Orientation.signs box27660_14_gram31_run0 0 0 1 7 (-96485009565134) true = box27660_14_gram31_right := by decide +kernel

private def box27660_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram31_left.bind (run row27660Orientation.signs 3 0x5341b1755471))).map Grid.toRows)
private def box27660_14_gram32_run0 : Option (Grid 12) := box27660_14_gram32_run0Rows.map Grid.ofRows
private theorem box27660_14_gram32_run0_eq : (box27660_14_gram31_left.bind (run row27660Orientation.signs 3 0x5341b1755471)) = box27660_14_gram32_run0 := by decide +kernel

private theorem box27660_14_gram32_run : box27660_14_gram31_left.bind (run row27660Orientation.signs 3 0x5341b1755471) = box27660_14_gram32_run0 :=
  box27660_14_gram32_run0_eq

private def box27660_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram32_run0 0 0 3 4 (190297577323193) false).map Grid.toRows)
private def box27660_14_gram32_left : Option (Grid 12) := box27660_14_gram32_leftRows.map Grid.ofRows
private theorem box27660_14_gram32_left_eq : splitChild? row27660Orientation.signs box27660_14_gram32_run0 0 0 3 4 (190297577323193) false = box27660_14_gram32_left := by decide +kernel

private def box27660_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram32_run0 0 0 3 4 (190297577323193) true).map Grid.toRows)
private def box27660_14_gram32_right : Option (Grid 12) := box27660_14_gram32_rightRows.map Grid.ofRows
private theorem box27660_14_gram32_right_eq : splitChild? row27660Orientation.signs box27660_14_gram32_run0 0 0 3 4 (190297577323193) true = box27660_14_gram32_right := by decide +kernel

private def box27660_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram32_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031))).map Grid.toRows)
private def box27660_14_gram33_run0 : Option (Grid 12) := box27660_14_gram33_run0Rows.map Grid.ofRows
private theorem box27660_14_gram33_run0_eq : (box27660_14_gram32_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031)) = box27660_14_gram33_run0 := by decide +kernel

private theorem box27660_14_gram33_run : box27660_14_gram32_left.bind (run row27660Orientation.signs 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031) = box27660_14_gram33_run0 :=
  box27660_14_gram33_run0_eq

def box27660_14_gram33 : Tree 12 := .close 19 0x80b780b4b084b073b0718741b398b1848193b98380439140b375849391437341534170414031
private theorem box27660_14_gram33_checked : box27660_14_gram33.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram33_run (by decide +kernel)

private def box27660_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram32_right.bind (run row27660Orientation.signs 23 0x805450838073875354818751703173b885b7b375b5a2b271874185418041b1848193918484939143734150414031))).map Grid.toRows)
private def box27660_14_gram34_run0 : Option (Grid 12) := box27660_14_gram34_run0Rows.map Grid.ofRows
private theorem box27660_14_gram34_run0_eq : (box27660_14_gram32_right.bind (run row27660Orientation.signs 23 0x805450838073875354818751703173b885b7b375b5a2b271874185418041b1848193918484939143734150414031)) = box27660_14_gram34_run0 := by decide +kernel

private theorem box27660_14_gram34_run : box27660_14_gram32_right.bind (run row27660Orientation.signs 23 0x805450838073875354818751703173b885b7b375b5a2b271874185418041b1848193918484939143734150414031) = box27660_14_gram34_run0 :=
  box27660_14_gram34_run0_eq

def box27660_14_gram34 : Tree 12 := .close 23 0x805450838073875354818751703173b885b7b375b5a2b271874185418041b1848193918484939143734150414031
private theorem box27660_14_gram34_checked : box27660_14_gram34.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram34_run (by decide +kernel)

def box27660_14_gram32 : Tree 12 := .split 3 0x5341b1755471 3 4 (190297577323193) box27660_14_gram33 box27660_14_gram34
private theorem box27660_14_gram32_checked : box27660_14_gram32.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram32_run box27660_14_gram32_left_eq box27660_14_gram32_right_eq box27660_14_gram33_checked box27660_14_gram34_checked

private def box27660_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram31_right.bind (run row27660Orientation.signs 9 0x954090539540534150417031b17454717341))).map Grid.toRows)
private def box27660_14_gram35_run0 : Option (Grid 12) := box27660_14_gram35_run0Rows.map Grid.ofRows
private theorem box27660_14_gram35_run0_eq : (box27660_14_gram31_right.bind (run row27660Orientation.signs 9 0x954090539540534150417031b17454717341)) = box27660_14_gram35_run0 := by decide +kernel

private theorem box27660_14_gram35_run : box27660_14_gram31_right.bind (run row27660Orientation.signs 9 0x954090539540534150417031b17454717341) = box27660_14_gram35_run0 :=
  box27660_14_gram35_run0_eq

private def box27660_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram35_run0 0 0 3 4 (190297577323193) false).map Grid.toRows)
private def box27660_14_gram35_left : Option (Grid 12) := box27660_14_gram35_leftRows.map Grid.ofRows
private theorem box27660_14_gram35_left_eq : splitChild? row27660Orientation.signs box27660_14_gram35_run0 0 0 3 4 (190297577323193) false = box27660_14_gram35_left := by decide +kernel

private def box27660_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27660Orientation.signs box27660_14_gram35_run0 0 0 3 4 (190297577323193) true).map Grid.toRows)
private def box27660_14_gram35_right : Option (Grid 12) := box27660_14_gram35_rightRows.map Grid.ofRows
private theorem box27660_14_gram35_right_eq : splitChild? row27660Orientation.signs box27660_14_gram35_run0 0 0 3 4 (190297577323193) true = box27660_14_gram35_right := by decide +kernel

private def box27660_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram35_left.bind (run row27660Orientation.signs 32 0x21b882b781b7b193b983b27382738741b23121809140823073b8b39882b780b7b37580b4b184b084819390538043b5a2b981b271b071874180413250215095409140b984b184849381939053914373415341704150414031))).map Grid.toRows)
private def box27660_14_gram36_run0 : Option (Grid 12) := box27660_14_gram36_run0Rows.map Grid.ofRows
private theorem box27660_14_gram36_run0_eq : (box27660_14_gram35_left.bind (run row27660Orientation.signs 32 0x21b882b781b7b193b983b27382738741b23121809140823073b8b39882b780b7b37580b4b184b084819390538043b5a2b981b271b071874180413250215095409140b984b184849381939053914373415341704150414031)) = box27660_14_gram36_run0 := by decide +kernel

private def box27660_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram36_run0.bind (run row27660Orientation.signs 12 0x21b882b781b7b193b983b27382738741b231218091408230))).map Grid.toRows)
private def box27660_14_gram36_run32 : Option (Grid 12) := box27660_14_gram36_run32Rows.map Grid.ofRows
private theorem box27660_14_gram36_run32_eq : (box27660_14_gram36_run0.bind (run row27660Orientation.signs 12 0x21b882b781b7b193b983b27382738741b231218091408230)) = box27660_14_gram36_run32 := by decide +kernel

private theorem box27660_14_gram36_run : box27660_14_gram35_left.bind (run row27660Orientation.signs 44 0x21b882b781b7b193b983b27382738741b23121809140823073b8b39882b780b7b37580b4b184b084819390538043b5a2b981b271b071874180413250215095409140b984b184849381939053914373415341704150414031) = box27660_14_gram36_run32 :=
  run_from_eq row27660Orientation.signs 32 12 0x21b882b781b7b193b983b27382738741b23121809140823073b8b39882b780b7b37580b4b184b084819390538043b5a2b981b271b071874180413250215095409140b984b184849381939053914373415341704150414031 box27660_14_gram36_run0_eq (box27660_14_gram36_run32_eq)

def box27660_14_gram36 : Tree 12 := .close 44 0x21b882b781b7b193b983b27382738741b23121809140823073b8b39882b780b7b37580b4b184b084819390538043b5a2b981b271b071874180413250215095409140b984b184849381939053914373415341704150414031
private theorem box27660_14_gram36_checked : box27660_14_gram36.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27660_14_gram36_run (by decide +kernel)

private def box27660_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram35_right.bind (run row27660Orientation.signs 32 0x85b787b1b193b981b190b398b375b084b593b981b381874185418041b190b398b08481939053b091b98195408094b984b1849184b0748493819390539143734153418041704150414031))).map Grid.toRows)
private def box27660_14_gram37_run0 : Option (Grid 12) := box27660_14_gram37_run0Rows.map Grid.ofRows
private theorem box27660_14_gram37_run0_eq : (box27660_14_gram35_right.bind (run row27660Orientation.signs 32 0x85b787b1b193b981b190b398b375b084b593b981b381874185418041b190b398b08481939053b091b98195408094b984b1849184b0748493819390539143734153418041704150414031)) = box27660_14_gram37_run0 := by decide +kernel

private def box27660_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram37_run0.bind (run row27660Orientation.signs 5 0x85b787b1b193b981b190))).map Grid.toRows)
private def box27660_14_gram37_run32 : Option (Grid 12) := box27660_14_gram37_run32Rows.map Grid.ofRows
private theorem box27660_14_gram37_run32_eq : (box27660_14_gram37_run0.bind (run row27660Orientation.signs 5 0x85b787b1b193b981b190)) = box27660_14_gram37_run32 := by decide +kernel

private theorem box27660_14_gram37_run : box27660_14_gram35_right.bind (run row27660Orientation.signs 37 0x85b787b1b193b981b190b398b375b084b593b981b381874185418041b190b398b08481939053b091b98195408094b984b1849184b0748493819390539143734153418041704150414031) = box27660_14_gram37_run32 :=
  run_from_eq row27660Orientation.signs 32 5 0x85b787b1b193b981b190b398b375b084b593b981b381874185418041b190b398b08481939053b091b98195408094b984b1849184b0748493819390539143734153418041704150414031 box27660_14_gram37_run0_eq (box27660_14_gram37_run32_eq)

def box27660_14_gram37 : Tree 12 := .close 37 0x85b787b1b193b981b190b398b375b084b593b981b381874185418041b190b398b08481939053b091b98195408094b984b1849184b0748493819390539143734153418041704150414031
private theorem box27660_14_gram37_checked : box27660_14_gram37.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram37_run (by decide +kernel)

def box27660_14_gram35 : Tree 12 := .split 9 0x954090539540534150417031b17454717341 3 4 (190297577323193) box27660_14_gram36 box27660_14_gram37
private theorem box27660_14_gram35_checked : box27660_14_gram35.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram35_run box27660_14_gram35_left_eq box27660_14_gram35_right_eq box27660_14_gram36_checked box27660_14_gram37_checked

def box27660_14_gram31 : Tree 12 := .split 4 0x3210918484934031 1 7 (-96485009565134) box27660_14_gram32 box27660_14_gram35
private theorem box27660_14_gram31_checked : box27660_14_gram31.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram31_run box27660_14_gram31_left_eq box27660_14_gram31_right_eq box27660_14_gram32_checked box27660_14_gram35_checked

def box27660_14_gram25 : Tree 12 := .split 1 0x5471 3 4 (171265732903881) box27660_14_gram26 box27660_14_gram31
private theorem box27660_14_gram25_checked : box27660_14_gram25.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27660_14_gram25_run box27660_14_gram25_left_eq box27660_14_gram25_right_eq box27660_14_gram26_checked box27660_14_gram31_checked

private def box27660_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27660_14_gram24_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471))).map Grid.toRows)
private def box27660_14_gram38_run0 : Option (Grid 12) := box27660_14_gram38_run0Rows.map Grid.ofRows
private theorem box27660_14_gram38_run0_eq : (box27660_14_gram24_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471)) = box27660_14_gram38_run0 := by decide +kernel

private theorem box27660_14_gram38_run : box27660_14_gram24_right.bind (run row27660Orientation.signs 9 0x547171545471715454717154547171545471) = box27660_14_gram38_run0 :=
  box27660_14_gram38_run0_eq

def box27660_14_gram38 : Tree 12 := .close 9 0x547171545471715454717154547171545471
private theorem box27660_14_gram38_checked : box27660_14_gram38.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box27660_14_gram38_run (by decide +kernel)

def box27660_14_gram24 : Tree 12 := .split 0 0x0 1 7 (-73916127129659) box27660_14_gram25 box27660_14_gram38
private theorem box27660_14_gram24_checked : box27660_14_gram24.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram24_run box27660_14_gram24_left_eq box27660_14_gram24_right_eq box27660_14_gram25_checked box27660_14_gram38_checked

def box27660_14_gram18 : Tree 12 := .split 0 0x0 3 4 (133202044065256) box27660_14_gram19 box27660_14_gram24
private theorem box27660_14_gram18_checked : box27660_14_gram18.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27660_14_gram18_run box27660_14_gram18_left_eq box27660_14_gram18_right_eq box27660_14_gram19_checked box27660_14_gram24_checked

def box27660_14_gram0 : Tree 12 := .split 6 0x5021b398b5a2a15243818531 1 7 (-119053892000608) box27660_14_gram1 box27660_14_gram18
private theorem box27660_14_gram0_checked : box27660_14_gram0.checkToFrom row27660Orientation.signs (fun _ => false) box27660_14_start = true :=
  Tree.checkToFrom_split_eq box27660_14_gram0_run box27660_14_gram0_left_eq box27660_14_gram0_right_eq box27660_14_gram1_checked box27660_14_gram18_checked

def box27660_14 : CoherenceTree 12 := .box box27660_14_gram0

theorem box27660_14_checked : box27660_14.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27660Pattern) (s := row27660Orientation.signs) (cuts := row27660Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27660_14_gram0)
    box27660_14_start_eq box27660_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
