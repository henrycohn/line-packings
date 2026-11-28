module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26070_13_start : Option (Grid 12) := box26070_13_startRows.map Grid.ofRows
private theorem box26070_13_start_eq : (some (angleStart row26070Pattern row26070Cuts (208959985835573, 209329421742506))) = box26070_13_start := by decide +kernel

private def box26070_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_start.bind (run row26070Orientation.signs 10 0xa194917395718193a98397839541543143809840))).map Grid.toRows)
private def box26070_13_gram0_run0 : Option (Grid 12) := box26070_13_gram0_run0Rows.map Grid.ofRows
private theorem box26070_13_gram0_run0_eq : (box26070_13_start.bind (run row26070Orientation.signs 10 0xa194917395718193a98397839541543143809840)) = box26070_13_gram0_run0 := by decide +kernel

private theorem box26070_13_gram0_run : box26070_13_start.bind (run row26070Orientation.signs 10 0xa194917395718193a98397839541543143809840) = box26070_13_gram0_run0 :=
  box26070_13_gram0_run0_eq

private def box26070_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram0_run0 0 0 1 10 (99360455441067) false).map Grid.toRows)
private def box26070_13_gram0_left : Option (Grid 12) := box26070_13_gram0_leftRows.map Grid.ofRows
private theorem box26070_13_gram0_left_eq : splitChild? row26070Orientation.signs box26070_13_gram0_run0 0 0 1 10 (99360455441067) false = box26070_13_gram0_left := by decide +kernel

private def box26070_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram0_run0 0 0 1 10 (99360455441067) true).map Grid.toRows)
private def box26070_13_gram0_right : Option (Grid 12) := box26070_13_gram0_rightRows.map Grid.ofRows
private theorem box26070_13_gram0_right_eq : splitChild? row26070Orientation.signs box26070_13_gram0_run0 0 0 1 10 (99360455441067) true = box26070_13_gram0_right := by decide +kernel

private def box26070_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram0_left.bind (run row26070Orientation.signs 3 0x5097954154a1))).map Grid.toRows)
private def box26070_13_gram1_run0 : Option (Grid 12) := box26070_13_gram1_run0Rows.map Grid.ofRows
private theorem box26070_13_gram1_run0_eq : (box26070_13_gram0_left.bind (run row26070Orientation.signs 3 0x5097954154a1)) = box26070_13_gram1_run0 := by decide +kernel

private theorem box26070_13_gram1_run : box26070_13_gram0_left.bind (run row26070Orientation.signs 3 0x5097954154a1) = box26070_13_gram1_run0 :=
  box26070_13_gram1_run0_eq

private def box26070_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram1_run0 0 0 3 10 (-89644702536704) false).map Grid.toRows)
private def box26070_13_gram1_left : Option (Grid 12) := box26070_13_gram1_leftRows.map Grid.ofRows
private theorem box26070_13_gram1_left_eq : splitChild? row26070Orientation.signs box26070_13_gram1_run0 0 0 3 10 (-89644702536704) false = box26070_13_gram1_left := by decide +kernel

private def box26070_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram1_run0 0 0 3 10 (-89644702536704) true).map Grid.toRows)
private def box26070_13_gram1_right : Option (Grid 12) := box26070_13_gram1_rightRows.map Grid.ofRows
private theorem box26070_13_gram1_right_eq : splitChild? row26070Orientation.signs box26070_13_gram1_run0 0 0 3 10 (-89644702536704) true = box26070_13_gram1_right := by decide +kernel

private def box26070_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram1_left.bind (run row26070Orientation.signs 2 0xa395a093))).map Grid.toRows)
private def box26070_13_gram2_run0 : Option (Grid 12) := box26070_13_gram2_run0Rows.map Grid.ofRows
private theorem box26070_13_gram2_run0_eq : (box26070_13_gram1_left.bind (run row26070Orientation.signs 2 0xa395a093)) = box26070_13_gram2_run0 := by decide +kernel

private theorem box26070_13_gram2_run : box26070_13_gram1_left.bind (run row26070Orientation.signs 2 0xa395a093) = box26070_13_gram2_run0 :=
  box26070_13_gram2_run0_eq

private def box26070_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram2_run0 0 0 3 10 (-119489714102013) false).map Grid.toRows)
private def box26070_13_gram2_left : Option (Grid 12) := box26070_13_gram2_leftRows.map Grid.ofRows
private theorem box26070_13_gram2_left_eq : splitChild? row26070Orientation.signs box26070_13_gram2_run0 0 0 3 10 (-119489714102013) false = box26070_13_gram2_left := by decide +kernel

private def box26070_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram2_run0 0 0 3 10 (-119489714102013) true).map Grid.toRows)
private def box26070_13_gram2_right : Option (Grid 12) := box26070_13_gram2_rightRows.map Grid.ofRows
private theorem box26070_13_gram2_right_eq : splitChild? row26070Orientation.signs box26070_13_gram2_run0 0 0 3 10 (-119489714102013) true = box26070_13_gram2_right := by decide +kernel

private def box26070_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073))).map Grid.toRows)
private def box26070_13_gram3_run0 : Option (Grid 12) := box26070_13_gram3_run0Rows.map Grid.ofRows
private theorem box26070_13_gram3_run0_eq : (box26070_13_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073)) = box26070_13_gram3_run0 := by decide +kernel

private theorem box26070_13_gram3_run : box26070_13_gram2_left.bind (run row26070Orientation.signs 2 0xa093a073) = box26070_13_gram3_run0 :=
  box26070_13_gram3_run0_eq

def box26070_13_gram3 : Tree 12 := .close 2 0xa093a073
private theorem box26070_13_gram3_checked : box26070_13_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box26070_13_gram3_run (by decide +kernel)

private def box26070_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram2_right.bind (run row26070Orientation.signs 32 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971a94071a9a1979783917387a1408184a0a9408193408198a084a081939783807387a1408198a08193807387a198a08193807387a198a0a13087a395a390a3a073))).map Grid.toRows)
private def box26070_13_gram4_run0 : Option (Grid 12) := box26070_13_gram4_run0Rows.map Grid.ofRows
private theorem box26070_13_gram4_run0_eq : (box26070_13_gram2_right.bind (run row26070Orientation.signs 32 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971a94071a9a1979783917387a1408184a0a9408193408198a084a081939783807387a1408198a08193807387a198a08193807387a198a0a13087a395a390a3a073)) = box26070_13_gram4_run0 := by decide +kernel

private def box26070_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram4_run0.bind (run row26070Orientation.signs 19 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971))).map Grid.toRows)
private def box26070_13_gram4_run32 : Option (Grid 12) := box26070_13_gram4_run32Rows.map Grid.ofRows
private theorem box26070_13_gram4_run32_eq : (box26070_13_gram4_run0.bind (run row26070Orientation.signs 19 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971)) = box26070_13_gram4_run32 := by decide +kernel

private theorem box26070_13_gram4_run : box26070_13_gram2_right.bind (run row26070Orientation.signs 51 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971a94071a9a1979783917387a1408184a0a9408193408198a084a081939783807387a1408198a08193807387a198a08193807387a198a0a13087a395a390a3a073) = box26070_13_gram4_run32 :=
  run_from_eq row26070Orientation.signs 32 19 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971a94071a9a1979783917387a1408184a0a9408193408198a084a081939783807387a1408198a08193807387a198a08193807387a198a0a13087a395a390a3a073 box26070_13_gram4_run0_eq (box26070_13_gram4_run32_eq)

def box26070_13_gram4 : Tree 12 := .close 51 0x21b8b296b9a5b1a58193ba819571927182712170213075a971a998a7a1977093917397a1a971a94071a9a1979783917387a1408184a0a9408193408198a084a081939783807387a1408198a08193807387a198a08193807387a198a0a13087a395a390a3a073
private theorem box26070_13_gram4_checked : box26070_13_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram4_run (by decide +kernel)

def box26070_13_gram2 : Tree 12 := .split 2 0xa395a093 3 10 (-119489714102013) box26070_13_gram3 box26070_13_gram4
private theorem box26070_13_gram2_checked : box26070_13_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram2_run box26070_13_gram2_left_eq box26070_13_gram2_right_eq box26070_13_gram3_checked box26070_13_gram4_checked

private def box26070_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram1_right.bind (run row26070Orientation.signs 2 0x87a3a083))).map Grid.toRows)
private def box26070_13_gram5_run0 : Option (Grid 12) := box26070_13_gram5_run0Rows.map Grid.ofRows
private theorem box26070_13_gram5_run0_eq : (box26070_13_gram1_right.bind (run row26070Orientation.signs 2 0x87a3a083)) = box26070_13_gram5_run0 := by decide +kernel

private theorem box26070_13_gram5_run : box26070_13_gram1_right.bind (run row26070Orientation.signs 2 0x87a3a083) = box26070_13_gram5_run0 :=
  box26070_13_gram5_run0_eq

private def box26070_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram5_run0 0 0 1 10 (64069408849888) false).map Grid.toRows)
private def box26070_13_gram5_left : Option (Grid 12) := box26070_13_gram5_leftRows.map Grid.ofRows
private theorem box26070_13_gram5_left_eq : splitChild? row26070Orientation.signs box26070_13_gram5_run0 0 0 1 10 (64069408849888) false = box26070_13_gram5_left := by decide +kernel

private def box26070_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram5_run0 0 0 1 10 (64069408849888) true).map Grid.toRows)
private def box26070_13_gram5_right : Option (Grid 12) := box26070_13_gram5_rightRows.map Grid.ofRows
private theorem box26070_13_gram5_right_eq : splitChild? row26070Orientation.signs box26070_13_gram5_run0 0 0 1 10 (64069408849888) true = box26070_13_gram5_right := by decide +kernel

private def box26070_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram5_left.bind (run row26070Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box26070_13_gram6_run0 : Option (Grid 12) := box26070_13_gram6_run0Rows.map Grid.ofRows
private theorem box26070_13_gram6_run0_eq : (box26070_13_gram5_left.bind (run row26070Orientation.signs 2 0xa041a031)) = box26070_13_gram6_run0 := by decide +kernel

private theorem box26070_13_gram6_run : box26070_13_gram5_left.bind (run row26070Orientation.signs 2 0xa041a031) = box26070_13_gram6_run0 :=
  box26070_13_gram6_run0_eq

def box26070_13_gram6 : Tree 12 := .close 2 0xa041a031
private theorem box26070_13_gram6_checked : box26070_13_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box26070_13_gram6_run (by decide +kernel)

private def box26070_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram5_right.bind (run row26070Orientation.signs 8 0x30a1a031a387a083807387a1a081a051))).map Grid.toRows)
private def box26070_13_gram7_run0 : Option (Grid 12) := box26070_13_gram7_run0Rows.map Grid.ofRows
private theorem box26070_13_gram7_run0_eq : (box26070_13_gram5_right.bind (run row26070Orientation.signs 8 0x30a1a031a387a083807387a1a081a051)) = box26070_13_gram7_run0 := by decide +kernel

private theorem box26070_13_gram7_run : box26070_13_gram5_right.bind (run row26070Orientation.signs 8 0x30a1a031a387a083807387a1a081a051) = box26070_13_gram7_run0 :=
  box26070_13_gram7_run0_eq

def box26070_13_gram7 : Tree 12 := .close 8 0x30a1a031a387a083807387a1a081a051
private theorem box26070_13_gram7_checked : box26070_13_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram7_run (by decide +kernel)

def box26070_13_gram5 : Tree 12 := .split 2 0x87a3a083 1 10 (64069408849888) box26070_13_gram6 box26070_13_gram7
private theorem box26070_13_gram5_checked : box26070_13_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box26070_13_gram5_run box26070_13_gram5_left_eq box26070_13_gram5_right_eq box26070_13_gram6_checked box26070_13_gram7_checked

def box26070_13_gram1 : Tree 12 := .split 3 0x5097954154a1 3 10 (-89644702536704) box26070_13_gram2 box26070_13_gram5
private theorem box26070_13_gram1_checked : box26070_13_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram1_run box26070_13_gram1_left_eq box26070_13_gram1_right_eq box26070_13_gram2_checked box26070_13_gram5_checked

private def box26070_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram0_right.bind (run row26070Orientation.signs 3 0xb1a5ba812130))).map Grid.toRows)
private def box26070_13_gram8_run0 : Option (Grid 12) := box26070_13_gram8_run0Rows.map Grid.ofRows
private theorem box26070_13_gram8_run0_eq : (box26070_13_gram0_right.bind (run row26070Orientation.signs 3 0xb1a5ba812130)) = box26070_13_gram8_run0 := by decide +kernel

private theorem box26070_13_gram8_run : box26070_13_gram0_right.bind (run row26070Orientation.signs 3 0xb1a5ba812130) = box26070_13_gram8_run0 :=
  box26070_13_gram8_run0_eq

private def box26070_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram8_run0 0 0 3 10 (-89978033533166) false).map Grid.toRows)
private def box26070_13_gram8_left : Option (Grid 12) := box26070_13_gram8_leftRows.map Grid.ofRows
private theorem box26070_13_gram8_left_eq : splitChild? row26070Orientation.signs box26070_13_gram8_run0 0 0 3 10 (-89978033533166) false = box26070_13_gram8_left := by decide +kernel

private def box26070_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram8_run0 0 0 3 10 (-89978033533166) true).map Grid.toRows)
private def box26070_13_gram8_right : Option (Grid 12) := box26070_13_gram8_rightRows.map Grid.ofRows
private theorem box26070_13_gram8_right_eq : splitChild? row26070Orientation.signs box26070_13_gram8_run0 0 0 3 10 (-89978033533166) true = box26070_13_gram8_right := by decide +kernel

private def box26070_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093))).map Grid.toRows)
private def box26070_13_gram9_run0 : Option (Grid 12) := box26070_13_gram9_run0Rows.map Grid.ofRows
private theorem box26070_13_gram9_run0_eq : (box26070_13_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093)) = box26070_13_gram9_run0 := by decide +kernel

private theorem box26070_13_gram9_run : box26070_13_gram8_left.bind (run row26070Orientation.signs 2 0x91a3a093) = box26070_13_gram9_run0 :=
  box26070_13_gram9_run0_eq

private def box26070_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram9_run0 0 0 3 10 (-115376030841228) false).map Grid.toRows)
private def box26070_13_gram9_left : Option (Grid 12) := box26070_13_gram9_leftRows.map Grid.ofRows
private theorem box26070_13_gram9_left_eq : splitChild? row26070Orientation.signs box26070_13_gram9_run0 0 0 3 10 (-115376030841228) false = box26070_13_gram9_left := by decide +kernel

private def box26070_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram9_run0 0 0 3 10 (-115376030841228) true).map Grid.toRows)
private def box26070_13_gram9_right : Option (Grid 12) := box26070_13_gram9_rightRows.map Grid.ofRows
private theorem box26070_13_gram9_right_eq : splitChild? row26070Orientation.signs box26070_13_gram9_run0 0 0 3 10 (-115376030841228) true = box26070_13_gram9_right := by decide +kernel

private def box26070_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram9_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_13_gram10_run0 : Option (Grid 12) := box26070_13_gram10_run0Rows.map Grid.ofRows
private theorem box26070_13_gram10_run0_eq : (box26070_13_gram9_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_13_gram10_run0 := by decide +kernel

private theorem box26070_13_gram10_run : box26070_13_gram9_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_13_gram10_run0 :=
  box26070_13_gram10_run0_eq

def box26070_13_gram10 : Tree 12 := .close 1 0xa031
private theorem box26070_13_gram10_checked : box26070_13_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box26070_13_gram10_run (by decide +kernel)

private def box26070_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram9_right.bind (run row26070Orientation.signs 24 0x32712130321032712130321050a93271a940213032103271213032103271213032108073713087a395a390a370a3a073))).map Grid.toRows)
private def box26070_13_gram11_run0 : Option (Grid 12) := box26070_13_gram11_run0Rows.map Grid.ofRows
private theorem box26070_13_gram11_run0_eq : (box26070_13_gram9_right.bind (run row26070Orientation.signs 24 0x32712130321032712130321050a93271a940213032103271213032103271213032108073713087a395a390a370a3a073)) = box26070_13_gram11_run0 := by decide +kernel

private theorem box26070_13_gram11_run : box26070_13_gram9_right.bind (run row26070Orientation.signs 24 0x32712130321032712130321050a93271a940213032103271213032103271213032108073713087a395a390a370a3a073) = box26070_13_gram11_run0 :=
  box26070_13_gram11_run0_eq

private def box26070_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram11_run0 0 0 1 10 (116159114628185) false).map Grid.toRows)
private def box26070_13_gram11_left : Option (Grid 12) := box26070_13_gram11_leftRows.map Grid.ofRows
private theorem box26070_13_gram11_left_eq : splitChild? row26070Orientation.signs box26070_13_gram11_run0 0 0 1 10 (116159114628185) false = box26070_13_gram11_left := by decide +kernel

private def box26070_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram11_run0 0 0 1 10 (116159114628185) true).map Grid.toRows)
private def box26070_13_gram11_right : Option (Grid 12) := box26070_13_gram11_rightRows.map Grid.ofRows
private theorem box26070_13_gram11_right_eq : splitChild? row26070Orientation.signs box26070_13_gram11_run0 0 0 1 10 (116159114628185) true = box26070_13_gram11_right := by decide +kernel

private def box26070_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram11_left.bind (run row26070Orientation.signs 12 0xba8181939840405195412130321054a150a1327121303210))).map Grid.toRows)
private def box26070_13_gram12_run0 : Option (Grid 12) := box26070_13_gram12_run0Rows.map Grid.ofRows
private theorem box26070_13_gram12_run0_eq : (box26070_13_gram11_left.bind (run row26070Orientation.signs 12 0xba8181939840405195412130321054a150a1327121303210)) = box26070_13_gram12_run0 := by decide +kernel

private theorem box26070_13_gram12_run : box26070_13_gram11_left.bind (run row26070Orientation.signs 12 0xba8181939840405195412130321054a150a1327121303210) = box26070_13_gram12_run0 :=
  box26070_13_gram12_run0_eq

private def box26070_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram12_run0 0 0 3 10 (-102677032187197) false).map Grid.toRows)
private def box26070_13_gram12_left : Option (Grid 12) := box26070_13_gram12_leftRows.map Grid.ofRows
private theorem box26070_13_gram12_left_eq : splitChild? row26070Orientation.signs box26070_13_gram12_run0 0 0 3 10 (-102677032187197) false = box26070_13_gram12_left := by decide +kernel

private def box26070_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram12_run0 0 0 3 10 (-102677032187197) true).map Grid.toRows)
private def box26070_13_gram12_right : Option (Grid 12) := box26070_13_gram12_rightRows.map Grid.ofRows
private theorem box26070_13_gram12_right_eq : splitChild? row26070Orientation.signs box26070_13_gram12_run0 0 0 3 10 (-102677032187197) true = box26070_13_gram12_right := by decide +kernel

private def box26070_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram12_left.bind (run row26070Orientation.signs 1 0xa931))).map Grid.toRows)
private def box26070_13_gram13_run0 : Option (Grid 12) := box26070_13_gram13_run0Rows.map Grid.ofRows
private theorem box26070_13_gram13_run0_eq : (box26070_13_gram12_left.bind (run row26070Orientation.signs 1 0xa931)) = box26070_13_gram13_run0 := by decide +kernel

private theorem box26070_13_gram13_run : box26070_13_gram12_left.bind (run row26070Orientation.signs 1 0xa931) = box26070_13_gram13_run0 :=
  box26070_13_gram13_run0_eq

def box26070_13_gram13 : Tree 12 := .close 1 0xa931
private theorem box26070_13_gram13_checked : box26070_13_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box26070_13_gram13_run (by decide +kernel)

private def box26070_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram12_right.bind (run row26070Orientation.signs 16 0xa073709292b6b9a597839873b2818271a940713098a387a395a390a370a3a073))).map Grid.toRows)
private def box26070_13_gram14_run0 : Option (Grid 12) := box26070_13_gram14_run0Rows.map Grid.ofRows
private theorem box26070_13_gram14_run0_eq : (box26070_13_gram12_right.bind (run row26070Orientation.signs 16 0xa073709292b6b9a597839873b2818271a940713098a387a395a390a370a3a073)) = box26070_13_gram14_run0 := by decide +kernel

private theorem box26070_13_gram14_run : box26070_13_gram12_right.bind (run row26070Orientation.signs 16 0xa073709292b6b9a597839873b2818271a940713098a387a395a390a370a3a073) = box26070_13_gram14_run0 :=
  box26070_13_gram14_run0_eq

def box26070_13_gram14 : Tree 12 := .close 16 0xa073709292b6b9a597839873b2818271a940713098a387a395a390a370a3a073
private theorem box26070_13_gram14_checked : box26070_13_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram14_run (by decide +kernel)

def box26070_13_gram12 : Tree 12 := .split 12 0xba8181939840405195412130321054a150a1327121303210 3 10 (-102677032187197) box26070_13_gram13 box26070_13_gram14
private theorem box26070_13_gram12_checked : box26070_13_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram12_run box26070_13_gram12_left_eq box26070_13_gram12_right_eq box26070_13_gram13_checked box26070_13_gram14_checked

private def box26070_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram11_right.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_13_gram15_run0 : Option (Grid 12) := box26070_13_gram15_run0Rows.map Grid.ofRows
private theorem box26070_13_gram15_run0_eq : (box26070_13_gram11_right.bind (run row26070Orientation.signs 1 0xa031)) = box26070_13_gram15_run0 := by decide +kernel

private theorem box26070_13_gram15_run : box26070_13_gram11_right.bind (run row26070Orientation.signs 1 0xa031) = box26070_13_gram15_run0 :=
  box26070_13_gram15_run0_eq

def box26070_13_gram15 : Tree 12 := .close 1 0xa031
private theorem box26070_13_gram15_checked : box26070_13_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram15_run (by decide +kernel)

def box26070_13_gram11 : Tree 12 := .split 24 0x32712130321032712130321050a93271a940213032103271213032103271213032108073713087a395a390a370a3a073 1 10 (116159114628185) box26070_13_gram12 box26070_13_gram15
private theorem box26070_13_gram11_checked : box26070_13_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box26070_13_gram11_run box26070_13_gram11_left_eq box26070_13_gram11_right_eq box26070_13_gram12_checked box26070_13_gram15_checked

def box26070_13_gram9 : Tree 12 := .split 2 0x91a3a093 3 10 (-115376030841228) box26070_13_gram10 box26070_13_gram11
private theorem box26070_13_gram9_checked : box26070_13_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram9_run box26070_13_gram9_left_eq box26070_13_gram9_right_eq box26070_13_gram10_checked box26070_13_gram11_checked

private def box26070_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram8_right.bind (run row26070Orientation.signs 6 0x827121808271218082a787a3))).map Grid.toRows)
private def box26070_13_gram16_run0 : Option (Grid 12) := box26070_13_gram16_run0Rows.map Grid.ofRows
private theorem box26070_13_gram16_run0_eq : (box26070_13_gram8_right.bind (run row26070Orientation.signs 6 0x827121808271218082a787a3)) = box26070_13_gram16_run0 := by decide +kernel

private theorem box26070_13_gram16_run : box26070_13_gram8_right.bind (run row26070Orientation.signs 6 0x827121808271218082a787a3) = box26070_13_gram16_run0 :=
  box26070_13_gram16_run0_eq

private def box26070_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram16_run0 0 0 1 10 (134651502032245) false).map Grid.toRows)
private def box26070_13_gram16_left : Option (Grid 12) := box26070_13_gram16_leftRows.map Grid.ofRows
private theorem box26070_13_gram16_left_eq : splitChild? row26070Orientation.signs box26070_13_gram16_run0 0 0 1 10 (134651502032245) false = box26070_13_gram16_left := by decide +kernel

private def box26070_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram16_run0 0 0 1 10 (134651502032245) true).map Grid.toRows)
private def box26070_13_gram16_right : Option (Grid 12) := box26070_13_gram16_rightRows.map Grid.ofRows
private theorem box26070_13_gram16_right_eq : splitChild? row26070Orientation.signs box26070_13_gram16_run0 0 0 1 10 (134651502032245) true = box26070_13_gram16_right := by decide +kernel

private theorem box26070_13_gram17_run : box26070_13_gram16_left.bind (run row26070Orientation.signs 0 0x0) = box26070_13_gram16_left :=
  run_from_zero row26070Orientation.signs 0 box26070_13_gram16_left

private def box26070_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram16_left 0 0 3 10 (-59378197895938) false).map Grid.toRows)
private def box26070_13_gram17_left : Option (Grid 12) := box26070_13_gram17_leftRows.map Grid.ofRows
private theorem box26070_13_gram17_left_eq : splitChild? row26070Orientation.signs box26070_13_gram16_left 0 0 3 10 (-59378197895938) false = box26070_13_gram17_left := by decide +kernel

private def box26070_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram16_left 0 0 3 10 (-59378197895938) true).map Grid.toRows)
private def box26070_13_gram17_right : Option (Grid 12) := box26070_13_gram17_rightRows.map Grid.ofRows
private theorem box26070_13_gram17_right_eq : splitChild? row26070Orientation.signs box26070_13_gram16_left 0 0 3 10 (-59378197895938) true = box26070_13_gram17_right := by decide +kernel

private def box26070_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram17_left.bind (run row26070Orientation.signs 10 0x827121809173827121808193978398a387a3a093))).map Grid.toRows)
private def box26070_13_gram18_run0 : Option (Grid 12) := box26070_13_gram18_run0Rows.map Grid.ofRows
private theorem box26070_13_gram18_run0_eq : (box26070_13_gram17_left.bind (run row26070Orientation.signs 10 0x827121809173827121808193978398a387a3a093)) = box26070_13_gram18_run0 := by decide +kernel

private theorem box26070_13_gram18_run : box26070_13_gram17_left.bind (run row26070Orientation.signs 10 0x827121809173827121808193978398a387a3a093) = box26070_13_gram18_run0 :=
  box26070_13_gram18_run0_eq

private def box26070_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram18_run0 0 0 1 10 (117005978736656) false).map Grid.toRows)
private def box26070_13_gram18_left : Option (Grid 12) := box26070_13_gram18_leftRows.map Grid.ofRows
private theorem box26070_13_gram18_left_eq : splitChild? row26070Orientation.signs box26070_13_gram18_run0 0 0 1 10 (117005978736656) false = box26070_13_gram18_left := by decide +kernel

private def box26070_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram18_run0 0 0 1 10 (117005978736656) true).map Grid.toRows)
private def box26070_13_gram18_right : Option (Grid 12) := box26070_13_gram18_rightRows.map Grid.ofRows
private theorem box26070_13_gram18_right_eq : splitChild? row26070Orientation.signs box26070_13_gram18_run0 0 0 1 10 (117005978736656) true = box26070_13_gram18_right := by decide +kernel

private def box26070_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram18_left.bind (run row26070Orientation.signs 3 0x5097954154a1))).map Grid.toRows)
private def box26070_13_gram19_run0 : Option (Grid 12) := box26070_13_gram19_run0Rows.map Grid.ofRows
private theorem box26070_13_gram19_run0_eq : (box26070_13_gram18_left.bind (run row26070Orientation.signs 3 0x5097954154a1)) = box26070_13_gram19_run0 := by decide +kernel

private theorem box26070_13_gram19_run : box26070_13_gram18_left.bind (run row26070Orientation.signs 3 0x5097954154a1) = box26070_13_gram19_run0 :=
  box26070_13_gram19_run0_eq

private def box26070_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram19_run0 0 0 3 10 (-74678115714552) false).map Grid.toRows)
private def box26070_13_gram19_left : Option (Grid 12) := box26070_13_gram19_leftRows.map Grid.ofRows
private theorem box26070_13_gram19_left_eq : splitChild? row26070Orientation.signs box26070_13_gram19_run0 0 0 3 10 (-74678115714552) false = box26070_13_gram19_left := by decide +kernel

private def box26070_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram19_run0 0 0 3 10 (-74678115714552) true).map Grid.toRows)
private def box26070_13_gram19_right : Option (Grid 12) := box26070_13_gram19_rightRows.map Grid.ofRows
private theorem box26070_13_gram19_right_eq : splitChild? row26070Orientation.signs box26070_13_gram19_run0 0 0 3 10 (-74678115714552) true = box26070_13_gram19_right := by decide +kernel

private def box26070_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram19_left.bind (run row26070Orientation.signs 18 0x2180b281a281827195412180a940917381939783405198a387a395a390a370a3a093a073))).map Grid.toRows)
private def box26070_13_gram20_run0 : Option (Grid 12) := box26070_13_gram20_run0Rows.map Grid.ofRows
private theorem box26070_13_gram20_run0_eq : (box26070_13_gram19_left.bind (run row26070Orientation.signs 18 0x2180b281a281827195412180a940917381939783405198a387a395a390a370a3a093a073)) = box26070_13_gram20_run0 := by decide +kernel

private theorem box26070_13_gram20_run : box26070_13_gram19_left.bind (run row26070Orientation.signs 18 0x2180b281a281827195412180a940917381939783405198a387a395a390a370a3a093a073) = box26070_13_gram20_run0 :=
  box26070_13_gram20_run0_eq

private def box26070_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram20_run0 0 0 1 10 (108183217088861) false).map Grid.toRows)
private def box26070_13_gram20_left : Option (Grid 12) := box26070_13_gram20_leftRows.map Grid.ofRows
private theorem box26070_13_gram20_left_eq : splitChild? row26070Orientation.signs box26070_13_gram20_run0 0 0 1 10 (108183217088861) false = box26070_13_gram20_left := by decide +kernel

private def box26070_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_13_gram20_run0 0 0 1 10 (108183217088861) true).map Grid.toRows)
private def box26070_13_gram20_right : Option (Grid 12) := box26070_13_gram20_rightRows.map Grid.ofRows
private theorem box26070_13_gram20_right_eq : splitChild? row26070Orientation.signs box26070_13_gram20_run0 0 0 1 10 (108183217088861) true = box26070_13_gram20_right := by decide +kernel

private def box26070_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram20_left.bind (run row26070Orientation.signs 28 0xb29792b6b296b9a5b962b281a97182719541ba2192a0a29021807130b7a892b6b296b9a580a370a3917397a154a192a1ba81a971a271a031))).map Grid.toRows)
private def box26070_13_gram21_run0 : Option (Grid 12) := box26070_13_gram21_run0Rows.map Grid.ofRows
private theorem box26070_13_gram21_run0_eq : (box26070_13_gram20_left.bind (run row26070Orientation.signs 28 0xb29792b6b296b9a5b962b281a97182719541ba2192a0a29021807130b7a892b6b296b9a580a370a3917397a154a192a1ba81a971a271a031)) = box26070_13_gram21_run0 := by decide +kernel

private theorem box26070_13_gram21_run : box26070_13_gram20_left.bind (run row26070Orientation.signs 28 0xb29792b6b296b9a5b962b281a97182719541ba2192a0a29021807130b7a892b6b296b9a580a370a3917397a154a192a1ba81a971a271a031) = box26070_13_gram21_run0 :=
  box26070_13_gram21_run0_eq

def box26070_13_gram21 : Tree 12 := .close 28 0xb29792b6b296b9a5b962b281a97182719541ba2192a0a29021807130b7a892b6b296b9a580a370a3917397a154a192a1ba81a971a271a031
private theorem box26070_13_gram21_checked : box26070_13_gram21.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box26070_13_gram21_run (by decide +kernel)

private def box26070_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram20_right.bind (run row26070Orientation.signs 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81))).map Grid.toRows)
private def box26070_13_gram22_run0 : Option (Grid 12) := box26070_13_gram22_run0Rows.map Grid.ofRows
private theorem box26070_13_gram22_run0_eq : (box26070_13_gram20_right.bind (run row26070Orientation.signs 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81)) = box26070_13_gram22_run0 := by decide +kernel

private theorem box26070_13_gram22_run : box26070_13_gram20_right.bind (run row26070Orientation.signs 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81) = box26070_13_gram22_run0 :=
  box26070_13_gram22_run0_eq

def box26070_13_gram22 : Tree 12 := .close 10 0x709292b6b9a5ba81b2819541b1a591a454a1ba81
private theorem box26070_13_gram22_checked : box26070_13_gram22.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram22_run (by decide +kernel)

def box26070_13_gram20 : Tree 12 := .split 18 0x2180b281a281827195412180a940917381939783405198a387a395a390a370a3a093a073 1 10 (108183217088861) box26070_13_gram21 box26070_13_gram22
private theorem box26070_13_gram20_checked : box26070_13_gram20.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram20_run box26070_13_gram20_left_eq box26070_13_gram20_right_eq box26070_13_gram21_checked box26070_13_gram22_checked

private def box26070_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram19_right.bind (run row26070Orientation.signs 32 0x209792b6b97595a375a390a370a39783b96253a1b781b2818271a03192802180a940a13081307130b7a870a882a7a387927698a387a390a380a3a083a2734051a0313210))).map Grid.toRows)
private def box26070_13_gram23_run0 : Option (Grid 12) := box26070_13_gram23_run0Rows.map Grid.ofRows
private theorem box26070_13_gram23_run0_eq : (box26070_13_gram19_right.bind (run row26070Orientation.signs 32 0x209792b6b97595a375a390a370a39783b96253a1b781b2818271a03192802180a940a13081307130b7a870a882a7a387927698a387a390a380a3a083a2734051a0313210)) = box26070_13_gram23_run0 := by decide +kernel

private def box26070_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram23_run0.bind (run row26070Orientation.signs 2 0x209792b6))).map Grid.toRows)
private def box26070_13_gram23_run32 : Option (Grid 12) := box26070_13_gram23_run32Rows.map Grid.ofRows
private theorem box26070_13_gram23_run32_eq : (box26070_13_gram23_run0.bind (run row26070Orientation.signs 2 0x209792b6)) = box26070_13_gram23_run32 := by decide +kernel

private theorem box26070_13_gram23_run : box26070_13_gram19_right.bind (run row26070Orientation.signs 34 0x209792b6b97595a375a390a370a39783b96253a1b781b2818271a03192802180a940a13081307130b7a870a882a7a387927698a387a390a380a3a083a2734051a0313210) = box26070_13_gram23_run32 :=
  run_from_eq row26070Orientation.signs 32 2 0x209792b6b97595a375a390a370a39783b96253a1b781b2818271a03192802180a940a13081307130b7a870a882a7a387927698a387a390a380a3a083a2734051a0313210 box26070_13_gram23_run0_eq (box26070_13_gram23_run32_eq)

def box26070_13_gram23 : Tree 12 := .close 34 0x209792b6b97595a375a390a370a39783b96253a1b781b2818271a03192802180a940a13081307130b7a870a882a7a387927698a387a390a380a3a083a2734051a0313210
private theorem box26070_13_gram23_checked : box26070_13_gram23.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram23_run (by decide +kernel)

def box26070_13_gram19 : Tree 12 := .split 3 0x5097954154a1 3 10 (-74678115714552) box26070_13_gram20 box26070_13_gram23
private theorem box26070_13_gram19_checked : box26070_13_gram19.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram19_run box26070_13_gram19_left_eq box26070_13_gram19_right_eq box26070_13_gram20_checked box26070_13_gram23_checked

private def box26070_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram18_right.bind (run row26070Orientation.signs 18 0x98328271327198419231982182903210219792b6b2968193b281b971b7a8b1a591a4ba81))).map Grid.toRows)
private def box26070_13_gram24_run0 : Option (Grid 12) := box26070_13_gram24_run0Rows.map Grid.ofRows
private theorem box26070_13_gram24_run0_eq : (box26070_13_gram18_right.bind (run row26070Orientation.signs 18 0x98328271327198419231982182903210219792b6b2968193b281b971b7a8b1a591a4ba81)) = box26070_13_gram24_run0 := by decide +kernel

private theorem box26070_13_gram24_run : box26070_13_gram18_right.bind (run row26070Orientation.signs 18 0x98328271327198419231982182903210219792b6b2968193b281b971b7a8b1a591a4ba81) = box26070_13_gram24_run0 :=
  box26070_13_gram24_run0_eq

def box26070_13_gram24 : Tree 12 := .close 18 0x98328271327198419231982182903210219792b6b2968193b281b971b7a8b1a591a4ba81
private theorem box26070_13_gram24_checked : box26070_13_gram24.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram24_run (by decide +kernel)

def box26070_13_gram18 : Tree 12 := .split 10 0x827121809173827121808193978398a387a3a093 1 10 (117005978736656) box26070_13_gram19 box26070_13_gram24
private theorem box26070_13_gram18_checked : box26070_13_gram18.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram18_run box26070_13_gram18_left_eq box26070_13_gram18_right_eq box26070_13_gram19_checked box26070_13_gram24_checked

private def box26070_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram17_right.bind (run row26070Orientation.signs 1 0xa873))).map Grid.toRows)
private def box26070_13_gram25_run0 : Option (Grid 12) := box26070_13_gram25_run0Rows.map Grid.ofRows
private theorem box26070_13_gram25_run0_eq : (box26070_13_gram17_right.bind (run row26070Orientation.signs 1 0xa873)) = box26070_13_gram25_run0 := by decide +kernel

private theorem box26070_13_gram25_run : box26070_13_gram17_right.bind (run row26070Orientation.signs 1 0xa873) = box26070_13_gram25_run0 :=
  box26070_13_gram25_run0_eq

def box26070_13_gram25 : Tree 12 := .close 1 0xa873
private theorem box26070_13_gram25_checked : box26070_13_gram25.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram25_run (by decide +kernel)

def box26070_13_gram17 : Tree 12 := .split 0 0x0 3 10 (-59378197895938) box26070_13_gram18 box26070_13_gram25
private theorem box26070_13_gram17_checked : box26070_13_gram17.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box26070_13_gram17_run box26070_13_gram17_left_eq box26070_13_gram17_right_eq box26070_13_gram18_checked box26070_13_gram25_checked

private def box26070_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_13_gram16_right.bind (run row26070Orientation.signs 11 0xb296b281b971927182712180b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_13_gram26_run0 : Option (Grid 12) := box26070_13_gram26_run0Rows.map Grid.ofRows
private theorem box26070_13_gram26_run0_eq : (box26070_13_gram16_right.bind (run row26070Orientation.signs 11 0xb296b281b971927182712180b7a8b1a591a487a1ba81)) = box26070_13_gram26_run0 := by decide +kernel

private theorem box26070_13_gram26_run : box26070_13_gram16_right.bind (run row26070Orientation.signs 11 0xb296b281b971927182712180b7a8b1a591a487a1ba81) = box26070_13_gram26_run0 :=
  box26070_13_gram26_run0_eq

def box26070_13_gram26 : Tree 12 := .close 11 0xb296b281b971927182712180b7a8b1a591a487a1ba81
private theorem box26070_13_gram26_checked : box26070_13_gram26.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box26070_13_gram26_run (by decide +kernel)

def box26070_13_gram16 : Tree 12 := .split 6 0x827121808271218082a787a3 1 10 (134651502032245) box26070_13_gram17 box26070_13_gram26
private theorem box26070_13_gram16_checked : box26070_13_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box26070_13_gram16_run box26070_13_gram16_left_eq box26070_13_gram16_right_eq box26070_13_gram17_checked box26070_13_gram26_checked

def box26070_13_gram8 : Tree 12 := .split 3 0xb1a5ba812130 3 10 (-89978033533166) box26070_13_gram9 box26070_13_gram16
private theorem box26070_13_gram8_checked : box26070_13_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_13_gram8_run box26070_13_gram8_left_eq box26070_13_gram8_right_eq box26070_13_gram9_checked box26070_13_gram16_checked

def box26070_13_gram0 : Tree 12 := .split 10 0xa194917395718193a98397839541543143809840 1 10 (99360455441067) box26070_13_gram1 box26070_13_gram8
private theorem box26070_13_gram0_checked : box26070_13_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_13_start = true :=
  Tree.checkToFrom_split_eq box26070_13_gram0_run box26070_13_gram0_left_eq box26070_13_gram0_right_eq box26070_13_gram1_checked box26070_13_gram8_checked

def box26070_13 : CoherenceTree 12 := .box box26070_13_gram0

theorem box26070_13_checked : box26070_13.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26070_13_gram0)
    box26070_13_start_eq box26070_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
