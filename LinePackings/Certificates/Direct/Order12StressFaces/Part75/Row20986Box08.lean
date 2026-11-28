module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20986_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20986Pattern row20986Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box20986_8_start : Option (Grid 12) := box20986_8_startRows.map Grid.ofRows
private theorem box20986_8_start_eq : (some (angleStart row20986Pattern row20986Cuts (209329421742506, 209698857649439))) = box20986_8_start := by decide +kernel

private def box20986_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_start.bind (run row20986Orientation.signs 25 0x823021303210b0838043845321535481845354815471b4758475b375b1757154b27392739753326076406340614021406310))).map Grid.toRows)
private def box20986_8_gram0_run0 : Option (Grid 12) := box20986_8_gram0_run0Rows.map Grid.ofRows
private theorem box20986_8_gram0_run0_eq : (box20986_8_start.bind (run row20986Orientation.signs 25 0x823021303210b0838043845321535481845354815471b4758475b375b1757154b27392739753326076406340614021406310)) = box20986_8_gram0_run0 := by decide +kernel

private theorem box20986_8_gram0_run : box20986_8_start.bind (run row20986Orientation.signs 25 0x823021303210b0838043845321535481845354815471b4758475b375b1757154b27392739753326076406340614021406310) = box20986_8_gram0_run0 :=
  box20986_8_gram0_run0_eq

private def box20986_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram0_run0 0 0 0 11 (93339354396123) false).map Grid.toRows)
private def box20986_8_gram0_left : Option (Grid 12) := box20986_8_gram0_leftRows.map Grid.ofRows
private theorem box20986_8_gram0_left_eq : splitChild? row20986Orientation.signs box20986_8_gram0_run0 0 0 0 11 (93339354396123) false = box20986_8_gram0_left := by decide +kernel

private def box20986_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram0_run0 0 0 0 11 (93339354396123) true).map Grid.toRows)
private def box20986_8_gram0_right : Option (Grid 12) := box20986_8_gram0_rightRows.map Grid.ofRows
private theorem box20986_8_gram0_right_eq : splitChild? row20986Orientation.signs box20986_8_gram0_run0 0 0 0 11 (93339354396123) true = box20986_8_gram0_right := by decide +kernel

private def box20986_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram0_left.bind (run row20986Orientation.signs 17 0x703250213210b573215321303210215321303210215321303210a0b8215321303210))).map Grid.toRows)
private def box20986_8_gram1_run0 : Option (Grid 12) := box20986_8_gram1_run0Rows.map Grid.ofRows
private theorem box20986_8_gram1_run0_eq : (box20986_8_gram0_left.bind (run row20986Orientation.signs 17 0x703250213210b573215321303210215321303210215321303210a0b8215321303210)) = box20986_8_gram1_run0 := by decide +kernel

private theorem box20986_8_gram1_run : box20986_8_gram0_left.bind (run row20986Orientation.signs 17 0x703250213210b573215321303210215321303210215321303210a0b8215321303210) = box20986_8_gram1_run0 :=
  box20986_8_gram1_run0_eq

private def box20986_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram1_run0 0 0 0 11 (35159602769465) false).map Grid.toRows)
private def box20986_8_gram1_left : Option (Grid 12) := box20986_8_gram1_leftRows.map Grid.ofRows
private theorem box20986_8_gram1_left_eq : splitChild? row20986Orientation.signs box20986_8_gram1_run0 0 0 0 11 (35159602769465) false = box20986_8_gram1_left := by decide +kernel

private def box20986_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram1_run0 0 0 0 11 (35159602769465) true).map Grid.toRows)
private def box20986_8_gram1_right : Option (Grid 12) := box20986_8_gram1_rightRows.map Grid.ofRows
private theorem box20986_8_gram1_right_eq : splitChild? row20986Orientation.signs box20986_8_gram1_run0 0 0 0 11 (35159602769465) true = box20986_8_gram1_right := by decide +kernel

private def box20986_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430))).map Grid.toRows)
private def box20986_8_gram2_run0 : Option (Grid 12) := box20986_8_gram2_run0Rows.map Grid.ofRows
private theorem box20986_8_gram2_run0_eq : (box20986_8_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430)) = box20986_8_gram2_run0 := by decide +kernel

private theorem box20986_8_gram2_run : box20986_8_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430) = box20986_8_gram2_run0 :=
  box20986_8_gram2_run0_eq

def box20986_8_gram2 : Tree 12 := .close 4 0xb593b540b340b430
private theorem box20986_8_gram2_checked : box20986_8_gram2.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram2_run (by decide +kernel)

private def box20986_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram1_right.bind (run row20986Orientation.signs 14 0xb674a0b3a3b8b385b593b385b593a083a3b8b385b593b640b340b430))).map Grid.toRows)
private def box20986_8_gram3_run0 : Option (Grid 12) := box20986_8_gram3_run0Rows.map Grid.ofRows
private theorem box20986_8_gram3_run0_eq : (box20986_8_gram1_right.bind (run row20986Orientation.signs 14 0xb674a0b3a3b8b385b593b385b593a083a3b8b385b593b640b340b430)) = box20986_8_gram3_run0 := by decide +kernel

private theorem box20986_8_gram3_run : box20986_8_gram1_right.bind (run row20986Orientation.signs 14 0xb674a0b3a3b8b385b593b385b593a083a3b8b385b593b640b340b430) = box20986_8_gram3_run0 :=
  box20986_8_gram3_run0_eq

private def box20986_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram3_run0 0 0 0 7 (81092104722880) false).map Grid.toRows)
private def box20986_8_gram3_left : Option (Grid 12) := box20986_8_gram3_leftRows.map Grid.ofRows
private theorem box20986_8_gram3_left_eq : splitChild? row20986Orientation.signs box20986_8_gram3_run0 0 0 0 7 (81092104722880) false = box20986_8_gram3_left := by decide +kernel

private def box20986_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram3_run0 0 0 0 7 (81092104722880) true).map Grid.toRows)
private def box20986_8_gram3_right : Option (Grid 12) := box20986_8_gram3_rightRows.map Grid.ofRows
private theorem box20986_8_gram3_right_eq : splitChild? row20986Orientation.signs box20986_8_gram3_run0 0 0 0 7 (81092104722880) true = box20986_8_gram3_right := by decide +kernel

private def box20986_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram3_left.bind (run row20986Orientation.signs 4 0x7541547075407130))).map Grid.toRows)
private def box20986_8_gram4_run0 : Option (Grid 12) := box20986_8_gram4_run0Rows.map Grid.ofRows
private theorem box20986_8_gram4_run0_eq : (box20986_8_gram3_left.bind (run row20986Orientation.signs 4 0x7541547075407130)) = box20986_8_gram4_run0 := by decide +kernel

private theorem box20986_8_gram4_run : box20986_8_gram3_left.bind (run row20986Orientation.signs 4 0x7541547075407130) = box20986_8_gram4_run0 :=
  box20986_8_gram4_run0_eq

def box20986_8_gram4 : Tree 12 := .close 4 0x7541547075407130
private theorem box20986_8_gram4_checked : box20986_8_gram4.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram4_run (by decide +kernel)

private def box20986_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram3_right.bind (run row20986Orientation.signs 26 0x60bab67060bab67060bab6a0b67060bab67060bab67060bab6a0b67060bab67060bab67060bab67060bab67060bab6a0b6707640))).map Grid.toRows)
private def box20986_8_gram5_run0 : Option (Grid 12) := box20986_8_gram5_run0Rows.map Grid.ofRows
private theorem box20986_8_gram5_run0_eq : (box20986_8_gram3_right.bind (run row20986Orientation.signs 26 0x60bab67060bab67060bab6a0b67060bab67060bab67060bab6a0b67060bab67060bab67060bab67060bab67060bab6a0b6707640)) = box20986_8_gram5_run0 := by decide +kernel

private theorem box20986_8_gram5_run : box20986_8_gram3_right.bind (run row20986Orientation.signs 26 0x60bab67060bab67060bab6a0b67060bab67060bab67060bab6a0b67060bab67060bab67060bab67060bab67060bab6a0b6707640) = box20986_8_gram5_run0 :=
  box20986_8_gram5_run0_eq

private def box20986_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram5_run0 0 0 0 11 (64249478582794) false).map Grid.toRows)
private def box20986_8_gram5_left : Option (Grid 12) := box20986_8_gram5_leftRows.map Grid.ofRows
private theorem box20986_8_gram5_left_eq : splitChild? row20986Orientation.signs box20986_8_gram5_run0 0 0 0 11 (64249478582794) false = box20986_8_gram5_left := by decide +kernel

private def box20986_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram5_run0 0 0 0 11 (64249478582794) true).map Grid.toRows)
private def box20986_8_gram5_right : Option (Grid 12) := box20986_8_gram5_rightRows.map Grid.ofRows
private theorem box20986_8_gram5_right_eq : splitChild? row20986Orientation.signs box20986_8_gram5_run0 0 0 0 11 (64249478582794) true = box20986_8_gram5_right := by decide +kernel

private def box20986_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram5_left.bind (run row20986Orientation.signs 4 0xb0a6a0b3b640b430))).map Grid.toRows)
private def box20986_8_gram6_run0 : Option (Grid 12) := box20986_8_gram6_run0Rows.map Grid.ofRows
private theorem box20986_8_gram6_run0_eq : (box20986_8_gram5_left.bind (run row20986Orientation.signs 4 0xb0a6a0b3b640b430)) = box20986_8_gram6_run0 := by decide +kernel

private theorem box20986_8_gram6_run : box20986_8_gram5_left.bind (run row20986Orientation.signs 4 0xb0a6a0b3b640b430) = box20986_8_gram6_run0 :=
  box20986_8_gram6_run0_eq

def box20986_8_gram6 : Tree 12 := .close 4 0xb0a6a0b3b640b430
private theorem box20986_8_gram6_checked : box20986_8_gram6.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram6_run (by decide +kernel)

private def box20986_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram5_right.bind (run row20986Orientation.signs 7 0x60baa0b6b0a6607276b0b6a0b670))).map Grid.toRows)
private def box20986_8_gram7_run0 : Option (Grid 12) := box20986_8_gram7_run0Rows.map Grid.ofRows
private theorem box20986_8_gram7_run0_eq : (box20986_8_gram5_right.bind (run row20986Orientation.signs 7 0x60baa0b6b0a6607276b0b6a0b670)) = box20986_8_gram7_run0 := by decide +kernel

private theorem box20986_8_gram7_run : box20986_8_gram5_right.bind (run row20986Orientation.signs 7 0x60baa0b6b0a6607276b0b6a0b670) = box20986_8_gram7_run0 :=
  box20986_8_gram7_run0_eq

def box20986_8_gram7 : Tree 12 := .close 7 0x60baa0b6b0a6607276b0b6a0b670
private theorem box20986_8_gram7_checked : box20986_8_gram7.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box20986_8_gram7_run (by decide +kernel)

def box20986_8_gram5 : Tree 12 := .split 26 0x60bab67060bab67060bab6a0b67060bab67060bab67060bab6a0b67060bab67060bab67060bab67060bab67060bab6a0b6707640 0 11 (64249478582794) box20986_8_gram6 box20986_8_gram7
private theorem box20986_8_gram5_checked : box20986_8_gram5.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram5_run box20986_8_gram5_left_eq box20986_8_gram5_right_eq box20986_8_gram6_checked box20986_8_gram7_checked

def box20986_8_gram3 : Tree 12 := .split 14 0xb674a0b3a3b8b385b593b385b593a083a3b8b385b593b640b340b430 0 7 (81092104722880) box20986_8_gram4 box20986_8_gram5
private theorem box20986_8_gram3_checked : box20986_8_gram3.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram3_run box20986_8_gram3_left_eq box20986_8_gram3_right_eq box20986_8_gram4_checked box20986_8_gram5_checked

def box20986_8_gram1 : Tree 12 := .split 17 0x703250213210b573215321303210215321303210215321303210a0b8215321303210 0 11 (35159602769465) box20986_8_gram2 box20986_8_gram3
private theorem box20986_8_gram1_checked : box20986_8_gram1.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box20986_8_gram1_run box20986_8_gram1_left_eq box20986_8_gram1_right_eq box20986_8_gram2_checked box20986_8_gram3_checked

private def box20986_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram0_right.bind (run row20986Orientation.signs 12 0x502121303210215370322130321021532130321021533210))).map Grid.toRows)
private def box20986_8_gram8_run0 : Option (Grid 12) := box20986_8_gram8_run0Rows.map Grid.ofRows
private theorem box20986_8_gram8_run0_eq : (box20986_8_gram0_right.bind (run row20986Orientation.signs 12 0x502121303210215370322130321021532130321021533210)) = box20986_8_gram8_run0 := by decide +kernel

private theorem box20986_8_gram8_run : box20986_8_gram0_right.bind (run row20986Orientation.signs 12 0x502121303210215370322130321021532130321021533210) = box20986_8_gram8_run0 :=
  box20986_8_gram8_run0_eq

private def box20986_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram8_run0 0 0 0 11 (151519106022781) false).map Grid.toRows)
private def box20986_8_gram8_left : Option (Grid 12) := box20986_8_gram8_leftRows.map Grid.ofRows
private theorem box20986_8_gram8_left_eq : splitChild? row20986Orientation.signs box20986_8_gram8_run0 0 0 0 11 (151519106022781) false = box20986_8_gram8_left := by decide +kernel

private def box20986_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram8_run0 0 0 0 11 (151519106022781) true).map Grid.toRows)
private def box20986_8_gram8_right : Option (Grid 12) := box20986_8_gram8_rightRows.map Grid.ofRows
private theorem box20986_8_gram8_right_eq : splitChild? row20986Orientation.signs box20986_8_gram8_run0 0 0 0 11 (151519106022781) true = box20986_8_gram8_right := by decide +kernel

private theorem box20986_8_gram9_run : box20986_8_gram8_left.bind (run row20986Orientation.signs 0 0x0) = box20986_8_gram8_left :=
  run_from_zero row20986Orientation.signs 0 box20986_8_gram8_left

private def box20986_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram8_left 0 0 0 7 (81092104722880) false).map Grid.toRows)
private def box20986_8_gram9_left : Option (Grid 12) := box20986_8_gram9_leftRows.map Grid.ofRows
private theorem box20986_8_gram9_left_eq : splitChild? row20986Orientation.signs box20986_8_gram8_left 0 0 0 7 (81092104722880) false = box20986_8_gram9_left := by decide +kernel

private def box20986_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram8_left 0 0 0 7 (81092104722880) true).map Grid.toRows)
private def box20986_8_gram9_right : Option (Grid 12) := box20986_8_gram9_rightRows.map Grid.ofRows
private theorem box20986_8_gram9_right_eq : splitChild? row20986Orientation.signs box20986_8_gram8_left 0 0 0 7 (81092104722880) true = box20986_8_gram9_right := by decide +kernel

private def box20986_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram9_left.bind (run row20986Orientation.signs 4 0x7541547075407130))).map Grid.toRows)
private def box20986_8_gram10_run0 : Option (Grid 12) := box20986_8_gram10_run0Rows.map Grid.ofRows
private theorem box20986_8_gram10_run0_eq : (box20986_8_gram9_left.bind (run row20986Orientation.signs 4 0x7541547075407130)) = box20986_8_gram10_run0 := by decide +kernel

private theorem box20986_8_gram10_run : box20986_8_gram9_left.bind (run row20986Orientation.signs 4 0x7541547075407130) = box20986_8_gram10_run0 :=
  box20986_8_gram10_run0_eq

def box20986_8_gram10 : Tree 12 := .close 4 0x7541547075407130
private theorem box20986_8_gram10_checked : box20986_8_gram10.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram10_run (by decide +kernel)

private def box20986_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram9_right.bind (run row20986Orientation.signs 4 0xb5737364b6727640))).map Grid.toRows)
private def box20986_8_gram11_run0 : Option (Grid 12) := box20986_8_gram11_run0Rows.map Grid.ofRows
private theorem box20986_8_gram11_run0_eq : (box20986_8_gram9_right.bind (run row20986Orientation.signs 4 0xb5737364b6727640)) = box20986_8_gram11_run0 := by decide +kernel

private theorem box20986_8_gram11_run : box20986_8_gram9_right.bind (run row20986Orientation.signs 4 0xb5737364b6727640) = box20986_8_gram11_run0 :=
  box20986_8_gram11_run0_eq

private def box20986_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram11_run0 0 0 0 11 (122429230209452) false).map Grid.toRows)
private def box20986_8_gram11_left : Option (Grid 12) := box20986_8_gram11_leftRows.map Grid.ofRows
private theorem box20986_8_gram11_left_eq : splitChild? row20986Orientation.signs box20986_8_gram11_run0 0 0 0 11 (122429230209452) false = box20986_8_gram11_left := by decide +kernel

private def box20986_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram11_run0 0 0 0 11 (122429230209452) true).map Grid.toRows)
private def box20986_8_gram11_right : Option (Grid 12) := box20986_8_gram11_rightRows.map Grid.ofRows
private theorem box20986_8_gram11_right_eq : splitChild? row20986Orientation.signs box20986_8_gram11_run0 0 0 0 11 (122429230209452) true = box20986_8_gram11_right := by decide +kernel

private def box20986_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram11_left.bind (run row20986Orientation.signs 11 0xa7b9a1b897b3a0b3a083b130a3b8a0b8b385b593b340))).map Grid.toRows)
private def box20986_8_gram12_run0 : Option (Grid 12) := box20986_8_gram12_run0Rows.map Grid.ofRows
private theorem box20986_8_gram12_run0_eq : (box20986_8_gram11_left.bind (run row20986Orientation.signs 11 0xa7b9a1b897b3a0b3a083b130a3b8a0b8b385b593b340)) = box20986_8_gram12_run0 := by decide +kernel

private theorem box20986_8_gram12_run : box20986_8_gram11_left.bind (run row20986Orientation.signs 11 0xa7b9a1b897b3a0b3a083b130a3b8a0b8b385b593b340) = box20986_8_gram12_run0 :=
  box20986_8_gram12_run0_eq

private def box20986_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram12_run0 0 0 0 7 (104552296550755) false).map Grid.toRows)
private def box20986_8_gram12_left : Option (Grid 12) := box20986_8_gram12_leftRows.map Grid.ofRows
private theorem box20986_8_gram12_left_eq : splitChild? row20986Orientation.signs box20986_8_gram12_run0 0 0 0 7 (104552296550755) false = box20986_8_gram12_left := by decide +kernel

private def box20986_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram12_run0 0 0 0 7 (104552296550755) true).map Grid.toRows)
private def box20986_8_gram12_right : Option (Grid 12) := box20986_8_gram12_rightRows.map Grid.ofRows
private theorem box20986_8_gram12_right_eq : splitChild? row20986Orientation.signs box20986_8_gram12_run0 0 0 0 7 (104552296550755) true = box20986_8_gram12_right := by decide +kernel

private def box20986_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram12_left.bind (run row20986Orientation.signs 19 0xa764a7b3a463a4b0b47063baa3b8a798b38587b3b593b4715371b670b3707640734071407130))).map Grid.toRows)
private def box20986_8_gram13_run0 : Option (Grid 12) := box20986_8_gram13_run0Rows.map Grid.ofRows
private theorem box20986_8_gram13_run0_eq : (box20986_8_gram12_left.bind (run row20986Orientation.signs 19 0xa764a7b3a463a4b0b47063baa3b8a798b38587b3b593b4715371b670b3707640734071407130)) = box20986_8_gram13_run0 := by decide +kernel

private theorem box20986_8_gram13_run : box20986_8_gram12_left.bind (run row20986Orientation.signs 19 0xa764a7b3a463a4b0b47063baa3b8a798b38587b3b593b4715371b670b3707640734071407130) = box20986_8_gram13_run0 :=
  box20986_8_gram13_run0_eq

def box20986_8_gram13 : Tree 12 := .close 19 0xa764a7b3a463a4b0b47063baa3b8a798b38587b3b593b4715371b670b3707640734071407130
private theorem box20986_8_gram13_checked : box20986_8_gram13.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram13_run (by decide +kernel)

private def box20986_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram12_right.bind (run row20986Orientation.signs 16 0x10a8a1b6a0b6b1a6b6a0b6706140a1b991736072703232b0b270764071407320))).map Grid.toRows)
private def box20986_8_gram14_run0 : Option (Grid 12) := box20986_8_gram14_run0Rows.map Grid.ofRows
private theorem box20986_8_gram14_run0_eq : (box20986_8_gram12_right.bind (run row20986Orientation.signs 16 0x10a8a1b6a0b6b1a6b6a0b6706140a1b991736072703232b0b270764071407320)) = box20986_8_gram14_run0 := by decide +kernel

private theorem box20986_8_gram14_run : box20986_8_gram12_right.bind (run row20986Orientation.signs 16 0x10a8a1b6a0b6b1a6b6a0b6706140a1b991736072703232b0b270764071407320) = box20986_8_gram14_run0 :=
  box20986_8_gram14_run0_eq

def box20986_8_gram14 : Tree 12 := .close 16 0x10a8a1b6a0b6b1a6b6a0b6706140a1b991736072703232b0b270764071407320
private theorem box20986_8_gram14_checked : box20986_8_gram14.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box20986_8_gram14_run (by decide +kernel)

def box20986_8_gram12 : Tree 12 := .split 11 0xa7b9a1b897b3a0b3a083b130a3b8a0b8b385b593b340 0 7 (104552296550755) box20986_8_gram13 box20986_8_gram14
private theorem box20986_8_gram12_checked : box20986_8_gram12.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box20986_8_gram12_run box20986_8_gram12_left_eq box20986_8_gram12_right_eq box20986_8_gram13_checked box20986_8_gram14_checked

private def box20986_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram11_right.bind (run row20986Orientation.signs 2 0xb340b130))).map Grid.toRows)
private def box20986_8_gram15_run0 : Option (Grid 12) := box20986_8_gram15_run0Rows.map Grid.ofRows
private theorem box20986_8_gram15_run0_eq : (box20986_8_gram11_right.bind (run row20986Orientation.signs 2 0xb340b130)) = box20986_8_gram15_run0 := by decide +kernel

private theorem box20986_8_gram15_run : box20986_8_gram11_right.bind (run row20986Orientation.signs 2 0xb340b130) = box20986_8_gram15_run0 :=
  box20986_8_gram15_run0_eq

private def box20986_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram15_run0 0 0 0 7 (104761215295874) false).map Grid.toRows)
private def box20986_8_gram15_left : Option (Grid 12) := box20986_8_gram15_leftRows.map Grid.ofRows
private theorem box20986_8_gram15_left_eq : splitChild? row20986Orientation.signs box20986_8_gram15_run0 0 0 0 7 (104761215295874) false = box20986_8_gram15_left := by decide +kernel

private def box20986_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram15_run0 0 0 0 7 (104761215295874) true).map Grid.toRows)
private def box20986_8_gram15_right : Option (Grid 12) := box20986_8_gram15_rightRows.map Grid.ofRows
private theorem box20986_8_gram15_right_eq : splitChild? row20986Orientation.signs box20986_8_gram15_run0 0 0 0 7 (104761215295874) true = box20986_8_gram15_right := by decide +kernel

private def box20986_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram15_left.bind (run row20986Orientation.signs 32 0x40a6a076a7b5a4b5b475a0b3a793b593a593a463a06397536043543163baa5b9a7b8a3b893b853b887b5b385b593b571754187b0b670b3707640734071407130))).map Grid.toRows)
private def box20986_8_gram16_run0 : Option (Grid 12) := box20986_8_gram16_run0Rows.map Grid.ofRows
private theorem box20986_8_gram16_run0_eq : (box20986_8_gram15_left.bind (run row20986Orientation.signs 32 0x40a6a076a7b5a4b5b475a0b3a793b593a593a463a06397536043543163baa5b9a7b8a3b893b853b887b5b385b593b571754187b0b670b3707640734071407130)) = box20986_8_gram16_run0 := by decide +kernel

private theorem box20986_8_gram16_run : box20986_8_gram15_left.bind (run row20986Orientation.signs 32 0x40a6a076a7b5a4b5b475a0b3a793b593a593a463a06397536043543163baa5b9a7b8a3b893b853b887b5b385b593b571754187b0b670b3707640734071407130) = box20986_8_gram16_run0 :=
  box20986_8_gram16_run0_eq

def box20986_8_gram16 : Tree 12 := .close 32 0x40a6a076a7b5a4b5b475a0b3a793b593a593a463a06397536043543163baa5b9a7b8a3b893b853b887b5b385b593b571754187b0b670b3707640734071407130
private theorem box20986_8_gram16_checked : box20986_8_gram16.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram16_run (by decide +kernel)

private def box20986_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram15_right.bind (run row20986Orientation.signs 19 0xa5b9a1b9a1b8b5739173b1302130b3207364b270634071406140825360727032327076407320))).map Grid.toRows)
private def box20986_8_gram17_run0 : Option (Grid 12) := box20986_8_gram17_run0Rows.map Grid.ofRows
private theorem box20986_8_gram17_run0_eq : (box20986_8_gram15_right.bind (run row20986Orientation.signs 19 0xa5b9a1b9a1b8b5739173b1302130b3207364b270634071406140825360727032327076407320)) = box20986_8_gram17_run0 := by decide +kernel

private theorem box20986_8_gram17_run : box20986_8_gram15_right.bind (run row20986Orientation.signs 19 0xa5b9a1b9a1b8b5739173b1302130b3207364b270634071406140825360727032327076407320) = box20986_8_gram17_run0 :=
  box20986_8_gram17_run0_eq

private def box20986_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram17_run0 0 0 0 11 (136974168116116) false).map Grid.toRows)
private def box20986_8_gram17_left : Option (Grid 12) := box20986_8_gram17_leftRows.map Grid.ofRows
private theorem box20986_8_gram17_left_eq : splitChild? row20986Orientation.signs box20986_8_gram17_run0 0 0 0 11 (136974168116116) false = box20986_8_gram17_left := by decide +kernel

private def box20986_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram17_run0 0 0 0 11 (136974168116116) true).map Grid.toRows)
private def box20986_8_gram17_right : Option (Grid 12) := box20986_8_gram17_rightRows.map Grid.ofRows
private theorem box20986_8_gram17_right_eq : splitChild? row20986Orientation.signs box20986_8_gram17_run0 0 0 0 11 (136974168116116) true = box20986_8_gram17_right := by decide +kernel

private def box20986_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram17_left.bind (run row20986Orientation.signs 11 0x61baa1b8b1a6a1b5b593b38282b032b0b670b270b130))).map Grid.toRows)
private def box20986_8_gram18_run0 : Option (Grid 12) := box20986_8_gram18_run0Rows.map Grid.ofRows
private theorem box20986_8_gram18_run0_eq : (box20986_8_gram17_left.bind (run row20986Orientation.signs 11 0x61baa1b8b1a6a1b5b593b38282b032b0b670b270b130)) = box20986_8_gram18_run0 := by decide +kernel

private theorem box20986_8_gram18_run : box20986_8_gram17_left.bind (run row20986Orientation.signs 11 0x61baa1b8b1a6a1b5b593b38282b032b0b670b270b130) = box20986_8_gram18_run0 :=
  box20986_8_gram18_run0_eq

def box20986_8_gram18 : Tree 12 := .close 11 0x61baa1b8b1a6a1b5b593b38282b032b0b670b270b130
private theorem box20986_8_gram18_checked : box20986_8_gram18.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram18_run (by decide +kernel)

private def box20986_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram17_right.bind (run row20986Orientation.signs 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b670b270b130b320))).map Grid.toRows)
private def box20986_8_gram19_run0 : Option (Grid 12) := box20986_8_gram19_run0Rows.map Grid.ofRows
private theorem box20986_8_gram19_run0_eq : (box20986_8_gram17_right.bind (run row20986Orientation.signs 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b670b270b130b320)) = box20986_8_gram19_run0 := by decide +kernel

private theorem box20986_8_gram19_run : box20986_8_gram17_right.bind (run row20986Orientation.signs 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b670b270b130b320) = box20986_8_gram19_run0 :=
  box20986_8_gram19_run0_eq

def box20986_8_gram19 : Tree 12 := .close 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b670b270b130b320
private theorem box20986_8_gram19_checked : box20986_8_gram19.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box20986_8_gram19_run (by decide +kernel)

def box20986_8_gram17 : Tree 12 := .split 19 0xa5b9a1b9a1b8b5739173b1302130b3207364b270634071406140825360727032327076407320 0 11 (136974168116116) box20986_8_gram18 box20986_8_gram19
private theorem box20986_8_gram17_checked : box20986_8_gram17.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram17_run box20986_8_gram17_left_eq box20986_8_gram17_right_eq box20986_8_gram18_checked box20986_8_gram19_checked

def box20986_8_gram15 : Tree 12 := .split 2 0xb340b130 0 7 (104761215295874) box20986_8_gram16 box20986_8_gram17
private theorem box20986_8_gram15_checked : box20986_8_gram15.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram15_run box20986_8_gram15_left_eq box20986_8_gram15_right_eq box20986_8_gram16_checked box20986_8_gram17_checked

def box20986_8_gram11 : Tree 12 := .split 4 0xb5737364b6727640 0 11 (122429230209452) box20986_8_gram12 box20986_8_gram15
private theorem box20986_8_gram11_checked : box20986_8_gram11.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram11_run box20986_8_gram11_left_eq box20986_8_gram11_right_eq box20986_8_gram12_checked box20986_8_gram15_checked

def box20986_8_gram9 : Tree 12 := .split 0 0x0 0 7 (81092104722880) box20986_8_gram10 box20986_8_gram11
private theorem box20986_8_gram9_checked : box20986_8_gram9.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box20986_8_gram9_run box20986_8_gram9_left_eq box20986_8_gram9_right_eq box20986_8_gram10_checked box20986_8_gram11_checked

private theorem box20986_8_gram20_run : box20986_8_gram8_right.bind (run row20986Orientation.signs 0 0x0) = box20986_8_gram8_right :=
  run_from_zero row20986Orientation.signs 0 box20986_8_gram8_right

private def box20986_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram8_right 0 0 0 7 (81092104722880) false).map Grid.toRows)
private def box20986_8_gram20_left : Option (Grid 12) := box20986_8_gram20_leftRows.map Grid.ofRows
private theorem box20986_8_gram20_left_eq : splitChild? row20986Orientation.signs box20986_8_gram8_right 0 0 0 7 (81092104722880) false = box20986_8_gram20_left := by decide +kernel

private def box20986_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram8_right 0 0 0 7 (81092104722880) true).map Grid.toRows)
private def box20986_8_gram20_right : Option (Grid 12) := box20986_8_gram20_rightRows.map Grid.ofRows
private theorem box20986_8_gram20_right_eq : splitChild? row20986Orientation.signs box20986_8_gram8_right 0 0 0 7 (81092104722880) true = box20986_8_gram20_right := by decide +kernel

private def box20986_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram20_left.bind (run row20986Orientation.signs 4 0x7541547075407130))).map Grid.toRows)
private def box20986_8_gram21_run0 : Option (Grid 12) := box20986_8_gram21_run0Rows.map Grid.ofRows
private theorem box20986_8_gram21_run0_eq : (box20986_8_gram20_left.bind (run row20986Orientation.signs 4 0x7541547075407130)) = box20986_8_gram21_run0 := by decide +kernel

private theorem box20986_8_gram21_run : box20986_8_gram20_left.bind (run row20986Orientation.signs 4 0x7541547075407130) = box20986_8_gram21_run0 :=
  box20986_8_gram21_run0_eq

def box20986_8_gram21 : Tree 12 := .close 4 0x7541547075407130
private theorem box20986_8_gram21_checked : box20986_8_gram21.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram21_run (by decide +kernel)

private def box20986_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram20_right.bind (run row20986Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20986_8_gram22_run0 : Option (Grid 12) := box20986_8_gram22_run0Rows.map Grid.ofRows
private theorem box20986_8_gram22_run0_eq : (box20986_8_gram20_right.bind (run row20986Orientation.signs 2 0x73647640)) = box20986_8_gram22_run0 := by decide +kernel

private theorem box20986_8_gram22_run : box20986_8_gram20_right.bind (run row20986Orientation.signs 2 0x73647640) = box20986_8_gram22_run0 :=
  box20986_8_gram22_run0_eq

private def box20986_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram22_run0 0 0 0 11 (180608981836110) false).map Grid.toRows)
private def box20986_8_gram22_left : Option (Grid 12) := box20986_8_gram22_leftRows.map Grid.ofRows
private theorem box20986_8_gram22_left_eq : splitChild? row20986Orientation.signs box20986_8_gram22_run0 0 0 0 11 (180608981836110) false = box20986_8_gram22_left := by decide +kernel

private def box20986_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram22_run0 0 0 0 11 (180608981836110) true).map Grid.toRows)
private def box20986_8_gram22_right : Option (Grid 12) := box20986_8_gram22_rightRows.map Grid.ofRows
private theorem box20986_8_gram22_right_eq : splitChild? row20986Orientation.signs box20986_8_gram22_run0 0 0 0 11 (180608981836110) true = box20986_8_gram22_right := by decide +kernel

private def box20986_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram22_left.bind (run row20986Orientation.signs 1 0xb672))).map Grid.toRows)
private def box20986_8_gram23_run0 : Option (Grid 12) := box20986_8_gram23_run0Rows.map Grid.ofRows
private theorem box20986_8_gram23_run0_eq : (box20986_8_gram22_left.bind (run row20986Orientation.signs 1 0xb672)) = box20986_8_gram23_run0 := by decide +kernel

private theorem box20986_8_gram23_run : box20986_8_gram22_left.bind (run row20986Orientation.signs 1 0xb672) = box20986_8_gram23_run0 :=
  box20986_8_gram23_run0_eq

private def box20986_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram23_run0 0 0 0 7 (104761215295874) false).map Grid.toRows)
private def box20986_8_gram23_left : Option (Grid 12) := box20986_8_gram23_leftRows.map Grid.ofRows
private theorem box20986_8_gram23_left_eq : splitChild? row20986Orientation.signs box20986_8_gram23_run0 0 0 0 7 (104761215295874) false = box20986_8_gram23_left := by decide +kernel

private def box20986_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_8_gram23_run0 0 0 0 7 (104761215295874) true).map Grid.toRows)
private def box20986_8_gram23_right : Option (Grid 12) := box20986_8_gram23_rightRows.map Grid.ofRows
private theorem box20986_8_gram23_right_eq : splitChild? row20986Orientation.signs box20986_8_gram23_run0 0 0 0 7 (104761215295874) true = box20986_8_gram23_right := by decide +kernel

private def box20986_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram23_left.bind (run row20986Orientation.signs 8 0x73b8875353717541b370734071407130))).map Grid.toRows)
private def box20986_8_gram24_run0 : Option (Grid 12) := box20986_8_gram24_run0Rows.map Grid.ofRows
private theorem box20986_8_gram24_run0_eq : (box20986_8_gram23_left.bind (run row20986Orientation.signs 8 0x73b8875353717541b370734071407130)) = box20986_8_gram24_run0 := by decide +kernel

private theorem box20986_8_gram24_run : box20986_8_gram23_left.bind (run row20986Orientation.signs 8 0x73b8875353717541b370734071407130) = box20986_8_gram24_run0 :=
  box20986_8_gram24_run0_eq

def box20986_8_gram24 : Tree 12 := .close 8 0x73b8875353717541b370734071407130
private theorem box20986_8_gram24_checked : box20986_8_gram24.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box20986_8_gram24_run (by decide +kernel)

private def box20986_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram23_right.bind (run row20986Orientation.signs 32 0x71a6a1b5b185a7b3a593b5836140b130a3b893b853b8b3a8a3b6b385b593b573a573a762b370b375a293925375327032b6703270a3b873646340b32060727032b2703270764071407320))).map Grid.toRows)
private def box20986_8_gram25_run0 : Option (Grid 12) := box20986_8_gram25_run0Rows.map Grid.ofRows
private theorem box20986_8_gram25_run0_eq : (box20986_8_gram23_right.bind (run row20986Orientation.signs 32 0x71a6a1b5b185a7b3a593b5836140b130a3b893b853b8b3a8a3b6b385b593b573a573a762b370b375a293925375327032b6703270a3b873646340b32060727032b2703270764071407320)) = box20986_8_gram25_run0 := by decide +kernel

private def box20986_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram25_run0.bind (run row20986Orientation.signs 5 0x71a6a1b5b185a7b3a593))).map Grid.toRows)
private def box20986_8_gram25_run32 : Option (Grid 12) := box20986_8_gram25_run32Rows.map Grid.ofRows
private theorem box20986_8_gram25_run32_eq : (box20986_8_gram25_run0.bind (run row20986Orientation.signs 5 0x71a6a1b5b185a7b3a593)) = box20986_8_gram25_run32 := by decide +kernel

private theorem box20986_8_gram25_run : box20986_8_gram23_right.bind (run row20986Orientation.signs 37 0x71a6a1b5b185a7b3a593b5836140b130a3b893b853b8b3a8a3b6b385b593b573a573a762b370b375a293925375327032b6703270a3b873646340b32060727032b2703270764071407320) = box20986_8_gram25_run32 :=
  run_from_eq row20986Orientation.signs 32 5 0x71a6a1b5b185a7b3a593b5836140b130a3b893b853b8b3a8a3b6b385b593b573a573a762b370b375a293925375327032b6703270a3b873646340b32060727032b2703270764071407320 box20986_8_gram25_run0_eq (box20986_8_gram25_run32_eq)

def box20986_8_gram25 : Tree 12 := .close 37 0x71a6a1b5b185a7b3a593b5836140b130a3b893b853b8b3a8a3b6b385b593b573a573a762b370b375a293925375327032b6703270a3b873646340b32060727032b2703270764071407320
private theorem box20986_8_gram25_checked : box20986_8_gram25.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box20986_8_gram25_run (by decide +kernel)

def box20986_8_gram23 : Tree 12 := .split 1 0xb672 0 7 (104761215295874) box20986_8_gram24 box20986_8_gram25
private theorem box20986_8_gram23_checked : box20986_8_gram23.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box20986_8_gram23_run box20986_8_gram23_left_eq box20986_8_gram23_right_eq box20986_8_gram24_checked box20986_8_gram25_checked

private def box20986_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_8_gram22_right.bind (run row20986Orientation.signs 18 0xb1a6a1b5b185a5b3a1b3b672b532b251b230b130b320a3b8b385b532b251b230b130b320))).map Grid.toRows)
private def box20986_8_gram26_run0 : Option (Grid 12) := box20986_8_gram26_run0Rows.map Grid.ofRows
private theorem box20986_8_gram26_run0_eq : (box20986_8_gram22_right.bind (run row20986Orientation.signs 18 0xb1a6a1b5b185a5b3a1b3b672b532b251b230b130b320a3b8b385b532b251b230b130b320)) = box20986_8_gram26_run0 := by decide +kernel

private theorem box20986_8_gram26_run : box20986_8_gram22_right.bind (run row20986Orientation.signs 18 0xb1a6a1b5b185a5b3a1b3b672b532b251b230b130b320a3b8b385b532b251b230b130b320) = box20986_8_gram26_run0 :=
  box20986_8_gram26_run0_eq

def box20986_8_gram26 : Tree 12 := .close 18 0xb1a6a1b5b185a5b3a1b3b672b532b251b230b130b320a3b8b385b532b251b230b130b320
private theorem box20986_8_gram26_checked : box20986_8_gram26.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box20986_8_gram26_run (by decide +kernel)

def box20986_8_gram22 : Tree 12 := .split 2 0x73647640 0 11 (180608981836110) box20986_8_gram23 box20986_8_gram26
private theorem box20986_8_gram22_checked : box20986_8_gram22.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram22_run box20986_8_gram22_left_eq box20986_8_gram22_right_eq box20986_8_gram23_checked box20986_8_gram26_checked

def box20986_8_gram20 : Tree 12 := .split 0 0x0 0 7 (81092104722880) box20986_8_gram21 box20986_8_gram22
private theorem box20986_8_gram20_checked : box20986_8_gram20.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram20_run box20986_8_gram20_left_eq box20986_8_gram20_right_eq box20986_8_gram21_checked box20986_8_gram22_checked

def box20986_8_gram8 : Tree 12 := .split 12 0x502121303210215370322130321021532130321021533210 0 11 (151519106022781) box20986_8_gram9 box20986_8_gram20
private theorem box20986_8_gram8_checked : box20986_8_gram8.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box20986_8_gram8_run box20986_8_gram8_left_eq box20986_8_gram8_right_eq box20986_8_gram9_checked box20986_8_gram20_checked

def box20986_8_gram0 : Tree 12 := .split 25 0x823021303210b0838043845321535481845354815471b4758475b375b1757154b27392739753326076406340614021406310 0 11 (93339354396123) box20986_8_gram1 box20986_8_gram8
private theorem box20986_8_gram0_checked : box20986_8_gram0.checkToFrom row20986Orientation.signs (fun _ => false) box20986_8_start = true :=
  Tree.checkToFrom_split_eq box20986_8_gram0_run box20986_8_gram0_left_eq box20986_8_gram0_right_eq box20986_8_gram1_checked box20986_8_gram8_checked

def box20986_8 : CoherenceTree 12 := .box box20986_8_gram0

theorem box20986_8_checked : box20986_8.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20986Pattern) (s := row20986Orientation.signs) (cuts := row20986Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box20986_8_gram0)
    box20986_8_start_eq box20986_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
