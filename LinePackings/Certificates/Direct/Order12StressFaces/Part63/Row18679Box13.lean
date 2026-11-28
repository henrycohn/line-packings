module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18679_13_start : Option (Grid 12) := box18679_13_startRows.map Grid.ofRows
private theorem box18679_13_start_eq : (some (angleStart row18679Pattern row18679Cuts (208590549928640, 208959985835573))) = box18679_13_start := by decide +kernel

private def box18679_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_start.bind (run row18679Orientation.signs 9 0x21303210b498908421534371635121303210))).map Grid.toRows)
private def box18679_13_gram0_run0 : Option (Grid 12) := box18679_13_gram0_run0Rows.map Grid.ofRows
private theorem box18679_13_gram0_run0_eq : (box18679_13_start.bind (run row18679Orientation.signs 9 0x21303210b498908421534371635121303210)) = box18679_13_gram0_run0 := by decide +kernel

private theorem box18679_13_gram0_run : box18679_13_start.bind (run row18679Orientation.signs 9 0x21303210b498908421534371635121303210) = box18679_13_gram0_run0 :=
  box18679_13_gram0_run0_eq

private def box18679_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram0_run0 0 0 3 9 (-118321138968951) false).map Grid.toRows)
private def box18679_13_gram0_left : Option (Grid 12) := box18679_13_gram0_leftRows.map Grid.ofRows
private theorem box18679_13_gram0_left_eq : splitChild? row18679Orientation.signs box18679_13_gram0_run0 0 0 3 9 (-118321138968951) false = box18679_13_gram0_left := by decide +kernel

private def box18679_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram0_run0 0 0 3 9 (-118321138968951) true).map Grid.toRows)
private def box18679_13_gram0_right : Option (Grid 12) := box18679_13_gram0_rightRows.map Grid.ofRows
private theorem box18679_13_gram0_right_eq : splitChild? row18679Orientation.signs box18679_13_gram0_run0 0 0 3 9 (-118321138968951) true = box18679_13_gram0_right := by decide +kernel

private def box18679_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram0_left.bind (run row18679Orientation.signs 7 0x8231823032106397819390832153))).map Grid.toRows)
private def box18679_13_gram1_run0 : Option (Grid 12) := box18679_13_gram1_run0Rows.map Grid.ofRows
private theorem box18679_13_gram1_run0_eq : (box18679_13_gram0_left.bind (run row18679Orientation.signs 7 0x8231823032106397819390832153)) = box18679_13_gram1_run0 := by decide +kernel

private theorem box18679_13_gram1_run : box18679_13_gram0_left.bind (run row18679Orientation.signs 7 0x8231823032106397819390832153) = box18679_13_gram1_run0 :=
  box18679_13_gram1_run0_eq

private def box18679_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram1_run0 0 0 3 4 (89564716557217) false).map Grid.toRows)
private def box18679_13_gram1_left : Option (Grid 12) := box18679_13_gram1_leftRows.map Grid.ofRows
private theorem box18679_13_gram1_left_eq : splitChild? row18679Orientation.signs box18679_13_gram1_run0 0 0 3 4 (89564716557217) false = box18679_13_gram1_left := by decide +kernel

private def box18679_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram1_run0 0 0 3 4 (89564716557217) true).map Grid.toRows)
private def box18679_13_gram1_right : Option (Grid 12) := box18679_13_gram1_rightRows.map Grid.ofRows
private theorem box18679_13_gram1_right_eq : splitChild? row18679Orientation.signs box18679_13_gram1_run0 0 0 3 4 (89564716557217) true = box18679_13_gram1_right := by decide +kernel

private def box18679_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram1_left.bind (run row18679Orientation.signs 8 0x82403240403143808143804340314380))).map Grid.toRows)
private def box18679_13_gram2_run0 : Option (Grid 12) := box18679_13_gram2_run0Rows.map Grid.ofRows
private theorem box18679_13_gram2_run0_eq : (box18679_13_gram1_left.bind (run row18679Orientation.signs 8 0x82403240403143808143804340314380)) = box18679_13_gram2_run0 := by decide +kernel

private theorem box18679_13_gram2_run : box18679_13_gram1_left.bind (run row18679Orientation.signs 8 0x82403240403143808143804340314380) = box18679_13_gram2_run0 :=
  box18679_13_gram2_run0_eq

private def box18679_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram2_run0 0 0 3 9 (-154973338819157) false).map Grid.toRows)
private def box18679_13_gram2_left : Option (Grid 12) := box18679_13_gram2_leftRows.map Grid.ofRows
private theorem box18679_13_gram2_left_eq : splitChild? row18679Orientation.signs box18679_13_gram2_run0 0 0 3 9 (-154973338819157) false = box18679_13_gram2_left := by decide +kernel

private def box18679_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram2_run0 0 0 3 9 (-154973338819157) true).map Grid.toRows)
private def box18679_13_gram2_right : Option (Grid 12) := box18679_13_gram2_rightRows.map Grid.ofRows
private theorem box18679_13_gram2_right_eq : splitChild? row18679Orientation.signs box18679_13_gram2_run0 0 0 3 9 (-154973338819157) true = box18679_13_gram2_right := by decide +kernel

private def box18679_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram2_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_13_gram3_run0 : Option (Grid 12) := box18679_13_gram3_run0Rows.map Grid.ofRows
private theorem box18679_13_gram3_run0_eq : (box18679_13_gram2_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_13_gram3_run0 := by decide +kernel

private theorem box18679_13_gram3_run : box18679_13_gram2_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_13_gram3_run0 :=
  box18679_13_gram3_run0_eq

def box18679_13_gram3 : Tree 12 := .close 1 0x9043
private theorem box18679_13_gram3_checked : box18679_13_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram3_run (by decide +kernel)

private def box18679_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram2_right.bind (run row18679Orientation.signs 3 0x605250212130))).map Grid.toRows)
private def box18679_13_gram4_run0 : Option (Grid 12) := box18679_13_gram4_run0Rows.map Grid.ofRows
private theorem box18679_13_gram4_run0_eq : (box18679_13_gram2_right.bind (run row18679Orientation.signs 3 0x605250212130)) = box18679_13_gram4_run0 := by decide +kernel

private theorem box18679_13_gram4_run : box18679_13_gram2_right.bind (run row18679Orientation.signs 3 0x605250212130) = box18679_13_gram4_run0 :=
  box18679_13_gram4_run0_eq

private def box18679_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram4_run0 0 0 3 9 (-136647238894054) false).map Grid.toRows)
private def box18679_13_gram4_left : Option (Grid 12) := box18679_13_gram4_leftRows.map Grid.ofRows
private theorem box18679_13_gram4_left_eq : splitChild? row18679Orientation.signs box18679_13_gram4_run0 0 0 3 9 (-136647238894054) false = box18679_13_gram4_left := by decide +kernel

private def box18679_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram4_run0 0 0 3 9 (-136647238894054) true).map Grid.toRows)
private def box18679_13_gram4_right : Option (Grid 12) := box18679_13_gram4_rightRows.map Grid.ofRows
private theorem box18679_13_gram4_right_eq : splitChild? row18679Orientation.signs box18679_13_gram4_run0 0 0 3 9 (-136647238894054) true = box18679_13_gram4_right := by decide +kernel

private def box18679_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram4_left.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b64296b0628691b491b96190318031913092b8b298b19882b6b26560848193918390839253b562653286916391953190319130))).map Grid.toRows)
private def box18679_13_gram5_run0 : Option (Grid 12) := box18679_13_gram5_run0Rows.map Grid.ofRows
private theorem box18679_13_gram5_run0_eq : (box18679_13_gram4_left.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b64296b0628691b491b96190318031913092b8b298b19882b6b26560848193918390839253b562653286916391953190319130)) = box18679_13_gram5_run0 := by decide +kernel

private theorem box18679_13_gram5_run : box18679_13_gram4_left.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b64296b0628691b491b96190318031913092b8b298b19882b6b26560848193918390839253b562653286916391953190319130) = box18679_13_gram5_run0 :=
  box18679_13_gram5_run0_eq

def box18679_13_gram5 : Tree 12 := .close 30 0xb480b420b298b09882b64296b0628691b491b96190318031913092b8b298b19882b6b26560848193918390839253b562653286916391953190319130
private theorem box18679_13_gram5_checked : box18679_13_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram5_run (by decide +kernel)

private def box18679_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram4_right.bind (run row18679Orientation.signs 1 0x7093))).map Grid.toRows)
private def box18679_13_gram6_run0 : Option (Grid 12) := box18679_13_gram6_run0Rows.map Grid.ofRows
private theorem box18679_13_gram6_run0_eq : (box18679_13_gram4_right.bind (run row18679Orientation.signs 1 0x7093)) = box18679_13_gram6_run0 := by decide +kernel

private theorem box18679_13_gram6_run : box18679_13_gram4_right.bind (run row18679Orientation.signs 1 0x7093) = box18679_13_gram6_run0 :=
  box18679_13_gram6_run0_eq

private def box18679_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram6_run0 0 0 3 4 (72411850155810) false).map Grid.toRows)
private def box18679_13_gram6_left : Option (Grid 12) := box18679_13_gram6_leftRows.map Grid.ofRows
private theorem box18679_13_gram6_left_eq : splitChild? row18679Orientation.signs box18679_13_gram6_run0 0 0 3 4 (72411850155810) false = box18679_13_gram6_left := by decide +kernel

private def box18679_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram6_run0 0 0 3 4 (72411850155810) true).map Grid.toRows)
private def box18679_13_gram6_right : Option (Grid 12) := box18679_13_gram6_rightRows.map Grid.ofRows
private theorem box18679_13_gram6_right_eq : splitChild? row18679Orientation.signs box18679_13_gram6_run0 0 0 3 4 (72411850155810) true = box18679_13_gram6_right := by decide +kernel

private def box18679_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram6_left.bind (run row18679Orientation.signs 2 0x30414083))).map Grid.toRows)
private def box18679_13_gram7_run0 : Option (Grid 12) := box18679_13_gram7_run0Rows.map Grid.ofRows
private theorem box18679_13_gram7_run0_eq : (box18679_13_gram6_left.bind (run row18679Orientation.signs 2 0x30414083)) = box18679_13_gram7_run0 := by decide +kernel

private theorem box18679_13_gram7_run : box18679_13_gram6_left.bind (run row18679Orientation.signs 2 0x30414083) = box18679_13_gram7_run0 :=
  box18679_13_gram7_run0_eq

def box18679_13_gram7 : Tree 12 := .close 2 0x30414083
private theorem box18679_13_gram7_checked : box18679_13_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram7_run (by decide +kernel)

private def box18679_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram6_right.bind (run row18679Orientation.signs 32 0xb682867287327691b29192618240913021307210321090b8b19882b6729642962196926386536392b0626052913285415021213092b8b29882b6b265608492632153653254328691824032407230914381434031))).map Grid.toRows)
private def box18679_13_gram8_run0 : Option (Grid 12) := box18679_13_gram8_run0Rows.map Grid.ofRows
private theorem box18679_13_gram8_run0_eq : (box18679_13_gram6_right.bind (run row18679Orientation.signs 32 0xb682867287327691b29192618240913021307210321090b8b19882b6729642962196926386536392b0626052913285415021213092b8b29882b6b265608492632153653254328691824032407230914381434031)) = box18679_13_gram8_run0 := by decide +kernel

private def box18679_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram8_run0.bind (run row18679Orientation.signs 10 0xb682867287327691b29192618240913021307210))).map Grid.toRows)
private def box18679_13_gram8_run32 : Option (Grid 12) := box18679_13_gram8_run32Rows.map Grid.ofRows
private theorem box18679_13_gram8_run32_eq : (box18679_13_gram8_run0.bind (run row18679Orientation.signs 10 0xb682867287327691b29192618240913021307210)) = box18679_13_gram8_run32 := by decide +kernel

private theorem box18679_13_gram8_run : box18679_13_gram6_right.bind (run row18679Orientation.signs 42 0xb682867287327691b29192618240913021307210321090b8b19882b6729642962196926386536392b0626052913285415021213092b8b29882b6b265608492632153653254328691824032407230914381434031) = box18679_13_gram8_run32 :=
  run_from_eq row18679Orientation.signs 32 10 0xb682867287327691b29192618240913021307210321090b8b19882b6729642962196926386536392b0626052913285415021213092b8b29882b6b265608492632153653254328691824032407230914381434031 box18679_13_gram8_run0_eq (box18679_13_gram8_run32_eq)

def box18679_13_gram8 : Tree 12 := .close 42 0xb682867287327691b29192618240913021307210321090b8b19882b6729642962196926386536392b0626052913285415021213092b8b29882b6b265608492632153653254328691824032407230914381434031
private theorem box18679_13_gram8_checked : box18679_13_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram8_run (by decide +kernel)

def box18679_13_gram6 : Tree 12 := .split 1 0x7093 3 4 (72411850155810) box18679_13_gram7 box18679_13_gram8
private theorem box18679_13_gram6_checked : box18679_13_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram6_run box18679_13_gram6_left_eq box18679_13_gram6_right_eq box18679_13_gram7_checked box18679_13_gram8_checked

def box18679_13_gram4 : Tree 12 := .split 3 0x605250212130 3 9 (-136647238894054) box18679_13_gram5 box18679_13_gram6
private theorem box18679_13_gram4_checked : box18679_13_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram4_run box18679_13_gram4_left_eq box18679_13_gram4_right_eq box18679_13_gram5_checked box18679_13_gram6_checked

def box18679_13_gram2 : Tree 12 := .split 8 0x82403240403143808143804340314380 3 9 (-154973338819157) box18679_13_gram3 box18679_13_gram4
private theorem box18679_13_gram2_checked : box18679_13_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram2_run box18679_13_gram2_left_eq box18679_13_gram2_right_eq box18679_13_gram3_checked box18679_13_gram4_checked

private def box18679_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram1_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_13_gram9_run0 : Option (Grid 12) := box18679_13_gram9_run0Rows.map Grid.ofRows
private theorem box18679_13_gram9_run0_eq : (box18679_13_gram1_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_13_gram9_run0 := by decide +kernel

private theorem box18679_13_gram9_run : box18679_13_gram1_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_13_gram9_run0 :=
  box18679_13_gram9_run0_eq

def box18679_13_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_13_gram9_checked : box18679_13_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram9_run (by decide +kernel)

def box18679_13_gram1 : Tree 12 := .split 7 0x8231823032106397819390832153 3 4 (89564716557217) box18679_13_gram2 box18679_13_gram9
private theorem box18679_13_gram1_checked : box18679_13_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram1_run box18679_13_gram1_left_eq box18679_13_gram1_right_eq box18679_13_gram2_checked box18679_13_gram9_checked

private def box18679_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram0_right.bind (run row18679Orientation.signs 18 0x823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_13_gram10_run0 : Option (Grid 12) := box18679_13_gram10_run0Rows.map Grid.ofRows
private theorem box18679_13_gram10_run0_eq : (box18679_13_gram0_right.bind (run row18679Orientation.signs 18 0x823021303210215321303210215321303210215321303210215321303210215321303210)) = box18679_13_gram10_run0 := by decide +kernel

private theorem box18679_13_gram10_run : box18679_13_gram0_right.bind (run row18679Orientation.signs 18 0x823021303210215321303210215321303210215321303210215321303210215321303210) = box18679_13_gram10_run0 :=
  box18679_13_gram10_run0_eq

private def box18679_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram10_run0 0 0 3 4 (126676915688970) false).map Grid.toRows)
private def box18679_13_gram10_left : Option (Grid 12) := box18679_13_gram10_leftRows.map Grid.ofRows
private theorem box18679_13_gram10_left_eq : splitChild? row18679Orientation.signs box18679_13_gram10_run0 0 0 3 4 (126676915688970) false = box18679_13_gram10_left := by decide +kernel

private def box18679_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram10_run0 0 0 3 4 (126676915688970) true).map Grid.toRows)
private def box18679_13_gram10_right : Option (Grid 12) := box18679_13_gram10_rightRows.map Grid.ofRows
private theorem box18679_13_gram10_right_eq : splitChild? row18679Orientation.signs box18679_13_gram10_run0 0 0 3 4 (126676915688970) true = box18679_13_gram10_right := by decide +kernel

private def box18679_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_13_gram11_run0 : Option (Grid 12) := box18679_13_gram11_run0Rows.map Grid.ofRows
private theorem box18679_13_gram11_run0_eq : (box18679_13_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_13_gram11_run0 := by decide +kernel

private theorem box18679_13_gram11_run : box18679_13_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_13_gram11_run0 :=
  box18679_13_gram11_run0_eq

private def box18679_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram11_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
private def box18679_13_gram11_left : Option (Grid 12) := box18679_13_gram11_leftRows.map Grid.ofRows
private theorem box18679_13_gram11_left_eq : splitChild? row18679Orientation.signs box18679_13_gram11_run0 0 0 3 9 (-73001715535640) false = box18679_13_gram11_left := by decide +kernel

private def box18679_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram11_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
private def box18679_13_gram11_right : Option (Grid 12) := box18679_13_gram11_rightRows.map Grid.ofRows
private theorem box18679_13_gram11_right_eq : splitChild? row18679Orientation.signs box18679_13_gram11_run0 0 0 3 9 (-73001715535640) true = box18679_13_gram11_right := by decide +kernel

private theorem box18679_13_gram12_run : box18679_13_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_13_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_13_gram11_left

private def box18679_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram11_left 0 0 3 4 (88646335927270) false).map Grid.toRows)
private def box18679_13_gram12_left : Option (Grid 12) := box18679_13_gram12_leftRows.map Grid.ofRows
private theorem box18679_13_gram12_left_eq : splitChild? row18679Orientation.signs box18679_13_gram11_left 0 0 3 4 (88646335927270) false = box18679_13_gram12_left := by decide +kernel

private def box18679_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram11_left 0 0 3 4 (88646335927270) true).map Grid.toRows)
private def box18679_13_gram12_right : Option (Grid 12) := box18679_13_gram12_rightRows.map Grid.ofRows
private theorem box18679_13_gram12_right_eq : splitChild? row18679Orientation.signs box18679_13_gram11_left 0 0 3 4 (88646335927270) true = box18679_13_gram12_right := by decide +kernel

private def box18679_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram12_left.bind (run row18679Orientation.signs 8 0x40314380824040314380408380436341))).map Grid.toRows)
private def box18679_13_gram13_run0 : Option (Grid 12) := box18679_13_gram13_run0Rows.map Grid.ofRows
private theorem box18679_13_gram13_run0_eq : (box18679_13_gram12_left.bind (run row18679Orientation.signs 8 0x40314380824040314380408380436341)) = box18679_13_gram13_run0 := by decide +kernel

private theorem box18679_13_gram13_run : box18679_13_gram12_left.bind (run row18679Orientation.signs 8 0x40314380824040314380408380436341) = box18679_13_gram13_run0 :=
  box18679_13_gram13_run0_eq

private def box18679_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram13_run0 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18679_13_gram13_left : Option (Grid 12) := box18679_13_gram13_leftRows.map Grid.ofRows
private theorem box18679_13_gram13_left_eq : splitChild? row18679Orientation.signs box18679_13_gram13_run0 0 0 3 9 (-95661427252296) false = box18679_13_gram13_left := by decide +kernel

private def box18679_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram13_run0 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18679_13_gram13_right : Option (Grid 12) := box18679_13_gram13_rightRows.map Grid.ofRows
private theorem box18679_13_gram13_right_eq : splitChild? row18679Orientation.signs box18679_13_gram13_run0 0 0 3 9 (-95661427252296) true = box18679_13_gram13_right := by decide +kernel

private def box18679_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram13_left.bind (run row18679Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18679_13_gram14_run0 : Option (Grid 12) := box18679_13_gram14_run0Rows.map Grid.ofRows
private theorem box18679_13_gram14_run0_eq : (box18679_13_gram13_left.bind (run row18679Orientation.signs 1 0x9531)) = box18679_13_gram14_run0 := by decide +kernel

private theorem box18679_13_gram14_run : box18679_13_gram13_left.bind (run row18679Orientation.signs 1 0x9531) = box18679_13_gram14_run0 :=
  box18679_13_gram14_run0_eq

private def box18679_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram14_run0 0 0 3 4 (72160891326910) false).map Grid.toRows)
private def box18679_13_gram14_left : Option (Grid 12) := box18679_13_gram14_leftRows.map Grid.ofRows
private theorem box18679_13_gram14_left_eq : splitChild? row18679Orientation.signs box18679_13_gram14_run0 0 0 3 4 (72160891326910) false = box18679_13_gram14_left := by decide +kernel

private def box18679_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram14_run0 0 0 3 4 (72160891326910) true).map Grid.toRows)
private def box18679_13_gram14_right : Option (Grid 12) := box18679_13_gram14_rightRows.map Grid.ofRows
private theorem box18679_13_gram14_right_eq : splitChild? row18679Orientation.signs box18679_13_gram14_run0 0 0 3 4 (72160891326910) true = box18679_13_gram14_right := by decide +kernel

private def box18679_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram14_left.bind (run row18679Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box18679_13_gram15_run0 : Option (Grid 12) := box18679_13_gram15_run0Rows.map Grid.ofRows
private theorem box18679_13_gram15_run0_eq : (box18679_13_gram14_left.bind (run row18679Orientation.signs 2 0x43104083)) = box18679_13_gram15_run0 := by decide +kernel

private theorem box18679_13_gram15_run : box18679_13_gram14_left.bind (run row18679Orientation.signs 2 0x43104083) = box18679_13_gram15_run0 :=
  box18679_13_gram15_run0_eq

def box18679_13_gram15 : Tree 12 := .close 2 0x43104083
private theorem box18679_13_gram15_checked : box18679_13_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram15_run (by decide +kernel)

private def box18679_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram14_right.bind (run row18679Orientation.signs 16 0xb2656532b5986384864282439532854182403240213021538143543240313240))).map Grid.toRows)
private def box18679_13_gram16_run0 : Option (Grid 12) := box18679_13_gram16_run0Rows.map Grid.ofRows
private theorem box18679_13_gram16_run0_eq : (box18679_13_gram14_right.bind (run row18679Orientation.signs 16 0xb2656532b5986384864282439532854182403240213021538143543240313240)) = box18679_13_gram16_run0 := by decide +kernel

private theorem box18679_13_gram16_run : box18679_13_gram14_right.bind (run row18679Orientation.signs 16 0xb2656532b5986384864282439532854182403240213021538143543240313240) = box18679_13_gram16_run0 :=
  box18679_13_gram16_run0_eq

private def box18679_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram16_run0 0 0 3 9 (-106991283110624) false).map Grid.toRows)
private def box18679_13_gram16_left : Option (Grid 12) := box18679_13_gram16_leftRows.map Grid.ofRows
private theorem box18679_13_gram16_left_eq : splitChild? row18679Orientation.signs box18679_13_gram16_run0 0 0 3 9 (-106991283110624) false = box18679_13_gram16_left := by decide +kernel

private def box18679_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram16_run0 0 0 3 9 (-106991283110624) true).map Grid.toRows)
private def box18679_13_gram16_right : Option (Grid 12) := box18679_13_gram16_rightRows.map Grid.ofRows
private theorem box18679_13_gram16_right_eq : splitChild? row18679Orientation.signs box18679_13_gram16_run0 0 0 3 9 (-106991283110624) true = box18679_13_gram16_right := by decide +kernel

private def box18679_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram16_left.bind (run row18679Orientation.signs 19 0xb9829261824021303210b29882b642962196926386536392913292b8b298b265926365326397))).map Grid.toRows)
private def box18679_13_gram17_run0 : Option (Grid 12) := box18679_13_gram17_run0Rows.map Grid.ofRows
private theorem box18679_13_gram17_run0_eq : (box18679_13_gram16_left.bind (run row18679Orientation.signs 19 0xb9829261824021303210b29882b642962196926386536392913292b8b298b265926365326397)) = box18679_13_gram17_run0 := by decide +kernel

private theorem box18679_13_gram17_run : box18679_13_gram16_left.bind (run row18679Orientation.signs 19 0xb9829261824021303210b29882b642962196926386536392913292b8b298b265926365326397) = box18679_13_gram17_run0 :=
  box18679_13_gram17_run0_eq

def box18679_13_gram17 : Tree 12 := .close 19 0xb9829261824021303210b29882b642962196926386536392913292b8b298b265926365326397
private theorem box18679_13_gram17_checked : box18679_13_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram17_run (by decide +kernel)

private def box18679_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram16_right.bind (run row18679Orientation.signs 13 0xb68286328240b29882b64296639492638653639292b8b2989263))).map Grid.toRows)
private def box18679_13_gram18_run0 : Option (Grid 12) := box18679_13_gram18_run0Rows.map Grid.ofRows
private theorem box18679_13_gram18_run0_eq : (box18679_13_gram16_right.bind (run row18679Orientation.signs 13 0xb68286328240b29882b64296639492638653639292b8b2989263)) = box18679_13_gram18_run0 := by decide +kernel

private theorem box18679_13_gram18_run : box18679_13_gram16_right.bind (run row18679Orientation.signs 13 0xb68286328240b29882b64296639492638653639292b8b2989263) = box18679_13_gram18_run0 :=
  box18679_13_gram18_run0_eq

def box18679_13_gram18 : Tree 12 := .close 13 0xb68286328240b29882b64296639492638653639292b8b2989263
private theorem box18679_13_gram18_checked : box18679_13_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram18_run (by decide +kernel)

def box18679_13_gram16 : Tree 12 := .split 16 0xb2656532b5986384864282439532854182403240213021538143543240313240 3 9 (-106991283110624) box18679_13_gram17 box18679_13_gram18
private theorem box18679_13_gram16_checked : box18679_13_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram16_run box18679_13_gram16_left_eq box18679_13_gram16_right_eq box18679_13_gram17_checked box18679_13_gram18_checked

def box18679_13_gram14 : Tree 12 := .split 1 0x9531 3 4 (72160891326910) box18679_13_gram15 box18679_13_gram16
private theorem box18679_13_gram14_checked : box18679_13_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram14_run box18679_13_gram14_left_eq box18679_13_gram14_right_eq box18679_13_gram15_checked box18679_13_gram16_checked

private theorem box18679_13_gram19_run : box18679_13_gram13_right.bind (run row18679Orientation.signs 0 0x0) = box18679_13_gram13_right :=
  run_from_zero row18679Orientation.signs 0 box18679_13_gram13_right

private def box18679_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram13_right 0 0 3 4 (72160891326910) false).map Grid.toRows)
private def box18679_13_gram19_left : Option (Grid 12) := box18679_13_gram19_leftRows.map Grid.ofRows
private theorem box18679_13_gram19_left_eq : splitChild? row18679Orientation.signs box18679_13_gram13_right 0 0 3 4 (72160891326910) false = box18679_13_gram19_left := by decide +kernel

private def box18679_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram13_right 0 0 3 4 (72160891326910) true).map Grid.toRows)
private def box18679_13_gram19_right : Option (Grid 12) := box18679_13_gram19_rightRows.map Grid.ofRows
private theorem box18679_13_gram19_right_eq : splitChild? row18679Orientation.signs box18679_13_gram13_right 0 0 3 4 (72160891326910) true = box18679_13_gram19_right := by decide +kernel

private def box18679_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram19_left.bind (run row18679Orientation.signs 4 0x9263924363413240))).map Grid.toRows)
private def box18679_13_gram20_run0 : Option (Grid 12) := box18679_13_gram20_run0Rows.map Grid.ofRows
private theorem box18679_13_gram20_run0_eq : (box18679_13_gram19_left.bind (run row18679Orientation.signs 4 0x9263924363413240)) = box18679_13_gram20_run0 := by decide +kernel

private theorem box18679_13_gram20_run : box18679_13_gram19_left.bind (run row18679Orientation.signs 4 0x9263924363413240) = box18679_13_gram20_run0 :=
  box18679_13_gram20_run0_eq

def box18679_13_gram20 : Tree 12 := .close 4 0x9263924363413240
private theorem box18679_13_gram20_checked : box18679_13_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram20_run (by decide +kernel)

private def box18679_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram19_right.bind (run row18679Orientation.signs 11 0x64936392324092b8b298b29692639843824340313240))).map Grid.toRows)
private def box18679_13_gram21_run0 : Option (Grid 12) := box18679_13_gram21_run0Rows.map Grid.ofRows
private theorem box18679_13_gram21_run0_eq : (box18679_13_gram19_right.bind (run row18679Orientation.signs 11 0x64936392324092b8b298b29692639843824340313240)) = box18679_13_gram21_run0 := by decide +kernel

private theorem box18679_13_gram21_run : box18679_13_gram19_right.bind (run row18679Orientation.signs 11 0x64936392324092b8b298b29692639843824340313240) = box18679_13_gram21_run0 :=
  box18679_13_gram21_run0_eq

def box18679_13_gram21 : Tree 12 := .close 11 0x64936392324092b8b298b29692639843824340313240
private theorem box18679_13_gram21_checked : box18679_13_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram21_run (by decide +kernel)

def box18679_13_gram19 : Tree 12 := .split 0 0x0 3 4 (72160891326910) box18679_13_gram20 box18679_13_gram21
private theorem box18679_13_gram19_checked : box18679_13_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram19_run box18679_13_gram19_left_eq box18679_13_gram19_right_eq box18679_13_gram20_checked box18679_13_gram21_checked

def box18679_13_gram13 : Tree 12 := .split 8 0x40314380824040314380408380436341 3 9 (-95661427252296) box18679_13_gram14 box18679_13_gram19
private theorem box18679_13_gram13_checked : box18679_13_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram13_run box18679_13_gram13_left_eq box18679_13_gram13_right_eq box18679_13_gram14_checked box18679_13_gram19_checked

private def box18679_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031))).map Grid.toRows)
private def box18679_13_gram22_run0 : Option (Grid 12) := box18679_13_gram22_run0Rows.map Grid.ofRows
private theorem box18679_13_gram22_run0_eq : (box18679_13_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031)) = box18679_13_gram22_run0 := by decide +kernel

private theorem box18679_13_gram22_run : box18679_13_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031) = box18679_13_gram22_run0 :=
  box18679_13_gram22_run0_eq

private def box18679_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram22_run0 0 0 3 9 (-95661427252296) false).map Grid.toRows)
private def box18679_13_gram22_left : Option (Grid 12) := box18679_13_gram22_leftRows.map Grid.ofRows
private theorem box18679_13_gram22_left_eq : splitChild? row18679Orientation.signs box18679_13_gram22_run0 0 0 3 9 (-95661427252296) false = box18679_13_gram22_left := by decide +kernel

private def box18679_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram22_run0 0 0 3 9 (-95661427252296) true).map Grid.toRows)
private def box18679_13_gram22_right : Option (Grid 12) := box18679_13_gram22_rightRows.map Grid.ofRows
private theorem box18679_13_gram22_right_eq : splitChild? row18679Orientation.signs box18679_13_gram22_run0 0 0 3 9 (-95661427252296) true = box18679_13_gram22_right := by decide +kernel

private def box18679_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram22_left.bind (run row18679Orientation.signs 2 0x70939043))).map Grid.toRows)
private def box18679_13_gram23_run0 : Option (Grid 12) := box18679_13_gram23_run0Rows.map Grid.ofRows
private theorem box18679_13_gram23_run0_eq : (box18679_13_gram22_left.bind (run row18679Orientation.signs 2 0x70939043)) = box18679_13_gram23_run0 := by decide +kernel

private theorem box18679_13_gram23_run : box18679_13_gram22_left.bind (run row18679Orientation.signs 2 0x70939043) = box18679_13_gram23_run0 :=
  box18679_13_gram23_run0_eq

private def box18679_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram23_run0 0 0 3 4 (107661625808120) false).map Grid.toRows)
private def box18679_13_gram23_left : Option (Grid 12) := box18679_13_gram23_leftRows.map Grid.ofRows
private theorem box18679_13_gram23_left_eq : splitChild? row18679Orientation.signs box18679_13_gram23_run0 0 0 3 4 (107661625808120) false = box18679_13_gram23_left := by decide +kernel

private def box18679_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram23_run0 0 0 3 4 (107661625808120) true).map Grid.toRows)
private def box18679_13_gram23_right : Option (Grid 12) := box18679_13_gram23_rightRows.map Grid.ofRows
private theorem box18679_13_gram23_right_eq : splitChild? row18679Orientation.signs box18679_13_gram23_run0 0 0 3 4 (107661625808120) true = box18679_13_gram23_right := by decide +kernel

private def box18679_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram23_left.bind (run row18679Orientation.signs 24 0x638460528642653250212130b084b0618240724032407230b1986384b184608474938243914381432143704340313240))).map Grid.toRows)
private def box18679_13_gram24_run0 : Option (Grid 12) := box18679_13_gram24_run0Rows.map Grid.ofRows
private theorem box18679_13_gram24_run0_eq : (box18679_13_gram23_left.bind (run row18679Orientation.signs 24 0x638460528642653250212130b084b0618240724032407230b1986384b184608474938243914381432143704340313240)) = box18679_13_gram24_run0 := by decide +kernel

private theorem box18679_13_gram24_run : box18679_13_gram23_left.bind (run row18679Orientation.signs 24 0x638460528642653250212130b084b0618240724032407230b1986384b184608474938243914381432143704340313240) = box18679_13_gram24_run0 :=
  box18679_13_gram24_run0_eq

private def box18679_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram24_run0 0 0 3 9 (-106991283110624) false).map Grid.toRows)
private def box18679_13_gram24_left : Option (Grid 12) := box18679_13_gram24_leftRows.map Grid.ofRows
private theorem box18679_13_gram24_left_eq : splitChild? row18679Orientation.signs box18679_13_gram24_run0 0 0 3 9 (-106991283110624) false = box18679_13_gram24_left := by decide +kernel

private def box18679_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram24_run0 0 0 3 9 (-106991283110624) true).map Grid.toRows)
private def box18679_13_gram24_right : Option (Grid 12) := box18679_13_gram24_rightRows.map Grid.ofRows
private theorem box18679_13_gram24_right_eq : splitChild? row18679Orientation.signs box18679_13_gram24_run0 0 0 3 9 (-106991283110624) true = box18679_13_gram24_right := by decide +kernel

private def box18679_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram24_left.bind (run row18679Orientation.signs 31 0x321032b8b398b29882b62196b38498b28692b3929261b480913092b890b8b29882b661849263b0628691b291b19892766394608476937293924391439043))).map Grid.toRows)
private def box18679_13_gram25_run0 : Option (Grid 12) := box18679_13_gram25_run0Rows.map Grid.ofRows
private theorem box18679_13_gram25_run0_eq : (box18679_13_gram24_left.bind (run row18679Orientation.signs 31 0x321032b8b398b29882b62196b38498b28692b3929261b480913092b890b8b29882b661849263b0628691b291b19892766394608476937293924391439043)) = box18679_13_gram25_run0 := by decide +kernel

private theorem box18679_13_gram25_run : box18679_13_gram24_left.bind (run row18679Orientation.signs 31 0x321032b8b398b29882b62196b38498b28692b3929261b480913092b890b8b29882b661849263b0628691b291b19892766394608476937293924391439043) = box18679_13_gram25_run0 :=
  box18679_13_gram25_run0_eq

def box18679_13_gram25 : Tree 12 := .close 31 0x321032b8b398b29882b62196b38498b28692b3929261b480913092b890b8b29882b661849263b0628691b291b19892766394608476937293924391439043
private theorem box18679_13_gram25_checked : box18679_13_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram25_run (by decide +kernel)

private def box18679_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram24_right.bind (run row18679Orientation.signs 14 0x3120329621966384869292b8b29882b69263b271b761639472939263))).map Grid.toRows)
private def box18679_13_gram26_run0 : Option (Grid 12) := box18679_13_gram26_run0Rows.map Grid.ofRows
private theorem box18679_13_gram26_run0_eq : (box18679_13_gram24_right.bind (run row18679Orientation.signs 14 0x3120329621966384869292b8b29882b69263b271b761639472939263)) = box18679_13_gram26_run0 := by decide +kernel

private theorem box18679_13_gram26_run : box18679_13_gram24_right.bind (run row18679Orientation.signs 14 0x3120329621966384869292b8b29882b69263b271b761639472939263) = box18679_13_gram26_run0 :=
  box18679_13_gram26_run0_eq

def box18679_13_gram26 : Tree 12 := .close 14 0x3120329621966384869292b8b29882b69263b271b761639472939263
private theorem box18679_13_gram26_checked : box18679_13_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram26_run (by decide +kernel)

def box18679_13_gram24 : Tree 12 := .split 24 0x638460528642653250212130b084b0618240724032407230b1986384b184608474938243914381432143704340313240 3 9 (-106991283110624) box18679_13_gram25 box18679_13_gram26
private theorem box18679_13_gram24_checked : box18679_13_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram24_run box18679_13_gram24_left_eq box18679_13_gram24_right_eq box18679_13_gram25_checked box18679_13_gram26_checked

private def box18679_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram23_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_13_gram27_run0 : Option (Grid 12) := box18679_13_gram27_run0Rows.map Grid.ofRows
private theorem box18679_13_gram27_run0_eq : (box18679_13_gram23_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_13_gram27_run0 := by decide +kernel

private theorem box18679_13_gram27_run : box18679_13_gram23_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_13_gram27_run0 :=
  box18679_13_gram27_run0_eq

def box18679_13_gram27 : Tree 12 := .close 1 0x9043
private theorem box18679_13_gram27_checked : box18679_13_gram27.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram27_run (by decide +kernel)

def box18679_13_gram23 : Tree 12 := .split 2 0x70939043 3 4 (107661625808120) box18679_13_gram24 box18679_13_gram27
private theorem box18679_13_gram23_checked : box18679_13_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram23_run box18679_13_gram23_left_eq box18679_13_gram23_right_eq box18679_13_gram24_checked box18679_13_gram27_checked

private theorem box18679_13_gram28_run : box18679_13_gram22_right.bind (run row18679Orientation.signs 0 0x0) = box18679_13_gram22_right :=
  run_from_zero row18679Orientation.signs 0 box18679_13_gram22_right

private def box18679_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram22_right 0 0 3 4 (107661625808120) false).map Grid.toRows)
private def box18679_13_gram28_left : Option (Grid 12) := box18679_13_gram28_leftRows.map Grid.ofRows
private theorem box18679_13_gram28_left_eq : splitChild? row18679Orientation.signs box18679_13_gram22_right 0 0 3 4 (107661625808120) false = box18679_13_gram28_left := by decide +kernel

private def box18679_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram22_right 0 0 3 4 (107661625808120) true).map Grid.toRows)
private def box18679_13_gram28_right : Option (Grid 12) := box18679_13_gram28_rightRows.map Grid.ofRows
private theorem box18679_13_gram28_right_eq : splitChild? row18679Orientation.signs box18679_13_gram22_right 0 0 3 4 (107661625808120) true = box18679_13_gram28_right := by decide +kernel

private def box18679_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram28_left.bind (run row18679Orientation.signs 18 0x3210329621966384869286429132213092b8b29882b6b293926382403240b38463844031))).map Grid.toRows)
private def box18679_13_gram29_run0 : Option (Grid 12) := box18679_13_gram29_run0Rows.map Grid.ofRows
private theorem box18679_13_gram29_run0_eq : (box18679_13_gram28_left.bind (run row18679Orientation.signs 18 0x3210329621966384869286429132213092b8b29882b6b293926382403240b38463844031)) = box18679_13_gram29_run0 := by decide +kernel

private theorem box18679_13_gram29_run : box18679_13_gram28_left.bind (run row18679Orientation.signs 18 0x3210329621966384869286429132213092b8b29882b6b293926382403240b38463844031) = box18679_13_gram29_run0 :=
  box18679_13_gram29_run0_eq

def box18679_13_gram29 : Tree 12 := .close 18 0x3210329621966384869286429132213092b8b29882b6b293926382403240b38463844031
private theorem box18679_13_gram29_checked : box18679_13_gram29.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram29_run (by decide +kernel)

private def box18679_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram28_right.bind (run row18679Orientation.signs 17 0xb29882b6b29692649263864263424231824032402130638480438642423140313240))).map Grid.toRows)
private def box18679_13_gram30_run0 : Option (Grid 12) := box18679_13_gram30_run0Rows.map Grid.ofRows
private theorem box18679_13_gram30_run0_eq : (box18679_13_gram28_right.bind (run row18679Orientation.signs 17 0xb29882b6b29692649263864263424231824032402130638480438642423140313240)) = box18679_13_gram30_run0 := by decide +kernel

private theorem box18679_13_gram30_run : box18679_13_gram28_right.bind (run row18679Orientation.signs 17 0xb29882b6b29692649263864263424231824032402130638480438642423140313240) = box18679_13_gram30_run0 :=
  box18679_13_gram30_run0_eq

def box18679_13_gram30 : Tree 12 := .close 17 0xb29882b6b29692649263864263424231824032402130638480438642423140313240
private theorem box18679_13_gram30_checked : box18679_13_gram30.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram30_run (by decide +kernel)

def box18679_13_gram28 : Tree 12 := .split 0 0x0 3 4 (107661625808120) box18679_13_gram29 box18679_13_gram30
private theorem box18679_13_gram28_checked : box18679_13_gram28.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram28_run box18679_13_gram28_left_eq box18679_13_gram28_right_eq box18679_13_gram29_checked box18679_13_gram30_checked

def box18679_13_gram22 : Tree 12 := .split 5 0x21308642824032404031 3 9 (-95661427252296) box18679_13_gram23 box18679_13_gram28
private theorem box18679_13_gram22_checked : box18679_13_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram22_run box18679_13_gram22_left_eq box18679_13_gram22_right_eq box18679_13_gram23_checked box18679_13_gram28_checked

def box18679_13_gram12 : Tree 12 := .split 0 0x0 3 4 (88646335927270) box18679_13_gram13 box18679_13_gram22
private theorem box18679_13_gram12_checked : box18679_13_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram12_run box18679_13_gram12_left_eq box18679_13_gram12_right_eq box18679_13_gram13_checked box18679_13_gram22_checked

private def box18679_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram11_right.bind (run row18679Orientation.signs 32 0x40b8b496b0626052b932b432502121303210b39842962196b28492846084917492b3b2938642b932b43274b18240321082b642969284b18492b3b2938642b43282404296829492848240429692b3b293b398))).map Grid.toRows)
private def box18679_13_gram31_run0 : Option (Grid 12) := box18679_13_gram31_run0Rows.map Grid.ofRows
private theorem box18679_13_gram31_run0_eq : (box18679_13_gram11_right.bind (run row18679Orientation.signs 32 0x40b8b496b0626052b932b432502121303210b39842962196b28492846084917492b3b2938642b932b43274b18240321082b642969284b18492b3b2938642b43282404296829492848240429692b3b293b398)) = box18679_13_gram31_run0 := by decide +kernel

private def box18679_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram31_run0.bind (run row18679Orientation.signs 9 0x40b8b496b0626052b932b432502121303210))).map Grid.toRows)
private def box18679_13_gram31_run32 : Option (Grid 12) := box18679_13_gram31_run32Rows.map Grid.ofRows
private theorem box18679_13_gram31_run32_eq : (box18679_13_gram31_run0.bind (run row18679Orientation.signs 9 0x40b8b496b0626052b932b432502121303210)) = box18679_13_gram31_run32 := by decide +kernel

private theorem box18679_13_gram31_run : box18679_13_gram11_right.bind (run row18679Orientation.signs 41 0x40b8b496b0626052b932b432502121303210b39842962196b28492846084917492b3b2938642b932b43274b18240321082b642969284b18492b3b2938642b43282404296829492848240429692b3b293b398) = box18679_13_gram31_run32 :=
  run_from_eq row18679Orientation.signs 32 9 0x40b8b496b0626052b932b432502121303210b39842962196b28492846084917492b3b2938642b932b43274b18240321082b642969284b18492b3b2938642b43282404296829492848240429692b3b293b398 box18679_13_gram31_run0_eq (box18679_13_gram31_run32_eq)

def box18679_13_gram31 : Tree 12 := .close 41 0x40b8b496b0626052b932b432502121303210b39842962196b28492846084917492b3b2938642b932b43274b18240321082b642969284b18492b3b2938642b43282404296829492848240429692b3b293b398
private theorem box18679_13_gram31_checked : box18679_13_gram31.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram31_run (by decide +kernel)

def box18679_13_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-73001715535640) box18679_13_gram12 box18679_13_gram31
private theorem box18679_13_gram11_checked : box18679_13_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_13_gram11_run box18679_13_gram11_left_eq box18679_13_gram11_right_eq box18679_13_gram12_checked box18679_13_gram31_checked

private def box18679_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram10_right.bind (run row18679Orientation.signs 1 0x4231))).map Grid.toRows)
private def box18679_13_gram32_run0 : Option (Grid 12) := box18679_13_gram32_run0Rows.map Grid.ofRows
private theorem box18679_13_gram32_run0_eq : (box18679_13_gram10_right.bind (run row18679Orientation.signs 1 0x4231)) = box18679_13_gram32_run0 := by decide +kernel

private theorem box18679_13_gram32_run : box18679_13_gram10_right.bind (run row18679Orientation.signs 1 0x4231) = box18679_13_gram32_run0 :=
  box18679_13_gram32_run0_eq

private def box18679_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram32_run0 0 0 3 9 (-73001715535640) false).map Grid.toRows)
private def box18679_13_gram32_left : Option (Grid 12) := box18679_13_gram32_leftRows.map Grid.ofRows
private theorem box18679_13_gram32_left_eq : splitChild? row18679Orientation.signs box18679_13_gram32_run0 0 0 3 9 (-73001715535640) false = box18679_13_gram32_left := by decide +kernel

private def box18679_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram32_run0 0 0 3 9 (-73001715535640) true).map Grid.toRows)
private def box18679_13_gram32_right : Option (Grid 12) := box18679_13_gram32_rightRows.map Grid.ofRows
private theorem box18679_13_gram32_right_eq : splitChild? row18679Orientation.signs box18679_13_gram32_run0 0 0 3 9 (-73001715535640) true = box18679_13_gram32_right := by decide +kernel

private def box18679_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram32_left.bind (run row18679Orientation.signs 20 0x92b8b298926492636320604242312130608486428240324042312130324082314231403143988193))).map Grid.toRows)
private def box18679_13_gram33_run0 : Option (Grid 12) := box18679_13_gram33_run0Rows.map Grid.ofRows
private theorem box18679_13_gram33_run0_eq : (box18679_13_gram32_left.bind (run row18679Orientation.signs 20 0x92b8b298926492636320604242312130608486428240324042312130324082314231403143988193)) = box18679_13_gram33_run0 := by decide +kernel

private theorem box18679_13_gram33_run : box18679_13_gram32_left.bind (run row18679Orientation.signs 20 0x92b8b298926492636320604242312130608486428240324042312130324082314231403143988193) = box18679_13_gram33_run0 :=
  box18679_13_gram33_run0_eq

def box18679_13_gram33 : Tree 12 := .close 20 0x92b8b298926492636320604242312130608486428240324042312130324082314231403143988193
private theorem box18679_13_gram33_checked : box18679_13_gram33.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram33_run (by decide +kernel)

private def box18679_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram32_right.bind (run row18679Orientation.signs 8 0x8231829481949174926474b392b3b398))).map Grid.toRows)
private def box18679_13_gram34_run0 : Option (Grid 12) := box18679_13_gram34_run0Rows.map Grid.ofRows
private theorem box18679_13_gram34_run0_eq : (box18679_13_gram32_right.bind (run row18679Orientation.signs 8 0x8231829481949174926474b392b3b398)) = box18679_13_gram34_run0 := by decide +kernel

private theorem box18679_13_gram34_run : box18679_13_gram32_right.bind (run row18679Orientation.signs 8 0x8231829481949174926474b392b3b398) = box18679_13_gram34_run0 :=
  box18679_13_gram34_run0_eq

private def box18679_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram34_run0 0 0 3 4 (164707495450670) false).map Grid.toRows)
private def box18679_13_gram34_left : Option (Grid 12) := box18679_13_gram34_leftRows.map Grid.ofRows
private theorem box18679_13_gram34_left_eq : splitChild? row18679Orientation.signs box18679_13_gram34_run0 0 0 3 4 (164707495450670) false = box18679_13_gram34_left := by decide +kernel

private def box18679_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_13_gram34_run0 0 0 3 4 (164707495450670) true).map Grid.toRows)
private def box18679_13_gram34_right : Option (Grid 12) := box18679_13_gram34_rightRows.map Grid.ofRows
private theorem box18679_13_gram34_right_eq : splitChild? row18679Orientation.signs box18679_13_gram34_run0 0 0 3 4 (164707495450670) true = box18679_13_gram34_right := by decide +kernel

private def box18679_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram34_left.bind (run row18679Orientation.signs 13 0x8132324142808240213032108294218492648243814342314031))).map Grid.toRows)
private def box18679_13_gram35_run0 : Option (Grid 12) := box18679_13_gram35_run0Rows.map Grid.ofRows
private theorem box18679_13_gram35_run0_eq : (box18679_13_gram34_left.bind (run row18679Orientation.signs 13 0x8132324142808240213032108294218492648243814342314031)) = box18679_13_gram35_run0 := by decide +kernel

private theorem box18679_13_gram35_run : box18679_13_gram34_left.bind (run row18679Orientation.signs 13 0x8132324142808240213032108294218492648243814342314031) = box18679_13_gram35_run0 :=
  box18679_13_gram35_run0_eq

def box18679_13_gram35 : Tree 12 := .close 13 0x8132324142808240213032108294218492648243814342314031
private theorem box18679_13_gram35_checked : box18679_13_gram35.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box18679_13_gram35_run (by decide +kernel)

private def box18679_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_13_gram34_right.bind (run row18679Orientation.signs 25 0x3210329621966194638492849184917481438691437174318240713081949384918491747183874382438143704374314031))).map Grid.toRows)
private def box18679_13_gram36_run0 : Option (Grid 12) := box18679_13_gram36_run0Rows.map Grid.ofRows
private theorem box18679_13_gram36_run0_eq : (box18679_13_gram34_right.bind (run row18679Orientation.signs 25 0x3210329621966194638492849184917481438691437174318240713081949384918491747183874382438143704374314031)) = box18679_13_gram36_run0 := by decide +kernel

private theorem box18679_13_gram36_run : box18679_13_gram34_right.bind (run row18679Orientation.signs 25 0x3210329621966194638492849184917481438691437174318240713081949384918491747183874382438143704374314031) = box18679_13_gram36_run0 :=
  box18679_13_gram36_run0_eq

def box18679_13_gram36 : Tree 12 := .close 25 0x3210329621966194638492849184917481438691437174318240713081949384918491747183874382438143704374314031
private theorem box18679_13_gram36_checked : box18679_13_gram36.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box18679_13_gram36_run (by decide +kernel)

def box18679_13_gram34 : Tree 12 := .split 8 0x8231829481949174926474b392b3b398 3 4 (164707495450670) box18679_13_gram35 box18679_13_gram36
private theorem box18679_13_gram34_checked : box18679_13_gram34.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram34_run box18679_13_gram34_left_eq box18679_13_gram34_right_eq box18679_13_gram35_checked box18679_13_gram36_checked

def box18679_13_gram32 : Tree 12 := .split 1 0x4231 3 9 (-73001715535640) box18679_13_gram33 box18679_13_gram34
private theorem box18679_13_gram32_checked : box18679_13_gram32.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram32_run box18679_13_gram32_left_eq box18679_13_gram32_right_eq box18679_13_gram33_checked box18679_13_gram34_checked

def box18679_13_gram10 : Tree 12 := .split 18 0x823021303210215321303210215321303210215321303210215321303210215321303210 3 4 (126676915688970) box18679_13_gram11 box18679_13_gram32
private theorem box18679_13_gram10_checked : box18679_13_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_13_gram10_run box18679_13_gram10_left_eq box18679_13_gram10_right_eq box18679_13_gram11_checked box18679_13_gram32_checked

def box18679_13_gram0 : Tree 12 := .split 9 0x21303210b498908421534371635121303210 3 9 (-118321138968951) box18679_13_gram1 box18679_13_gram10
private theorem box18679_13_gram0_checked : box18679_13_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_13_start = true :=
  Tree.checkToFrom_split_eq box18679_13_gram0_run box18679_13_gram0_left_eq box18679_13_gram0_right_eq box18679_13_gram1_checked box18679_13_gram10_checked

def box18679_13 : CoherenceTree 12 := .box box18679_13_gram0

theorem box18679_13_checked : box18679_13.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18679_13_gram0)
    box18679_13_start_eq box18679_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
