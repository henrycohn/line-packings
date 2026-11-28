module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18679_15_start : Option (Grid 12) := box18679_15_startRows.map Grid.ofRows
private theorem box18679_15_start_eq : (some (angleStart row18679Pattern row18679Cuts (209329421742506, 209698857649439))) = box18679_15_start := by decide +kernel

private def box18679_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_start.bind (run row18679Orientation.signs 6 0x2130b4989084215343716351))).map Grid.toRows)
private def box18679_15_gram0_run0 : Option (Grid 12) := box18679_15_gram0_run0Rows.map Grid.ofRows
private theorem box18679_15_gram0_run0_eq : (box18679_15_start.bind (run row18679Orientation.signs 6 0x2130b4989084215343716351)) = box18679_15_gram0_run0 := by decide +kernel

private theorem box18679_15_gram0_run : box18679_15_start.bind (run row18679Orientation.signs 6 0x2130b4989084215343716351) = box18679_15_gram0_run0 :=
  box18679_15_gram0_run0_eq

private def box18679_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram0_run0 0 0 3 9 (-119787614801521) false).map Grid.toRows)
private def box18679_15_gram0_left : Option (Grid 12) := box18679_15_gram0_leftRows.map Grid.ofRows
private theorem box18679_15_gram0_left_eq : splitChild? row18679Orientation.signs box18679_15_gram0_run0 0 0 3 9 (-119787614801521) false = box18679_15_gram0_left := by decide +kernel

private def box18679_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram0_run0 0 0 3 9 (-119787614801521) true).map Grid.toRows)
private def box18679_15_gram0_right : Option (Grid 12) := box18679_15_gram0_rightRows.map Grid.ofRows
private theorem box18679_15_gram0_right_eq : splitChild? row18679Orientation.signs box18679_15_gram0_run0 0 0 3 9 (-119787614801521) true = box18679_15_gram0_right := by decide +kernel

private def box18679_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210))).map Grid.toRows)
private def box18679_15_gram1_run0 : Option (Grid 12) := box18679_15_gram1_run0Rows.map Grid.ofRows
private theorem box18679_15_gram1_run0_eq : (box18679_15_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210)) = box18679_15_gram1_run0 := by decide +kernel

private theorem box18679_15_gram1_run : box18679_15_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210) = box18679_15_gram1_run0 :=
  box18679_15_gram1_run0_eq

private def box18679_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram1_run0 0 0 3 4 (89171564105250) false).map Grid.toRows)
private def box18679_15_gram1_left : Option (Grid 12) := box18679_15_gram1_leftRows.map Grid.ofRows
private theorem box18679_15_gram1_left_eq : splitChild? row18679Orientation.signs box18679_15_gram1_run0 0 0 3 4 (89171564105250) false = box18679_15_gram1_left := by decide +kernel

private def box18679_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram1_run0 0 0 3 4 (89171564105250) true).map Grid.toRows)
private def box18679_15_gram1_right : Option (Grid 12) := box18679_15_gram1_rightRows.map Grid.ofRows
private theorem box18679_15_gram1_right_eq : splitChild? row18679Orientation.signs box18679_15_gram1_run0 0 0 3 4 (89171564105250) true = box18679_15_gram1_right := by decide +kernel

private def box18679_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram1_left.bind (run row18679Orientation.signs 13 0x8541824032404031438080435432438032404083814380435431))).map Grid.toRows)
private def box18679_15_gram2_run0 : Option (Grid 12) := box18679_15_gram2_run0Rows.map Grid.ofRows
private theorem box18679_15_gram2_run0_eq : (box18679_15_gram1_left.bind (run row18679Orientation.signs 13 0x8541824032404031438080435432438032404083814380435431)) = box18679_15_gram2_run0 := by decide +kernel

private theorem box18679_15_gram2_run : box18679_15_gram1_left.bind (run row18679Orientation.signs 13 0x8541824032404031438080435432438032404083814380435431) = box18679_15_gram2_run0 :=
  box18679_15_gram2_run0_eq

private def box18679_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram2_run0 0 0 3 9 (-152860028909035) false).map Grid.toRows)
private def box18679_15_gram2_left : Option (Grid 12) := box18679_15_gram2_leftRows.map Grid.ofRows
private theorem box18679_15_gram2_left_eq : splitChild? row18679Orientation.signs box18679_15_gram2_run0 0 0 3 9 (-152860028909035) false = box18679_15_gram2_left := by decide +kernel

private def box18679_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram2_run0 0 0 3 9 (-152860028909035) true).map Grid.toRows)
private def box18679_15_gram2_right : Option (Grid 12) := box18679_15_gram2_rightRows.map Grid.ofRows
private theorem box18679_15_gram2_right_eq : splitChild? row18679Orientation.signs box18679_15_gram2_run0 0 0 3 9 (-152860028909035) true = box18679_15_gram2_right := by decide +kernel

private def box18679_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram2_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_15_gram3_run0 : Option (Grid 12) := box18679_15_gram3_run0Rows.map Grid.ofRows
private theorem box18679_15_gram3_run0_eq : (box18679_15_gram2_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_15_gram3_run0 := by decide +kernel

private theorem box18679_15_gram3_run : box18679_15_gram2_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_15_gram3_run0 :=
  box18679_15_gram3_run0_eq

def box18679_15_gram3 : Tree 12 := .close 1 0x9043
private theorem box18679_15_gram3_checked : box18679_15_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram3_run (by decide +kernel)

private theorem box18679_15_gram4_run : box18679_15_gram2_right.bind (run row18679Orientation.signs 0 0x0) = box18679_15_gram2_right :=
  run_from_zero row18679Orientation.signs 0 box18679_15_gram2_right

private def box18679_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram2_right 0 0 3 9 (-136323821855278) false).map Grid.toRows)
private def box18679_15_gram4_left : Option (Grid 12) := box18679_15_gram4_leftRows.map Grid.ofRows
private theorem box18679_15_gram4_left_eq : splitChild? row18679Orientation.signs box18679_15_gram2_right 0 0 3 9 (-136323821855278) false = box18679_15_gram4_left := by decide +kernel

private def box18679_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram2_right 0 0 3 9 (-136323821855278) true).map Grid.toRows)
private def box18679_15_gram4_right : Option (Grid 12) := box18679_15_gram4_rightRows.map Grid.ofRows
private theorem box18679_15_gram4_right_eq : splitChild? row18679Orientation.signs box18679_15_gram2_right 0 0 3 9 (-136323821855278) true = box18679_15_gram4_right := by decide +kernel

private def box18679_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram4_left.bind (run row18679Orientation.signs 20 0x928092b882b686948691983190319130b29882b6b265819390839253653286916391953190319130))).map Grid.toRows)
private def box18679_15_gram5_run0 : Option (Grid 12) := box18679_15_gram5_run0Rows.map Grid.ofRows
private theorem box18679_15_gram5_run0_eq : (box18679_15_gram4_left.bind (run row18679Orientation.signs 20 0x928092b882b686948691983190319130b29882b6b265819390839253653286916391953190319130)) = box18679_15_gram5_run0 := by decide +kernel

private theorem box18679_15_gram5_run : box18679_15_gram4_left.bind (run row18679Orientation.signs 20 0x928092b882b686948691983190319130b29882b6b265819390839253653286916391953190319130) = box18679_15_gram5_run0 :=
  box18679_15_gram5_run0_eq

def box18679_15_gram5 : Tree 12 := .close 20 0x928092b882b686948691983190319130b29882b6b265819390839253653286916391953190319130
private theorem box18679_15_gram5_checked : box18679_15_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram5_run (by decide +kernel)

private def box18679_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram4_right.bind (run row18679Orientation.signs 7 0x86917230b5987693709391839532))).map Grid.toRows)
private def box18679_15_gram6_run0 : Option (Grid 12) := box18679_15_gram6_run0Rows.map Grid.ofRows
private theorem box18679_15_gram6_run0_eq : (box18679_15_gram4_right.bind (run row18679Orientation.signs 7 0x86917230b5987693709391839532)) = box18679_15_gram6_run0 := by decide +kernel

private theorem box18679_15_gram6_run : box18679_15_gram4_right.bind (run row18679Orientation.signs 7 0x86917230b5987693709391839532) = box18679_15_gram6_run0 :=
  box18679_15_gram6_run0_eq

private def box18679_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram6_run0 0 0 3 4 (73571597287299) false).map Grid.toRows)
private def box18679_15_gram6_left : Option (Grid 12) := box18679_15_gram6_leftRows.map Grid.ofRows
private theorem box18679_15_gram6_left_eq : splitChild? row18679Orientation.signs box18679_15_gram6_run0 0 0 3 4 (73571597287299) false = box18679_15_gram6_left := by decide +kernel

private def box18679_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram6_run0 0 0 3 4 (73571597287299) true).map Grid.toRows)
private def box18679_15_gram6_right : Option (Grid 12) := box18679_15_gram6_rightRows.map Grid.ofRows
private theorem box18679_15_gram6_right_eq : splitChild? row18679Orientation.signs box18679_15_gram6_run0 0 0 3 4 (73571597287299) true = box18679_15_gram6_right := by decide +kernel

private def box18679_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram6_left.bind (run row18679Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box18679_15_gram7_run0 : Option (Grid 12) := box18679_15_gram7_run0Rows.map Grid.ofRows
private theorem box18679_15_gram7_run0_eq : (box18679_15_gram6_left.bind (run row18679Orientation.signs 2 0x43104083)) = box18679_15_gram7_run0 := by decide +kernel

private theorem box18679_15_gram7_run : box18679_15_gram6_left.bind (run row18679Orientation.signs 2 0x43104083) = box18679_15_gram7_run0 :=
  box18679_15_gram7_run0_eq

def box18679_15_gram7 : Tree 12 := .close 2 0x43104083
private theorem box18679_15_gram7_checked : box18679_15_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram7_run (by decide +kernel)

private def box18679_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram6_right.bind (run row18679Orientation.signs 32 0xb420b298b09882b6429686b4926398b26392b982b04292319031b48082403240913092b890b8b298b09882b642962196927672939263b0626052869176919031502182403240213092b8b298b2656394608492632153824391438143653240313240))).map Grid.toRows)
private def box18679_15_gram8_run0 : Option (Grid 12) := box18679_15_gram8_run0Rows.map Grid.ofRows
private theorem box18679_15_gram8_run0_eq : (box18679_15_gram6_right.bind (run row18679Orientation.signs 32 0xb420b298b09882b6429686b4926398b26392b982b04292319031b48082403240913092b890b8b298b09882b642962196927672939263b0626052869176919031502182403240213092b8b298b2656394608492632153824391438143653240313240)) = box18679_15_gram8_run0 := by decide +kernel

private def box18679_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram8_run0.bind (run row18679Orientation.signs 17 0xb420b298b09882b6429686b4926398b26392b982b04292319031b480824032409130))).map Grid.toRows)
private def box18679_15_gram8_run32 : Option (Grid 12) := box18679_15_gram8_run32Rows.map Grid.ofRows
private theorem box18679_15_gram8_run32_eq : (box18679_15_gram8_run0.bind (run row18679Orientation.signs 17 0xb420b298b09882b6429686b4926398b26392b982b04292319031b480824032409130)) = box18679_15_gram8_run32 := by decide +kernel

private theorem box18679_15_gram8_run : box18679_15_gram6_right.bind (run row18679Orientation.signs 49 0xb420b298b09882b6429686b4926398b26392b982b04292319031b48082403240913092b890b8b298b09882b642962196927672939263b0626052869176919031502182403240213092b8b298b2656394608492632153824391438143653240313240) = box18679_15_gram8_run32 :=
  run_from_eq row18679Orientation.signs 32 17 0xb420b298b09882b6429686b4926398b26392b982b04292319031b48082403240913092b890b8b298b09882b642962196927672939263b0626052869176919031502182403240213092b8b298b2656394608492632153824391438143653240313240 box18679_15_gram8_run0_eq (box18679_15_gram8_run32_eq)

def box18679_15_gram8 : Tree 12 := .close 49 0xb420b298b09882b6429686b4926398b26392b982b04292319031b48082403240913092b890b8b298b09882b642962196927672939263b0626052869176919031502182403240213092b8b298b2656394608492632153824391438143653240313240
private theorem box18679_15_gram8_checked : box18679_15_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram8_run (by decide +kernel)

def box18679_15_gram6 : Tree 12 := .split 7 0x86917230b5987693709391839532 3 4 (73571597287299) box18679_15_gram7 box18679_15_gram8
private theorem box18679_15_gram6_checked : box18679_15_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram6_run box18679_15_gram6_left_eq box18679_15_gram6_right_eq box18679_15_gram7_checked box18679_15_gram8_checked

def box18679_15_gram4 : Tree 12 := .split 0 0x0 3 9 (-136323821855278) box18679_15_gram5 box18679_15_gram6
private theorem box18679_15_gram4_checked : box18679_15_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram4_run box18679_15_gram4_left_eq box18679_15_gram4_right_eq box18679_15_gram5_checked box18679_15_gram6_checked

def box18679_15_gram2 : Tree 12 := .split 13 0x8541824032404031438080435432438032404083814380435431 3 9 (-152860028909035) box18679_15_gram3 box18679_15_gram4
private theorem box18679_15_gram2_checked : box18679_15_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram2_run box18679_15_gram2_left_eq box18679_15_gram2_right_eq box18679_15_gram3_checked box18679_15_gram4_checked

private def box18679_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram1_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_15_gram9_run0 : Option (Grid 12) := box18679_15_gram9_run0Rows.map Grid.ofRows
private theorem box18679_15_gram9_run0_eq : (box18679_15_gram1_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_15_gram9_run0 := by decide +kernel

private theorem box18679_15_gram9_run : box18679_15_gram1_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_15_gram9_run0 :=
  box18679_15_gram9_run0_eq

def box18679_15_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_15_gram9_checked : box18679_15_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram9_run (by decide +kernel)

def box18679_15_gram1 : Tree 12 := .split 11 0x82318230213032106397819390832153953121303210 3 4 (89171564105250) box18679_15_gram2 box18679_15_gram9
private theorem box18679_15_gram1_checked : box18679_15_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram1_run box18679_15_gram1_left_eq box18679_15_gram1_right_eq box18679_15_gram2_checked box18679_15_gram9_checked

private def box18679_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram0_right.bind (run row18679Orientation.signs 16 0x8230213032102153213032102130321021533210215321303210215321303210))).map Grid.toRows)
private def box18679_15_gram10_run0 : Option (Grid 12) := box18679_15_gram10_run0Rows.map Grid.ofRows
private theorem box18679_15_gram10_run0_eq : (box18679_15_gram0_right.bind (run row18679Orientation.signs 16 0x8230213032102153213032102130321021533210215321303210215321303210)) = box18679_15_gram10_run0 := by decide +kernel

private theorem box18679_15_gram10_run : box18679_15_gram0_right.bind (run row18679Orientation.signs 16 0x8230213032102153213032102130321021533210215321303210215321303210) = box18679_15_gram10_run0 :=
  box18679_15_gram10_run0_eq

private def box18679_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram10_run0 0 0 3 4 (126491482290291) false).map Grid.toRows)
private def box18679_15_gram10_left : Option (Grid 12) := box18679_15_gram10_leftRows.map Grid.ofRows
private theorem box18679_15_gram10_left_eq : splitChild? row18679Orientation.signs box18679_15_gram10_run0 0 0 3 4 (126491482290291) false = box18679_15_gram10_left := by decide +kernel

private def box18679_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram10_run0 0 0 3 4 (126491482290291) true).map Grid.toRows)
private def box18679_15_gram10_right : Option (Grid 12) := box18679_15_gram10_rightRows.map Grid.ofRows
private theorem box18679_15_gram10_right_eq : splitChild? row18679Orientation.signs box18679_15_gram10_run0 0 0 3 4 (126491482290291) true = box18679_15_gram10_right := by decide +kernel

private def box18679_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram10_left.bind (run row18679Orientation.signs 3 0x8231b1848143))).map Grid.toRows)
private def box18679_15_gram11_run0 : Option (Grid 12) := box18679_15_gram11_run0Rows.map Grid.ofRows
private theorem box18679_15_gram11_run0_eq : (box18679_15_gram10_left.bind (run row18679Orientation.signs 3 0x8231b1848143)) = box18679_15_gram11_run0 := by decide +kernel

private theorem box18679_15_gram11_run : box18679_15_gram10_left.bind (run row18679Orientation.signs 3 0x8231b1848143) = box18679_15_gram11_run0 :=
  box18679_15_gram11_run0_eq

private def box18679_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram11_run0 0 0 3 9 (-74831993377562) false).map Grid.toRows)
private def box18679_15_gram11_left : Option (Grid 12) := box18679_15_gram11_leftRows.map Grid.ofRows
private theorem box18679_15_gram11_left_eq : splitChild? row18679Orientation.signs box18679_15_gram11_run0 0 0 3 9 (-74831993377562) false = box18679_15_gram11_left := by decide +kernel

private def box18679_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram11_run0 0 0 3 9 (-74831993377562) true).map Grid.toRows)
private def box18679_15_gram11_right : Option (Grid 12) := box18679_15_gram11_rightRows.map Grid.ofRows
private theorem box18679_15_gram11_right_eq : splitChild? row18679Orientation.signs box18679_15_gram11_run0 0 0 3 9 (-74831993377562) true = box18679_15_gram11_right := by decide +kernel

private theorem box18679_15_gram12_run : box18679_15_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_15_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_15_gram11_left

private def box18679_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram11_left 0 0 3 4 (89331267825665) false).map Grid.toRows)
private def box18679_15_gram12_left : Option (Grid 12) := box18679_15_gram12_leftRows.map Grid.ofRows
private theorem box18679_15_gram12_left_eq : splitChild? row18679Orientation.signs box18679_15_gram11_left 0 0 3 4 (89331267825665) false = box18679_15_gram12_left := by decide +kernel

private def box18679_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram11_left 0 0 3 4 (89331267825665) true).map Grid.toRows)
private def box18679_15_gram12_right : Option (Grid 12) := box18679_15_gram12_rightRows.map Grid.ofRows
private theorem box18679_15_gram12_right_eq : splitChild? row18679Orientation.signs box18679_15_gram11_left 0 0 3 4 (89331267825665) true = box18679_15_gram12_right := by decide +kernel

private def box18679_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram12_left.bind (run row18679Orientation.signs 13 0x8240854140314380403143808143804343804083804363415431))).map Grid.toRows)
private def box18679_15_gram13_run0 : Option (Grid 12) := box18679_15_gram13_run0Rows.map Grid.ofRows
private theorem box18679_15_gram13_run0_eq : (box18679_15_gram12_left.bind (run row18679Orientation.signs 13 0x8240854140314380403143808143804343804083804363415431)) = box18679_15_gram13_run0 := by decide +kernel

private theorem box18679_15_gram13_run : box18679_15_gram12_left.bind (run row18679Orientation.signs 13 0x8240854140314380403143808143804343804083804363415431) = box18679_15_gram13_run0 :=
  box18679_15_gram13_run0_eq

private def box18679_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram13_run0 0 0 3 9 (-97309804089542) false).map Grid.toRows)
private def box18679_15_gram13_left : Option (Grid 12) := box18679_15_gram13_leftRows.map Grid.ofRows
private theorem box18679_15_gram13_left_eq : splitChild? row18679Orientation.signs box18679_15_gram13_run0 0 0 3 9 (-97309804089542) false = box18679_15_gram13_left := by decide +kernel

private def box18679_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram13_run0 0 0 3 9 (-97309804089542) true).map Grid.toRows)
private def box18679_15_gram13_right : Option (Grid 12) := box18679_15_gram13_rightRows.map Grid.ofRows
private theorem box18679_15_gram13_right_eq : splitChild? row18679Orientation.signs box18679_15_gram13_run0 0 0 3 9 (-97309804089542) true = box18679_15_gram13_right := by decide +kernel

private def box18679_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram13_left.bind (run row18679Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18679_15_gram14_run0 : Option (Grid 12) := box18679_15_gram14_run0Rows.map Grid.ofRows
private theorem box18679_15_gram14_run0_eq : (box18679_15_gram13_left.bind (run row18679Orientation.signs 1 0x9531)) = box18679_15_gram14_run0 := by decide +kernel

private theorem box18679_15_gram14_run : box18679_15_gram13_left.bind (run row18679Orientation.signs 1 0x9531) = box18679_15_gram14_run0 :=
  box18679_15_gram14_run0_eq

private def box18679_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram14_run0 0 0 3 4 (73611067367416) false).map Grid.toRows)
private def box18679_15_gram14_left : Option (Grid 12) := box18679_15_gram14_leftRows.map Grid.ofRows
private theorem box18679_15_gram14_left_eq : splitChild? row18679Orientation.signs box18679_15_gram14_run0 0 0 3 4 (73611067367416) false = box18679_15_gram14_left := by decide +kernel

private def box18679_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram14_run0 0 0 3 4 (73611067367416) true).map Grid.toRows)
private def box18679_15_gram14_right : Option (Grid 12) := box18679_15_gram14_rightRows.map Grid.ofRows
private theorem box18679_15_gram14_right_eq : splitChild? row18679Orientation.signs box18679_15_gram14_run0 0 0 3 4 (73611067367416) true = box18679_15_gram14_right := by decide +kernel

private def box18679_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram14_left.bind (run row18679Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box18679_15_gram15_run0 : Option (Grid 12) := box18679_15_gram15_run0Rows.map Grid.ofRows
private theorem box18679_15_gram15_run0_eq : (box18679_15_gram14_left.bind (run row18679Orientation.signs 2 0x43104083)) = box18679_15_gram15_run0 := by decide +kernel

private theorem box18679_15_gram15_run : box18679_15_gram14_left.bind (run row18679Orientation.signs 2 0x43104083) = box18679_15_gram15_run0 :=
  box18679_15_gram15_run0_eq

def box18679_15_gram15 : Tree 12 := .close 2 0x43104083
private theorem box18679_15_gram15_checked : box18679_15_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram15_run (by decide +kernel)

private def box18679_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram14_right.bind (run row18679Orientation.signs 25 0xb26560846052864250212130b598b08495326532b061854182403240b1986084865321538243914380436532543240313240))).map Grid.toRows)
private def box18679_15_gram16_run0 : Option (Grid 12) := box18679_15_gram16_run0Rows.map Grid.ofRows
private theorem box18679_15_gram16_run0_eq : (box18679_15_gram14_right.bind (run row18679Orientation.signs 25 0xb26560846052864250212130b598b08495326532b061854182403240b1986084865321538243914380436532543240313240)) = box18679_15_gram16_run0 := by decide +kernel

private theorem box18679_15_gram16_run : box18679_15_gram14_right.bind (run row18679Orientation.signs 25 0xb26560846052864250212130b598b08495326532b061854182403240b1986084865321538243914380436532543240313240) = box18679_15_gram16_run0 :=
  box18679_15_gram16_run0_eq

private def box18679_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram16_run0 0 0 3 9 (-108548709445532) false).map Grid.toRows)
private def box18679_15_gram16_left : Option (Grid 12) := box18679_15_gram16_leftRows.map Grid.ofRows
private theorem box18679_15_gram16_left_eq : splitChild? row18679Orientation.signs box18679_15_gram16_run0 0 0 3 9 (-108548709445532) false = box18679_15_gram16_left := by decide +kernel

private def box18679_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram16_run0 0 0 3 9 (-108548709445532) true).map Grid.toRows)
private def box18679_15_gram16_right : Option (Grid 12) := box18679_15_gram16_rightRows.map Grid.ofRows
private theorem box18679_15_gram16_right_eq : splitChild? row18679Orientation.signs box18679_15_gram16_run0 0 0 3 9 (-108548709445532) true = box18679_15_gram16_right := by decide +kernel

private def box18679_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram16_left.bind (run row18679Orientation.signs 31 0x92b898b2b9829261824091302130321090b8b29882b642962196926386536392b062913292b8b29892766084769372939263869172306397709390839143))).map Grid.toRows)
private def box18679_15_gram17_run0 : Option (Grid 12) := box18679_15_gram17_run0Rows.map Grid.ofRows
private theorem box18679_15_gram17_run0_eq : (box18679_15_gram16_left.bind (run row18679Orientation.signs 31 0x92b898b2b9829261824091302130321090b8b29882b642962196926386536392b062913292b8b29892766084769372939263869172306397709390839143)) = box18679_15_gram17_run0 := by decide +kernel

private theorem box18679_15_gram17_run : box18679_15_gram16_left.bind (run row18679Orientation.signs 31 0x92b898b2b9829261824091302130321090b8b29882b642962196926386536392b062913292b8b29892766084769372939263869172306397709390839143) = box18679_15_gram17_run0 :=
  box18679_15_gram17_run0_eq

def box18679_15_gram17 : Tree 12 := .close 31 0x92b898b2b9829261824091302130321090b8b29882b642962196926386536392b062913292b8b29892766084769372939263869172306397709390839143
private theorem box18679_15_gram17_checked : box18679_15_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram17_run (by decide +kernel)

private def box18679_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram16_right.bind (run row18679Orientation.signs 25 0x32b8b39882b686b4b384b982b3429832b48082403210b29882b642962196926386536392b062913292b8b298b09890839263))).map Grid.toRows)
private def box18679_15_gram18_run0 : Option (Grid 12) := box18679_15_gram18_run0Rows.map Grid.ofRows
private theorem box18679_15_gram18_run0_eq : (box18679_15_gram16_right.bind (run row18679Orientation.signs 25 0x32b8b39882b686b4b384b982b3429832b48082403210b29882b642962196926386536392b062913292b8b298b09890839263)) = box18679_15_gram18_run0 := by decide +kernel

private theorem box18679_15_gram18_run : box18679_15_gram16_right.bind (run row18679Orientation.signs 25 0x32b8b39882b686b4b384b982b3429832b48082403210b29882b642962196926386536392b062913292b8b298b09890839263) = box18679_15_gram18_run0 :=
  box18679_15_gram18_run0_eq

def box18679_15_gram18 : Tree 12 := .close 25 0x32b8b39882b686b4b384b982b3429832b48082403210b29882b642962196926386536392b062913292b8b298b09890839263
private theorem box18679_15_gram18_checked : box18679_15_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram18_run (by decide +kernel)

def box18679_15_gram16 : Tree 12 := .split 25 0xb26560846052864250212130b598b08495326532b061854182403240b1986084865321538243914380436532543240313240 3 9 (-108548709445532) box18679_15_gram17 box18679_15_gram18
private theorem box18679_15_gram16_checked : box18679_15_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram16_run box18679_15_gram16_left_eq box18679_15_gram16_right_eq box18679_15_gram17_checked box18679_15_gram18_checked

def box18679_15_gram14 : Tree 12 := .split 1 0x9531 3 4 (73611067367416) box18679_15_gram15 box18679_15_gram16
private theorem box18679_15_gram14_checked : box18679_15_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram14_run box18679_15_gram14_left_eq box18679_15_gram14_right_eq box18679_15_gram15_checked box18679_15_gram16_checked

private theorem box18679_15_gram19_run : box18679_15_gram13_right.bind (run row18679Orientation.signs 0 0x0) = box18679_15_gram13_right :=
  run_from_zero row18679Orientation.signs 0 box18679_15_gram13_right

private def box18679_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram13_right 0 0 3 4 (73611067367416) false).map Grid.toRows)
private def box18679_15_gram19_left : Option (Grid 12) := box18679_15_gram19_leftRows.map Grid.ofRows
private theorem box18679_15_gram19_left_eq : splitChild? row18679Orientation.signs box18679_15_gram13_right 0 0 3 4 (73611067367416) false = box18679_15_gram19_left := by decide +kernel

private def box18679_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram13_right 0 0 3 4 (73611067367416) true).map Grid.toRows)
private def box18679_15_gram19_right : Option (Grid 12) := box18679_15_gram19_rightRows.map Grid.ofRows
private theorem box18679_15_gram19_right_eq : splitChild? row18679Orientation.signs box18679_15_gram13_right 0 0 3 4 (73611067367416) true = box18679_15_gram19_right := by decide +kernel

private def box18679_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram19_left.bind (run row18679Orientation.signs 4 0x4293926363413240))).map Grid.toRows)
private def box18679_15_gram20_run0 : Option (Grid 12) := box18679_15_gram20_run0Rows.map Grid.ofRows
private theorem box18679_15_gram20_run0_eq : (box18679_15_gram19_left.bind (run row18679Orientation.signs 4 0x4293926363413240)) = box18679_15_gram20_run0 := by decide +kernel

private theorem box18679_15_gram20_run : box18679_15_gram19_left.bind (run row18679Orientation.signs 4 0x4293926363413240) = box18679_15_gram20_run0 :=
  box18679_15_gram20_run0_eq

def box18679_15_gram20 : Tree 12 := .close 4 0x4293926363413240
private theorem box18679_15_gram20_checked : box18679_15_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram20_run (by decide +kernel)

private def box18679_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram19_right.bind (run row18679Orientation.signs 14 0x439663946384865363926532324092b8b298b2969263824340313240))).map Grid.toRows)
private def box18679_15_gram21_run0 : Option (Grid 12) := box18679_15_gram21_run0Rows.map Grid.ofRows
private theorem box18679_15_gram21_run0_eq : (box18679_15_gram19_right.bind (run row18679Orientation.signs 14 0x439663946384865363926532324092b8b298b2969263824340313240)) = box18679_15_gram21_run0 := by decide +kernel

private theorem box18679_15_gram21_run : box18679_15_gram19_right.bind (run row18679Orientation.signs 14 0x439663946384865363926532324092b8b298b2969263824340313240) = box18679_15_gram21_run0 :=
  box18679_15_gram21_run0_eq

def box18679_15_gram21 : Tree 12 := .close 14 0x439663946384865363926532324092b8b298b2969263824340313240
private theorem box18679_15_gram21_checked : box18679_15_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram21_run (by decide +kernel)

def box18679_15_gram19 : Tree 12 := .split 0 0x0 3 4 (73611067367416) box18679_15_gram20 box18679_15_gram21
private theorem box18679_15_gram19_checked : box18679_15_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram19_run box18679_15_gram19_left_eq box18679_15_gram19_right_eq box18679_15_gram20_checked box18679_15_gram21_checked

def box18679_15_gram13 : Tree 12 := .split 13 0x8240854140314380403143808143804343804083804363415431 3 9 (-97309804089542) box18679_15_gram14 box18679_15_gram19
private theorem box18679_15_gram13_checked : box18679_15_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram13_run box18679_15_gram13_left_eq box18679_15_gram13_right_eq box18679_15_gram14_checked box18679_15_gram19_checked

private def box18679_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram12_right.bind (run row18679Orientation.signs 3 0x864282404031))).map Grid.toRows)
private def box18679_15_gram22_run0 : Option (Grid 12) := box18679_15_gram22_run0Rows.map Grid.ofRows
private theorem box18679_15_gram22_run0_eq : (box18679_15_gram12_right.bind (run row18679Orientation.signs 3 0x864282404031)) = box18679_15_gram22_run0 := by decide +kernel

private theorem box18679_15_gram22_run : box18679_15_gram12_right.bind (run row18679Orientation.signs 3 0x864282404031) = box18679_15_gram22_run0 :=
  box18679_15_gram22_run0_eq

private def box18679_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram22_run0 0 0 3 9 (-97309804089542) false).map Grid.toRows)
private def box18679_15_gram22_left : Option (Grid 12) := box18679_15_gram22_leftRows.map Grid.ofRows
private theorem box18679_15_gram22_left_eq : splitChild? row18679Orientation.signs box18679_15_gram22_run0 0 0 3 9 (-97309804089542) false = box18679_15_gram22_left := by decide +kernel

private def box18679_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram22_run0 0 0 3 9 (-97309804089542) true).map Grid.toRows)
private def box18679_15_gram22_right : Option (Grid 12) := box18679_15_gram22_rightRows.map Grid.ofRows
private theorem box18679_15_gram22_right_eq : splitChild? row18679Orientation.signs box18679_15_gram22_run0 0 0 3 9 (-97309804089542) true = box18679_15_gram22_right := by decide +kernel

private def box18679_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram22_left.bind (run row18679Orientation.signs 2 0x70939043))).map Grid.toRows)
private def box18679_15_gram23_run0 : Option (Grid 12) := box18679_15_gram23_run0Rows.map Grid.ofRows
private theorem box18679_15_gram23_run0_eq : (box18679_15_gram22_left.bind (run row18679Orientation.signs 2 0x70939043)) = box18679_15_gram23_run0 := by decide +kernel

private theorem box18679_15_gram23_run : box18679_15_gram22_left.bind (run row18679Orientation.signs 2 0x70939043) = box18679_15_gram23_run0 :=
  box18679_15_gram23_run0_eq

private def box18679_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram23_run0 0 0 3 4 (107911375057978) false).map Grid.toRows)
private def box18679_15_gram23_left : Option (Grid 12) := box18679_15_gram23_leftRows.map Grid.ofRows
private theorem box18679_15_gram23_left_eq : splitChild? row18679Orientation.signs box18679_15_gram23_run0 0 0 3 4 (107911375057978) false = box18679_15_gram23_left := by decide +kernel

private def box18679_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram23_run0 0 0 3 4 (107911375057978) true).map Grid.toRows)
private def box18679_15_gram23_right : Option (Grid 12) := box18679_15_gram23_rightRows.map Grid.ofRows
private theorem box18679_15_gram23_right_eq : splitChild? row18679Orientation.signs box18679_15_gram23_run0 0 0 3 4 (107911375057978) true = box18679_15_gram23_right := by decide +kernel

private def box18679_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram23_left.bind (run row18679Orientation.signs 24 0x60526532502121306384b08460848691b0618541824072403240b1986084749372539143814370435432543140313240))).map Grid.toRows)
private def box18679_15_gram24_run0 : Option (Grid 12) := box18679_15_gram24_run0Rows.map Grid.ofRows
private theorem box18679_15_gram24_run0_eq : (box18679_15_gram23_left.bind (run row18679Orientation.signs 24 0x60526532502121306384b08460848691b0618541824072403240b1986084749372539143814370435432543140313240)) = box18679_15_gram24_run0 := by decide +kernel

private theorem box18679_15_gram24_run : box18679_15_gram23_left.bind (run row18679Orientation.signs 24 0x60526532502121306384b08460848691b0618541824072403240b1986084749372539143814370435432543140313240) = box18679_15_gram24_run0 :=
  box18679_15_gram24_run0_eq

private def box18679_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram24_run0 0 0 3 9 (-108548709445532) false).map Grid.toRows)
private def box18679_15_gram24_left : Option (Grid 12) := box18679_15_gram24_leftRows.map Grid.ofRows
private theorem box18679_15_gram24_left_eq : splitChild? row18679Orientation.signs box18679_15_gram24_run0 0 0 3 9 (-108548709445532) false = box18679_15_gram24_left := by decide +kernel

private def box18679_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram24_run0 0 0 3 9 (-108548709445532) true).map Grid.toRows)
private def box18679_15_gram24_right : Option (Grid 12) := box18679_15_gram24_rightRows.map Grid.ofRows
private theorem box18679_15_gram24_right_eq : splitChild? row18679Orientation.signs box18679_15_gram24_run0 0 0 3 9 (-108548709445532) true = box18679_15_gram24_right := by decide +kernel

private def box18679_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram24_left.bind (run row18679Orientation.signs 22 0xb084b493b342b042b480428082b992b8b29882b69263b0628691b291b198b098927663947693729392439143))).map Grid.toRows)
private def box18679_15_gram25_run0 : Option (Grid 12) := box18679_15_gram25_run0Rows.map Grid.ofRows
private theorem box18679_15_gram25_run0_eq : (box18679_15_gram24_left.bind (run row18679Orientation.signs 22 0xb084b493b342b042b480428082b992b8b29882b69263b0628691b291b198b098927663947693729392439143)) = box18679_15_gram25_run0 := by decide +kernel

private theorem box18679_15_gram25_run : box18679_15_gram24_left.bind (run row18679Orientation.signs 22 0xb084b493b342b042b480428082b992b8b29882b69263b0628691b291b198b098927663947693729392439143) = box18679_15_gram25_run0 :=
  box18679_15_gram25_run0_eq

def box18679_15_gram25 : Tree 12 := .close 22 0xb084b493b342b042b480428082b992b8b29882b69263b0628691b291b198b098927663947693729392439143
private theorem box18679_15_gram25_checked : box18679_15_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram25_run (by decide +kernel)

private def box18679_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram24_right.bind (run row18679Orientation.signs 30 0x82b6869498b29261824091302130321090b8b29882b6429621966184926386536392b06292b8b29882b6638492638691b271b7616394729392639143))).map Grid.toRows)
private def box18679_15_gram26_run0 : Option (Grid 12) := box18679_15_gram26_run0Rows.map Grid.ofRows
private theorem box18679_15_gram26_run0_eq : (box18679_15_gram24_right.bind (run row18679Orientation.signs 30 0x82b6869498b29261824091302130321090b8b29882b6429621966184926386536392b06292b8b29882b6638492638691b271b7616394729392639143)) = box18679_15_gram26_run0 := by decide +kernel

private theorem box18679_15_gram26_run : box18679_15_gram24_right.bind (run row18679Orientation.signs 30 0x82b6869498b29261824091302130321090b8b29882b6429621966184926386536392b06292b8b29882b6638492638691b271b7616394729392639143) = box18679_15_gram26_run0 :=
  box18679_15_gram26_run0_eq

def box18679_15_gram26 : Tree 12 := .close 30 0x82b6869498b29261824091302130321090b8b29882b6429621966184926386536392b06292b8b29882b6638492638691b271b7616394729392639143
private theorem box18679_15_gram26_checked : box18679_15_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram26_run (by decide +kernel)

def box18679_15_gram24 : Tree 12 := .split 24 0x60526532502121306384b08460848691b0618541824072403240b1986084749372539143814370435432543140313240 3 9 (-108548709445532) box18679_15_gram25 box18679_15_gram26
private theorem box18679_15_gram24_checked : box18679_15_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram24_run box18679_15_gram24_left_eq box18679_15_gram24_right_eq box18679_15_gram25_checked box18679_15_gram26_checked

private def box18679_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram23_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_15_gram27_run0 : Option (Grid 12) := box18679_15_gram27_run0Rows.map Grid.ofRows
private theorem box18679_15_gram27_run0_eq : (box18679_15_gram23_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_15_gram27_run0 := by decide +kernel

private theorem box18679_15_gram27_run : box18679_15_gram23_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_15_gram27_run0 :=
  box18679_15_gram27_run0_eq

def box18679_15_gram27 : Tree 12 := .close 1 0x9043
private theorem box18679_15_gram27_checked : box18679_15_gram27.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram27_run (by decide +kernel)

def box18679_15_gram23 : Tree 12 := .split 2 0x70939043 3 4 (107911375057978) box18679_15_gram24 box18679_15_gram27
private theorem box18679_15_gram23_checked : box18679_15_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram23_run box18679_15_gram23_left_eq box18679_15_gram23_right_eq box18679_15_gram24_checked box18679_15_gram27_checked

private theorem box18679_15_gram28_run : box18679_15_gram22_right.bind (run row18679Orientation.signs 0 0x0) = box18679_15_gram22_right :=
  run_from_zero row18679Orientation.signs 0 box18679_15_gram22_right

private def box18679_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram22_right 0 0 3 4 (107911375057978) false).map Grid.toRows)
private def box18679_15_gram28_left : Option (Grid 12) := box18679_15_gram28_leftRows.map Grid.ofRows
private theorem box18679_15_gram28_left_eq : splitChild? row18679Orientation.signs box18679_15_gram22_right 0 0 3 4 (107911375057978) false = box18679_15_gram28_left := by decide +kernel

private def box18679_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram22_right 0 0 3 4 (107911375057978) true).map Grid.toRows)
private def box18679_15_gram28_right : Option (Grid 12) := box18679_15_gram28_rightRows.map Grid.ofRows
private theorem box18679_15_gram28_right_eq : splitChild? row18679Orientation.signs box18679_15_gram22_right 0 0 3 4 (107911375057978) true = box18679_15_gram28_right := by decide +kernel

private def box18679_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram28_left.bind (run row18679Orientation.signs 15 0x638486428541824032402130b38472538243814370435432543140313240))).map Grid.toRows)
private def box18679_15_gram29_run0 : Option (Grid 12) := box18679_15_gram29_run0Rows.map Grid.ofRows
private theorem box18679_15_gram29_run0_eq : (box18679_15_gram28_left.bind (run row18679Orientation.signs 15 0x638486428541824032402130b38472538243814370435432543140313240)) = box18679_15_gram29_run0 := by decide +kernel

private theorem box18679_15_gram29_run : box18679_15_gram28_left.bind (run row18679Orientation.signs 15 0x638486428541824032402130b38472538243814370435432543140313240) = box18679_15_gram29_run0 :=
  box18679_15_gram29_run0_eq

private def box18679_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram29_run0 0 0 3 9 (-86070898733552) false).map Grid.toRows)
private def box18679_15_gram29_left : Option (Grid 12) := box18679_15_gram29_leftRows.map Grid.ofRows
private theorem box18679_15_gram29_left_eq : splitChild? row18679Orientation.signs box18679_15_gram29_run0 0 0 3 9 (-86070898733552) false = box18679_15_gram29_left := by decide +kernel

private def box18679_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram29_run0 0 0 3 9 (-86070898733552) true).map Grid.toRows)
private def box18679_15_gram29_right : Option (Grid 12) := box18679_15_gram29_rightRows.map Grid.ofRows
private theorem box18679_15_gram29_right_eq : splitChild? row18679Orientation.signs box18679_15_gram29_run0 0 0 3 9 (-86070898733552) true = box18679_15_gram29_right := by decide +kernel

private def box18679_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram29_left.bind (run row18679Orientation.signs 22 0x31203296219663846184865363926532913292b8b29882b6b2717293b7617240b19874937093926391439043))).map Grid.toRows)
private def box18679_15_gram30_run0 : Option (Grid 12) := box18679_15_gram30_run0Rows.map Grid.ofRows
private theorem box18679_15_gram30_run0_eq : (box18679_15_gram29_left.bind (run row18679Orientation.signs 22 0x31203296219663846184865363926532913292b8b29882b6b2717293b7617240b19874937093926391439043)) = box18679_15_gram30_run0 := by decide +kernel

private theorem box18679_15_gram30_run : box18679_15_gram29_left.bind (run row18679Orientation.signs 22 0x31203296219663846184865363926532913292b8b29882b6b2717293b7617240b19874937093926391439043) = box18679_15_gram30_run0 :=
  box18679_15_gram30_run0_eq

def box18679_15_gram30 : Tree 12 := .close 22 0x31203296219663846184865363926532913292b8b29882b6b2717293b7617240b19874937093926391439043
private theorem box18679_15_gram30_checked : box18679_15_gram30.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram30_run (by decide +kernel)

private def box18679_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram29_right.bind (run row18679Orientation.signs 7 0x928382b992b8b29882b6b2939263))).map Grid.toRows)
private def box18679_15_gram31_run0 : Option (Grid 12) := box18679_15_gram31_run0Rows.map Grid.ofRows
private theorem box18679_15_gram31_run0_eq : (box18679_15_gram29_right.bind (run row18679Orientation.signs 7 0x928382b992b8b29882b6b2939263)) = box18679_15_gram31_run0 := by decide +kernel

private theorem box18679_15_gram31_run : box18679_15_gram29_right.bind (run row18679Orientation.signs 7 0x928382b992b8b29882b6b2939263) = box18679_15_gram31_run0 :=
  box18679_15_gram31_run0_eq

def box18679_15_gram31 : Tree 12 := .close 7 0x928382b992b8b29882b6b2939263
private theorem box18679_15_gram31_checked : box18679_15_gram31.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram31_run (by decide +kernel)

def box18679_15_gram29 : Tree 12 := .split 15 0x638486428541824032402130b38472538243814370435432543140313240 3 9 (-86070898733552) box18679_15_gram30 box18679_15_gram31
private theorem box18679_15_gram29_checked : box18679_15_gram29.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram29_run box18679_15_gram29_left_eq box18679_15_gram29_right_eq box18679_15_gram30_checked box18679_15_gram31_checked

private def box18679_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram28_right.bind (run row18679Orientation.signs 22 0x92649263639242313240213092b8b29882b66384b293926386424231824032402130b3846384804340313240))).map Grid.toRows)
private def box18679_15_gram32_run0 : Option (Grid 12) := box18679_15_gram32_run0Rows.map Grid.ofRows
private theorem box18679_15_gram32_run0_eq : (box18679_15_gram28_right.bind (run row18679Orientation.signs 22 0x92649263639242313240213092b8b29882b66384b293926386424231824032402130b3846384804340313240)) = box18679_15_gram32_run0 := by decide +kernel

private theorem box18679_15_gram32_run : box18679_15_gram28_right.bind (run row18679Orientation.signs 22 0x92649263639242313240213092b8b29882b66384b293926386424231824032402130b3846384804340313240) = box18679_15_gram32_run0 :=
  box18679_15_gram32_run0_eq

def box18679_15_gram32 : Tree 12 := .close 22 0x92649263639242313240213092b8b29882b66384b293926386424231824032402130b3846384804340313240
private theorem box18679_15_gram32_checked : box18679_15_gram32.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram32_run (by decide +kernel)

def box18679_15_gram28 : Tree 12 := .split 0 0x0 3 4 (107911375057978) box18679_15_gram29 box18679_15_gram32
private theorem box18679_15_gram28_checked : box18679_15_gram28.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram28_run box18679_15_gram28_left_eq box18679_15_gram28_right_eq box18679_15_gram29_checked box18679_15_gram32_checked

def box18679_15_gram22 : Tree 12 := .split 3 0x864282404031 3 9 (-97309804089542) box18679_15_gram23 box18679_15_gram28
private theorem box18679_15_gram22_checked : box18679_15_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram22_run box18679_15_gram22_left_eq box18679_15_gram22_right_eq box18679_15_gram23_checked box18679_15_gram28_checked

def box18679_15_gram12 : Tree 12 := .split 0 0x0 3 4 (89331267825665) box18679_15_gram13 box18679_15_gram22
private theorem box18679_15_gram12_checked : box18679_15_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram12_run box18679_15_gram12_left_eq box18679_15_gram12_right_eq box18679_15_gram13_checked box18679_15_gram22_checked

private theorem box18679_15_gram33_run : box18679_15_gram11_right.bind (run row18679Orientation.signs 0 0x0) = box18679_15_gram11_right :=
  run_from_zero row18679Orientation.signs 0 box18679_15_gram11_right

private def box18679_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram11_right 0 0 3 4 (89331267825665) false).map Grid.toRows)
private def box18679_15_gram33_left : Option (Grid 12) := box18679_15_gram33_leftRows.map Grid.ofRows
private theorem box18679_15_gram33_left_eq : splitChild? row18679Orientation.signs box18679_15_gram11_right 0 0 3 4 (89331267825665) false = box18679_15_gram33_left := by decide +kernel

private def box18679_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram11_right 0 0 3 4 (89331267825665) true).map Grid.toRows)
private def box18679_15_gram33_right : Option (Grid 12) := box18679_15_gram33_rightRows.map Grid.ofRows
private theorem box18679_15_gram33_right_eq : splitChild? row18679Orientation.signs box18679_15_gram11_right 0 0 3 4 (89331267825665) true = box18679_15_gram33_right := by decide +kernel

private def box18679_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram33_left.bind (run row18679Orientation.signs 4 0x3296639492436341))).map Grid.toRows)
private def box18679_15_gram34_run0 : Option (Grid 12) := box18679_15_gram34_run0Rows.map Grid.ofRows
private theorem box18679_15_gram34_run0_eq : (box18679_15_gram33_left.bind (run row18679Orientation.signs 4 0x3296639492436341)) = box18679_15_gram34_run0 := by decide +kernel

private theorem box18679_15_gram34_run : box18679_15_gram33_left.bind (run row18679Orientation.signs 4 0x3296639492436341) = box18679_15_gram34_run0 :=
  box18679_15_gram34_run0_eq

def box18679_15_gram34 : Tree 12 := .close 4 0x3296639492436341
private theorem box18679_15_gram34_checked : box18679_15_gram34.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram34_run (by decide +kernel)

private def box18679_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram33_right.bind (run row18679Orientation.signs 6 0x213063848642824032404031))).map Grid.toRows)
private def box18679_15_gram35_run0 : Option (Grid 12) := box18679_15_gram35_run0Rows.map Grid.ofRows
private theorem box18679_15_gram35_run0_eq : (box18679_15_gram33_right.bind (run row18679Orientation.signs 6 0x213063848642824032404031)) = box18679_15_gram35_run0 := by decide +kernel

private theorem box18679_15_gram35_run : box18679_15_gram33_right.bind (run row18679Orientation.signs 6 0x213063848642824032404031) = box18679_15_gram35_run0 :=
  box18679_15_gram35_run0_eq

private def box18679_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram35_run0 0 0 3 9 (-52354182665582) false).map Grid.toRows)
private def box18679_15_gram35_left : Option (Grid 12) := box18679_15_gram35_leftRows.map Grid.ofRows
private theorem box18679_15_gram35_left_eq : splitChild? row18679Orientation.signs box18679_15_gram35_run0 0 0 3 9 (-52354182665582) false = box18679_15_gram35_left := by decide +kernel

private def box18679_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram35_run0 0 0 3 9 (-52354182665582) true).map Grid.toRows)
private def box18679_15_gram35_right : Option (Grid 12) := box18679_15_gram35_rightRows.map Grid.ofRows
private theorem box18679_15_gram35_right_eq : splitChild? row18679Orientation.signs box18679_15_gram35_run0 0 0 3 9 (-52354182665582) true = box18679_15_gram35_right := by decide +kernel

private def box18679_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram35_left.bind (run row18679Orientation.signs 11 0x82b66384b2939263864282b66384864282b6b2939263))).map Grid.toRows)
private def box18679_15_gram36_run0 : Option (Grid 12) := box18679_15_gram36_run0Rows.map Grid.ofRows
private theorem box18679_15_gram36_run0_eq : (box18679_15_gram35_left.bind (run row18679Orientation.signs 11 0x82b66384b2939263864282b66384864282b6b2939263)) = box18679_15_gram36_run0 := by decide +kernel

private theorem box18679_15_gram36_run : box18679_15_gram35_left.bind (run row18679Orientation.signs 11 0x82b66384b2939263864282b66384864282b6b2939263) = box18679_15_gram36_run0 :=
  box18679_15_gram36_run0_eq

private def box18679_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram36_run0 0 0 3 4 (107911375057978) false).map Grid.toRows)
private def box18679_15_gram36_left : Option (Grid 12) := box18679_15_gram36_leftRows.map Grid.ofRows
private theorem box18679_15_gram36_left_eq : splitChild? row18679Orientation.signs box18679_15_gram36_run0 0 0 3 4 (107911375057978) false = box18679_15_gram36_left := by decide +kernel

private def box18679_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram36_run0 0 0 3 4 (107911375057978) true).map Grid.toRows)
private def box18679_15_gram36_right : Option (Grid 12) := box18679_15_gram36_rightRows.map Grid.ofRows
private theorem box18679_15_gram36_right_eq : splitChild? row18679Orientation.signs box18679_15_gram36_run0 0 0 3 4 (107911375057978) true = box18679_15_gram36_right := by decide +kernel

private def box18679_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram36_left.bind (run row18679Orientation.signs 9 0xb932b2313240b398b1989183984381434031))).map Grid.toRows)
private def box18679_15_gram37_run0 : Option (Grid 12) := box18679_15_gram37_run0Rows.map Grid.ofRows
private theorem box18679_15_gram37_run0_eq : (box18679_15_gram36_left.bind (run row18679Orientation.signs 9 0xb932b2313240b398b1989183984381434031)) = box18679_15_gram37_run0 := by decide +kernel

private theorem box18679_15_gram37_run : box18679_15_gram36_left.bind (run row18679Orientation.signs 9 0xb932b2313240b398b1989183984381434031) = box18679_15_gram37_run0 :=
  box18679_15_gram37_run0_eq

def box18679_15_gram37 : Tree 12 := .close 9 0xb932b2313240b398b1989183984381434031
private theorem box18679_15_gram37_checked : box18679_15_gram37.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram37_run (by decide +kernel)

private def box18679_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram36_right.bind (run row18679Orientation.signs 28 0x40b3b483b043b392b0626052b9326532b432b061b231502132402130b398b198b38460849174749392638143214380438642423140313240))).map Grid.toRows)
private def box18679_15_gram38_run0 : Option (Grid 12) := box18679_15_gram38_run0Rows.map Grid.ofRows
private theorem box18679_15_gram38_run0_eq : (box18679_15_gram36_right.bind (run row18679Orientation.signs 28 0x40b3b483b043b392b0626052b9326532b432b061b231502132402130b398b198b38460849174749392638143214380438642423140313240)) = box18679_15_gram38_run0 := by decide +kernel

private theorem box18679_15_gram38_run : box18679_15_gram36_right.bind (run row18679Orientation.signs 28 0x40b3b483b043b392b0626052b9326532b432b061b231502132402130b398b198b38460849174749392638143214380438642423140313240) = box18679_15_gram38_run0 :=
  box18679_15_gram38_run0_eq

def box18679_15_gram38 : Tree 12 := .close 28 0x40b3b483b043b392b0626052b9326532b432b061b231502132402130b398b198b38460849174749392638143214380438642423140313240
private theorem box18679_15_gram38_checked : box18679_15_gram38.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram38_run (by decide +kernel)

def box18679_15_gram36 : Tree 12 := .split 11 0x82b66384b2939263864282b66384864282b6b2939263 3 4 (107911375057978) box18679_15_gram37 box18679_15_gram38
private theorem box18679_15_gram36_checked : box18679_15_gram36.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram36_run box18679_15_gram36_left_eq box18679_15_gram36_right_eq box18679_15_gram37_checked box18679_15_gram38_checked

private def box18679_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram35_right.bind (run row18679Orientation.signs 8 0x312032b992b8b398b29882b6b2939263))).map Grid.toRows)
private def box18679_15_gram39_run0 : Option (Grid 12) := box18679_15_gram39_run0Rows.map Grid.ofRows
private theorem box18679_15_gram39_run0_eq : (box18679_15_gram35_right.bind (run row18679Orientation.signs 8 0x312032b992b8b398b29882b6b2939263)) = box18679_15_gram39_run0 := by decide +kernel

private theorem box18679_15_gram39_run : box18679_15_gram35_right.bind (run row18679Orientation.signs 8 0x312032b992b8b398b29882b6b2939263) = box18679_15_gram39_run0 :=
  box18679_15_gram39_run0_eq

def box18679_15_gram39 : Tree 12 := .close 8 0x312032b992b8b398b29882b6b2939263
private theorem box18679_15_gram39_checked : box18679_15_gram39.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram39_run (by decide +kernel)

def box18679_15_gram35 : Tree 12 := .split 6 0x213063848642824032404031 3 9 (-52354182665582) box18679_15_gram36 box18679_15_gram39
private theorem box18679_15_gram35_checked : box18679_15_gram35.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram35_run box18679_15_gram35_left_eq box18679_15_gram35_right_eq box18679_15_gram36_checked box18679_15_gram39_checked

def box18679_15_gram33 : Tree 12 := .split 0 0x0 3 4 (89331267825665) box18679_15_gram34 box18679_15_gram35
private theorem box18679_15_gram33_checked : box18679_15_gram33.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram33_run box18679_15_gram33_left_eq box18679_15_gram33_right_eq box18679_15_gram34_checked box18679_15_gram35_checked

def box18679_15_gram11 : Tree 12 := .split 3 0x8231b1848143 3 9 (-74831993377562) box18679_15_gram12 box18679_15_gram33
private theorem box18679_15_gram11_checked : box18679_15_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_15_gram11_run box18679_15_gram11_left_eq box18679_15_gram11_right_eq box18679_15_gram12_checked box18679_15_gram33_checked

private def box18679_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431))).map Grid.toRows)
private def box18679_15_gram40_run0 : Option (Grid 12) := box18679_15_gram40_run0Rows.map Grid.ofRows
private theorem box18679_15_gram40_run0_eq : (box18679_15_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431)) = box18679_15_gram40_run0 := by decide +kernel

private theorem box18679_15_gram40_run : box18679_15_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431) = box18679_15_gram40_run0 :=
  box18679_15_gram40_run0_eq

private def box18679_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram40_run0 0 0 3 9 (-74831993377562) false).map Grid.toRows)
private def box18679_15_gram40_left : Option (Grid 12) := box18679_15_gram40_leftRows.map Grid.ofRows
private theorem box18679_15_gram40_left_eq : splitChild? row18679Orientation.signs box18679_15_gram40_run0 0 0 3 9 (-74831993377562) false = box18679_15_gram40_left := by decide +kernel

private def box18679_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram40_run0 0 0 3 9 (-74831993377562) true).map Grid.toRows)
private def box18679_15_gram40_right : Option (Grid 12) := box18679_15_gram40_rightRows.map Grid.ofRows
private theorem box18679_15_gram40_right_eq : splitChild? row18679Orientation.signs box18679_15_gram40_run0 0 0 3 9 (-74831993377562) true = box18679_15_gram40_right := by decide +kernel

private def box18679_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram40_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_15_gram41_run0 : Option (Grid 12) := box18679_15_gram41_run0Rows.map Grid.ofRows
private theorem box18679_15_gram41_run0_eq : (box18679_15_gram40_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_15_gram41_run0 := by decide +kernel

private theorem box18679_15_gram41_run : box18679_15_gram40_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_15_gram41_run0 :=
  box18679_15_gram41_run0_eq

def box18679_15_gram41 : Tree 12 := .close 1 0x9043
private theorem box18679_15_gram41_checked : box18679_15_gram41.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram41_run (by decide +kernel)

private theorem box18679_15_gram42_run : box18679_15_gram40_right.bind (run row18679Orientation.signs 0 0x0) = box18679_15_gram40_right :=
  run_from_zero row18679Orientation.signs 0 box18679_15_gram40_right

private def box18679_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram40_right 0 0 3 4 (163651696754916) false).map Grid.toRows)
private def box18679_15_gram42_left : Option (Grid 12) := box18679_15_gram42_leftRows.map Grid.ofRows
private theorem box18679_15_gram42_left_eq : splitChild? row18679Orientation.signs box18679_15_gram40_right 0 0 3 4 (163651696754916) false = box18679_15_gram42_left := by decide +kernel

private def box18679_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_15_gram40_right 0 0 3 4 (163651696754916) true).map Grid.toRows)
private def box18679_15_gram42_right : Option (Grid 12) := box18679_15_gram42_rightRows.map Grid.ofRows
private theorem box18679_15_gram42_right_eq : splitChild? row18679Orientation.signs box18679_15_gram40_right 0 0 3 4 (163651696754916) true = box18679_15_gram42_right := by decide +kernel

private def box18679_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram42_left.bind (run row18679Orientation.signs 15 0x31203296219663849284926492b3b29386428240b398b384824342314031))).map Grid.toRows)
private def box18679_15_gram43_run0 : Option (Grid 12) := box18679_15_gram43_run0Rows.map Grid.ofRows
private theorem box18679_15_gram43_run0_eq : (box18679_15_gram42_left.bind (run row18679Orientation.signs 15 0x31203296219663849284926492b3b29386428240b398b384824342314031)) = box18679_15_gram43_run0 := by decide +kernel

private theorem box18679_15_gram43_run : box18679_15_gram42_left.bind (run row18679Orientation.signs 15 0x31203296219663849284926492b3b29386428240b398b384824342314031) = box18679_15_gram43_run0 :=
  box18679_15_gram43_run0_eq

def box18679_15_gram43 : Tree 12 := .close 15 0x31203296219663849284926492b3b29386428240b398b384824342314031
private theorem box18679_15_gram43_checked : box18679_15_gram43.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box18679_15_gram43_run (by decide +kernel)

private def box18679_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_15_gram42_right.bind (run row18679Orientation.signs 20 0x321032b6639463842174b293867143717431724072307130b3987694938487438143704374314031))).map Grid.toRows)
private def box18679_15_gram44_run0 : Option (Grid 12) := box18679_15_gram44_run0Rows.map Grid.ofRows
private theorem box18679_15_gram44_run0_eq : (box18679_15_gram42_right.bind (run row18679Orientation.signs 20 0x321032b6639463842174b293867143717431724072307130b3987694938487438143704374314031)) = box18679_15_gram44_run0 := by decide +kernel

private theorem box18679_15_gram44_run : box18679_15_gram42_right.bind (run row18679Orientation.signs 20 0x321032b6639463842174b293867143717431724072307130b3987694938487438143704374314031) = box18679_15_gram44_run0 :=
  box18679_15_gram44_run0_eq

def box18679_15_gram44 : Tree 12 := .close 20 0x321032b6639463842174b293867143717431724072307130b3987694938487438143704374314031
private theorem box18679_15_gram44_checked : box18679_15_gram44.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box18679_15_gram44_run (by decide +kernel)

def box18679_15_gram42 : Tree 12 := .split 0 0x0 3 4 (163651696754916) box18679_15_gram43 box18679_15_gram44
private theorem box18679_15_gram42_checked : box18679_15_gram42.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram42_run box18679_15_gram42_left_eq box18679_15_gram42_right_eq box18679_15_gram43_checked box18679_15_gram44_checked

def box18679_15_gram40 : Tree 12 := .split 4 0x8231819491747431 3 9 (-74831993377562) box18679_15_gram41 box18679_15_gram42
private theorem box18679_15_gram40_checked : box18679_15_gram40.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram40_run box18679_15_gram40_left_eq box18679_15_gram40_right_eq box18679_15_gram41_checked box18679_15_gram42_checked

def box18679_15_gram10 : Tree 12 := .split 16 0x8230213032102153213032102130321021533210215321303210215321303210 3 4 (126491482290291) box18679_15_gram11 box18679_15_gram40
private theorem box18679_15_gram10_checked : box18679_15_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_15_gram10_run box18679_15_gram10_left_eq box18679_15_gram10_right_eq box18679_15_gram11_checked box18679_15_gram40_checked

def box18679_15_gram0 : Tree 12 := .split 6 0x2130b4989084215343716351 3 9 (-119787614801521) box18679_15_gram1 box18679_15_gram10
private theorem box18679_15_gram0_checked : box18679_15_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_15_start = true :=
  Tree.checkToFrom_split_eq box18679_15_gram0_run box18679_15_gram0_left_eq box18679_15_gram0_right_eq box18679_15_gram1_checked box18679_15_gram10_checked

def box18679_15 : CoherenceTree 12 := .box box18679_15_gram0

theorem box18679_15_checked : box18679_15.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18679_15_gram0)
    box18679_15_start_eq box18679_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
