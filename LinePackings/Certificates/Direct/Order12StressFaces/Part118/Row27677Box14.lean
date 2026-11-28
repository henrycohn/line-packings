module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27677_14_start : Option (Grid 12) := box27677_14_startRows.map Grid.ofRows
private theorem box27677_14_start_eq : (some (angleStart row27677Pattern row27677Cuts (208959985835573, 209329421742506))) = box27677_14_start := by decide +kernel

private def box27677_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_start.bind (run row27677Orientation.signs 5 0x84724390328021303210))).map Grid.toRows)
private def box27677_14_gram0_run0 : Option (Grid 12) := box27677_14_gram0_run0Rows.map Grid.ofRows
private theorem box27677_14_gram0_run0_eq : (box27677_14_start.bind (run row27677Orientation.signs 5 0x84724390328021303210)) = box27677_14_gram0_run0 := by decide +kernel

private theorem box27677_14_gram0_run : box27677_14_start.bind (run row27677Orientation.signs 5 0x84724390328021303210) = box27677_14_gram0_run0 :=
  box27677_14_gram0_run0_eq

private def box27677_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram0_run0 0 0 3 4 (130360724871544) false).map Grid.toRows)
private def box27677_14_gram0_left : Option (Grid 12) := box27677_14_gram0_leftRows.map Grid.ofRows
private theorem box27677_14_gram0_left_eq : splitChild? row27677Orientation.signs box27677_14_gram0_run0 0 0 3 4 (130360724871544) false = box27677_14_gram0_left := by decide +kernel

private def box27677_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram0_run0 0 0 3 4 (130360724871544) true).map Grid.toRows)
private def box27677_14_gram0_right : Option (Grid 12) := box27677_14_gram0_rightRows.map Grid.ofRows
private theorem box27677_14_gram0_right_eq : splitChild? row27677Orientation.signs box27677_14_gram0_run0 0 0 3 4 (130360724871544) true = box27677_14_gram0_right := by decide +kernel

private def box27677_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240))).map Grid.toRows)
private def box27677_14_gram1_run0 : Option (Grid 12) := box27677_14_gram1_run0Rows.map Grid.ofRows
private theorem box27677_14_gram1_run0_eq : (box27677_14_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240)) = box27677_14_gram1_run0 := by decide +kernel

private theorem box27677_14_gram1_run : box27677_14_gram0_left.bind (run row27677Orientation.signs 4 0x9230213091433240) = box27677_14_gram1_run0 :=
  box27677_14_gram1_run0_eq

private def box27677_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram1_run0 0 0 1 7 (-96436964145977) false).map Grid.toRows)
private def box27677_14_gram1_left : Option (Grid 12) := box27677_14_gram1_leftRows.map Grid.ofRows
private theorem box27677_14_gram1_left_eq : splitChild? row27677Orientation.signs box27677_14_gram1_run0 0 0 1 7 (-96436964145977) false = box27677_14_gram1_left := by decide +kernel

private def box27677_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram1_run0 0 0 1 7 (-96436964145977) true).map Grid.toRows)
private def box27677_14_gram1_right : Option (Grid 12) := box27677_14_gram1_rightRows.map Grid.ofRows
private theorem box27677_14_gram1_right_eq : splitChild? row27677Orientation.signs box27677_14_gram1_run0 0 0 1 7 (-96436964145977) true = box27677_14_gram1_right := by decide +kernel

private theorem box27677_14_gram2_run : box27677_14_gram1_left.bind (run row27677Orientation.signs 0 0x0) = box27677_14_gram1_left :=
  run_from_zero row27677Orientation.signs 0 box27677_14_gram1_left

private def box27677_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram1_left 0 0 3 4 (90876376436063) false).map Grid.toRows)
private def box27677_14_gram2_left : Option (Grid 12) := box27677_14_gram2_leftRows.map Grid.ofRows
private theorem box27677_14_gram2_left_eq : splitChild? row27677Orientation.signs box27677_14_gram1_left 0 0 3 4 (90876376436063) false = box27677_14_gram2_left := by decide +kernel

private def box27677_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram1_left 0 0 3 4 (90876376436063) true).map Grid.toRows)
private def box27677_14_gram2_right : Option (Grid 12) := box27677_14_gram2_rightRows.map Grid.ofRows
private theorem box27677_14_gram2_right_eq : splitChild? row27677Orientation.signs box27677_14_gram1_left 0 0 3 4 (90876376436063) true = box27677_14_gram2_right := by decide +kernel

private def box27677_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram2_left.bind (run row27677Orientation.signs 5 0xb2755243754154313240))).map Grid.toRows)
private def box27677_14_gram3_run0 : Option (Grid 12) := box27677_14_gram3_run0Rows.map Grid.ofRows
private theorem box27677_14_gram3_run0_eq : (box27677_14_gram2_left.bind (run row27677Orientation.signs 5 0xb2755243754154313240)) = box27677_14_gram3_run0 := by decide +kernel

private theorem box27677_14_gram3_run : box27677_14_gram2_left.bind (run row27677Orientation.signs 5 0xb2755243754154313240) = box27677_14_gram3_run0 :=
  box27677_14_gram3_run0_eq

def box27677_14_gram3 : Tree 12 := .close 5 0xb2755243754154313240
private theorem box27677_14_gram3_checked : box27677_14_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27677_14_gram3_run (by decide +kernel)

private def box27677_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram2_right.bind (run row27677Orientation.signs 6 0x917497429240914392314031))).map Grid.toRows)
private def box27677_14_gram4_run0 : Option (Grid 12) := box27677_14_gram4_run0Rows.map Grid.ofRows
private theorem box27677_14_gram4_run0_eq : (box27677_14_gram2_right.bind (run row27677Orientation.signs 6 0x917497429240914392314031)) = box27677_14_gram4_run0 := by decide +kernel

private theorem box27677_14_gram4_run : box27677_14_gram2_right.bind (run row27677Orientation.signs 6 0x917497429240914392314031) = box27677_14_gram4_run0 :=
  box27677_14_gram4_run0_eq

def box27677_14_gram4 : Tree 12 := .close 6 0x917497429240914392314031
private theorem box27677_14_gram4_checked : box27677_14_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box27677_14_gram4_run (by decide +kernel)

def box27677_14_gram2 : Tree 12 := .split 0 0x0 3 4 (90876376436063) box27677_14_gram3 box27677_14_gram4
private theorem box27677_14_gram2_checked : box27677_14_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27677_14_gram2_run box27677_14_gram2_left_eq box27677_14_gram2_right_eq box27677_14_gram3_checked box27677_14_gram4_checked

private theorem box27677_14_gram5_run : box27677_14_gram1_right.bind (run row27677Orientation.signs 0 0x0) = box27677_14_gram1_right :=
  run_from_zero row27677Orientation.signs 0 box27677_14_gram1_right

private def box27677_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram1_right 0 0 3 4 (90876376436063) false).map Grid.toRows)
private def box27677_14_gram5_left : Option (Grid 12) := box27677_14_gram5_leftRows.map Grid.ofRows
private theorem box27677_14_gram5_left_eq : splitChild? row27677Orientation.signs box27677_14_gram1_right 0 0 3 4 (90876376436063) false = box27677_14_gram5_left := by decide +kernel

private def box27677_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram1_right 0 0 3 4 (90876376436063) true).map Grid.toRows)
private def box27677_14_gram5_right : Option (Grid 12) := box27677_14_gram5_rightRows.map Grid.ofRows
private theorem box27677_14_gram5_right_eq : splitChild? row27677Orientation.signs box27677_14_gram1_right 0 0 3 4 (90876376436063) true = box27677_14_gram5_right := by decide +kernel

private def box27677_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b275b17452439143974273429741403143909240324092b7b275719490439742974140314390924090434031439092435243914390435431923140313240))).map Grid.toRows)
private def box27677_14_gram6_run0 : Option (Grid 12) := box27677_14_gram6_run0Rows.map Grid.ofRows
private theorem box27677_14_gram6_run0_eq : (box27677_14_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b275b17452439143974273429741403143909240324092b7b275719490439742974140314390924090434031439092435243914390435431923140313240)) = box27677_14_gram6_run0 := by decide +kernel

private theorem box27677_14_gram6_run : box27677_14_gram5_left.bind (run row27677Orientation.signs 32 0x92b7b275b17452439143974273429741403143909240324092b7b275719490439742974140314390924090434031439092435243914390435431923140313240) = box27677_14_gram6_run0 :=
  box27677_14_gram6_run0_eq

private def box27677_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram6_run0 0 0 1 7 (-55106344680075) false).map Grid.toRows)
private def box27677_14_gram6_left : Option (Grid 12) := box27677_14_gram6_leftRows.map Grid.ofRows
private theorem box27677_14_gram6_left_eq : splitChild? row27677Orientation.signs box27677_14_gram6_run0 0 0 1 7 (-55106344680075) false = box27677_14_gram6_left := by decide +kernel

private def box27677_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram6_run0 0 0 1 7 (-55106344680075) true).map Grid.toRows)
private def box27677_14_gram6_right : Option (Grid 12) := box27677_14_gram6_rightRows.map Grid.ofRows
private theorem box27677_14_gram6_right_eq : splitChild? row27677Orientation.signs box27677_14_gram6_run0 0 0 1 7 (-55106344680075) true = box27677_14_gram6_right := by decide +kernel

private def box27677_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram6_left.bind (run row27677Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27677_14_gram7_run0 : Option (Grid 12) := box27677_14_gram7_run0Rows.map Grid.ofRows
private theorem box27677_14_gram7_run0_eq : (box27677_14_gram6_left.bind (run row27677Orientation.signs 1 0x9174)) = box27677_14_gram7_run0 := by decide +kernel

private theorem box27677_14_gram7_run : box27677_14_gram6_left.bind (run row27677Orientation.signs 1 0x9174) = box27677_14_gram7_run0 :=
  box27677_14_gram7_run0_eq

def box27677_14_gram7 : Tree 12 := .close 1 0x9174
private theorem box27677_14_gram7_checked : box27677_14_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27677_14_gram7_run (by decide +kernel)

private def box27677_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram6_right.bind (run row27677Orientation.signs 19 0x9043409243724290321092b721b7b294974292b7b174b473b173b2539742b371974173412130))).map Grid.toRows)
private def box27677_14_gram8_run0 : Option (Grid 12) := box27677_14_gram8_run0Rows.map Grid.ofRows
private theorem box27677_14_gram8_run0_eq : (box27677_14_gram6_right.bind (run row27677Orientation.signs 19 0x9043409243724290321092b721b7b294974292b7b174b473b173b2539742b371974173412130)) = box27677_14_gram8_run0 := by decide +kernel

private theorem box27677_14_gram8_run : box27677_14_gram6_right.bind (run row27677Orientation.signs 19 0x9043409243724290321092b721b7b294974292b7b174b473b173b2539742b371974173412130) = box27677_14_gram8_run0 :=
  box27677_14_gram8_run0_eq

def box27677_14_gram8 : Tree 12 := .close 19 0x9043409243724290321092b721b7b294974292b7b174b473b173b2539742b371974173412130
private theorem box27677_14_gram8_checked : box27677_14_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27677_14_gram8_run (by decide +kernel)

def box27677_14_gram6 : Tree 12 := .split 32 0x92b7b275b17452439143974273429741403143909240324092b7b275719490439742974140314390924090434031439092435243914390435431923140313240 1 7 (-55106344680075) box27677_14_gram7 box27677_14_gram8
private theorem box27677_14_gram6_checked : box27677_14_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27677_14_gram6_run box27677_14_gram6_left_eq box27677_14_gram6_right_eq box27677_14_gram7_checked box27677_14_gram8_checked

private def box27677_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram5_right.bind (run row27677Orientation.signs 19 0xb174974292b7b2a7a287719497428721213092b7b2a7a2875243974292403240914392314031))).map Grid.toRows)
private def box27677_14_gram9_run0 : Option (Grid 12) := box27677_14_gram9_run0Rows.map Grid.ofRows
private theorem box27677_14_gram9_run0_eq : (box27677_14_gram5_right.bind (run row27677Orientation.signs 19 0xb174974292b7b2a7a287719497428721213092b7b2a7a2875243974292403240914392314031)) = box27677_14_gram9_run0 := by decide +kernel

private theorem box27677_14_gram9_run : box27677_14_gram5_right.bind (run row27677Orientation.signs 19 0xb174974292b7b2a7a287719497428721213092b7b2a7a2875243974292403240914392314031) = box27677_14_gram9_run0 :=
  box27677_14_gram9_run0_eq

private def box27677_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram9_run0 0 0 1 7 (-61352759652603) false).map Grid.toRows)
private def box27677_14_gram9_left : Option (Grid 12) := box27677_14_gram9_leftRows.map Grid.ofRows
private theorem box27677_14_gram9_left_eq : splitChild? row27677Orientation.signs box27677_14_gram9_run0 0 0 1 7 (-61352759652603) false = box27677_14_gram9_left := by decide +kernel

private def box27677_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram9_run0 0 0 1 7 (-61352759652603) true).map Grid.toRows)
private def box27677_14_gram9_right : Option (Grid 12) := box27677_14_gram9_rightRows.map Grid.ofRows
private theorem box27677_14_gram9_right_eq : splitChild? row27677Orientation.signs box27677_14_gram9_run0 0 0 1 7 (-61352759652603) true = box27677_14_gram9_right := by decide +kernel

private def box27677_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram9_left.bind (run row27677Orientation.signs 13 0x9431432142902130321092b7219492749174b253b37197417341))).map Grid.toRows)
private def box27677_14_gram10_run0 : Option (Grid 12) := box27677_14_gram10_run0Rows.map Grid.ofRows
private theorem box27677_14_gram10_run0_eq : (box27677_14_gram9_left.bind (run row27677Orientation.signs 13 0x9431432142902130321092b7219492749174b253b37197417341)) = box27677_14_gram10_run0 := by decide +kernel

private theorem box27677_14_gram10_run : box27677_14_gram9_left.bind (run row27677Orientation.signs 13 0x9431432142902130321092b7219492749174b253b37197417341) = box27677_14_gram10_run0 :=
  box27677_14_gram10_run0_eq

def box27677_14_gram10 : Tree 12 := .close 13 0x9431432142902130321092b7219492749174b253b37197417341
private theorem box27677_14_gram10_checked : box27677_14_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_14_gram10_run (by decide +kernel)

private theorem box27677_14_gram11_run : box27677_14_gram9_right.bind (run row27677Orientation.signs 0 0x0) = box27677_14_gram9_right :=
  run_from_zero row27677Orientation.signs 0 box27677_14_gram9_right

private def box27677_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram9_right 0 0 3 4 (110618550653803) false).map Grid.toRows)
private def box27677_14_gram11_left : Option (Grid 12) := box27677_14_gram11_leftRows.map Grid.ofRows
private theorem box27677_14_gram11_left_eq : splitChild? row27677Orientation.signs box27677_14_gram9_right 0 0 3 4 (110618550653803) false = box27677_14_gram11_left := by decide +kernel

private def box27677_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram9_right 0 0 3 4 (110618550653803) true).map Grid.toRows)
private def box27677_14_gram11_right : Option (Grid 12) := box27677_14_gram11_rightRows.map Grid.ofRows
private theorem box27677_14_gram11_right_eq : splitChild? row27677Orientation.signs box27677_14_gram9_right 0 0 3 4 (110618550653803) true = box27677_14_gram11_right := by decide +kernel

private def box27677_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram11_left.bind (run row27677Orientation.signs 14 0x974292b79742213092b7b27552439742974192403240914354314031))).map Grid.toRows)
private def box27677_14_gram12_run0 : Option (Grid 12) := box27677_14_gram12_run0Rows.map Grid.ofRows
private theorem box27677_14_gram12_run0_eq : (box27677_14_gram11_left.bind (run row27677Orientation.signs 14 0x974292b79742213092b7b27552439742974192403240914354314031)) = box27677_14_gram12_run0 := by decide +kernel

private theorem box27677_14_gram12_run : box27677_14_gram11_left.bind (run row27677Orientation.signs 14 0x974292b79742213092b7b27552439742974192403240914354314031) = box27677_14_gram12_run0 :=
  box27677_14_gram12_run0_eq

private def box27677_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram12_run0 0 0 1 7 (-45065560955657) false).map Grid.toRows)
private def box27677_14_gram12_left : Option (Grid 12) := box27677_14_gram12_leftRows.map Grid.ofRows
private theorem box27677_14_gram12_left_eq : splitChild? row27677Orientation.signs box27677_14_gram12_run0 0 0 1 7 (-45065560955657) false = box27677_14_gram12_left := by decide +kernel

private def box27677_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram12_run0 0 0 1 7 (-45065560955657) true).map Grid.toRows)
private def box27677_14_gram12_right : Option (Grid 12) := box27677_14_gram12_rightRows.map Grid.ofRows
private theorem box27677_14_gram12_right_eq : splitChild? row27677Orientation.signs box27677_14_gram12_run0 0 0 1 7 (-45065560955657) true = box27677_14_gram12_right := by decide +kernel

private def box27677_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram12_left.bind (run row27677Orientation.signs 7 0x2194927491744273217397417341))).map Grid.toRows)
private def box27677_14_gram13_run0 : Option (Grid 12) := box27677_14_gram13_run0Rows.map Grid.ofRows
private theorem box27677_14_gram13_run0_eq : (box27677_14_gram12_left.bind (run row27677Orientation.signs 7 0x2194927491744273217397417341)) = box27677_14_gram13_run0 := by decide +kernel

private theorem box27677_14_gram13_run : box27677_14_gram12_left.bind (run row27677Orientation.signs 7 0x2194927491744273217397417341) = box27677_14_gram13_run0 :=
  box27677_14_gram13_run0_eq

def box27677_14_gram13 : Tree 12 := .close 7 0x2194927491744273217397417341
private theorem box27677_14_gram13_checked : box27677_14_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27677_14_gram13_run (by decide +kernel)

private def box27677_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram12_right.bind (run row27677Orientation.signs 13 0x7342734132414321429092b721b7b294b174b473b17397417341))).map Grid.toRows)
private def box27677_14_gram14_run0 : Option (Grid 12) := box27677_14_gram14_run0Rows.map Grid.ofRows
private theorem box27677_14_gram14_run0_eq : (box27677_14_gram12_right.bind (run row27677Orientation.signs 13 0x7342734132414321429092b721b7b294b174b473b17397417341)) = box27677_14_gram14_run0 := by decide +kernel

private theorem box27677_14_gram14_run : box27677_14_gram12_right.bind (run row27677Orientation.signs 13 0x7342734132414321429092b721b7b294b174b473b17397417341) = box27677_14_gram14_run0 :=
  box27677_14_gram14_run0_eq

def box27677_14_gram14 : Tree 12 := .close 13 0x7342734132414321429092b721b7b294b174b473b17397417341
private theorem box27677_14_gram14_checked : box27677_14_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27677_14_gram14_run (by decide +kernel)

def box27677_14_gram12 : Tree 12 := .split 14 0x974292b79742213092b7b27552439742974192403240914354314031 1 7 (-45065560955657) box27677_14_gram13 box27677_14_gram14
private theorem box27677_14_gram12_checked : box27677_14_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27677_14_gram12_run box27677_14_gram12_left_eq box27677_14_gram12_right_eq box27677_14_gram13_checked box27677_14_gram14_checked

private def box27677_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram11_right.bind (run row27677Orientation.signs 32 0x429092b7b2a7a28797424231872192402130321092b7b2a7a2872194974287324231213092b7b2a7a2879742734297418721924032402130914321439043423140313240))).map Grid.toRows)
private def box27677_14_gram15_run0 : Option (Grid 12) := box27677_14_gram15_run0Rows.map Grid.ofRows
private theorem box27677_14_gram15_run0_eq : (box27677_14_gram11_right.bind (run row27677Orientation.signs 32 0x429092b7b2a7a28797424231872192402130321092b7b2a7a2872194974287324231213092b7b2a7a2879742734297418721924032402130914321439043423140313240)) = box27677_14_gram15_run0 := by decide +kernel

private def box27677_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram15_run0.bind (run row27677Orientation.signs 2 0x429092b7))).map Grid.toRows)
private def box27677_14_gram15_run32 : Option (Grid 12) := box27677_14_gram15_run32Rows.map Grid.ofRows
private theorem box27677_14_gram15_run32_eq : (box27677_14_gram15_run0.bind (run row27677Orientation.signs 2 0x429092b7)) = box27677_14_gram15_run32 := by decide +kernel

private theorem box27677_14_gram15_run : box27677_14_gram11_right.bind (run row27677Orientation.signs 34 0x429092b7b2a7a28797424231872192402130321092b7b2a7a2872194974287324231213092b7b2a7a2879742734297418721924032402130914321439043423140313240) = box27677_14_gram15_run32 :=
  run_from_eq row27677Orientation.signs 32 2 0x429092b7b2a7a28797424231872192402130321092b7b2a7a2872194974287324231213092b7b2a7a2879742734297418721924032402130914321439043423140313240 box27677_14_gram15_run0_eq (box27677_14_gram15_run32_eq)

def box27677_14_gram15 : Tree 12 := .close 34 0x429092b7b2a7a28797424231872192402130321092b7b2a7a2872194974287324231213092b7b2a7a2879742734297418721924032402130914321439043423140313240
private theorem box27677_14_gram15_checked : box27677_14_gram15.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27677_14_gram15_run (by decide +kernel)

def box27677_14_gram11 : Tree 12 := .split 0 0x0 3 4 (110618550653803) box27677_14_gram12 box27677_14_gram15
private theorem box27677_14_gram11_checked : box27677_14_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27677_14_gram11_run box27677_14_gram11_left_eq box27677_14_gram11_right_eq box27677_14_gram12_checked box27677_14_gram15_checked

def box27677_14_gram9 : Tree 12 := .split 19 0xb174974292b7b2a7a287719497428721213092b7b2a7a2875243974292403240914392314031 1 7 (-61352759652603) box27677_14_gram10 box27677_14_gram11
private theorem box27677_14_gram9_checked : box27677_14_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27677_14_gram9_run box27677_14_gram9_left_eq box27677_14_gram9_right_eq box27677_14_gram10_checked box27677_14_gram11_checked

def box27677_14_gram5 : Tree 12 := .split 0 0x0 3 4 (90876376436063) box27677_14_gram6 box27677_14_gram9
private theorem box27677_14_gram5_checked : box27677_14_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_14_gram5_run box27677_14_gram5_left_eq box27677_14_gram5_right_eq box27677_14_gram6_checked box27677_14_gram9_checked

def box27677_14_gram1 : Tree 12 := .split 4 0x9230213091433240 1 7 (-96436964145977) box27677_14_gram2 box27677_14_gram5
private theorem box27677_14_gram1_checked : box27677_14_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_14_gram1_run box27677_14_gram1_left_eq box27677_14_gram1_right_eq box27677_14_gram2_checked box27677_14_gram5_checked

private theorem box27677_14_gram16_run : box27677_14_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_14_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_14_gram0_right

private def box27677_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram0_right 0 0 1 7 (-96436964145977) false).map Grid.toRows)
private def box27677_14_gram16_left : Option (Grid 12) := box27677_14_gram16_leftRows.map Grid.ofRows
private theorem box27677_14_gram16_left_eq : splitChild? row27677Orientation.signs box27677_14_gram0_right 0 0 1 7 (-96436964145977) false = box27677_14_gram16_left := by decide +kernel

private def box27677_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram0_right 0 0 1 7 (-96436964145977) true).map Grid.toRows)
private def box27677_14_gram16_right : Option (Grid 12) := box27677_14_gram16_rightRows.map Grid.ofRows
private theorem box27677_14_gram16_right_eq : splitChild? row27677Orientation.signs box27677_14_gram0_right 0 0 1 7 (-96436964145977) true = box27677_14_gram16_right := by decide +kernel

private def box27677_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681))).map Grid.toRows)
private def box27677_14_gram17_run0 : Option (Grid 12) := box27677_14_gram17_run0Rows.map Grid.ofRows
private theorem box27677_14_gram17_run0_eq : (box27677_14_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681)) = box27677_14_gram17_run0 := by decide +kernel

private theorem box27677_14_gram17_run : box27677_14_gram16_left.bind (run row27677Orientation.signs 2 0xb2767681) = box27677_14_gram17_run0 :=
  box27677_14_gram17_run0_eq

private def box27677_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram17_run0 0 0 3 4 (169845073307025) false).map Grid.toRows)
private def box27677_14_gram17_left : Option (Grid 12) := box27677_14_gram17_leftRows.map Grid.ofRows
private theorem box27677_14_gram17_left_eq : splitChild? row27677Orientation.signs box27677_14_gram17_run0 0 0 3 4 (169845073307025) false = box27677_14_gram17_left := by decide +kernel

private def box27677_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram17_run0 0 0 3 4 (169845073307025) true).map Grid.toRows)
private def box27677_14_gram17_right : Option (Grid 12) := box27677_14_gram17_rightRows.map Grid.ofRows
private theorem box27677_14_gram17_right_eq : splitChild? row27677Orientation.signs box27677_14_gram17_run0 0 0 3 4 (169845073307025) true = box27677_14_gram17_right := by decide +kernel

private def box27677_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram17_left.bind (run row27677Orientation.signs 11 0x31949174974292409231423192302130324091404031))).map Grid.toRows)
private def box27677_14_gram18_run0 : Option (Grid 12) := box27677_14_gram18_run0Rows.map Grid.ofRows
private theorem box27677_14_gram18_run0_eq : (box27677_14_gram17_left.bind (run row27677Orientation.signs 11 0x31949174974292409231423192302130324091404031)) = box27677_14_gram18_run0 := by decide +kernel

private theorem box27677_14_gram18_run : box27677_14_gram17_left.bind (run row27677Orientation.signs 11 0x31949174974292409231423192302130324091404031) = box27677_14_gram18_run0 :=
  box27677_14_gram18_run0_eq

def box27677_14_gram18 : Tree 12 := .close 11 0x31949174974292409231423192302130324091404031
private theorem box27677_14_gram18_checked : box27677_14_gram18.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box27677_14_gram18_run (by decide +kernel)

private def box27677_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram17_right.bind (run row27677Orientation.signs 26 0x43b9b4a2b3727342a4717341423143213210a287218721848493a182718284328721984032102187218480728742843270414031))).map Grid.toRows)
private def box27677_14_gram19_run0 : Option (Grid 12) := box27677_14_gram19_run0Rows.map Grid.ofRows
private theorem box27677_14_gram19_run0_eq : (box27677_14_gram17_right.bind (run row27677Orientation.signs 26 0x43b9b4a2b3727342a4717341423143213210a287218721848493a182718284328721984032102187218480728742843270414031)) = box27677_14_gram19_run0 := by decide +kernel

private theorem box27677_14_gram19_run : box27677_14_gram17_right.bind (run row27677Orientation.signs 26 0x43b9b4a2b3727342a4717341423143213210a287218721848493a182718284328721984032102187218480728742843270414031) = box27677_14_gram19_run0 :=
  box27677_14_gram19_run0_eq

def box27677_14_gram19 : Tree 12 := .close 26 0x43b9b4a2b3727342a4717341423143213210a287218721848493a182718284328721984032102187218480728742843270414031
private theorem box27677_14_gram19_checked : box27677_14_gram19.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27677_14_gram19_run (by decide +kernel)

def box27677_14_gram17 : Tree 12 := .split 2 0xb2767681 3 4 (169845073307025) box27677_14_gram18 box27677_14_gram19
private theorem box27677_14_gram17_checked : box27677_14_gram17.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27677_14_gram17_run box27677_14_gram17_left_eq box27677_14_gram17_right_eq box27677_14_gram18_checked box27677_14_gram19_checked

private theorem box27677_14_gram20_run : box27677_14_gram16_right.bind (run row27677Orientation.signs 0 0x0) = box27677_14_gram16_right :=
  run_from_zero row27677Orientation.signs 0 box27677_14_gram16_right

private def box27677_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram16_right 0 0 3 4 (169845073307025) false).map Grid.toRows)
private def box27677_14_gram20_left : Option (Grid 12) := box27677_14_gram20_leftRows.map Grid.ofRows
private theorem box27677_14_gram20_left_eq : splitChild? row27677Orientation.signs box27677_14_gram16_right 0 0 3 4 (169845073307025) false = box27677_14_gram20_left := by decide +kernel

private def box27677_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_14_gram16_right 0 0 3 4 (169845073307025) true).map Grid.toRows)
private def box27677_14_gram20_right : Option (Grid 12) := box27677_14_gram20_rightRows.map Grid.ofRows
private theorem box27677_14_gram20_right_eq : splitChild? row27677Orientation.signs box27677_14_gram16_right 0 0 3 4 (169845073307025) true = box27677_14_gram20_right := by decide +kernel

private def box27677_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram20_left.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a2872194914390439742874290428432423140314321924021303210219491434231403143212130321092b721949742423192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031))).map Grid.toRows)
private def box27677_14_gram21_run0 : Option (Grid 12) := box27677_14_gram21_run0Rows.map Grid.ofRows
private theorem box27677_14_gram21_run0_eq : (box27677_14_gram20_left.bind (run row27677Orientation.signs 32 0x2190924021309120321092b7b2a7a2872194914390439742874290428432423140314321924021303210219491434231403143212130321092b721949742423192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031)) = box27677_14_gram21_run0 := by decide +kernel

private def box27677_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram21_run0.bind (run row27677Orientation.signs 28 0x2190924021309120321092b7b2a7a28721949143904397428742904284324231403143219240213032102194914342314031432121303210))).map Grid.toRows)
private def box27677_14_gram21_run32 : Option (Grid 12) := box27677_14_gram21_run32Rows.map Grid.ofRows
private theorem box27677_14_gram21_run32_eq : (box27677_14_gram21_run0.bind (run row27677Orientation.signs 28 0x2190924021309120321092b7b2a7a28721949143904397428742904284324231403143219240213032102194914342314031432121303210)) = box27677_14_gram21_run32 := by decide +kernel

private theorem box27677_14_gram21_run : box27677_14_gram20_left.bind (run row27677Orientation.signs 60 0x2190924021309120321092b7b2a7a2872194914390439742874290428432423140314321924021303210219491434231403143212130321092b721949742423192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031) = box27677_14_gram21_run32 :=
  run_from_eq row27677Orientation.signs 32 28 0x2190924021309120321092b7b2a7a2872194914390439742874290428432423140314321924021303210219491434231403143212130321092b721949742423192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031 box27677_14_gram21_run0_eq (box27677_14_gram21_run32_eq)

def box27677_14_gram21 : Tree 12 := .close 60 0x2190924021309120321092b7b2a7a2872194914390439742874290428432423140314321924021303210219491434231403143212130321092b721949742423192402130321092b7b2a7a28721949742874284324231213092b7b2a7a2879742874284329240324092314231923021303240914091434031
private theorem box27677_14_gram21_checked : box27677_14_gram21.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27677_14_gram21_run (by decide +kernel)

private def box27677_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram20_right.bind (run row27677Orientation.signs 32 0x10838142843280323241804142314031432121303210218484938432423143212130321021848493843242319840213032102184849384324231984021303210218480428432803221303210218484324031))).map Grid.toRows)
private def box27677_14_gram22_run0 : Option (Grid 12) := box27677_14_gram22_run0Rows.map Grid.ofRows
private theorem box27677_14_gram22_run0_eq : (box27677_14_gram20_right.bind (run row27677Orientation.signs 32 0x10838142843280323241804142314031432121303210218484938432423143212130321021848493843242319840213032102184849384324231984021303210218480428432803221303210218484324031)) = box27677_14_gram22_run0 := by decide +kernel

private def box27677_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_14_gram22_run0.bind (run row27677Orientation.signs 9 0x108381428432803232418041423140314321))).map Grid.toRows)
private def box27677_14_gram22_run32 : Option (Grid 12) := box27677_14_gram22_run32Rows.map Grid.ofRows
private theorem box27677_14_gram22_run32_eq : (box27677_14_gram22_run0.bind (run row27677Orientation.signs 9 0x108381428432803232418041423140314321)) = box27677_14_gram22_run32 := by decide +kernel

private theorem box27677_14_gram22_run : box27677_14_gram20_right.bind (run row27677Orientation.signs 41 0x10838142843280323241804142314031432121303210218484938432423143212130321021848493843242319840213032102184849384324231984021303210218480428432803221303210218484324031) = box27677_14_gram22_run32 :=
  run_from_eq row27677Orientation.signs 32 9 0x10838142843280323241804142314031432121303210218484938432423143212130321021848493843242319840213032102184849384324231984021303210218480428432803221303210218484324031 box27677_14_gram22_run0_eq (box27677_14_gram22_run32_eq)

def box27677_14_gram22 : Tree 12 := .close 41 0x10838142843280323241804142314031432121303210218484938432423143212130321021848493843242319840213032102184849384324231984021303210218480428432803221303210218484324031
private theorem box27677_14_gram22_checked : box27677_14_gram22.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27677_14_gram22_run (by decide +kernel)

def box27677_14_gram20 : Tree 12 := .split 0 0x0 3 4 (169845073307025) box27677_14_gram21 box27677_14_gram22
private theorem box27677_14_gram20_checked : box27677_14_gram20.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27677_14_gram20_run box27677_14_gram20_left_eq box27677_14_gram20_right_eq box27677_14_gram21_checked box27677_14_gram22_checked

def box27677_14_gram16 : Tree 12 := .split 0 0x0 1 7 (-96436964145977) box27677_14_gram17 box27677_14_gram20
private theorem box27677_14_gram16_checked : box27677_14_gram16.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_14_gram16_run box27677_14_gram16_left_eq box27677_14_gram16_right_eq box27677_14_gram17_checked box27677_14_gram20_checked

def box27677_14_gram0 : Tree 12 := .split 5 0x84724390328021303210 3 4 (130360724871544) box27677_14_gram1 box27677_14_gram16
private theorem box27677_14_gram0_checked : box27677_14_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_14_start = true :=
  Tree.checkToFrom_split_eq box27677_14_gram0_run box27677_14_gram0_left_eq box27677_14_gram0_right_eq box27677_14_gram1_checked box27677_14_gram16_checked

def box27677_14 : CoherenceTree 12 := .box box27677_14_gram0

theorem box27677_14_checked : box27677_14.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27677_14_gram0)
    box27677_14_start_eq box27677_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
