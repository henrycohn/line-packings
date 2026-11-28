module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27973_13_start : Option (Grid 12) := box27973_13_startRows.map Grid.ofRows
private theorem box27973_13_start_eq : (some (angleStart row27973Pattern row27973Cuts (208959985835573, 209329421742506))) = box27973_13_start := by decide +kernel

private def box27973_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_start.bind (run row27973Orientation.signs 2 0x32645263))).map Grid.toRows)
private def box27973_13_gram0_run0 : Option (Grid 12) := box27973_13_gram0_run0Rows.map Grid.ofRows
private theorem box27973_13_gram0_run0_eq : (box27973_13_start.bind (run row27973Orientation.signs 2 0x32645263)) = box27973_13_gram0_run0 := by decide +kernel

private theorem box27973_13_gram0_run : box27973_13_start.bind (run row27973Orientation.signs 2 0x32645263) = box27973_13_gram0_run0 :=
  box27973_13_gram0_run0_eq

private def box27973_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram0_run0 0 0 1 9 (115860414218537) false).map Grid.toRows)
private def box27973_13_gram0_left : Option (Grid 12) := box27973_13_gram0_leftRows.map Grid.ofRows
private theorem box27973_13_gram0_left_eq : splitChild? row27973Orientation.signs box27973_13_gram0_run0 0 0 1 9 (115860414218537) false = box27973_13_gram0_left := by decide +kernel

private def box27973_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram0_run0 0 0 1 9 (115860414218537) true).map Grid.toRows)
private def box27973_13_gram0_right : Option (Grid 12) := box27973_13_gram0_rightRows.map Grid.ofRows
private theorem box27973_13_gram0_right_eq : splitChild? row27973Orientation.signs box27973_13_gram0_run0 0 0 1 9 (115860414218537) true = box27973_13_gram0_right := by decide +kernel

private theorem box27973_13_gram1_run : box27973_13_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram0_left

private def box27973_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram0_left 0 0 5 9 (-99895409296142) false).map Grid.toRows)
private def box27973_13_gram1_left : Option (Grid 12) := box27973_13_gram1_leftRows.map Grid.ofRows
private theorem box27973_13_gram1_left_eq : splitChild? row27973Orientation.signs box27973_13_gram0_left 0 0 5 9 (-99895409296142) false = box27973_13_gram1_left := by decide +kernel

private def box27973_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram0_left 0 0 5 9 (-99895409296142) true).map Grid.toRows)
private def box27973_13_gram1_right : Option (Grid 12) := box27973_13_gram1_rightRows.map Grid.ofRows
private theorem box27973_13_gram1_right_eq : splitChild? row27973Orientation.signs box27973_13_gram0_left 0 0 5 9 (-99895409296142) true = box27973_13_gram1_right := by decide +kernel

private theorem box27973_13_gram2_run : box27973_13_gram1_left.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram1_left :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram1_left

private def box27973_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram1_left 0 0 1 9 (74288966524605) false).map Grid.toRows)
private def box27973_13_gram2_left : Option (Grid 12) := box27973_13_gram2_leftRows.map Grid.ofRows
private theorem box27973_13_gram2_left_eq : splitChild? row27973Orientation.signs box27973_13_gram1_left 0 0 1 9 (74288966524605) false = box27973_13_gram2_left := by decide +kernel

private def box27973_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram1_left 0 0 1 9 (74288966524605) true).map Grid.toRows)
private def box27973_13_gram2_right : Option (Grid 12) := box27973_13_gram2_rightRows.map Grid.ofRows
private theorem box27973_13_gram2_right_eq : splitChild? row27973Orientation.signs box27973_13_gram1_left 0 0 1 9 (74288966524605) true = box27973_13_gram2_right := by decide +kernel

private def box27973_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram2_left.bind (run row27973Orientation.signs 26 0x514221303210529621544251213092103210215421305296329092409083409194519831803181939183908398b1809198719831))).map Grid.toRows)
private def box27973_13_gram3_run0 : Option (Grid 12) := box27973_13_gram3_run0Rows.map Grid.ofRows
private theorem box27973_13_gram3_run0_eq : (box27973_13_gram2_left.bind (run row27973Orientation.signs 26 0x514221303210529621544251213092103210215421305296329092409083409194519831803181939183908398b1809198719831)) = box27973_13_gram3_run0 := by decide +kernel

private theorem box27973_13_gram3_run : box27973_13_gram2_left.bind (run row27973Orientation.signs 26 0x514221303210529621544251213092103210215421305296329092409083409194519831803181939183908398b1809198719831) = box27973_13_gram3_run0 :=
  box27973_13_gram3_run0_eq

def box27973_13_gram3 : Tree 12 := .close 26 0x514221303210529621544251213092103210215421305296329092409083409194519831803181939183908398b1809198719831
private theorem box27973_13_gram3_checked : box27973_13_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram3_run (by decide +kernel)

private def box27973_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram2_right.bind (run row27973Orientation.signs 5 0x52969240409194519031))).map Grid.toRows)
private def box27973_13_gram4_run0 : Option (Grid 12) := box27973_13_gram4_run0Rows.map Grid.ofRows
private theorem box27973_13_gram4_run0_eq : (box27973_13_gram2_right.bind (run row27973Orientation.signs 5 0x52969240409194519031)) = box27973_13_gram4_run0 := by decide +kernel

private theorem box27973_13_gram4_run : box27973_13_gram2_right.bind (run row27973Orientation.signs 5 0x52969240409194519031) = box27973_13_gram4_run0 :=
  box27973_13_gram4_run0_eq

private def box27973_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram4_run0 0 0 1 9 (95074690371571) false).map Grid.toRows)
private def box27973_13_gram4_left : Option (Grid 12) := box27973_13_gram4_leftRows.map Grid.ofRows
private theorem box27973_13_gram4_left_eq : splitChild? row27973Orientation.signs box27973_13_gram4_run0 0 0 1 9 (95074690371571) false = box27973_13_gram4_left := by decide +kernel

private def box27973_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram4_run0 0 0 1 9 (95074690371571) true).map Grid.toRows)
private def box27973_13_gram4_right : Option (Grid 12) := box27973_13_gram4_rightRows.map Grid.ofRows
private theorem box27973_13_gram4_right_eq : splitChild? row27973Orientation.signs box27973_13_gram4_run0 0 0 1 9 (95074690371571) true = box27973_13_gram4_right := by decide +kernel

private def box27973_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram4_left.bind (run row27973Orientation.signs 15 0x406260524052604250425296524350419240324043915091409194519031))).map Grid.toRows)
private def box27973_13_gram5_run0 : Option (Grid 12) := box27973_13_gram5_run0Rows.map Grid.ofRows
private theorem box27973_13_gram5_run0_eq : (box27973_13_gram4_left.bind (run row27973Orientation.signs 15 0x406260524052604250425296524350419240324043915091409194519031)) = box27973_13_gram5_run0 := by decide +kernel

private theorem box27973_13_gram5_run : box27973_13_gram4_left.bind (run row27973Orientation.signs 15 0x406260524052604250425296524350419240324043915091409194519031) = box27973_13_gram5_run0 :=
  box27973_13_gram5_run0_eq

def box27973_13_gram5 : Tree 12 := .close 15 0x406260524052604250425296524350419240324043915091409194519031
private theorem box27973_13_gram5_checked : box27973_13_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram5_run (by decide +kernel)

private def box27973_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram4_right.bind (run row27973Orientation.signs 17 0x52105296509621545243604292403240649560945094439150914091945195419031))).map Grid.toRows)
private def box27973_13_gram6_run0 : Option (Grid 12) := box27973_13_gram6_run0Rows.map Grid.ofRows
private theorem box27973_13_gram6_run0_eq : (box27973_13_gram4_right.bind (run row27973Orientation.signs 17 0x52105296509621545243604292403240649560945094439150914091945195419031)) = box27973_13_gram6_run0 := by decide +kernel

private theorem box27973_13_gram6_run : box27973_13_gram4_right.bind (run row27973Orientation.signs 17 0x52105296509621545243604292403240649560945094439150914091945195419031) = box27973_13_gram6_run0 :=
  box27973_13_gram6_run0_eq

def box27973_13_gram6 : Tree 12 := .close 17 0x52105296509621545243604292403240649560945094439150914091945195419031
private theorem box27973_13_gram6_checked : box27973_13_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram6_run (by decide +kernel)

def box27973_13_gram4 : Tree 12 := .split 5 0x52969240409194519031 1 9 (95074690371571) box27973_13_gram5 box27973_13_gram6
private theorem box27973_13_gram4_checked : box27973_13_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram4_run box27973_13_gram4_left_eq box27973_13_gram4_right_eq box27973_13_gram5_checked box27973_13_gram6_checked

def box27973_13_gram2 : Tree 12 := .split 0 0x0 1 9 (74288966524605) box27973_13_gram3 box27973_13_gram4
private theorem box27973_13_gram2_checked : box27973_13_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram2_run box27973_13_gram2_left_eq box27973_13_gram2_right_eq box27973_13_gram3_checked box27973_13_gram4_checked

private theorem box27973_13_gram7_run : box27973_13_gram1_right.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram1_right :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram1_right

private def box27973_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram1_right 0 0 1 9 (74288966524605) false).map Grid.toRows)
private def box27973_13_gram7_left : Option (Grid 12) := box27973_13_gram7_leftRows.map Grid.ofRows
private theorem box27973_13_gram7_left_eq : splitChild? row27973Orientation.signs box27973_13_gram1_right 0 0 1 9 (74288966524605) false = box27973_13_gram7_left := by decide +kernel

private def box27973_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram1_right 0 0 1 9 (74288966524605) true).map Grid.toRows)
private def box27973_13_gram7_right : Option (Grid 12) := box27973_13_gram7_rightRows.map Grid.ofRows
private theorem box27973_13_gram7_right_eq : splitChild? row27973Orientation.signs box27973_13_gram1_right 0 0 1 9 (74288966524605) true = box27973_13_gram7_right := by decide +kernel

private def box27973_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram7_left.bind (run row27973Orientation.signs 9 0x756391839083983180318193918398b18091))).map Grid.toRows)
private def box27973_13_gram8_run0 : Option (Grid 12) := box27973_13_gram8_run0Rows.map Grid.ofRows
private theorem box27973_13_gram8_run0_eq : (box27973_13_gram7_left.bind (run row27973Orientation.signs 9 0x756391839083983180318193918398b18091)) = box27973_13_gram8_run0 := by decide +kernel

private theorem box27973_13_gram8_run : box27973_13_gram7_left.bind (run row27973Orientation.signs 9 0x756391839083983180318193918398b18091) = box27973_13_gram8_run0 :=
  box27973_13_gram8_run0_eq

private def box27973_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram8_run0 0 0 5 9 (-65861166380380) false).map Grid.toRows)
private def box27973_13_gram8_left : Option (Grid 12) := box27973_13_gram8_leftRows.map Grid.ofRows
private theorem box27973_13_gram8_left_eq : splitChild? row27973Orientation.signs box27973_13_gram8_run0 0 0 5 9 (-65861166380380) false = box27973_13_gram8_left := by decide +kernel

private def box27973_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram8_run0 0 0 5 9 (-65861166380380) true).map Grid.toRows)
private def box27973_13_gram8_right : Option (Grid 12) := box27973_13_gram8_rightRows.map Grid.ofRows
private theorem box27973_13_gram8_right_eq : splitChild? row27973Orientation.signs box27973_13_gram8_run0 0 0 5 9 (-65861166380380) true = box27973_13_gram8_right := by decide +kernel

private def box27973_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram8_left.bind (run row27973Orientation.signs 7 0x2130325052969240509140919451))).map Grid.toRows)
private def box27973_13_gram9_run0 : Option (Grid 12) := box27973_13_gram9_run0Rows.map Grid.ofRows
private theorem box27973_13_gram9_run0_eq : (box27973_13_gram8_left.bind (run row27973Orientation.signs 7 0x2130325052969240509140919451)) = box27973_13_gram9_run0 := by decide +kernel

private theorem box27973_13_gram9_run : box27973_13_gram8_left.bind (run row27973Orientation.signs 7 0x2130325052969240509140919451) = box27973_13_gram9_run0 :=
  box27973_13_gram9_run0_eq

private def box27973_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram9_run0 0 0 5 9 (-82878287838261) false).map Grid.toRows)
private def box27973_13_gram9_left : Option (Grid 12) := box27973_13_gram9_leftRows.map Grid.ofRows
private theorem box27973_13_gram9_left_eq : splitChild? row27973Orientation.signs box27973_13_gram9_run0 0 0 5 9 (-82878287838261) false = box27973_13_gram9_left := by decide +kernel

private def box27973_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram9_run0 0 0 5 9 (-82878287838261) true).map Grid.toRows)
private def box27973_13_gram9_right : Option (Grid 12) := box27973_13_gram9_rightRows.map Grid.ofRows
private theorem box27973_13_gram9_right_eq : splitChild? row27973Orientation.signs box27973_13_gram9_run0 0 0 5 9 (-82878287838261) true = box27973_13_gram9_right := by decide +kernel

private def box27973_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram9_left.bind (run row27973Orientation.signs 7 0x9851983185b98193918398b1b195))).map Grid.toRows)
private def box27973_13_gram10_run0 : Option (Grid 12) := box27973_13_gram10_run0Rows.map Grid.ofRows
private theorem box27973_13_gram10_run0_eq : (box27973_13_gram9_left.bind (run row27973Orientation.signs 7 0x9851983185b98193918398b1b195)) = box27973_13_gram10_run0 := by decide +kernel

private theorem box27973_13_gram10_run : box27973_13_gram9_left.bind (run row27973Orientation.signs 7 0x9851983185b98193918398b1b195) = box27973_13_gram10_run0 :=
  box27973_13_gram10_run0_eq

def box27973_13_gram10 : Tree 12 := .close 7 0x9851983185b98193918398b1b195
private theorem box27973_13_gram10_checked : box27973_13_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram10_run (by decide +kernel)

private def box27973_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram9_right.bind (run row27973Orientation.signs 32 0x90a49083a07298b170914091a2719451a2519831803194a0a1902130321021a7b195a195a09597a4a5747154819391839083a07298b1a2b175917091409194a7b296b695b195a19597a4a1949451))).map Grid.toRows)
private def box27973_13_gram11_run0 : Option (Grid 12) := box27973_13_gram11_run0Rows.map Grid.ofRows
private theorem box27973_13_gram11_run0_eq : (box27973_13_gram9_right.bind (run row27973Orientation.signs 32 0x90a49083a07298b170914091a2719451a2519831803194a0a1902130321021a7b195a195a09597a4a5747154819391839083a07298b1a2b175917091409194a7b296b695b195a19597a4a1949451)) = box27973_13_gram11_run0 := by decide +kernel

private def box27973_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram11_run0.bind (run row27973Orientation.signs 7 0x90a49083a07298b170914091a271))).map Grid.toRows)
private def box27973_13_gram11_run32 : Option (Grid 12) := box27973_13_gram11_run32Rows.map Grid.ofRows
private theorem box27973_13_gram11_run32_eq : (box27973_13_gram11_run0.bind (run row27973Orientation.signs 7 0x90a49083a07298b170914091a271)) = box27973_13_gram11_run32 := by decide +kernel

private theorem box27973_13_gram11_run : box27973_13_gram9_right.bind (run row27973Orientation.signs 39 0x90a49083a07298b170914091a2719451a2519831803194a0a1902130321021a7b195a195a09597a4a5747154819391839083a07298b1a2b175917091409194a7b296b695b195a19597a4a1949451) = box27973_13_gram11_run32 :=
  run_from_eq row27973Orientation.signs 32 7 0x90a49083a07298b170914091a2719451a2519831803194a0a1902130321021a7b195a195a09597a4a5747154819391839083a07298b1a2b175917091409194a7b296b695b195a19597a4a1949451 box27973_13_gram11_run0_eq (box27973_13_gram11_run32_eq)

def box27973_13_gram11 : Tree 12 := .close 39 0x90a49083a07298b170914091a2719451a2519831803194a0a1902130321021a7b195a195a09597a4a5747154819391839083a07298b1a2b175917091409194a7b296b695b195a19597a4a1949451
private theorem box27973_13_gram11_checked : box27973_13_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram11_run (by decide +kernel)

def box27973_13_gram9 : Tree 12 := .split 7 0x2130325052969240509140919451 5 9 (-82878287838261) box27973_13_gram10 box27973_13_gram11
private theorem box27973_13_gram9_checked : box27973_13_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram9_run box27973_13_gram9_left_eq box27973_13_gram9_right_eq box27973_13_gram10_checked box27973_13_gram11_checked

private def box27973_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram8_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_13_gram12_run0 : Option (Grid 12) := box27973_13_gram12_run0Rows.map Grid.ofRows
private theorem box27973_13_gram12_run0_eq : (box27973_13_gram8_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_13_gram12_run0 := by decide +kernel

private theorem box27973_13_gram12_run : box27973_13_gram8_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_13_gram12_run0 :=
  box27973_13_gram12_run0_eq

def box27973_13_gram12 : Tree 12 := .close 1 0xb695
private theorem box27973_13_gram12_checked : box27973_13_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram12_run (by decide +kernel)

def box27973_13_gram8 : Tree 12 := .split 9 0x756391839083983180318193918398b18091 5 9 (-65861166380380) box27973_13_gram9 box27973_13_gram12
private theorem box27973_13_gram8_checked : box27973_13_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram8_run box27973_13_gram8_left_eq box27973_13_gram8_right_eq box27973_13_gram9_checked box27973_13_gram12_checked

private theorem box27973_13_gram13_run : box27973_13_gram7_right.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram7_right :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram7_right

private def box27973_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram7_right 0 0 5 9 (-64336885777426) false).map Grid.toRows)
private def box27973_13_gram13_left : Option (Grid 12) := box27973_13_gram13_leftRows.map Grid.ofRows
private theorem box27973_13_gram13_left_eq : splitChild? row27973Orientation.signs box27973_13_gram7_right 0 0 5 9 (-64336885777426) false = box27973_13_gram13_left := by decide +kernel

private def box27973_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram7_right 0 0 5 9 (-64336885777426) true).map Grid.toRows)
private def box27973_13_gram13_right : Option (Grid 12) := box27973_13_gram13_rightRows.map Grid.ofRows
private theorem box27973_13_gram13_right_eq : splitChild? row27973Orientation.signs box27973_13_gram7_right 0 0 5 9 (-64336885777426) true = box27973_13_gram13_right := by decide +kernel

private def box27973_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram13_left.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_13_gram14_run0 : Option (Grid 12) := box27973_13_gram14_run0Rows.map Grid.ofRows
private theorem box27973_13_gram14_run0_eq : (box27973_13_gram13_left.bind (run row27973Orientation.signs 1 0xb695)) = box27973_13_gram14_run0 := by decide +kernel

private theorem box27973_13_gram14_run : box27973_13_gram13_left.bind (run row27973Orientation.signs 1 0xb695) = box27973_13_gram14_run0 :=
  box27973_13_gram14_run0_eq

private def box27973_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram14_run0 0 0 1 9 (95074690371571) false).map Grid.toRows)
private def box27973_13_gram14_left : Option (Grid 12) := box27973_13_gram14_leftRows.map Grid.ofRows
private theorem box27973_13_gram14_left_eq : splitChild? row27973Orientation.signs box27973_13_gram14_run0 0 0 1 9 (95074690371571) false = box27973_13_gram14_left := by decide +kernel

private def box27973_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram14_run0 0 0 1 9 (95074690371571) true).map Grid.toRows)
private def box27973_13_gram14_right : Option (Grid 12) := box27973_13_gram14_rightRows.map Grid.ofRows
private theorem box27973_13_gram14_right_eq : splitChild? row27973Orientation.signs box27973_13_gram14_run0 0 0 1 9 (95074690371571) true = box27973_13_gram14_right := by decide +kernel

private def box27973_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram14_left.bind (run row27973Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27973_13_gram15_run0 : Option (Grid 12) := box27973_13_gram15_run0Rows.map Grid.ofRows
private theorem box27973_13_gram15_run0_eq : (box27973_13_gram14_left.bind (run row27973Orientation.signs 1 0x9031)) = box27973_13_gram15_run0 := by decide +kernel

private theorem box27973_13_gram15_run : box27973_13_gram14_left.bind (run row27973Orientation.signs 1 0x9031) = box27973_13_gram15_run0 :=
  box27973_13_gram15_run0_eq

private def box27973_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram15_run0 0 0 5 9 (-82116147536784) false).map Grid.toRows)
private def box27973_13_gram15_left : Option (Grid 12) := box27973_13_gram15_leftRows.map Grid.ofRows
private theorem box27973_13_gram15_left_eq : splitChild? row27973Orientation.signs box27973_13_gram15_run0 0 0 5 9 (-82116147536784) false = box27973_13_gram15_left := by decide +kernel

private def box27973_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram15_run0 0 0 5 9 (-82116147536784) true).map Grid.toRows)
private def box27973_13_gram15_right : Option (Grid 12) := box27973_13_gram15_rightRows.map Grid.ofRows
private theorem box27973_13_gram15_right_eq : splitChild? row27973Orientation.signs box27973_13_gram15_run0 0 0 5 9 (-82116147536784) true = box27973_13_gram15_right := by decide +kernel

private def box27973_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram15_left.bind (run row27973Orientation.signs 3 0x504140919451))).map Grid.toRows)
private def box27973_13_gram16_run0 : Option (Grid 12) := box27973_13_gram16_run0Rows.map Grid.ofRows
private theorem box27973_13_gram16_run0_eq : (box27973_13_gram15_left.bind (run row27973Orientation.signs 3 0x504140919451)) = box27973_13_gram16_run0 := by decide +kernel

private theorem box27973_13_gram16_run : box27973_13_gram15_left.bind (run row27973Orientation.signs 3 0x504140919451) = box27973_13_gram16_run0 :=
  box27973_13_gram16_run0_eq

private def box27973_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram16_run0 0 0 1 9 (84681828448088) false).map Grid.toRows)
private def box27973_13_gram16_left : Option (Grid 12) := box27973_13_gram16_leftRows.map Grid.ofRows
private theorem box27973_13_gram16_left_eq : splitChild? row27973Orientation.signs box27973_13_gram16_run0 0 0 1 9 (84681828448088) false = box27973_13_gram16_left := by decide +kernel

private def box27973_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram16_run0 0 0 1 9 (84681828448088) true).map Grid.toRows)
private def box27973_13_gram16_right : Option (Grid 12) := box27973_13_gram16_rightRows.map Grid.ofRows
private theorem box27973_13_gram16_right_eq : splitChild? row27973Orientation.signs box27973_13_gram16_run0 0 0 1 9 (84681828448088) true = box27973_13_gram16_right := by decide +kernel

private def box27973_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram16_left.bind (run row27973Orientation.signs 32 0x605464534352605250425240642063b960b9529650969265b065b0836042b391645032509240524080b960b9b0965096b1956095b365b065604298b153914391b0915091409194519031))).map Grid.toRows)
private def box27973_13_gram17_run0 : Option (Grid 12) := box27973_13_gram17_run0Rows.map Grid.ofRows
private theorem box27973_13_gram17_run0_eq : (box27973_13_gram16_left.bind (run row27973Orientation.signs 32 0x605464534352605250425240642063b960b9529650969265b065b0836042b391645032509240524080b960b9b0965096b1956095b365b065604298b153914391b0915091409194519031)) = box27973_13_gram17_run0 := by decide +kernel

private def box27973_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram17_run0.bind (run row27973Orientation.signs 5 0x60546453435260525042))).map Grid.toRows)
private def box27973_13_gram17_run32 : Option (Grid 12) := box27973_13_gram17_run32Rows.map Grid.ofRows
private theorem box27973_13_gram17_run32_eq : (box27973_13_gram17_run0.bind (run row27973Orientation.signs 5 0x60546453435260525042)) = box27973_13_gram17_run32 := by decide +kernel

private theorem box27973_13_gram17_run : box27973_13_gram16_left.bind (run row27973Orientation.signs 37 0x605464534352605250425240642063b960b9529650969265b065b0836042b391645032509240524080b960b9b0965096b1956095b365b065604298b153914391b0915091409194519031) = box27973_13_gram17_run32 :=
  run_from_eq row27973Orientation.signs 32 5 0x605464534352605250425240642063b960b9529650969265b065b0836042b391645032509240524080b960b9b0965096b1956095b365b065604298b153914391b0915091409194519031 box27973_13_gram17_run0_eq (box27973_13_gram17_run32_eq)

def box27973_13_gram17 : Tree 12 := .close 37 0x605464534352605250425240642063b960b9529650969265b065b0836042b391645032509240524080b960b9b0965096b1956095b365b065604298b153914391b0915091409194519031
private theorem box27973_13_gram17_checked : box27973_13_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram17_run (by decide +kernel)

private def box27973_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram16_right.bind (run row27973Orientation.signs 14 0x605460424051642060b950966095b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_13_gram18_run0 : Option (Grid 12) := box27973_13_gram18_run0Rows.map Grid.ofRows
private theorem box27973_13_gram18_run0_eq : (box27973_13_gram16_right.bind (run row27973Orientation.signs 14 0x605460424051642060b950966095b0656042b0915091409194519031)) = box27973_13_gram18_run0 := by decide +kernel

private theorem box27973_13_gram18_run : box27973_13_gram16_right.bind (run row27973Orientation.signs 14 0x605460424051642060b950966095b0656042b0915091409194519031) = box27973_13_gram18_run0 :=
  box27973_13_gram18_run0_eq

def box27973_13_gram18 : Tree 12 := .close 14 0x605460424051642060b950966095b0656042b0915091409194519031
private theorem box27973_13_gram18_checked : box27973_13_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram18_run (by decide +kernel)

def box27973_13_gram16 : Tree 12 := .split 3 0x504140919451 1 9 (84681828448088) box27973_13_gram17 box27973_13_gram18
private theorem box27973_13_gram16_checked : box27973_13_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram16_run box27973_13_gram16_left_eq box27973_13_gram16_right_eq box27973_13_gram17_checked box27973_13_gram18_checked

private def box27973_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram15_right.bind (run row27973Orientation.signs 14 0xa25332505296924061b9b695a395b195b36597a45391509140919451))).map Grid.toRows)
private def box27973_13_gram19_run0 : Option (Grid 12) := box27973_13_gram19_run0Rows.map Grid.ofRows
private theorem box27973_13_gram19_run0_eq : (box27973_13_gram15_right.bind (run row27973Orientation.signs 14 0xa25332505296924061b9b695a395b195b36597a45391509140919451)) = box27973_13_gram19_run0 := by decide +kernel

private theorem box27973_13_gram19_run : box27973_13_gram15_right.bind (run row27973Orientation.signs 14 0xa25332505296924061b9b695a395b195b36597a45391509140919451) = box27973_13_gram19_run0 :=
  box27973_13_gram19_run0_eq

private def box27973_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram19_run0 0 0 1 9 (84681828448088) false).map Grid.toRows)
private def box27973_13_gram19_left : Option (Grid 12) := box27973_13_gram19_leftRows.map Grid.ofRows
private theorem box27973_13_gram19_left_eq : splitChild? row27973Orientation.signs box27973_13_gram19_run0 0 0 1 9 (84681828448088) false = box27973_13_gram19_left := by decide +kernel

private def box27973_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram19_run0 0 0 1 9 (84681828448088) true).map Grid.toRows)
private def box27973_13_gram19_right : Option (Grid 12) := box27973_13_gram19_rightRows.map Grid.ofRows
private theorem box27973_13_gram19_right_eq : splitChild? row27973Orientation.signs box27973_13_gram19_run0 0 0 1 9 (84681828448088) true = box27973_13_gram19_right := by decide +kernel

private def box27973_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram19_left.bind (run row27973Orientation.signs 32 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a07260427632809170914091b7816451954194a03250a2409240524063b960b94297b3956195a095b06597a471948193b083a072604298b1b39173915391809170915091409194519031))).map Grid.toRows)
private def box27973_13_gram20_run0 : Option (Grid 12) := box27973_13_gram20_run0Rows.map Grid.ofRows
private theorem box27973_13_gram20_run0_eq : (box27973_13_gram19_left.bind (run row27973Orientation.signs 32 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a07260427632809170914091b7816451954194a03250a2409240524063b960b94297b3956195a095b06597a471948193b083a072604298b1b39173915391809170915091409194519031)) = box27973_13_gram20_run0 := by decide +kernel

private def box27973_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram20_run0.bind (run row27973Orientation.signs 19 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a0726042763280917091))).map Grid.toRows)
private def box27973_13_gram20_run32 : Option (Grid 12) := box27973_13_gram20_run32Rows.map Grid.ofRows
private theorem box27973_13_gram20_run32_eq : (box27973_13_gram20_run0.bind (run row27973Orientation.signs 19 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a0726042763280917091)) = box27973_13_gram20_run32 := by decide +kernel

private theorem box27973_13_gram20_run : box27973_13_gram19_left.bind (run row27973Orientation.signs 51 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a07260427632809170914091b7816451954194a03250a2409240524063b960b94297b3956195a095b06597a471948193b083a072604298b1b39173915391809170915091409194519031) = box27973_13_gram20_run32 :=
  run_from_eq row27973Orientation.signs 32 19 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a07260427632809170914091b7816451954194a03250a2409240524063b960b94297b3956195a095b06597a471948193b083a072604298b1b39173915391809170915091409194519031 box27973_13_gram20_run0_eq (box27973_13_gram20_run32_eq)

def box27973_13_gram20 : Tree 12 := .close 51 0xa072a0917091a24070b84297b796b096b69597a490a4a1947194a094a07260427632809170914091b7816451954194a03250a2409240524063b960b94297b3956195a095b06597a471948193b083a072604298b1b39173915391809170915091409194519031
private theorem box27973_13_gram20_checked : box27973_13_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram20_run (by decide +kernel)

private def box27973_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram19_right.bind (run row27973Orientation.signs 11 0x61546451642060b96195b0656042b091409194519031))).map Grid.toRows)
private def box27973_13_gram21_run0 : Option (Grid 12) := box27973_13_gram21_run0Rows.map Grid.ofRows
private theorem box27973_13_gram21_run0_eq : (box27973_13_gram19_right.bind (run row27973Orientation.signs 11 0x61546451642060b96195b0656042b091409194519031)) = box27973_13_gram21_run0 := by decide +kernel

private theorem box27973_13_gram21_run : box27973_13_gram19_right.bind (run row27973Orientation.signs 11 0x61546451642060b96195b0656042b091409194519031) = box27973_13_gram21_run0 :=
  box27973_13_gram21_run0_eq

def box27973_13_gram21 : Tree 12 := .close 11 0x61546451642060b96195b0656042b091409194519031
private theorem box27973_13_gram21_checked : box27973_13_gram21.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram21_run (by decide +kernel)

def box27973_13_gram19 : Tree 12 := .split 14 0xa25332505296924061b9b695a395b195b36597a45391509140919451 1 9 (84681828448088) box27973_13_gram20 box27973_13_gram21
private theorem box27973_13_gram19_checked : box27973_13_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram19_run box27973_13_gram19_left_eq box27973_13_gram19_right_eq box27973_13_gram20_checked box27973_13_gram21_checked

def box27973_13_gram15 : Tree 12 := .split 1 0x9031 5 9 (-82116147536784) box27973_13_gram16 box27973_13_gram19
private theorem box27973_13_gram15_checked : box27973_13_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram15_run box27973_13_gram15_left_eq box27973_13_gram15_right_eq box27973_13_gram16_checked box27973_13_gram19_checked

private def box27973_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram14_right.bind (run row27973Orientation.signs 4 0x5041409194519031))).map Grid.toRows)
private def box27973_13_gram22_run0 : Option (Grid 12) := box27973_13_gram22_run0Rows.map Grid.ofRows
private theorem box27973_13_gram22_run0_eq : (box27973_13_gram14_right.bind (run row27973Orientation.signs 4 0x5041409194519031)) = box27973_13_gram22_run0 := by decide +kernel

private theorem box27973_13_gram22_run : box27973_13_gram14_right.bind (run row27973Orientation.signs 4 0x5041409194519031) = box27973_13_gram22_run0 :=
  box27973_13_gram22_run0_eq

private def box27973_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram22_run0 0 0 5 9 (-82116147536784) false).map Grid.toRows)
private def box27973_13_gram22_left : Option (Grid 12) := box27973_13_gram22_leftRows.map Grid.ofRows
private theorem box27973_13_gram22_left_eq : splitChild? row27973Orientation.signs box27973_13_gram22_run0 0 0 5 9 (-82116147536784) false = box27973_13_gram22_left := by decide +kernel

private def box27973_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram22_run0 0 0 5 9 (-82116147536784) true).map Grid.toRows)
private def box27973_13_gram22_right : Option (Grid 12) := box27973_13_gram22_rightRows.map Grid.ofRows
private theorem box27973_13_gram22_right_eq : splitChild? row27973Orientation.signs box27973_13_gram22_run0 0 0 5 9 (-82116147536784) true = box27973_13_gram22_right := by decide +kernel

private def box27973_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram22_left.bind (run row27973Orientation.signs 32 0x52964253524343525341924032405296425352434352534192403240529642535243435292403240425352434352324043525296524392403240439140919451))).map Grid.toRows)
private def box27973_13_gram23_run0 : Option (Grid 12) := box27973_13_gram23_run0Rows.map Grid.ofRows
private theorem box27973_13_gram23_run0_eq : (box27973_13_gram22_left.bind (run row27973Orientation.signs 32 0x52964253524343525341924032405296425352434352534192403240529642535243435292403240425352434352324043525296524392403240439140919451)) = box27973_13_gram23_run0 := by decide +kernel

private theorem box27973_13_gram23_run : box27973_13_gram22_left.bind (run row27973Orientation.signs 32 0x52964253524343525341924032405296425352434352534192403240529642535243435292403240425352434352324043525296524392403240439140919451) = box27973_13_gram23_run0 :=
  box27973_13_gram23_run0_eq

private def box27973_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram23_run0 0 0 1 9 (105467552295054) false).map Grid.toRows)
private def box27973_13_gram23_left : Option (Grid 12) := box27973_13_gram23_leftRows.map Grid.ofRows
private theorem box27973_13_gram23_left_eq : splitChild? row27973Orientation.signs box27973_13_gram23_run0 0 0 1 9 (105467552295054) false = box27973_13_gram23_left := by decide +kernel

private def box27973_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram23_run0 0 0 1 9 (105467552295054) true).map Grid.toRows)
private def box27973_13_gram23_right : Option (Grid 12) := box27973_13_gram23_rightRows.map Grid.ofRows
private theorem box27973_13_gram23_right_eq : splitChild? row27973Orientation.signs box27973_13_gram23_run0 0 0 1 9 (105467552295054) true = box27973_13_gram23_right := by decide +kernel

private def box27973_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram23_left.bind (run row27973Orientation.signs 21 0x921092652154425152412190924052969265215442535243435253424391409194519031924032402130))).map Grid.toRows)
private def box27973_13_gram24_run0 : Option (Grid 12) := box27973_13_gram24_run0Rows.map Grid.ofRows
private theorem box27973_13_gram24_run0_eq : (box27973_13_gram23_left.bind (run row27973Orientation.signs 21 0x921092652154425152412190924052969265215442535243435253424391409194519031924032402130)) = box27973_13_gram24_run0 := by decide +kernel

private theorem box27973_13_gram24_run : box27973_13_gram23_left.bind (run row27973Orientation.signs 21 0x921092652154425152412190924052969265215442535243435253424391409194519031924032402130) = box27973_13_gram24_run0 :=
  box27973_13_gram24_run0_eq

def box27973_13_gram24 : Tree 12 := .close 21 0x921092652154425152412190924052969265215442535243435253424391409194519031924032402130
private theorem box27973_13_gram24_checked : box27973_13_gram24.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram24_run (by decide +kernel)

private def box27973_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram23_right.bind (run row27973Orientation.signs 10 0x5210215442535243504353424391509194519031))).map Grid.toRows)
private def box27973_13_gram25_run0 : Option (Grid 12) := box27973_13_gram25_run0Rows.map Grid.ofRows
private theorem box27973_13_gram25_run0_eq : (box27973_13_gram23_right.bind (run row27973Orientation.signs 10 0x5210215442535243504353424391509194519031)) = box27973_13_gram25_run0 := by decide +kernel

private theorem box27973_13_gram25_run : box27973_13_gram23_right.bind (run row27973Orientation.signs 10 0x5210215442535243504353424391509194519031) = box27973_13_gram25_run0 :=
  box27973_13_gram25_run0_eq

def box27973_13_gram25 : Tree 12 := .close 10 0x5210215442535243504353424391509194519031
private theorem box27973_13_gram25_checked : box27973_13_gram25.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram25_run (by decide +kernel)

def box27973_13_gram23 : Tree 12 := .split 32 0x52964253524343525341924032405296425352434352534192403240529642535243435292403240425352434352324043525296524392403240439140919451 1 9 (105467552295054) box27973_13_gram24 box27973_13_gram25
private theorem box27973_13_gram23_checked : box27973_13_gram23.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram23_run box27973_13_gram23_left_eq box27973_13_gram23_right_eq box27973_13_gram24_checked box27973_13_gram25_checked

private def box27973_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram22_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_13_gram26_run0 : Option (Grid 12) := box27973_13_gram26_run0Rows.map Grid.ofRows
private theorem box27973_13_gram26_run0_eq : (box27973_13_gram22_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_13_gram26_run0 := by decide +kernel

private theorem box27973_13_gram26_run : box27973_13_gram22_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_13_gram26_run0 :=
  box27973_13_gram26_run0_eq

private def box27973_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram26_run0 0 0 1 9 (105467552295054) false).map Grid.toRows)
private def box27973_13_gram26_left : Option (Grid 12) := box27973_13_gram26_leftRows.map Grid.ofRows
private theorem box27973_13_gram26_left_eq : splitChild? row27973Orientation.signs box27973_13_gram26_run0 0 0 1 9 (105467552295054) false = box27973_13_gram26_left := by decide +kernel

private def box27973_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram26_run0 0 0 1 9 (105467552295054) true).map Grid.toRows)
private def box27973_13_gram26_right : Option (Grid 12) := box27973_13_gram26_rightRows.map Grid.ofRows
private theorem box27973_13_gram26_right_eq : splitChild? row27973Orientation.signs box27973_13_gram26_run0 0 0 1 9 (105467552295054) true = box27973_13_gram26_right := by decide +kernel

private def box27973_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram26_left.bind (run row27973Orientation.signs 10 0x6054642060b9b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_13_gram27_run0 : Option (Grid 12) := box27973_13_gram27_run0Rows.map Grid.ofRows
private theorem box27973_13_gram27_run0_eq : (box27973_13_gram26_left.bind (run row27973Orientation.signs 10 0x6054642060b9b0656042b0915091409194519031)) = box27973_13_gram27_run0 := by decide +kernel

private theorem box27973_13_gram27_run : box27973_13_gram26_left.bind (run row27973Orientation.signs 10 0x6054642060b9b0656042b0915091409194519031) = box27973_13_gram27_run0 :=
  box27973_13_gram27_run0_eq

def box27973_13_gram27 : Tree 12 := .close 10 0x6054642060b9b0656042b0915091409194519031
private theorem box27973_13_gram27_checked : box27973_13_gram27.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram27_run (by decide +kernel)

private def box27973_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram26_right.bind (run row27973Orientation.signs 17 0x604264b5b465b461b490642060b9b09660b96195b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_13_gram28_run0 : Option (Grid 12) := box27973_13_gram28_run0Rows.map Grid.ofRows
private theorem box27973_13_gram28_run0_eq : (box27973_13_gram26_right.bind (run row27973Orientation.signs 17 0x604264b5b465b461b490642060b9b09660b96195b0656042b0915091409194519031)) = box27973_13_gram28_run0 := by decide +kernel

private theorem box27973_13_gram28_run : box27973_13_gram26_right.bind (run row27973Orientation.signs 17 0x604264b5b465b461b490642060b9b09660b96195b0656042b0915091409194519031) = box27973_13_gram28_run0 :=
  box27973_13_gram28_run0_eq

def box27973_13_gram28 : Tree 12 := .close 17 0x604264b5b465b461b490642060b9b09660b96195b0656042b0915091409194519031
private theorem box27973_13_gram28_checked : box27973_13_gram28.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram28_run (by decide +kernel)

def box27973_13_gram26 : Tree 12 := .split 1 0xb695 1 9 (105467552295054) box27973_13_gram27 box27973_13_gram28
private theorem box27973_13_gram26_checked : box27973_13_gram26.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram26_run box27973_13_gram26_left_eq box27973_13_gram26_right_eq box27973_13_gram27_checked box27973_13_gram28_checked

def box27973_13_gram22 : Tree 12 := .split 4 0x5041409194519031 5 9 (-82116147536784) box27973_13_gram23 box27973_13_gram26
private theorem box27973_13_gram22_checked : box27973_13_gram22.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram22_run box27973_13_gram22_left_eq box27973_13_gram22_right_eq box27973_13_gram23_checked box27973_13_gram26_checked

def box27973_13_gram14 : Tree 12 := .split 1 0xb695 1 9 (95074690371571) box27973_13_gram15 box27973_13_gram22
private theorem box27973_13_gram14_checked : box27973_13_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram14_run box27973_13_gram14_left_eq box27973_13_gram14_right_eq box27973_13_gram15_checked box27973_13_gram22_checked

private def box27973_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram13_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_13_gram29_run0 : Option (Grid 12) := box27973_13_gram29_run0Rows.map Grid.ofRows
private theorem box27973_13_gram29_run0_eq : (box27973_13_gram13_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_13_gram29_run0 := by decide +kernel

private theorem box27973_13_gram29_run : box27973_13_gram13_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_13_gram29_run0 :=
  box27973_13_gram29_run0_eq

def box27973_13_gram29 : Tree 12 := .close 1 0xb695
private theorem box27973_13_gram29_checked : box27973_13_gram29.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram29_run (by decide +kernel)

def box27973_13_gram13 : Tree 12 := .split 0 0x0 5 9 (-64336885777426) box27973_13_gram14 box27973_13_gram29
private theorem box27973_13_gram13_checked : box27973_13_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram13_run box27973_13_gram13_left_eq box27973_13_gram13_right_eq box27973_13_gram14_checked box27973_13_gram29_checked

def box27973_13_gram7 : Tree 12 := .split 0 0x0 1 9 (74288966524605) box27973_13_gram8 box27973_13_gram13
private theorem box27973_13_gram7_checked : box27973_13_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram7_run box27973_13_gram7_left_eq box27973_13_gram7_right_eq box27973_13_gram8_checked box27973_13_gram13_checked

def box27973_13_gram1 : Tree 12 := .split 0 0x0 5 9 (-99895409296142) box27973_13_gram2 box27973_13_gram7
private theorem box27973_13_gram1_checked : box27973_13_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram1_run box27973_13_gram1_left_eq box27973_13_gram1_right_eq box27973_13_gram2_checked box27973_13_gram7_checked

private theorem box27973_13_gram30_run : box27973_13_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram0_right

private def box27973_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram0_right 0 0 1 9 (157431861912468) false).map Grid.toRows)
private def box27973_13_gram30_left : Option (Grid 12) := box27973_13_gram30_leftRows.map Grid.ofRows
private theorem box27973_13_gram30_left_eq : splitChild? row27973Orientation.signs box27973_13_gram0_right 0 0 1 9 (157431861912468) false = box27973_13_gram30_left := by decide +kernel

private def box27973_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram0_right 0 0 1 9 (157431861912468) true).map Grid.toRows)
private def box27973_13_gram30_right : Option (Grid 12) := box27973_13_gram30_rightRows.map Grid.ofRows
private theorem box27973_13_gram30_right_eq : splitChild? row27973Orientation.signs box27973_13_gram0_right 0 0 1 9 (157431861912468) true = box27973_13_gram30_right := by decide +kernel

private theorem box27973_13_gram31_run : box27973_13_gram30_left.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram30_left :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram30_left

private def box27973_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram30_left 0 0 5 9 (-68664399538620) false).map Grid.toRows)
private def box27973_13_gram31_left : Option (Grid 12) := box27973_13_gram31_leftRows.map Grid.ofRows
private theorem box27973_13_gram31_left_eq : splitChild? row27973Orientation.signs box27973_13_gram30_left 0 0 5 9 (-68664399538620) false = box27973_13_gram31_left := by decide +kernel

private def box27973_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram30_left 0 0 5 9 (-68664399538620) true).map Grid.toRows)
private def box27973_13_gram31_right : Option (Grid 12) := box27973_13_gram31_rightRows.map Grid.ofRows
private theorem box27973_13_gram31_right_eq : splitChild? row27973Orientation.signs box27973_13_gram30_left 0 0 5 9 (-68664399538620) true = box27973_13_gram31_right := by decide +kernel

private theorem box27973_13_gram32_run : box27973_13_gram31_left.bind (run row27973Orientation.signs 0 0x0) = box27973_13_gram31_left :=
  run_from_zero row27973Orientation.signs 0 box27973_13_gram31_left

private def box27973_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram31_left 0 0 1 9 (136646138065502) false).map Grid.toRows)
private def box27973_13_gram32_left : Option (Grid 12) := box27973_13_gram32_leftRows.map Grid.ofRows
private theorem box27973_13_gram32_left_eq : splitChild? row27973Orientation.signs box27973_13_gram31_left 0 0 1 9 (136646138065502) false = box27973_13_gram32_left := by decide +kernel

private def box27973_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram31_left 0 0 1 9 (136646138065502) true).map Grid.toRows)
private def box27973_13_gram32_right : Option (Grid 12) := box27973_13_gram32_rightRows.map Grid.ofRows
private theorem box27973_13_gram32_right_eq : splitChild? row27973Orientation.signs box27973_13_gram31_left 0 0 1 9 (136646138065502) true = box27973_13_gram32_right := by decide +kernel

private def box27973_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram32_left.bind (run row27973Orientation.signs 3 0x439150919451))).map Grid.toRows)
private def box27973_13_gram33_run0 : Option (Grid 12) := box27973_13_gram33_run0Rows.map Grid.ofRows
private theorem box27973_13_gram33_run0_eq : (box27973_13_gram32_left.bind (run row27973Orientation.signs 3 0x439150919451)) = box27973_13_gram33_run0 := by decide +kernel

private theorem box27973_13_gram33_run : box27973_13_gram32_left.bind (run row27973Orientation.signs 3 0x439150919451) = box27973_13_gram33_run0 :=
  box27973_13_gram33_run0_eq

private def box27973_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram33_run0 0 0 5 9 (-85277230222146) false).map Grid.toRows)
private def box27973_13_gram33_left : Option (Grid 12) := box27973_13_gram33_leftRows.map Grid.ofRows
private theorem box27973_13_gram33_left_eq : splitChild? row27973Orientation.signs box27973_13_gram33_run0 0 0 5 9 (-85277230222146) false = box27973_13_gram33_left := by decide +kernel

private def box27973_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram33_run0 0 0 5 9 (-85277230222146) true).map Grid.toRows)
private def box27973_13_gram33_right : Option (Grid 12) := box27973_13_gram33_rightRows.map Grid.ofRows
private theorem box27973_13_gram33_right_eq : splitChild? row27973Orientation.signs box27973_13_gram33_run0 0 0 5 9 (-85277230222146) true = box27973_13_gram33_right := by decide +kernel

private def box27973_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram33_left.bind (run row27973Orientation.signs 1 0x4195))).map Grid.toRows)
private def box27973_13_gram34_run0 : Option (Grid 12) := box27973_13_gram34_run0Rows.map Grid.ofRows
private theorem box27973_13_gram34_run0_eq : (box27973_13_gram33_left.bind (run row27973Orientation.signs 1 0x4195)) = box27973_13_gram34_run0 := by decide +kernel

private theorem box27973_13_gram34_run : box27973_13_gram33_left.bind (run row27973Orientation.signs 1 0x4195) = box27973_13_gram34_run0 :=
  box27973_13_gram34_run0_eq

def box27973_13_gram34 : Tree 12 := .close 1 0x4195
private theorem box27973_13_gram34_checked : box27973_13_gram34.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram34_run (by decide +kernel)

private def box27973_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram33_right.bind (run row27973Orientation.signs 8 0x64b5b06560436042b461b695b4956195))).map Grid.toRows)
private def box27973_13_gram35_run0 : Option (Grid 12) := box27973_13_gram35_run0Rows.map Grid.ofRows
private theorem box27973_13_gram35_run0_eq : (box27973_13_gram33_right.bind (run row27973Orientation.signs 8 0x64b5b06560436042b461b695b4956195)) = box27973_13_gram35_run0 := by decide +kernel

private theorem box27973_13_gram35_run : box27973_13_gram33_right.bind (run row27973Orientation.signs 8 0x64b5b06560436042b461b695b4956195) = box27973_13_gram35_run0 :=
  box27973_13_gram35_run0_eq

private def box27973_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram35_run0 0 0 1 9 (126253276142019) false).map Grid.toRows)
private def box27973_13_gram35_left : Option (Grid 12) := box27973_13_gram35_leftRows.map Grid.ofRows
private theorem box27973_13_gram35_left_eq : splitChild? row27973Orientation.signs box27973_13_gram35_run0 0 0 1 9 (126253276142019) false = box27973_13_gram35_left := by decide +kernel

private def box27973_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram35_run0 0 0 1 9 (126253276142019) true).map Grid.toRows)
private def box27973_13_gram35_right : Option (Grid 12) := box27973_13_gram35_rightRows.map Grid.ofRows
private theorem box27973_13_gram35_right_eq : splitChild? row27973Orientation.signs box27973_13_gram35_run0 0 0 1 9 (126253276142019) true = box27973_13_gram35_right := by decide +kernel

private def box27973_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram35_left.bind (run row27973Orientation.signs 17 0x3240b2965296b095b06540515041924060b9926460424391b0915091409194519031))).map Grid.toRows)
private def box27973_13_gram36_run0 : Option (Grid 12) := box27973_13_gram36_run0Rows.map Grid.ofRows
private theorem box27973_13_gram36_run0_eq : (box27973_13_gram35_left.bind (run row27973Orientation.signs 17 0x3240b2965296b095b06540515041924060b9926460424391b0915091409194519031)) = box27973_13_gram36_run0 := by decide +kernel

private theorem box27973_13_gram36_run : box27973_13_gram35_left.bind (run row27973Orientation.signs 17 0x3240b2965296b095b06540515041924060b9926460424391b0915091409194519031) = box27973_13_gram36_run0 :=
  box27973_13_gram36_run0_eq

private def box27973_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram36_run0 0 0 5 9 (-76970814880383) false).map Grid.toRows)
private def box27973_13_gram36_left : Option (Grid 12) := box27973_13_gram36_leftRows.map Grid.ofRows
private theorem box27973_13_gram36_left_eq : splitChild? row27973Orientation.signs box27973_13_gram36_run0 0 0 5 9 (-76970814880383) false = box27973_13_gram36_left := by decide +kernel

private def box27973_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_13_gram36_run0 0 0 5 9 (-76970814880383) true).map Grid.toRows)
private def box27973_13_gram36_right : Option (Grid 12) := box27973_13_gram36_rightRows.map Grid.ofRows
private theorem box27973_13_gram36_right_eq : splitChild? row27973Orientation.signs box27973_13_gram36_run0 0 0 5 9 (-76970814880383) true = box27973_13_gram36_right := by decide +kernel

private def box27973_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram36_left.bind (run row27973Orientation.signs 12 0x514242512190924052969265425352434391945121b09240))).map Grid.toRows)
private def box27973_13_gram37_run0 : Option (Grid 12) := box27973_13_gram37_run0Rows.map Grid.ofRows
private theorem box27973_13_gram37_run0_eq : (box27973_13_gram36_left.bind (run row27973Orientation.signs 12 0x514242512190924052969265425352434391945121b09240)) = box27973_13_gram37_run0 := by decide +kernel

private theorem box27973_13_gram37_run : box27973_13_gram36_left.bind (run row27973Orientation.signs 12 0x514242512190924052969265425352434391945121b09240) = box27973_13_gram37_run0 :=
  box27973_13_gram37_run0_eq

def box27973_13_gram37 : Tree 12 := .close 12 0x514242512190924052969265425352434391945121b09240
private theorem box27973_13_gram37_checked : box27973_13_gram37.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27973_13_gram37_run (by decide +kernel)

private def box27973_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram36_right.bind (run row27973Orientation.signs 17 0x5410509640626042405160b950b9b09664b5b0426042b46160b964b5b695b4956195))).map Grid.toRows)
private def box27973_13_gram38_run0 : Option (Grid 12) := box27973_13_gram38_run0Rows.map Grid.ofRows
private theorem box27973_13_gram38_run0_eq : (box27973_13_gram36_right.bind (run row27973Orientation.signs 17 0x5410509640626042405160b950b9b09664b5b0426042b46160b964b5b695b4956195)) = box27973_13_gram38_run0 := by decide +kernel

private theorem box27973_13_gram38_run : box27973_13_gram36_right.bind (run row27973Orientation.signs 17 0x5410509640626042405160b950b9b09664b5b0426042b46160b964b5b695b4956195) = box27973_13_gram38_run0 :=
  box27973_13_gram38_run0_eq

def box27973_13_gram38 : Tree 12 := .close 17 0x5410509640626042405160b950b9b09664b5b0426042b46160b964b5b695b4956195
private theorem box27973_13_gram38_checked : box27973_13_gram38.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram38_run (by decide +kernel)

def box27973_13_gram36 : Tree 12 := .split 17 0x3240b2965296b095b06540515041924060b9926460424391b0915091409194519031 5 9 (-76970814880383) box27973_13_gram37 box27973_13_gram38
private theorem box27973_13_gram36_checked : box27973_13_gram36.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram36_run box27973_13_gram36_left_eq box27973_13_gram36_right_eq box27973_13_gram37_checked box27973_13_gram38_checked

private def box27973_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram35_right.bind (run row27973Orientation.signs 32 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b59874b42121b09240b2969264b0428461425121b09240b296529664b5b06592648193b4614051924086b960b964b5b4956195b06598b1b0915091409194519031))).map Grid.toRows)
private def box27973_13_gram39_run0 : Option (Grid 12) := box27973_13_gram39_run0Rows.map Grid.ofRows
private theorem box27973_13_gram39_run0_eq : (box27973_13_gram35_right.bind (run row27973Orientation.signs 32 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b59874b42121b09240b2969264b0428461425121b09240b296529664b5b06592648193b4614051924086b960b964b5b4956195b06598b1b0915091409194519031)) = box27973_13_gram39_run0 := by decide +kernel

private def box27973_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram39_run0.bind (run row27973Orientation.signs 20 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b5))).map Grid.toRows)
private def box27973_13_gram39_run32 : Option (Grid 12) := box27973_13_gram39_run32Rows.map Grid.ofRows
private theorem box27973_13_gram39_run32_eq : (box27973_13_gram39_run0.bind (run row27973Orientation.signs 20 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b5)) = box27973_13_gram39_run32 := by decide +kernel

private theorem box27973_13_gram39_run : box27973_13_gram35_right.bind (run row27973Orientation.signs 52 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b59874b42121b09240b2969264b0428461425121b09240b296529664b5b06592648193b4614051924086b960b964b5b4956195b06598b1b0915091409194519031) = box27973_13_gram39_run32 :=
  run_from_eq row27973Orientation.signs 32 20 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b59874b42121b09240b2969264b0428461425121b09240b296529664b5b06592648193b4614051924086b960b964b5b4956195b06598b1b0915091409194519031 box27973_13_gram39_run0_eq (box27973_13_gram39_run32_eq)

def box27973_13_gram39 : Tree 12 := .close 52 0xb2818271b26121b0b190b0968193b042604242514051b69060b9b29692645062b0426042529664b59874b42121b09240b2969264b0428461425121b09240b296529664b5b06592648193b4614051924086b960b964b5b4956195b06598b1b0915091409194519031
private theorem box27973_13_gram39_checked : box27973_13_gram39.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram39_run (by decide +kernel)

def box27973_13_gram35 : Tree 12 := .split 8 0x64b5b06560436042b461b695b4956195 1 9 (126253276142019) box27973_13_gram36 box27973_13_gram39
private theorem box27973_13_gram35_checked : box27973_13_gram35.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram35_run box27973_13_gram35_left_eq box27973_13_gram35_right_eq box27973_13_gram36_checked box27973_13_gram39_checked

def box27973_13_gram33 : Tree 12 := .split 3 0x439150919451 5 9 (-85277230222146) box27973_13_gram34 box27973_13_gram35
private theorem box27973_13_gram33_checked : box27973_13_gram33.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram33_run box27973_13_gram33_left_eq box27973_13_gram33_right_eq box27973_13_gram34_checked box27973_13_gram35_checked

private def box27973_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram32_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_13_gram40_run0 : Option (Grid 12) := box27973_13_gram40_run0Rows.map Grid.ofRows
private theorem box27973_13_gram40_run0_eq : (box27973_13_gram32_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_13_gram40_run0 := by decide +kernel

private theorem box27973_13_gram40_run : box27973_13_gram32_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_13_gram40_run0 :=
  box27973_13_gram40_run0_eq

def box27973_13_gram40 : Tree 12 := .close 1 0x9051
private theorem box27973_13_gram40_checked : box27973_13_gram40.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram40_run (by decide +kernel)

def box27973_13_gram32 : Tree 12 := .split 0 0x0 1 9 (136646138065502) box27973_13_gram33 box27973_13_gram40
private theorem box27973_13_gram32_checked : box27973_13_gram32.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram32_run box27973_13_gram32_left_eq box27973_13_gram32_right_eq box27973_13_gram33_checked box27973_13_gram40_checked

private def box27973_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram31_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_13_gram41_run0 : Option (Grid 12) := box27973_13_gram41_run0Rows.map Grid.ofRows
private theorem box27973_13_gram41_run0_eq : (box27973_13_gram31_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_13_gram41_run0 := by decide +kernel

private theorem box27973_13_gram41_run : box27973_13_gram31_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_13_gram41_run0 :=
  box27973_13_gram41_run0_eq

def box27973_13_gram41 : Tree 12 := .close 2 0xb596b695
private theorem box27973_13_gram41_checked : box27973_13_gram41.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram41_run (by decide +kernel)

def box27973_13_gram31 : Tree 12 := .split 0 0x0 5 9 (-68664399538620) box27973_13_gram32 box27973_13_gram41
private theorem box27973_13_gram31_checked : box27973_13_gram31.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27973_13_gram31_run box27973_13_gram31_left_eq box27973_13_gram31_right_eq box27973_13_gram32_checked box27973_13_gram41_checked

private def box27973_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_13_gram30_right.bind (run row27973Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27973_13_gram42_run0 : Option (Grid 12) := box27973_13_gram42_run0Rows.map Grid.ofRows
private theorem box27973_13_gram42_run0_eq : (box27973_13_gram30_right.bind (run row27973Orientation.signs 1 0xb691)) = box27973_13_gram42_run0 := by decide +kernel

private theorem box27973_13_gram42_run : box27973_13_gram30_right.bind (run row27973Orientation.signs 1 0xb691) = box27973_13_gram42_run0 :=
  box27973_13_gram42_run0_eq

def box27973_13_gram42 : Tree 12 := .close 1 0xb691
private theorem box27973_13_gram42_checked : box27973_13_gram42.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27973_13_gram42_run (by decide +kernel)

def box27973_13_gram30 : Tree 12 := .split 0 0x0 1 9 (157431861912468) box27973_13_gram31 box27973_13_gram42
private theorem box27973_13_gram30_checked : box27973_13_gram30.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_13_gram30_run box27973_13_gram30_left_eq box27973_13_gram30_right_eq box27973_13_gram31_checked box27973_13_gram42_checked

def box27973_13_gram0 : Tree 12 := .split 2 0x32645263 1 9 (115860414218537) box27973_13_gram1 box27973_13_gram30
private theorem box27973_13_gram0_checked : box27973_13_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_13_start = true :=
  Tree.checkToFrom_split_eq box27973_13_gram0_run box27973_13_gram0_left_eq box27973_13_gram0_right_eq box27973_13_gram1_checked box27973_13_gram30_checked

def box27973_13 : CoherenceTree 12 := .box box27973_13_gram0

theorem box27973_13_checked : box27973_13.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27973_13_gram0)
    box27973_13_start_eq box27973_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
