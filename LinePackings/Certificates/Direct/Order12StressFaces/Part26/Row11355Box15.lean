module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11355_15_start : Option (Grid 12) := box11355_15_startRows.map Grid.ofRows
private theorem box11355_15_start_eq : (some (angleStart row11355Pattern row11355Cuts (209329421742506, 209698857649439))) = box11355_15_start := by decide +kernel

private def box11355_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_start.bind (run row11355Orientation.signs 3 0x84b9a3b763b4))).map Grid.toRows)
private def box11355_15_gram0_run0 : Option (Grid 12) := box11355_15_gram0_run0Rows.map Grid.ofRows
private theorem box11355_15_gram0_run0_eq : (box11355_15_start.bind (run row11355Orientation.signs 3 0x84b9a3b763b4)) = box11355_15_gram0_run0 := by decide +kernel

private theorem box11355_15_gram0_run : box11355_15_start.bind (run row11355Orientation.signs 3 0x84b9a3b763b4) = box11355_15_gram0_run0 :=
  box11355_15_gram0_run0_eq

private def box11355_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram0_run0 0 0 3 4 (106033937051302) false).map Grid.toRows)
private def box11355_15_gram0_left : Option (Grid 12) := box11355_15_gram0_leftRows.map Grid.ofRows
private theorem box11355_15_gram0_left_eq : splitChild? row11355Orientation.signs box11355_15_gram0_run0 0 0 3 4 (106033937051302) false = box11355_15_gram0_left := by decide +kernel

private def box11355_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram0_run0 0 0 3 4 (106033937051302) true).map Grid.toRows)
private def box11355_15_gram0_right : Option (Grid 12) := box11355_15_gram0_rightRows.map Grid.ofRows
private theorem box11355_15_gram0_right_eq : splitChild? row11355Orientation.signs box11355_15_gram0_run0 0 0 3 4 (106033937051302) true = box11355_15_gram0_right := by decide +kernel

private def box11355_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram0_left.bind (run row11355Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11355_15_gram1_run0 : Option (Grid 12) := box11355_15_gram1_run0Rows.map Grid.ofRows
private theorem box11355_15_gram1_run0_eq : (box11355_15_gram0_left.bind (run row11355Orientation.signs 1 0x3210)) = box11355_15_gram1_run0 := by decide +kernel

private theorem box11355_15_gram1_run : box11355_15_gram0_left.bind (run row11355Orientation.signs 1 0x3210) = box11355_15_gram1_run0 :=
  box11355_15_gram1_run0_eq

private def box11355_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram1_run0 0 0 3 10 (-105417452621406) false).map Grid.toRows)
private def box11355_15_gram1_left : Option (Grid 12) := box11355_15_gram1_leftRows.map Grid.ofRows
private theorem box11355_15_gram1_left_eq : splitChild? row11355Orientation.signs box11355_15_gram1_run0 0 0 3 10 (-105417452621406) false = box11355_15_gram1_left := by decide +kernel

private def box11355_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram1_run0 0 0 3 10 (-105417452621406) true).map Grid.toRows)
private def box11355_15_gram1_right : Option (Grid 12) := box11355_15_gram1_rightRows.map Grid.ofRows
private theorem box11355_15_gram1_right_eq : splitChild? row11355Orientation.signs box11355_15_gram1_run0 0 0 3 10 (-105417452621406) true = box11355_15_gram1_right := by decide +kernel

private def box11355_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7))).map Grid.toRows)
private def box11355_15_gram2_run0 : Option (Grid 12) := box11355_15_gram2_run0Rows.map Grid.ofRows
private theorem box11355_15_gram2_run0_eq : (box11355_15_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7)) = box11355_15_gram2_run0 := by decide +kernel

private theorem box11355_15_gram2_run : box11355_15_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7) = box11355_15_gram2_run0 :=
  box11355_15_gram2_run0_eq

private def box11355_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram2_run0 0 0 3 4 (67955154502452) false).map Grid.toRows)
private def box11355_15_gram2_left : Option (Grid 12) := box11355_15_gram2_leftRows.map Grid.ofRows
private theorem box11355_15_gram2_left_eq : splitChild? row11355Orientation.signs box11355_15_gram2_run0 0 0 3 4 (67955154502452) false = box11355_15_gram2_left := by decide +kernel

private def box11355_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram2_run0 0 0 3 4 (67955154502452) true).map Grid.toRows)
private def box11355_15_gram2_right : Option (Grid 12) := box11355_15_gram2_rightRows.map Grid.ofRows
private theorem box11355_15_gram2_right_eq : splitChild? row11355Orientation.signs box11355_15_gram2_run0 0 0 3 4 (67955154502452) true = box11355_15_gram2_right := by decide +kernel

private def box11355_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram2_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_15_gram3_run0 : Option (Grid 12) := box11355_15_gram3_run0Rows.map Grid.ofRows
private theorem box11355_15_gram3_run0_eq : (box11355_15_gram2_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_15_gram3_run0 := by decide +kernel

private theorem box11355_15_gram3_run : box11355_15_gram2_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_15_gram3_run0 :=
  box11355_15_gram3_run0_eq

private def box11355_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram3_run0 0 0 3 10 (-143187992955308) false).map Grid.toRows)
private def box11355_15_gram3_left : Option (Grid 12) := box11355_15_gram3_leftRows.map Grid.ofRows
private theorem box11355_15_gram3_left_eq : splitChild? row11355Orientation.signs box11355_15_gram3_run0 0 0 3 10 (-143187992955308) false = box11355_15_gram3_left := by decide +kernel

private def box11355_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram3_run0 0 0 3 10 (-143187992955308) true).map Grid.toRows)
private def box11355_15_gram3_right : Option (Grid 12) := box11355_15_gram3_rightRows.map Grid.ofRows
private theorem box11355_15_gram3_right_eq : splitChild? row11355Orientation.signs box11355_15_gram3_run0 0 0 3 10 (-143187992955308) true = box11355_15_gram3_right := by decide +kernel

private def box11355_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram3_left.bind (run row11355Orientation.signs 20 0xa198a1b491b4b9a4b1839183ba73a873a89181a9a3b7b3a793b6ba6481a3ba73a873b64363a1a831))).map Grid.toRows)
private def box11355_15_gram4_run0 : Option (Grid 12) := box11355_15_gram4_run0Rows.map Grid.ofRows
private theorem box11355_15_gram4_run0_eq : (box11355_15_gram3_left.bind (run row11355Orientation.signs 20 0xa198a1b491b4b9a4b1839183ba73a873a89181a9a3b7b3a793b6ba6481a3ba73a873b64363a1a831)) = box11355_15_gram4_run0 := by decide +kernel

private theorem box11355_15_gram4_run : box11355_15_gram3_left.bind (run row11355Orientation.signs 20 0xa198a1b491b4b9a4b1839183ba73a873a89181a9a3b7b3a793b6ba6481a3ba73a873b64363a1a831) = box11355_15_gram4_run0 :=
  box11355_15_gram4_run0_eq

def box11355_15_gram4 : Tree 12 := .close 20 0xa198a1b491b4b9a4b1839183ba73a873a89181a9a3b7b3a793b6ba6481a3ba73a873b64363a1a831
private theorem box11355_15_gram4_checked : box11355_15_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_15_gram4_run (by decide +kernel)

private theorem box11355_15_gram5_run : box11355_15_gram3_right.bind (run row11355Orientation.signs 0 0x0) = box11355_15_gram3_right :=
  run_from_zero row11355Orientation.signs 0 box11355_15_gram3_right

private def box11355_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram3_right 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11355_15_gram5_left : Option (Grid 12) := box11355_15_gram5_leftRows.map Grid.ofRows
private theorem box11355_15_gram5_left_eq : splitChild? row11355Orientation.signs box11355_15_gram3_right 0 0 3 4 (48915763228027) false = box11355_15_gram5_left := by decide +kernel

private def box11355_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram3_right 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11355_15_gram5_right : Option (Grid 12) := box11355_15_gram5_rightRows.map Grid.ofRows
private theorem box11355_15_gram5_right_eq : splitChild? row11355Orientation.signs box11355_15_gram3_right 0 0 3 4 (48915763228027) true = box11355_15_gram5_right := by decide +kernel

private def box11355_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram5_left.bind (run row11355Orientation.signs 11 0xb673b64376a1b3a993b6a1b461b463a4b643b1436341))).map Grid.toRows)
private def box11355_15_gram6_run0 : Option (Grid 12) := box11355_15_gram6_run0Rows.map Grid.ofRows
private theorem box11355_15_gram6_run0_eq : (box11355_15_gram5_left.bind (run row11355Orientation.signs 11 0xb673b64376a1b3a993b6a1b461b463a4b643b1436341)) = box11355_15_gram6_run0 := by decide +kernel

private theorem box11355_15_gram6_run : box11355_15_gram5_left.bind (run row11355Orientation.signs 11 0xb673b64376a1b3a993b6a1b461b463a4b643b1436341) = box11355_15_gram6_run0 :=
  box11355_15_gram6_run0_eq

def box11355_15_gram6 : Tree 12 := .close 11 0xb673b64376a1b3a993b6a1b461b463a4b643b1436341
private theorem box11355_15_gram6_checked : box11355_15_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_15_gram6_run (by decide +kernel)

private def box11355_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram5_right.bind (run row11355Orientation.signs 20 0x843181a9a8738143849080438490904391a4936487b384b3b3a763b4a1b4ba64b643b14390414031))).map Grid.toRows)
private def box11355_15_gram7_run0 : Option (Grid 12) := box11355_15_gram7_run0Rows.map Grid.ofRows
private theorem box11355_15_gram7_run0_eq : (box11355_15_gram5_right.bind (run row11355Orientation.signs 20 0x843181a9a8738143849080438490904391a4936487b384b3b3a763b4a1b4ba64b643b14390414031)) = box11355_15_gram7_run0 := by decide +kernel

private theorem box11355_15_gram7_run : box11355_15_gram5_right.bind (run row11355Orientation.signs 20 0x843181a9a8738143849080438490904391a4936487b384b3b3a763b4a1b4ba64b643b14390414031) = box11355_15_gram7_run0 :=
  box11355_15_gram7_run0_eq

def box11355_15_gram7 : Tree 12 := .close 20 0x843181a9a8738143849080438490904391a4936487b384b3b3a763b4a1b4ba64b643b14390414031
private theorem box11355_15_gram7_checked : box11355_15_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_15_gram7_run (by decide +kernel)

def box11355_15_gram5 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11355_15_gram6 box11355_15_gram7
private theorem box11355_15_gram5_checked : box11355_15_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_15_gram5_run box11355_15_gram5_left_eq box11355_15_gram5_right_eq box11355_15_gram6_checked box11355_15_gram7_checked

def box11355_15_gram3 : Tree 12 := .split 1 0x6341 3 10 (-143187992955308) box11355_15_gram4 box11355_15_gram5
private theorem box11355_15_gram3_checked : box11355_15_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_15_gram3_run box11355_15_gram3_left_eq box11355_15_gram3_right_eq box11355_15_gram4_checked box11355_15_gram5_checked

private def box11355_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram2_right.bind (run row11355Orientation.signs 32 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1a831849081a990a8a1b4a864a873a843814380438490b176869487b3804376a18490b3a790b6a3646032324076b463b4a0b4a09474b3ba43b043b04190414031))).map Grid.toRows)
private def box11355_15_gram8_run0 : Option (Grid 12) := box11355_15_gram8_run0Rows.map Grid.ofRows
private theorem box11355_15_gram8_run0_eq : (box11355_15_gram2_right.bind (run row11355Orientation.signs 32 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1a831849081a990a8a1b4a864a873a843814380438490b176869487b3804376a18490b3a790b6a3646032324076b463b4a0b4a09474b3ba43b043b04190414031)) = box11355_15_gram8_run0 := by decide +kernel

private def box11355_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram8_run0.bind (run row11355Orientation.signs 20 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1))).map Grid.toRows)
private def box11355_15_gram8_run32 : Option (Grid 12) := box11355_15_gram8_run32Rows.map Grid.ofRows
private theorem box11355_15_gram8_run32_eq : (box11355_15_gram8_run0.bind (run row11355Orientation.signs 20 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1)) = box11355_15_gram8_run32 := by decide +kernel

private theorem box11355_15_gram8_run : box11355_15_gram2_right.bind (run row11355Orientation.signs 52 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1a831849081a990a8a1b4a864a873a843814380438490b176869487b3804376a18490b3a790b6a3646032324076b463b4a0b4a09474b3ba43b043b04190414031) = box11355_15_gram8_run32 :=
  run_from_eq row11355Orientation.signs 32 20 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1a831849081a990a8a1b4a864a873a843814380438490b176869487b3804376a18490b3a790b6a3646032324076b463b4a0b4a09474b3ba43b043b04190414031 box11355_15_gram8_run0_eq (box11355_15_gram8_run32_eq)

def box11355_15_gram8 : Tree 12 := .close 52 0x81a7a896869481a3a183a873a381a83186a984a981a991a8a8968694918481a3a183a87387a186a1a831849081a990a8a1b4a864a873a843814380438490b176869487b3804376a18490b3a790b6a3646032324076b463b4a0b4a09474b3ba43b043b04190414031
private theorem box11355_15_gram8_checked : box11355_15_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_15_gram8_run (by decide +kernel)

def box11355_15_gram2 : Tree 12 := .split 2 0x87b3b3a7 3 4 (67955154502452) box11355_15_gram3 box11355_15_gram8
private theorem box11355_15_gram2_checked : box11355_15_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_15_gram2_run box11355_15_gram2_left_eq box11355_15_gram2_right_eq box11355_15_gram3_checked box11355_15_gram8_checked

private theorem box11355_15_gram9_run : box11355_15_gram1_right.bind (run row11355Orientation.signs 0 0x0) = box11355_15_gram1_right :=
  run_from_zero row11355Orientation.signs 0 box11355_15_gram1_right

private def box11355_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram1_right 0 0 3 4 (67955154502452) false).map Grid.toRows)
private def box11355_15_gram9_left : Option (Grid 12) := box11355_15_gram9_leftRows.map Grid.ofRows
private theorem box11355_15_gram9_left_eq : splitChild? row11355Orientation.signs box11355_15_gram1_right 0 0 3 4 (67955154502452) false = box11355_15_gram9_left := by decide +kernel

private def box11355_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram1_right 0 0 3 4 (67955154502452) true).map Grid.toRows)
private def box11355_15_gram9_right : Option (Grid 12) := box11355_15_gram9_rightRows.map Grid.ofRows
private theorem box11355_15_gram9_right_eq : splitChild? row11355Orientation.signs box11355_15_gram1_right 0 0 3 4 (67955154502452) true = box11355_15_gram9_right := by decide +kernel

private def box11355_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram9_left.bind (run row11355Orientation.signs 5 0x43b643a663a4a3646341))).map Grid.toRows)
private def box11355_15_gram10_run0 : Option (Grid 12) := box11355_15_gram10_run0Rows.map Grid.ofRows
private theorem box11355_15_gram10_run0_eq : (box11355_15_gram9_left.bind (run row11355Orientation.signs 5 0x43b643a663a4a3646341)) = box11355_15_gram10_run0 := by decide +kernel

private theorem box11355_15_gram10_run : box11355_15_gram9_left.bind (run row11355Orientation.signs 5 0x43b643a663a4a3646341) = box11355_15_gram10_run0 :=
  box11355_15_gram10_run0_eq

def box11355_15_gram10 : Tree 12 := .close 5 0x43b643a663a4a3646341
private theorem box11355_15_gram10_checked : box11355_15_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box11355_15_gram10_run (by decide +kernel)

private def box11355_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram9_right.bind (run row11355Orientation.signs 20 0xa894869481438490804376a1849090b676b4a364936460323240743063b46394b043b04190414031))).map Grid.toRows)
private def box11355_15_gram11_run0 : Option (Grid 12) := box11355_15_gram11_run0Rows.map Grid.ofRows
private theorem box11355_15_gram11_run0_eq : (box11355_15_gram9_right.bind (run row11355Orientation.signs 20 0xa894869481438490804376a1849090b676b4a364936460323240743063b46394b043b04190414031)) = box11355_15_gram11_run0 := by decide +kernel

private theorem box11355_15_gram11_run : box11355_15_gram9_right.bind (run row11355Orientation.signs 20 0xa894869481438490804376a1849090b676b4a364936460323240743063b46394b043b04190414031) = box11355_15_gram11_run0 :=
  box11355_15_gram11_run0_eq

private def box11355_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram11_run0 0 0 3 10 (-71558534887009) false).map Grid.toRows)
private def box11355_15_gram11_left : Option (Grid 12) := box11355_15_gram11_leftRows.map Grid.ofRows
private theorem box11355_15_gram11_left_eq : splitChild? row11355Orientation.signs box11355_15_gram11_run0 0 0 3 10 (-71558534887009) false = box11355_15_gram11_left := by decide +kernel

private def box11355_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_15_gram11_run0 0 0 3 10 (-71558534887009) true).map Grid.toRows)
private def box11355_15_gram11_right : Option (Grid 12) := box11355_15_gram11_rightRows.map Grid.ofRows
private theorem box11355_15_gram11_right_eq : splitChild? row11355Orientation.signs box11355_15_gram11_run0 0 0 3 10 (-71558534887009) true = box11355_15_gram11_right := by decide +kernel

private def box11355_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram11_left.bind (run row11355Orientation.signs 13 0x83a993a8a8968694a87386a1a861876184a981a9a864a8738761))).map Grid.toRows)
private def box11355_15_gram12_run0 : Option (Grid 12) := box11355_15_gram12_run0Rows.map Grid.ofRows
private theorem box11355_15_gram12_run0_eq : (box11355_15_gram11_left.bind (run row11355Orientation.signs 13 0x83a993a8a8968694a87386a1a861876184a981a9a864a8738761)) = box11355_15_gram12_run0 := by decide +kernel

private theorem box11355_15_gram12_run : box11355_15_gram11_left.bind (run row11355Orientation.signs 13 0x83a993a8a8968694a87386a1a861876184a981a9a864a8738761) = box11355_15_gram12_run0 :=
  box11355_15_gram12_run0_eq

def box11355_15_gram12 : Tree 12 := .close 13 0x83a993a8a8968694a87386a1a861876184a981a9a864a8738761
private theorem box11355_15_gram12_checked : box11355_15_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11355_15_gram12_run (by decide +kernel)

private def box11355_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram11_right.bind (run row11355Orientation.signs 2 0x64a363a1))).map Grid.toRows)
private def box11355_15_gram13_run0 : Option (Grid 12) := box11355_15_gram13_run0Rows.map Grid.ofRows
private theorem box11355_15_gram13_run0_eq : (box11355_15_gram11_right.bind (run row11355Orientation.signs 2 0x64a363a1)) = box11355_15_gram13_run0 := by decide +kernel

private theorem box11355_15_gram13_run : box11355_15_gram11_right.bind (run row11355Orientation.signs 2 0x64a363a1) = box11355_15_gram13_run0 :=
  box11355_15_gram13_run0_eq

def box11355_15_gram13 : Tree 12 := .close 2 0x64a363a1
private theorem box11355_15_gram13_checked : box11355_15_gram13.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box11355_15_gram13_run (by decide +kernel)

def box11355_15_gram11 : Tree 12 := .split 20 0xa894869481438490804376a1849090b676b4a364936460323240743063b46394b043b04190414031 3 10 (-71558534887009) box11355_15_gram12 box11355_15_gram13
private theorem box11355_15_gram11_checked : box11355_15_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box11355_15_gram11_run box11355_15_gram11_left_eq box11355_15_gram11_right_eq box11355_15_gram12_checked box11355_15_gram13_checked

def box11355_15_gram9 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11355_15_gram10 box11355_15_gram11
private theorem box11355_15_gram9_checked : box11355_15_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_15_gram9_run box11355_15_gram9_left_eq box11355_15_gram9_right_eq box11355_15_gram10_checked box11355_15_gram11_checked

def box11355_15_gram1 : Tree 12 := .split 1 0x3210 3 10 (-105417452621406) box11355_15_gram2 box11355_15_gram9
private theorem box11355_15_gram1_checked : box11355_15_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_15_gram1_run box11355_15_gram1_left_eq box11355_15_gram1_right_eq box11355_15_gram2_checked box11355_15_gram9_checked

private def box11355_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_15_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_15_gram14_run0 : Option (Grid 12) := box11355_15_gram14_run0Rows.map Grid.ofRows
private theorem box11355_15_gram14_run0_eq : (box11355_15_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_15_gram14_run0 := by decide +kernel

private theorem box11355_15_gram14_run : box11355_15_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_15_gram14_run0 :=
  box11355_15_gram14_run0_eq

def box11355_15_gram14 : Tree 12 := .close 1 0x3041
private theorem box11355_15_gram14_checked : box11355_15_gram14.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_15_gram14_run (by decide +kernel)

def box11355_15_gram0 : Tree 12 := .split 3 0x84b9a3b763b4 3 4 (106033937051302) box11355_15_gram1 box11355_15_gram14
private theorem box11355_15_gram0_checked : box11355_15_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_15_start = true :=
  Tree.checkToFrom_split_eq box11355_15_gram0_run box11355_15_gram0_left_eq box11355_15_gram0_right_eq box11355_15_gram1_checked box11355_15_gram14_checked

def box11355_15 : CoherenceTree 12 := .box box11355_15_gram0

theorem box11355_15_checked : box11355_15.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11355_15_gram0)
    box11355_15_start_eq box11355_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
