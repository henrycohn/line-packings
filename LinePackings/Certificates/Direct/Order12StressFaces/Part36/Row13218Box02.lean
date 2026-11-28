module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13218_2_start : Option (Grid 12) := box13218_2_startRows.map Grid.ofRows
private theorem box13218_2_start_eq : (some (angleStart row13218Pattern row13218Cuts (204526754952379, 204896190859312))) = box13218_2_start := by decide +kernel

private def box13218_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_start.bind (run row13218Orientation.signs 7 0x213064a8b6523260b295a0636592))).map Grid.toRows)
private def box13218_2_gram0_run0 : Option (Grid 12) := box13218_2_gram0_run0Rows.map Grid.ofRows
private theorem box13218_2_gram0_run0_eq : (box13218_2_start.bind (run row13218Orientation.signs 7 0x213064a8b6523260b295a0636592)) = box13218_2_gram0_run0 := by decide +kernel

private theorem box13218_2_gram0_run : box13218_2_start.bind (run row13218Orientation.signs 7 0x213064a8b6523260b295a0636592) = box13218_2_gram0_run0 :=
  box13218_2_gram0_run0_eq

private def box13218_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram0_run0 0 0 1 8 (112690954108126) false).map Grid.toRows)
private def box13218_2_gram0_left : Option (Grid 12) := box13218_2_gram0_leftRows.map Grid.ofRows
private theorem box13218_2_gram0_left_eq : splitChild? row13218Orientation.signs box13218_2_gram0_run0 0 0 1 8 (112690954108126) false = box13218_2_gram0_left := by decide +kernel

private def box13218_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram0_run0 0 0 1 8 (112690954108126) true).map Grid.toRows)
private def box13218_2_gram0_right : Option (Grid 12) := box13218_2_gram0_rightRows.map Grid.ofRows
private theorem box13218_2_gram0_right_eq : splitChild? row13218Orientation.signs box13218_2_gram0_run0 0 0 1 8 (112690954108126) true = box13218_2_gram0_right := by decide +kernel

private theorem box13218_2_gram1_run : box13218_2_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_2_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_2_gram0_left

private def box13218_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram0_left 0 0 1 9 (139457833157767) false).map Grid.toRows)
private def box13218_2_gram1_left : Option (Grid 12) := box13218_2_gram1_leftRows.map Grid.ofRows
private theorem box13218_2_gram1_left_eq : splitChild? row13218Orientation.signs box13218_2_gram0_left 0 0 1 9 (139457833157767) false = box13218_2_gram1_left := by decide +kernel

private def box13218_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram0_left 0 0 1 9 (139457833157767) true).map Grid.toRows)
private def box13218_2_gram1_right : Option (Grid 12) := box13218_2_gram1_rightRows.map Grid.ofRows
private theorem box13218_2_gram1_right_eq : splitChild? row13218Orientation.signs box13218_2_gram0_left 0 0 1 9 (139457833157767) true = box13218_2_gram1_right := by decide +kernel

private def box13218_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_2_gram2_run0 : Option (Grid 12) := box13218_2_gram2_run0Rows.map Grid.ofRows
private theorem box13218_2_gram2_run0_eq : (box13218_2_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_2_gram2_run0 := by decide +kernel

private theorem box13218_2_gram2_run : box13218_2_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_2_gram2_run0 :=
  box13218_2_gram2_run0_eq

def box13218_2_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_2_gram2_checked : box13218_2_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_2_gram2_run (by decide +kernel)

private def box13218_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram1_right.bind (run row13218Orientation.signs 5 0x60329031326060329381))).map Grid.toRows)
private def box13218_2_gram3_run0 : Option (Grid 12) := box13218_2_gram3_run0Rows.map Grid.ofRows
private theorem box13218_2_gram3_run0_eq : (box13218_2_gram1_right.bind (run row13218Orientation.signs 5 0x60329031326060329381)) = box13218_2_gram3_run0 := by decide +kernel

private theorem box13218_2_gram3_run : box13218_2_gram1_right.bind (run row13218Orientation.signs 5 0x60329031326060329381) = box13218_2_gram3_run0 :=
  box13218_2_gram3_run0_eq

private def box13218_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram3_run0 0 0 1 8 (66588335732533) false).map Grid.toRows)
private def box13218_2_gram3_left : Option (Grid 12) := box13218_2_gram3_leftRows.map Grid.ofRows
private theorem box13218_2_gram3_left_eq : splitChild? row13218Orientation.signs box13218_2_gram3_run0 0 0 1 8 (66588335732533) false = box13218_2_gram3_left := by decide +kernel

private def box13218_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram3_run0 0 0 1 8 (66588335732533) true).map Grid.toRows)
private def box13218_2_gram3_right : Option (Grid 12) := box13218_2_gram3_rightRows.map Grid.ofRows
private theorem box13218_2_gram3_right_eq : splitChild? row13218Orientation.signs box13218_2_gram3_run0 0 0 1 8 (66588335732533) true = box13218_2_gram3_right := by decide +kernel

private def box13218_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram3_left.bind (run row13218Orientation.signs 15 0x60323261603121306120321021a66031a230613060986183a381a0819081))).map Grid.toRows)
private def box13218_2_gram4_run0 : Option (Grid 12) := box13218_2_gram4_run0Rows.map Grid.ofRows
private theorem box13218_2_gram4_run0_eq : (box13218_2_gram3_left.bind (run row13218Orientation.signs 15 0x60323261603121306120321021a66031a230613060986183a381a0819081)) = box13218_2_gram4_run0 := by decide +kernel

private theorem box13218_2_gram4_run : box13218_2_gram3_left.bind (run row13218Orientation.signs 15 0x60323261603121306120321021a66031a230613060986183a381a0819081) = box13218_2_gram4_run0 :=
  box13218_2_gram4_run0_eq

def box13218_2_gram4 : Tree 12 := .close 15 0x60323261603121306120321021a66031a230613060986183a381a0819081
private theorem box13218_2_gram4_checked : box13218_2_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box13218_2_gram4_run (by decide +kernel)

private def box13218_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram3_right.bind (run row13218Orientation.signs 10 0x326060316130b052509250626031613061989381))).map Grid.toRows)
private def box13218_2_gram5_run0 : Option (Grid 12) := box13218_2_gram5_run0Rows.map Grid.ofRows
private theorem box13218_2_gram5_run0_eq : (box13218_2_gram3_right.bind (run row13218Orientation.signs 10 0x326060316130b052509250626031613061989381)) = box13218_2_gram5_run0 := by decide +kernel

private theorem box13218_2_gram5_run : box13218_2_gram3_right.bind (run row13218Orientation.signs 10 0x326060316130b052509250626031613061989381) = box13218_2_gram5_run0 :=
  box13218_2_gram5_run0_eq

private def box13218_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram5_run0 0 0 1 9 (172177012008539) false).map Grid.toRows)
private def box13218_2_gram5_left : Option (Grid 12) := box13218_2_gram5_leftRows.map Grid.ofRows
private theorem box13218_2_gram5_left_eq : splitChild? row13218Orientation.signs box13218_2_gram5_run0 0 0 1 9 (172177012008539) false = box13218_2_gram5_left := by decide +kernel

private def box13218_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram5_run0 0 0 1 9 (172177012008539) true).map Grid.toRows)
private def box13218_2_gram5_right : Option (Grid 12) := box13218_2_gram5_rightRows.map Grid.ofRows
private theorem box13218_2_gram5_right_eq : splitChild? row13218Orientation.signs box13218_2_gram5_run0 0 0 1 9 (172177012008539) true = box13218_2_gram5_right := by decide +kernel

private def box13218_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130))).map Grid.toRows)
private def box13218_2_gram6_run0 : Option (Grid 12) := box13218_2_gram6_run0Rows.map Grid.ofRows
private theorem box13218_2_gram6_run0_eq : (box13218_2_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130)) = box13218_2_gram6_run0 := by decide +kernel

private theorem box13218_2_gram6_run : box13218_2_gram5_left.bind (run row13218Orientation.signs 5 0xb210b192b09290812130) = box13218_2_gram6_run0 :=
  box13218_2_gram6_run0_eq

def box13218_2_gram6 : Tree 12 := .close 5 0xb210b192b09290812130
private theorem box13218_2_gram6_checked : box13218_2_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box13218_2_gram6_run (by decide +kernel)

private def box13218_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram5_right.bind (run row13218Orientation.signs 19 0x632121306120321021b9b192b1402130321021b9b09240819031b120b0928491938190312130))).map Grid.toRows)
private def box13218_2_gram7_run0 : Option (Grid 12) := box13218_2_gram7_run0Rows.map Grid.ofRows
private theorem box13218_2_gram7_run0_eq : (box13218_2_gram5_right.bind (run row13218Orientation.signs 19 0x632121306120321021b9b192b1402130321021b9b09240819031b120b0928491938190312130)) = box13218_2_gram7_run0 := by decide +kernel

private theorem box13218_2_gram7_run : box13218_2_gram5_right.bind (run row13218Orientation.signs 19 0x632121306120321021b9b192b1402130321021b9b09240819031b120b0928491938190312130) = box13218_2_gram7_run0 :=
  box13218_2_gram7_run0_eq

def box13218_2_gram7 : Tree 12 := .close 19 0x632121306120321021b9b192b1402130321021b9b09240819031b120b0928491938190312130
private theorem box13218_2_gram7_checked : box13218_2_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box13218_2_gram7_run (by decide +kernel)

def box13218_2_gram5 : Tree 12 := .split 10 0x326060316130b052509250626031613061989381 1 9 (172177012008539) box13218_2_gram6 box13218_2_gram7
private theorem box13218_2_gram5_checked : box13218_2_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_2_gram5_run box13218_2_gram5_left_eq box13218_2_gram5_right_eq box13218_2_gram6_checked box13218_2_gram7_checked

def box13218_2_gram3 : Tree 12 := .split 5 0x60329031326060329381 1 8 (66588335732533) box13218_2_gram4 box13218_2_gram5
private theorem box13218_2_gram3_checked : box13218_2_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_2_gram3_run box13218_2_gram3_left_eq box13218_2_gram3_right_eq box13218_2_gram4_checked box13218_2_gram5_checked

def box13218_2_gram1 : Tree 12 := .split 0 0x0 1 9 (139457833157767) box13218_2_gram2 box13218_2_gram3
private theorem box13218_2_gram1_checked : box13218_2_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_2_gram1_run box13218_2_gram1_left_eq box13218_2_gram1_right_eq box13218_2_gram2_checked box13218_2_gram3_checked

private def box13218_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram0_right.bind (run row13218Orientation.signs 3 0x849664a88496))).map Grid.toRows)
private def box13218_2_gram8_run0 : Option (Grid 12) := box13218_2_gram8_run0Rows.map Grid.ofRows
private theorem box13218_2_gram8_run0_eq : (box13218_2_gram0_right.bind (run row13218Orientation.signs 3 0x849664a88496)) = box13218_2_gram8_run0 := by decide +kernel

private theorem box13218_2_gram8_run : box13218_2_gram0_right.bind (run row13218Orientation.signs 3 0x849664a88496) = box13218_2_gram8_run0 :=
  box13218_2_gram8_run0_eq

private def box13218_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram8_run0 0 0 1 9 (139329076661521) false).map Grid.toRows)
private def box13218_2_gram8_left : Option (Grid 12) := box13218_2_gram8_leftRows.map Grid.ofRows
private theorem box13218_2_gram8_left_eq : splitChild? row13218Orientation.signs box13218_2_gram8_run0 0 0 1 9 (139329076661521) false = box13218_2_gram8_left := by decide +kernel

private def box13218_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram8_run0 0 0 1 9 (139329076661521) true).map Grid.toRows)
private def box13218_2_gram8_right : Option (Grid 12) := box13218_2_gram8_rightRows.map Grid.ofRows
private theorem box13218_2_gram8_right_eq : splitChild? row13218Orientation.signs box13218_2_gram8_run0 0 0 1 9 (139329076661521) true = box13218_2_gram8_right := by decide +kernel

private def box13218_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_2_gram9_run0 : Option (Grid 12) := box13218_2_gram9_run0Rows.map Grid.ofRows
private theorem box13218_2_gram9_run0_eq : (box13218_2_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_2_gram9_run0 := by decide +kernel

private theorem box13218_2_gram9_run : box13218_2_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_2_gram9_run0 :=
  box13218_2_gram9_run0_eq

def box13218_2_gram9 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_2_gram9_checked : box13218_2_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box13218_2_gram9_run (by decide +kernel)

private theorem box13218_2_gram10_run : box13218_2_gram8_right.bind (run row13218Orientation.signs 0 0x0) = box13218_2_gram8_right :=
  run_from_zero row13218Orientation.signs 0 box13218_2_gram8_right

private def box13218_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram8_right 0 0 1 8 (158793572483719) false).map Grid.toRows)
private def box13218_2_gram10_left : Option (Grid 12) := box13218_2_gram10_leftRows.map Grid.ofRows
private theorem box13218_2_gram10_left_eq : splitChild? row13218Orientation.signs box13218_2_gram8_right 0 0 1 8 (158793572483719) false = box13218_2_gram10_left := by decide +kernel

private def box13218_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram8_right 0 0 1 8 (158793572483719) true).map Grid.toRows)
private def box13218_2_gram10_right : Option (Grid 12) := box13218_2_gram10_rightRows.map Grid.ofRows
private theorem box13218_2_gram10_right_eq : splitChild? row13218Orientation.signs box13218_2_gram8_right 0 0 1 8 (158793572483719) true = box13218_2_gram10_right := by decide +kernel

private def box13218_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram10_left.bind (run row13218Orientation.signs 6 0x32606032603161a861988031))).map Grid.toRows)
private def box13218_2_gram11_run0 : Option (Grid 12) := box13218_2_gram11_run0Rows.map Grid.ofRows
private theorem box13218_2_gram11_run0_eq : (box13218_2_gram10_left.bind (run row13218Orientation.signs 6 0x32606032603161a861988031)) = box13218_2_gram11_run0 := by decide +kernel

private theorem box13218_2_gram11_run : box13218_2_gram10_left.bind (run row13218Orientation.signs 6 0x32606032603161a861988031) = box13218_2_gram11_run0 :=
  box13218_2_gram11_run0_eq

private def box13218_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram11_run0 0 0 1 9 (172112633760416) false).map Grid.toRows)
private def box13218_2_gram11_left : Option (Grid 12) := box13218_2_gram11_leftRows.map Grid.ofRows
private theorem box13218_2_gram11_left_eq : splitChild? row13218Orientation.signs box13218_2_gram11_run0 0 0 1 9 (172112633760416) false = box13218_2_gram11_left := by decide +kernel

private def box13218_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_2_gram11_run0 0 0 1 9 (172112633760416) true).map Grid.toRows)
private def box13218_2_gram11_right : Option (Grid 12) := box13218_2_gram11_rightRows.map Grid.ofRows
private theorem box13218_2_gram11_right_eq : splitChild? row13218Orientation.signs box13218_2_gram11_run0 0 0 1 9 (172112633760416) true = box13218_2_gram11_right := by decide +kernel

private def box13218_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram11_left.bind (run row13218Orientation.signs 5 0x10b3b392b19293812130))).map Grid.toRows)
private def box13218_2_gram12_run0 : Option (Grid 12) := box13218_2_gram12_run0Rows.map Grid.ofRows
private theorem box13218_2_gram12_run0_eq : (box13218_2_gram11_left.bind (run row13218Orientation.signs 5 0x10b3b392b19293812130)) = box13218_2_gram12_run0 := by decide +kernel

private theorem box13218_2_gram12_run : box13218_2_gram11_left.bind (run row13218Orientation.signs 5 0x10b3b392b19293812130) = box13218_2_gram12_run0 :=
  box13218_2_gram12_run0_eq

def box13218_2_gram12 : Tree 12 := .close 5 0x10b3b392b19293812130
private theorem box13218_2_gram12_checked : box13218_2_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box13218_2_gram12_run (by decide +kernel)

private def box13218_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram11_right.bind (run row13218Orientation.signs 22 0xb2737263b39276a1326121306120321021b92130b120b092b052326050926032908190316031213061989381))).map Grid.toRows)
private def box13218_2_gram13_run0 : Option (Grid 12) := box13218_2_gram13_run0Rows.map Grid.ofRows
private theorem box13218_2_gram13_run0_eq : (box13218_2_gram11_right.bind (run row13218Orientation.signs 22 0xb2737263b39276a1326121306120321021b92130b120b092b052326050926032908190316031213061989381)) = box13218_2_gram13_run0 := by decide +kernel

private theorem box13218_2_gram13_run : box13218_2_gram11_right.bind (run row13218Orientation.signs 22 0xb2737263b39276a1326121306120321021b92130b120b092b052326050926032908190316031213061989381) = box13218_2_gram13_run0 :=
  box13218_2_gram13_run0_eq

def box13218_2_gram13 : Tree 12 := .close 22 0xb2737263b39276a1326121306120321021b92130b120b092b052326050926032908190316031213061989381
private theorem box13218_2_gram13_checked : box13218_2_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box13218_2_gram13_run (by decide +kernel)

def box13218_2_gram11 : Tree 12 := .split 6 0x32606032603161a861988031 1 9 (172112633760416) box13218_2_gram12 box13218_2_gram13
private theorem box13218_2_gram11_checked : box13218_2_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box13218_2_gram11_run box13218_2_gram11_left_eq box13218_2_gram11_right_eq box13218_2_gram12_checked box13218_2_gram13_checked

private def box13218_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram10_right.bind (run row13218Orientation.signs 32 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a19381746143613260213064a861a8649891a6a89684966194a964b673b392603276a16031326064a864988496619464a864988496603264a864988496603164a861a86498619893818431))).map Grid.toRows)
private def box13218_2_gram14_run0 : Option (Grid 12) := box13218_2_gram14_run0Rows.map Grid.ofRows
private theorem box13218_2_gram14_run0_eq : (box13218_2_gram10_right.bind (run row13218Orientation.signs 32 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a19381746143613260213064a861a8649891a6a89684966194a964b673b392603276a16031326064a864988496619464a864988496603264a864988496603164a861a86498619893818431)) = box13218_2_gram14_run0 := by decide +kernel

private def box13218_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_2_gram14_run0.bind (run row13218Orientation.signs 22 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a193817461436132602130))).map Grid.toRows)
private def box13218_2_gram14_run32 : Option (Grid 12) := box13218_2_gram14_run32Rows.map Grid.ofRows
private theorem box13218_2_gram14_run32_eq : (box13218_2_gram14_run0.bind (run row13218Orientation.signs 22 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a193817461436132602130)) = box13218_2_gram14_run32 := by decide +kernel

private theorem box13218_2_gram14_run : box13218_2_gram10_right.bind (run row13218Orientation.signs 54 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a19381746143613260213064a861a8649891a6a89684966194a964b673b392603276a16031326064a864988496619464a864988496603264a864988496603164a861a86498619893818431) = box13218_2_gram14_run32 :=
  run_from_eq row13218Orientation.signs 32 22 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a19381746143613260213064a861a8649891a6a89684966194a964b673b392603276a16031326064a864988496619464a864988496603264a864988496603164a861a86498619893818431 box13218_2_gram14_run0_eq (box13218_2_gram14_run32_eq)

def box13218_2_gram14 : Tree 12 := .close 54 0x706276327261603176212130321072b921b991a697a4619463847263b163b39276a19381746143613260213064a861a8649891a6a89684966194a964b673b392603276a16031326064a864988496619464a864988496603264a864988496603164a861a86498619893818431
private theorem box13218_2_gram14_checked : box13218_2_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box13218_2_gram14_run (by decide +kernel)

def box13218_2_gram10 : Tree 12 := .split 0 0x0 1 8 (158793572483719) box13218_2_gram11 box13218_2_gram14
private theorem box13218_2_gram10_checked : box13218_2_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box13218_2_gram10_run box13218_2_gram10_left_eq box13218_2_gram10_right_eq box13218_2_gram11_checked box13218_2_gram14_checked

def box13218_2_gram8 : Tree 12 := .split 3 0x849664a88496 1 9 (139329076661521) box13218_2_gram9 box13218_2_gram10
private theorem box13218_2_gram8_checked : box13218_2_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_2_gram8_run box13218_2_gram8_left_eq box13218_2_gram8_right_eq box13218_2_gram9_checked box13218_2_gram10_checked

def box13218_2_gram0 : Tree 12 := .split 7 0x213064a8b6523260b295a0636592 1 8 (112690954108126) box13218_2_gram1 box13218_2_gram8
private theorem box13218_2_gram0_checked : box13218_2_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_2_start = true :=
  Tree.checkToFrom_split_eq box13218_2_gram0_run box13218_2_gram0_left_eq box13218_2_gram0_right_eq box13218_2_gram1_checked box13218_2_gram8_checked

def box13218_2 : CoherenceTree 12 := .box box13218_2_gram0

theorem box13218_2_checked : box13218_2.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13218_2_gram0)
    box13218_2_start_eq box13218_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
