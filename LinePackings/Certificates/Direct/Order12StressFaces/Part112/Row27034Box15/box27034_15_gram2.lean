module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram1_left.bind (run row27034Orientation.signs 6 0xb483b32032102130321021b0))).map Grid.toRows)
private def box27034_15_gram2_run0 : Option (Grid 12) := box27034_15_gram2_run0Rows.map Grid.ofRows
private theorem box27034_15_gram2_run0_eq : (box27034_15_gram1_left.bind (run row27034Orientation.signs 6 0xb483b32032102130321021b0)) = box27034_15_gram2_run0 := by decide +kernel

private theorem box27034_15_gram2_run : box27034_15_gram1_left.bind (run row27034Orientation.signs 6 0xb483b32032102130321021b0) = box27034_15_gram2_run0 :=
  box27034_15_gram2_run0_eq

private def box27034_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram2_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box27034_15_gram2_left : Option (Grid 12) := box27034_15_gram2_leftRows.map Grid.ofRows
private theorem box27034_15_gram2_left_eq : splitChild? row27034Orientation.signs box27034_15_gram2_run0 0 0 4 6 (-119787614801521) false = box27034_15_gram2_left := by decide +kernel

private def box27034_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram2_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box27034_15_gram2_right : Option (Grid 12) := box27034_15_gram2_rightRows.map Grid.ofRows
private theorem box27034_15_gram2_right_eq : splitChild? row27034Orientation.signs box27034_15_gram2_run0 0 0 4 6 (-119787614801521) true = box27034_15_gram2_right := by decide +kernel

private def box27034_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram2_left.bind (run row27034Orientation.signs 25 0xb04121b021303210b483b341b0412130b320b4103210b48321b0b1402130b3203210b041b4832130b320321021b0b0412130))).map Grid.toRows)
private def box27034_15_gram3_run0 : Option (Grid 12) := box27034_15_gram3_run0Rows.map Grid.ofRows
private theorem box27034_15_gram3_run0_eq : (box27034_15_gram2_left.bind (run row27034Orientation.signs 25 0xb04121b021303210b483b341b0412130b320b4103210b48321b0b1402130b3203210b041b4832130b320321021b0b0412130)) = box27034_15_gram3_run0 := by decide +kernel

private theorem box27034_15_gram3_run : box27034_15_gram2_left.bind (run row27034Orientation.signs 25 0xb04121b021303210b483b341b0412130b320b4103210b48321b0b1402130b3203210b041b4832130b320321021b0b0412130) = box27034_15_gram3_run0 :=
  box27034_15_gram3_run0_eq

private def box27034_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram3_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram3_left : Option (Grid 12) := box27034_15_gram3_leftRows.map Grid.ofRows
private theorem box27034_15_gram3_left_eq : splitChild? row27034Orientation.signs box27034_15_gram3_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram3_left := by decide +kernel

private def box27034_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram3_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram3_right : Option (Grid 12) := box27034_15_gram3_rightRows.map Grid.ofRows
private theorem box27034_15_gram3_right_eq : splitChild? row27034Orientation.signs box27034_15_gram3_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram3_right := by decide +kernel

private def box27034_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram3_left.bind (run row27034Orientation.signs 4 0x40b880b484b3b460))).map Grid.toRows)
private def box27034_15_gram4_run0 : Option (Grid 12) := box27034_15_gram4_run0Rows.map Grid.ofRows
private theorem box27034_15_gram4_run0_eq : (box27034_15_gram3_left.bind (run row27034Orientation.signs 4 0x40b880b484b3b460)) = box27034_15_gram4_run0 := by decide +kernel

private theorem box27034_15_gram4_run : box27034_15_gram3_left.bind (run row27034Orientation.signs 4 0x40b880b484b3b460) = box27034_15_gram4_run0 :=
  box27034_15_gram4_run0_eq

def box27034_15_gram4 : Tree 12 := .close 4 0x40b880b484b3b460
private theorem box27034_15_gram4_checked : box27034_15_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram4_run (by decide +kernel)

private def box27034_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram3_right.bind (run row27034Orientation.signs 25 0x429692b4b964b48342312130b32032102140421042962130321092b6b964b483b341423121b0b1402130b320b410b2103210))).map Grid.toRows)
private def box27034_15_gram5_run0 : Option (Grid 12) := box27034_15_gram5_run0Rows.map Grid.ofRows
private theorem box27034_15_gram5_run0_eq : (box27034_15_gram3_right.bind (run row27034Orientation.signs 25 0x429692b4b964b48342312130b32032102140421042962130321092b6b964b483b341423121b0b1402130b320b410b2103210)) = box27034_15_gram5_run0 := by decide +kernel

private theorem box27034_15_gram5_run : box27034_15_gram3_right.bind (run row27034Orientation.signs 25 0x429692b4b964b48342312130b32032102140421042962130321092b6b964b483b341423121b0b1402130b320b410b2103210) = box27034_15_gram5_run0 :=
  box27034_15_gram5_run0_eq

def box27034_15_gram5 : Tree 12 := .close 25 0x429692b4b964b48342312130b32032102140421042962130321092b6b964b483b341423121b0b1402130b320b410b2103210
private theorem box27034_15_gram5_checked : box27034_15_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram5_run (by decide +kernel)

def box27034_15_gram3 : Tree 12 := .split 25 0xb04121b021303210b483b341b0412130b320b4103210b48321b0b1402130b3203210b041b4832130b320321021b0b0412130 4 6 (-164743236225480) box27034_15_gram4 box27034_15_gram5
private theorem box27034_15_gram3_checked : box27034_15_gram3.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram3_run box27034_15_gram3_left_eq box27034_15_gram3_right_eq box27034_15_gram4_checked box27034_15_gram5_checked

private def box27034_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram2_right.bind (run row27034Orientation.signs 32 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b04121b02130b3203210b483b341b041b1402130b3203210b4832130b320b410321021b0b0412130))).map Grid.toRows)
private def box27034_15_gram6_run0 : Option (Grid 12) := box27034_15_gram6_run0Rows.map Grid.ofRows
private theorem box27034_15_gram6_run0_eq : (box27034_15_gram2_right.bind (run row27034Orientation.signs 32 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b04121b02130b3203210b483b341b041b1402130b3203210b4832130b320b410321021b0b0412130)) = box27034_15_gram6_run0 := by decide +kernel

private def box27034_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram6_run0.bind (run row27034Orientation.signs 32 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130))).map Grid.toRows)
private def box27034_15_gram6_run32 : Option (Grid 12) := box27034_15_gram6_run32Rows.map Grid.ofRows
private theorem box27034_15_gram6_run32_eq : (box27034_15_gram6_run0.bind (run row27034Orientation.signs 32 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130)) = box27034_15_gram6_run32 := by decide +kernel

private def box27034_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram6_run32.bind (run row27034Orientation.signs 18 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b410))).map Grid.toRows)
private def box27034_15_gram6_run64 : Option (Grid 12) := box27034_15_gram6_run64Rows.map Grid.ofRows
private theorem box27034_15_gram6_run64_eq : (box27034_15_gram6_run32.bind (run row27034Orientation.signs 18 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b410)) = box27034_15_gram6_run64 := by decide +kernel

private theorem box27034_15_gram6_run : box27034_15_gram2_right.bind (run row27034Orientation.signs 82 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b04121b02130b3203210b483b341b041b1402130b3203210b4832130b320b410321021b0b0412130) = box27034_15_gram6_run64 :=
  run_from_eq row27034Orientation.signs 32 50 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b04121b02130b3203210b483b341b041b1402130b3203210b4832130b320b410321021b0b0412130 box27034_15_gram6_run0_eq (run_from_eq row27034Orientation.signs 32 18 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130 box27034_15_gram6_run32_eq (box27034_15_gram6_run64_eq))

private def box27034_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram6_run64 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box27034_15_gram6_left : Option (Grid 12) := box27034_15_gram6_leftRows.map Grid.ofRows
private theorem box27034_15_gram6_left_eq : splitChild? row27034Orientation.signs box27034_15_gram6_run64 0 0 4 6 (-74831993377562) false = box27034_15_gram6_left := by decide +kernel

private def box27034_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram6_run64 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box27034_15_gram6_right : Option (Grid 12) := box27034_15_gram6_rightRows.map Grid.ofRows
private theorem box27034_15_gram6_right_eq : splitChild? row27034Orientation.signs box27034_15_gram6_run64 0 0 4 6 (-74831993377562) true = box27034_15_gram6_right := by decide +kernel

private def box27034_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram6_left.bind (run row27034Orientation.signs 8 0x4210429692b42140429692b6b964b210))).map Grid.toRows)
private def box27034_15_gram7_run0 : Option (Grid 12) := box27034_15_gram7_run0Rows.map Grid.ofRows
private theorem box27034_15_gram7_run0_eq : (box27034_15_gram6_left.bind (run row27034Orientation.signs 8 0x4210429692b42140429692b6b964b210)) = box27034_15_gram7_run0 := by decide +kernel

private theorem box27034_15_gram7_run : box27034_15_gram6_left.bind (run row27034Orientation.signs 8 0x4210429692b42140429692b6b964b210) = box27034_15_gram7_run0 :=
  box27034_15_gram7_run0_eq

def box27034_15_gram7 : Tree 12 := .close 8 0x4210429692b42140429692b6b964b210
private theorem box27034_15_gram7_checked : box27034_15_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram7_run (by decide +kernel)

private def box27034_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram6_right.bind (run row27034Orientation.signs 32 0x804384b184b0b480b140843080b4b483b0838463803282b1b34121b06340b1402130b320b410b210321082b686b482b484b3b48360b2b341b041423121b0b1402130b3206320b410b21042103210))).map Grid.toRows)
private def box27034_15_gram8_run0 : Option (Grid 12) := box27034_15_gram8_run0Rows.map Grid.ofRows
private theorem box27034_15_gram8_run0_eq : (box27034_15_gram6_right.bind (run row27034Orientation.signs 32 0x804384b184b0b480b140843080b4b483b0838463803282b1b34121b06340b1402130b320b410b210321082b686b482b484b3b48360b2b341b041423121b0b1402130b3206320b410b21042103210)) = box27034_15_gram8_run0 := by decide +kernel

private def box27034_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram8_run0.bind (run row27034Orientation.signs 7 0x804384b184b0b480b140843080b4))).map Grid.toRows)
private def box27034_15_gram8_run32 : Option (Grid 12) := box27034_15_gram8_run32Rows.map Grid.ofRows
private theorem box27034_15_gram8_run32_eq : (box27034_15_gram8_run0.bind (run row27034Orientation.signs 7 0x804384b184b0b480b140843080b4)) = box27034_15_gram8_run32 := by decide +kernel

private theorem box27034_15_gram8_run : box27034_15_gram6_right.bind (run row27034Orientation.signs 39 0x804384b184b0b480b140843080b4b483b0838463803282b1b34121b06340b1402130b320b410b210321082b686b482b484b3b48360b2b341b041423121b0b1402130b3206320b410b21042103210) = box27034_15_gram8_run32 :=
  run_from_eq row27034Orientation.signs 32 7 0x804384b184b0b480b140843080b4b483b0838463803282b1b34121b06340b1402130b320b410b210321082b686b482b484b3b48360b2b341b041423121b0b1402130b3206320b410b21042103210 box27034_15_gram8_run0_eq (box27034_15_gram8_run32_eq)

def box27034_15_gram8 : Tree 12 := .close 39 0x804384b184b0b480b140843080b4b483b0838463803282b1b34121b06340b1402130b320b410b210321082b686b482b484b3b48360b2b341b041423121b0b1402130b3206320b410b21042103210
private theorem box27034_15_gram8_checked : box27034_15_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram8_run (by decide +kernel)

def box27034_15_gram6 : Tree 12 := .split 82 0xb48360b2b341b041423121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b341b04121b0b1402130b320b4103210b483b341b04121b0b1402130b3203210b483b04121b02130b3203210b483b341b041b1402130b3203210b4832130b320b410321021b0b0412130 4 6 (-74831993377562) box27034_15_gram7 box27034_15_gram8
private theorem box27034_15_gram6_checked : box27034_15_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram6_run box27034_15_gram6_left_eq box27034_15_gram6_right_eq box27034_15_gram7_checked box27034_15_gram8_checked

def box27034_15_gram2 : Tree 12 := .split 6 0xb483b32032102130321021b0 4 6 (-119787614801521) box27034_15_gram3 box27034_15_gram6
theorem box27034_15_gram2_checked : box27034_15_gram2.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram2_run box27034_15_gram2_left_eq box27034_15_gram2_right_eq box27034_15_gram3_checked box27034_15_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
