module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27719_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27719_0_start : Option (Grid 12) := box27719_0_startRows.map Grid.ofRows
private theorem box27719_0_start_eq : (some (angleStart row27719Pattern row27719Cuts (203787883138514, 204157319045446))) = box27719_0_start := by decide +kernel

private def box27719_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_start.bind (run row27719Orientation.signs 8 0x2130321052b663a5a95384b1b0412130))).map Grid.toRows)
private def box27719_0_gram0_run0 : Option (Grid 12) := box27719_0_gram0_run0Rows.map Grid.ofRows
private theorem box27719_0_gram0_run0_eq : (box27719_0_start.bind (run row27719Orientation.signs 8 0x2130321052b663a5a95384b1b0412130)) = box27719_0_gram0_run0 := by decide +kernel

private theorem box27719_0_gram0_run : box27719_0_start.bind (run row27719Orientation.signs 8 0x2130321052b663a5a95384b1b0412130) = box27719_0_gram0_run0 :=
  box27719_0_gram0_run0_eq

private def box27719_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram0_run0 0 0 0 6 (108883598559678) false).map Grid.toRows)
private def box27719_0_gram0_left : Option (Grid 12) := box27719_0_gram0_leftRows.map Grid.ofRows
private theorem box27719_0_gram0_left_eq : splitChild? row27719Orientation.signs box27719_0_gram0_run0 0 0 0 6 (108883598559678) false = box27719_0_gram0_left := by decide +kernel

private def box27719_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram0_run0 0 0 0 6 (108883598559678) true).map Grid.toRows)
private def box27719_0_gram0_right : Option (Grid 12) := box27719_0_gram0_rightRows.map Grid.ofRows
private theorem box27719_0_gram0_right_eq : splitChild? row27719Orientation.signs box27719_0_gram0_run0 0 0 0 6 (108883598559678) true = box27719_0_gram0_right := by decide +kernel

private theorem box27719_0_gram1_run : box27719_0_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_0_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_0_gram0_left

private def box27719_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram0_left 0 0 1 6 (111320701832466) false).map Grid.toRows)
private def box27719_0_gram1_left : Option (Grid 12) := box27719_0_gram1_leftRows.map Grid.ofRows
private theorem box27719_0_gram1_left_eq : splitChild? row27719Orientation.signs box27719_0_gram0_left 0 0 1 6 (111320701832466) false = box27719_0_gram1_left := by decide +kernel

private def box27719_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram0_left 0 0 1 6 (111320701832466) true).map Grid.toRows)
private def box27719_0_gram1_right : Option (Grid 12) := box27719_0_gram1_rightRows.map Grid.ofRows
private theorem box27719_0_gram1_right_eq : splitChild? row27719Orientation.signs box27719_0_gram0_left 0 0 1 6 (111320701832466) true = box27719_0_gram1_right := by decide +kernel

private def box27719_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram1_left.bind (run row27719Orientation.signs 1 0xa186))).map Grid.toRows)
private def box27719_0_gram2_run0 : Option (Grid 12) := box27719_0_gram2_run0Rows.map Grid.ofRows
private theorem box27719_0_gram2_run0_eq : (box27719_0_gram1_left.bind (run row27719Orientation.signs 1 0xa186)) = box27719_0_gram2_run0 := by decide +kernel

private theorem box27719_0_gram2_run : box27719_0_gram1_left.bind (run row27719Orientation.signs 1 0xa186) = box27719_0_gram2_run0 :=
  box27719_0_gram2_run0_eq

private def box27719_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram2_run0 0 0 1 6 (64902393225976) false).map Grid.toRows)
private def box27719_0_gram2_left : Option (Grid 12) := box27719_0_gram2_leftRows.map Grid.ofRows
private theorem box27719_0_gram2_left_eq : splitChild? row27719Orientation.signs box27719_0_gram2_run0 0 0 1 6 (64902393225976) false = box27719_0_gram2_left := by decide +kernel

private def box27719_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram2_run0 0 0 1 6 (64902393225976) true).map Grid.toRows)
private def box27719_0_gram2_right : Option (Grid 12) := box27719_0_gram2_rightRows.map Grid.ofRows
private theorem box27719_0_gram2_right_eq : splitChild? row27719Orientation.signs box27719_0_gram2_run0 0 0 1 6 (64902393225976) true = box27719_0_gram2_right := by decide +kernel

private def box27719_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram2_left.bind (run row27719Orientation.signs 19 0x63b9b3a8b3a5ba65a65396a06310a386a086a9b5ba65a0836083a65386b1ba61a06180616310))).map Grid.toRows)
private def box27719_0_gram3_run0 : Option (Grid 12) := box27719_0_gram3_run0Rows.map Grid.ofRows
private theorem box27719_0_gram3_run0_eq : (box27719_0_gram2_left.bind (run row27719Orientation.signs 19 0x63b9b3a8b3a5ba65a65396a06310a386a086a9b5ba65a0836083a65386b1ba61a06180616310)) = box27719_0_gram3_run0 := by decide +kernel

private theorem box27719_0_gram3_run : box27719_0_gram2_left.bind (run row27719Orientation.signs 19 0x63b9b3a8b3a5ba65a65396a06310a386a086a9b5ba65a0836083a65386b1ba61a06180616310) = box27719_0_gram3_run0 :=
  box27719_0_gram3_run0_eq

def box27719_0_gram3 : Tree 12 := .close 19 0x63b9b3a8b3a5ba65a65396a06310a386a086a9b5ba65a0836083a65386b1ba61a06180616310
private theorem box27719_0_gram3_checked : box27719_0_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram3_run (by decide +kernel)

private def box27719_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram2_right.bind (run row27719Orientation.signs 23 0x863063b9b3a8b3a5ba656083a653ba61631063b9b386a386a1656083a65386b196506310b1656083806150616310))).map Grid.toRows)
private def box27719_0_gram4_run0 : Option (Grid 12) := box27719_0_gram4_run0Rows.map Grid.ofRows
private theorem box27719_0_gram4_run0_eq : (box27719_0_gram2_right.bind (run row27719Orientation.signs 23 0x863063b9b3a8b3a5ba656083a653ba61631063b9b386a386a1656083a65386b196506310b1656083806150616310)) = box27719_0_gram4_run0 := by decide +kernel

private theorem box27719_0_gram4_run : box27719_0_gram2_right.bind (run row27719Orientation.signs 23 0x863063b9b3a8b3a5ba656083a653ba61631063b9b386a386a1656083a65386b196506310b1656083806150616310) = box27719_0_gram4_run0 :=
  box27719_0_gram4_run0_eq

def box27719_0_gram4 : Tree 12 := .close 23 0x863063b9b3a8b3a5ba656083a653ba61631063b9b386a386a1656083a65386b196506310b1656083806150616310
private theorem box27719_0_gram4_checked : box27719_0_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram4_run (by decide +kernel)

def box27719_0_gram2 : Tree 12 := .split 1 0xa186 1 6 (64902393225976) box27719_0_gram3 box27719_0_gram4
private theorem box27719_0_gram2_checked : box27719_0_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram2_run box27719_0_gram2_left_eq box27719_0_gram2_right_eq box27719_0_gram3_checked box27719_0_gram4_checked

private def box27719_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram1_right.bind (run row27719Orientation.signs 32 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261b321b49021306320321084b9a386b165b0836451b321b4905490216061206410b2103210b165b065608363818061506160212130632061203210213032102160))).map Grid.toRows)
private def box27719_0_gram5_run0 : Option (Grid 12) := box27719_0_gram5_run0Rows.map Grid.ofRows
private theorem box27719_0_gram5_run0_eq : (box27719_0_gram1_right.bind (run row27719Orientation.signs 32 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261b321b49021306320321084b9a386b165b0836451b321b4905490216061206410b2103210b165b065608363818061506160212130632061203210213032102160)) = box27719_0_gram5_run0 := by decide +kernel

private def box27719_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram5_run0.bind (run row27719Orientation.signs 13 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261))).map Grid.toRows)
private def box27719_0_gram5_run32 : Option (Grid 12) := box27719_0_gram5_run32Rows.map Grid.ofRows
private theorem box27719_0_gram5_run32_eq : (box27719_0_gram5_run0.bind (run row27719Orientation.signs 13 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261)) = box27719_0_gram5_run32 := by decide +kernel

private theorem box27719_0_gram5_run : box27719_0_gram1_right.bind (run row27719Orientation.signs 45 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261b321b49021306320321084b9a386b165b0836451b321b4905490216061206410b2103210b165b065608363818061506160212130632061203210213032102160) = box27719_0_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 13 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261b321b49021306320321084b9a386b165b0836451b321b4905490216061206410b2103210b165b065608363818061506160212130632061203210213032102160 box27719_0_gram5_run0_eq (box27719_0_gram5_run32_eq)

def box27719_0_gram5 : Tree 12 := .close 45 0xb421b490b2402130321042a7a486b083a26384b164b142b1b261b321b49021306320321084b9a386b165b0836451b321b4905490216061206410b2103210b165b065608363818061506160212130632061203210213032102160
private theorem box27719_0_gram5_checked : box27719_0_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram5_run (by decide +kernel)

def box27719_0_gram1 : Tree 12 := .split 0 0x0 1 6 (111320701832466) box27719_0_gram2 box27719_0_gram5
private theorem box27719_0_gram1_checked : box27719_0_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram1_run box27719_0_gram1_left_eq box27719_0_gram1_right_eq box27719_0_gram2_checked box27719_0_gram5_checked

private theorem box27719_0_gram6_run : box27719_0_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_0_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_0_gram0_right

private def box27719_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram0_right 0 0 1 6 (111320701832466) false).map Grid.toRows)
private def box27719_0_gram6_left : Option (Grid 12) := box27719_0_gram6_leftRows.map Grid.ofRows
private theorem box27719_0_gram6_left_eq : splitChild? row27719Orientation.signs box27719_0_gram0_right 0 0 1 6 (111320701832466) false = box27719_0_gram6_left := by decide +kernel

private def box27719_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram0_right 0 0 1 6 (111320701832466) true).map Grid.toRows)
private def box27719_0_gram6_right : Option (Grid 12) := box27719_0_gram6_rightRows.map Grid.ofRows
private theorem box27719_0_gram6_right_eq : splitChild? row27719Orientation.signs box27719_0_gram0_right 0 0 1 6 (111320701832466) true = box27719_0_gram6_right := by decide +kernel

private def box27719_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram6_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_0_gram7_run0 : Option (Grid 12) := box27719_0_gram7_run0Rows.map Grid.ofRows
private theorem box27719_0_gram7_run0_eq : (box27719_0_gram6_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_0_gram7_run0 := by decide +kernel

private theorem box27719_0_gram7_run : box27719_0_gram6_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_0_gram7_run0 :=
  box27719_0_gram7_run0_eq

private def box27719_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram7_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27719_0_gram7_left : Option (Grid 12) := box27719_0_gram7_leftRows.map Grid.ofRows
private theorem box27719_0_gram7_left_eq : splitChild? row27719Orientation.signs box27719_0_gram7_run0 0 0 0 6 (156520458802562) false = box27719_0_gram7_left := by decide +kernel

private def box27719_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram7_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27719_0_gram7_right : Option (Grid 12) := box27719_0_gram7_rightRows.map Grid.ofRows
private theorem box27719_0_gram7_right_eq : splitChild? row27719Orientation.signs box27719_0_gram7_run0 0 0 0 6 (156520458802562) true = box27719_0_gram7_right := by decide +kernel

private def box27719_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram7_left.bind (run row27719Orientation.signs 3 0x8230b0658061))).map Grid.toRows)
private def box27719_0_gram8_run0 : Option (Grid 12) := box27719_0_gram8_run0Rows.map Grid.ofRows
private theorem box27719_0_gram8_run0_eq : (box27719_0_gram7_left.bind (run row27719Orientation.signs 3 0x8230b0658061)) = box27719_0_gram8_run0 := by decide +kernel

private theorem box27719_0_gram8_run : box27719_0_gram7_left.bind (run row27719Orientation.signs 3 0x8230b0658061) = box27719_0_gram8_run0 :=
  box27719_0_gram8_run0_eq

private def box27719_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram8_run0 0 0 1 6 (64902393225976) false).map Grid.toRows)
private def box27719_0_gram8_left : Option (Grid 12) := box27719_0_gram8_leftRows.map Grid.ofRows
private theorem box27719_0_gram8_left_eq : splitChild? row27719Orientation.signs box27719_0_gram8_run0 0 0 1 6 (64902393225976) false = box27719_0_gram8_left := by decide +kernel

private def box27719_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram8_run0 0 0 1 6 (64902393225976) true).map Grid.toRows)
private def box27719_0_gram8_right : Option (Grid 12) := box27719_0_gram8_rightRows.map Grid.ofRows
private theorem box27719_0_gram8_right_eq : splitChild? row27719Orientation.signs box27719_0_gram8_run0 0 0 1 6 (64902393225976) true = box27719_0_gram8_right := by decide +kernel

private def box27719_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram8_left.bind (run row27719Orientation.signs 24 0xa983a38663b996a0a983a386a451a051b32154903210b3a852b6ba65a165a083a65386b1ba61b2618061506121606310))).map Grid.toRows)
private def box27719_0_gram9_run0 : Option (Grid 12) := box27719_0_gram9_run0Rows.map Grid.ofRows
private theorem box27719_0_gram9_run0_eq : (box27719_0_gram8_left.bind (run row27719Orientation.signs 24 0xa983a38663b996a0a983a386a451a051b32154903210b3a852b6ba65a165a083a65386b1ba61b2618061506121606310)) = box27719_0_gram9_run0 := by decide +kernel

private theorem box27719_0_gram9_run : box27719_0_gram8_left.bind (run row27719Orientation.signs 24 0xa983a38663b996a0a983a386a451a051b32154903210b3a852b6ba65a165a083a65386b1ba61b2618061506121606310) = box27719_0_gram9_run0 :=
  box27719_0_gram9_run0_eq

private def box27719_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram9_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27719_0_gram9_left : Option (Grid 12) := box27719_0_gram9_leftRows.map Grid.ofRows
private theorem box27719_0_gram9_left_eq : splitChild? row27719Orientation.signs box27719_0_gram9_run0 0 0 0 6 (132702028681120) false = box27719_0_gram9_left := by decide +kernel

private def box27719_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram9_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27719_0_gram9_right : Option (Grid 12) := box27719_0_gram9_rightRows.map Grid.ofRows
private theorem box27719_0_gram9_right_eq : splitChild? row27719Orientation.signs box27719_0_gram9_run0 0 0 0 6 (132702028681120) true = box27719_0_gram9_right := by decide +kernel

private def box27719_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310))).map Grid.toRows)
private def box27719_0_gram10_run0 : Option (Grid 12) := box27719_0_gram10_run0Rows.map Grid.ofRows
private theorem box27719_0_gram10_run0_eq : (box27719_0_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310)) = box27719_0_gram10_run0 := by decide +kernel

private theorem box27719_0_gram10_run : box27719_0_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310) = box27719_0_gram10_run0 :=
  box27719_0_gram10_run0_eq

def box27719_0_gram10 : Tree 12 := .close 8 0x613063b9b3a8b3a5ba65a65396a06310
private theorem box27719_0_gram10_checked : box27719_0_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram10_run (by decide +kernel)

private def box27719_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram9_right.bind (run row27719Orientation.signs 28 0xa094a95340b2a472a3b842a7a2b5a274a472a051b321a9b0a4b042b0b490321042a752b6a2b5ba65a653b062b2615261b061506121606310))).map Grid.toRows)
private def box27719_0_gram11_run0 : Option (Grid 12) := box27719_0_gram11_run0Rows.map Grid.ofRows
private theorem box27719_0_gram11_run0_eq : (box27719_0_gram9_right.bind (run row27719Orientation.signs 28 0xa094a95340b2a472a3b842a7a2b5a274a472a051b321a9b0a4b042b0b490321042a752b6a2b5ba65a653b062b2615261b061506121606310)) = box27719_0_gram11_run0 := by decide +kernel

private theorem box27719_0_gram11_run : box27719_0_gram9_right.bind (run row27719Orientation.signs 28 0xa094a95340b2a472a3b842a7a2b5a274a472a051b321a9b0a4b042b0b490321042a752b6a2b5ba65a653b062b2615261b061506121606310) = box27719_0_gram11_run0 :=
  box27719_0_gram11_run0_eq

def box27719_0_gram11 : Tree 12 := .close 28 0xa094a95340b2a472a3b842a7a2b5a274a472a051b321a9b0a4b042b0b490321042a752b6a2b5ba65a653b062b2615261b061506121606310
private theorem box27719_0_gram11_checked : box27719_0_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram11_run (by decide +kernel)

def box27719_0_gram9 : Tree 12 := .split 24 0xa983a38663b996a0a983a386a451a051b32154903210b3a852b6ba65a165a083a65386b1ba61b2618061506121606310 0 6 (132702028681120) box27719_0_gram10 box27719_0_gram11
private theorem box27719_0_gram9_checked : box27719_0_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram9_run box27719_0_gram9_left_eq box27719_0_gram9_right_eq box27719_0_gram10_checked box27719_0_gram11_checked

private def box27719_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram8_right.bind (run row27719Orientation.signs 25 0x648142a796a3a983a25384b1a45184b952b6a386a18686b164b16481b2616451b49054908410b165b0618061506121606310))).map Grid.toRows)
private def box27719_0_gram12_run0 : Option (Grid 12) := box27719_0_gram12_run0Rows.map Grid.ofRows
private theorem box27719_0_gram12_run0_eq : (box27719_0_gram8_right.bind (run row27719Orientation.signs 25 0x648142a796a3a983a25384b1a45184b952b6a386a18686b164b16481b2616451b49054908410b165b0618061506121606310)) = box27719_0_gram12_run0 := by decide +kernel

private theorem box27719_0_gram12_run : box27719_0_gram8_right.bind (run row27719Orientation.signs 25 0x648142a796a3a983a25384b1a45184b952b6a386a18686b164b16481b2616451b49054908410b165b0618061506121606310) = box27719_0_gram12_run0 :=
  box27719_0_gram12_run0_eq

private def box27719_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram12_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27719_0_gram12_left : Option (Grid 12) := box27719_0_gram12_leftRows.map Grid.ofRows
private theorem box27719_0_gram12_left_eq : splitChild? row27719Orientation.signs box27719_0_gram12_run0 0 0 0 6 (132702028681120) false = box27719_0_gram12_left := by decide +kernel

private def box27719_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram12_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27719_0_gram12_right : Option (Grid 12) := box27719_0_gram12_rightRows.map Grid.ofRows
private theorem box27719_0_gram12_right_eq : splitChild? row27719Orientation.signs box27719_0_gram12_run0 0 0 0 6 (132702028681120) true = box27719_0_gram12_right := by decide +kernel

private def box27719_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram12_left.bind (run row27719Orientation.signs 15 0x63b1b361613063b9b3a8ba65b365ba6163b9b365a165a653965396406310))).map Grid.toRows)
private def box27719_0_gram13_run0 : Option (Grid 12) := box27719_0_gram13_run0Rows.map Grid.ofRows
private theorem box27719_0_gram13_run0_eq : (box27719_0_gram12_left.bind (run row27719Orientation.signs 15 0x63b1b361613063b9b3a8ba65b365ba6163b9b365a165a653965396406310)) = box27719_0_gram13_run0 := by decide +kernel

private theorem box27719_0_gram13_run : box27719_0_gram12_left.bind (run row27719Orientation.signs 15 0x63b1b361613063b9b3a8ba65b365ba6163b9b365a165a653965396406310) = box27719_0_gram13_run0 :=
  box27719_0_gram13_run0_eq

def box27719_0_gram13 : Tree 12 := .close 15 0x63b1b361613063b9b3a8ba65b365ba6163b9b365a165a653965396406310
private theorem box27719_0_gram13_checked : box27719_0_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram13_run (by decide +kernel)

private def box27719_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram12_right.bind (run row27719Orientation.signs 26 0x321032a821b4a274a47242a7a486a274a25384b164b142b1a451b4905490321052b6a386a186a65382b1b261b061506121606310))).map Grid.toRows)
private def box27719_0_gram14_run0 : Option (Grid 12) := box27719_0_gram14_run0Rows.map Grid.ofRows
private theorem box27719_0_gram14_run0_eq : (box27719_0_gram12_right.bind (run row27719Orientation.signs 26 0x321032a821b4a274a47242a7a486a274a25384b164b142b1a451b4905490321052b6a386a186a65382b1b261b061506121606310)) = box27719_0_gram14_run0 := by decide +kernel

private theorem box27719_0_gram14_run : box27719_0_gram12_right.bind (run row27719Orientation.signs 26 0x321032a821b4a274a47242a7a486a274a25384b164b142b1a451b4905490321052b6a386a186a65382b1b261b061506121606310) = box27719_0_gram14_run0 :=
  box27719_0_gram14_run0_eq

def box27719_0_gram14 : Tree 12 := .close 26 0x321032a821b4a274a47242a7a486a274a25384b164b142b1a451b4905490321052b6a386a186a65382b1b261b061506121606310
private theorem box27719_0_gram14_checked : box27719_0_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram14_run (by decide +kernel)

def box27719_0_gram12 : Tree 12 := .split 25 0x648142a796a3a983a25384b1a45184b952b6a386a18686b164b16481b2616451b49054908410b165b0618061506121606310 0 6 (132702028681120) box27719_0_gram13 box27719_0_gram14
private theorem box27719_0_gram12_checked : box27719_0_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram12_run box27719_0_gram12_left_eq box27719_0_gram12_right_eq box27719_0_gram13_checked box27719_0_gram14_checked

def box27719_0_gram8 : Tree 12 := .split 3 0x8230b0658061 1 6 (64902393225976) box27719_0_gram9 box27719_0_gram12
private theorem box27719_0_gram8_checked : box27719_0_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram8_run box27719_0_gram8_left_eq box27719_0_gram8_right_eq box27719_0_gram9_checked box27719_0_gram12_checked

private def box27719_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram7_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_0_gram15_run0 : Option (Grid 12) := box27719_0_gram15_run0Rows.map Grid.ofRows
private theorem box27719_0_gram15_run0_eq : (box27719_0_gram7_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_0_gram15_run0 := by decide +kernel

private theorem box27719_0_gram15_run : box27719_0_gram7_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_0_gram15_run0 :=
  box27719_0_gram15_run0_eq

private def box27719_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram15_run0 0 0 1 6 (66537904871910) false).map Grid.toRows)
private def box27719_0_gram15_left : Option (Grid 12) := box27719_0_gram15_leftRows.map Grid.ofRows
private theorem box27719_0_gram15_left_eq : splitChild? row27719Orientation.signs box27719_0_gram15_run0 0 0 1 6 (66537904871910) false = box27719_0_gram15_left := by decide +kernel

private def box27719_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram15_run0 0 0 1 6 (66537904871910) true).map Grid.toRows)
private def box27719_0_gram15_right : Option (Grid 12) := box27719_0_gram15_rightRows.map Grid.ofRows
private theorem box27719_0_gram15_right_eq : splitChild? row27719Orientation.signs box27719_0_gram15_run0 0 0 1 6 (66537904871910) true = box27719_0_gram15_right := by decide +kernel

private def box27719_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram15_left.bind (run row27719Orientation.signs 29 0xa386b065602121b0631052b6b065b261602121b0b065b261602121b0b065b261a451a051602121b0549082b6a165b06586b1b261b06150612160))).map Grid.toRows)
private def box27719_0_gram16_run0 : Option (Grid 12) := box27719_0_gram16_run0Rows.map Grid.ofRows
private theorem box27719_0_gram16_run0_eq : (box27719_0_gram15_left.bind (run row27719Orientation.signs 29 0xa386b065602121b0631052b6b065b261602121b0b065b261602121b0b065b261a451a051602121b0549082b6a165b06586b1b261b06150612160)) = box27719_0_gram16_run0 := by decide +kernel

private theorem box27719_0_gram16_run : box27719_0_gram15_left.bind (run row27719Orientation.signs 29 0xa386b065602121b0631052b6b065b261602121b0b065b261602121b0b065b261a451a051602121b0549082b6a165b06586b1b261b06150612160) = box27719_0_gram16_run0 :=
  box27719_0_gram16_run0_eq

private def box27719_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram16_run0 0 0 1 6 (44146506391632) false).map Grid.toRows)
private def box27719_0_gram16_left : Option (Grid 12) := box27719_0_gram16_leftRows.map Grid.ofRows
private theorem box27719_0_gram16_left_eq : splitChild? row27719Orientation.signs box27719_0_gram16_run0 0 0 1 6 (44146506391632) false = box27719_0_gram16_left := by decide +kernel

private def box27719_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram16_run0 0 0 1 6 (44146506391632) true).map Grid.toRows)
private def box27719_0_gram16_right : Option (Grid 12) := box27719_0_gram16_rightRows.map Grid.ofRows
private theorem box27719_0_gram16_right_eq : splitChild? row27719Orientation.signs box27719_0_gram16_run0 0 0 1 6 (44146506391632) true = box27719_0_gram16_right := by decide +kernel

private def box27719_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram16_left.bind (run row27719Orientation.signs 25 0xa094a953a47242b1b261a261a051a9b0a4b021b0b49042a7a386a186a2b5a165b065a065a98386b1ba61b261506163516021))).map Grid.toRows)
private def box27719_0_gram17_run0 : Option (Grid 12) := box27719_0_gram17_run0Rows.map Grid.ofRows
private theorem box27719_0_gram17_run0_eq : (box27719_0_gram16_left.bind (run row27719Orientation.signs 25 0xa094a953a47242b1b261a261a051a9b0a4b021b0b49042a7a386a186a2b5a165b065a065a98386b1ba61b261506163516021)) = box27719_0_gram17_run0 := by decide +kernel

private theorem box27719_0_gram17_run : box27719_0_gram16_left.bind (run row27719Orientation.signs 25 0xa094a953a47242b1b261a261a051a9b0a4b021b0b49042a7a386a186a2b5a165b065a065a98386b1ba61b261506163516021) = box27719_0_gram17_run0 :=
  box27719_0_gram17_run0_eq

def box27719_0_gram17 : Tree 12 := .close 25 0xa094a953a47242b1b261a261a051a9b0a4b021b0b49042a7a386a186a2b5a165b065a065a98386b1ba61b261506163516021
private theorem box27719_0_gram17_checked : box27719_0_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram17_run (by decide +kernel)

private def box27719_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram16_right.bind (run row27719Orientation.signs 32 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b021b0b490321042a7a386a186a28386b182b1b26152613261b061a451602121b0549063103210a386a186b165b06586b1b261b06150616321602121b063103210))).map Grid.toRows)
private def box27719_0_gram18_run0 : Option (Grid 12) := box27719_0_gram18_run0Rows.map Grid.ofRows
private theorem box27719_0_gram18_run0_eq : (box27719_0_gram16_right.bind (run row27719Orientation.signs 32 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b021b0b490321042a7a386a186a28386b182b1b26152613261b061a451602121b0549063103210a386a186b165b06586b1b261b06150616321602121b063103210)) = box27719_0_gram18_run0 := by decide +kernel

private def box27719_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram18_run0.bind (run row27719Orientation.signs 18 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b0))).map Grid.toRows)
private def box27719_0_gram18_run32 : Option (Grid 12) := box27719_0_gram18_run32Rows.map Grid.ofRows
private theorem box27719_0_gram18_run32_eq : (box27719_0_gram18_run0.bind (run row27719Orientation.signs 18 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b0)) = box27719_0_gram18_run32 := by decide +kernel

private theorem box27719_0_gram18_run : box27719_0_gram16_right.bind (run row27719Orientation.signs 50 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b021b0b490321042a7a386a186a28386b182b1b26152613261b061a451602121b0549063103210a386a186b165b06586b1b261b06150616321602121b063103210) = box27719_0_gram18_run32 :=
  run_from_eq row27719Orientation.signs 32 18 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b021b0b490321042a7a386a186a28386b182b1b26152613261b061a451602121b0549063103210a386a186b165b06586b1b261b06150616321602121b063103210 box27719_0_gram18_run0_eq (box27719_0_gram18_run32_eq)

def box27719_0_gram18 : Tree 12 := .close 50 0x432143a02130321043b932a842a7a274a283a47282b142b1b261a451a251b421b32142b021b0b490321042a7a386a186a28386b182b1b26152613261b061a451602121b0549063103210a386a186b165b06586b1b261b06150616321602121b063103210
private theorem box27719_0_gram18_checked : box27719_0_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram18_run (by decide +kernel)

def box27719_0_gram16 : Tree 12 := .split 29 0xa386b065602121b0631052b6b065b261602121b0b065b261602121b0b065b261a451a051602121b0549082b6a165b06586b1b261b06150612160 1 6 (44146506391632) box27719_0_gram17 box27719_0_gram18
private theorem box27719_0_gram16_checked : box27719_0_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram16_run box27719_0_gram16_left_eq box27719_0_gram16_right_eq box27719_0_gram17_checked box27719_0_gram18_checked

private def box27719_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram15_right.bind (run row27719Orientation.signs 8 0x86b154b182b6b165b065b26150612160))).map Grid.toRows)
private def box27719_0_gram19_run0 : Option (Grid 12) := box27719_0_gram19_run0Rows.map Grid.ofRows
private theorem box27719_0_gram19_run0_eq : (box27719_0_gram15_right.bind (run row27719Orientation.signs 8 0x86b154b182b6b165b065b26150612160)) = box27719_0_gram19_run0 := by decide +kernel

private theorem box27719_0_gram19_run : box27719_0_gram15_right.bind (run row27719Orientation.signs 8 0x86b154b182b6b165b065b26150612160) = box27719_0_gram19_run0 :=
  box27719_0_gram19_run0_eq

private def box27719_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram19_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27719_0_gram19_left : Option (Grid 12) := box27719_0_gram19_leftRows.map Grid.ofRows
private theorem box27719_0_gram19_left_eq : splitChild? row27719Orientation.signs box27719_0_gram19_run0 0 0 0 6 (180338888924004) false = box27719_0_gram19_left := by decide +kernel

private def box27719_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram19_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27719_0_gram19_right : Option (Grid 12) := box27719_0_gram19_rightRows.map Grid.ofRows
private theorem box27719_0_gram19_right_eq : splitChild? row27719Orientation.signs box27719_0_gram19_run0 0 0 0 6 (180338888924004) true = box27719_0_gram19_right := by decide +kernel

private def box27719_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram19_left.bind (run row27719Orientation.signs 23 0x321032a621b4a274a47242a7a48684b184b9a25364b142b16451b4905490321052b6a386b261b061506121606310))).map Grid.toRows)
private def box27719_0_gram20_run0 : Option (Grid 12) := box27719_0_gram20_run0Rows.map Grid.ofRows
private theorem box27719_0_gram20_run0_eq : (box27719_0_gram19_left.bind (run row27719Orientation.signs 23 0x321032a621b4a274a47242a7a48684b184b9a25364b142b16451b4905490321052b6a386b261b061506121606310)) = box27719_0_gram20_run0 := by decide +kernel

private theorem box27719_0_gram20_run : box27719_0_gram19_left.bind (run row27719Orientation.signs 23 0x321032a621b4a274a47242a7a48684b184b9a25364b142b16451b4905490321052b6a386b261b061506121606310) = box27719_0_gram20_run0 :=
  box27719_0_gram20_run0_eq

def box27719_0_gram20 : Tree 12 := .close 23 0x321032a621b4a274a47242a7a48684b184b9a25364b142b16451b4905490321052b6a386b261b061506121606310
private theorem box27719_0_gram20_checked : box27719_0_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram20_run (by decide +kernel)

private theorem box27719_0_gram21_run : box27719_0_gram19_right.bind (run row27719Orientation.signs 0 0x0) = box27719_0_gram19_right :=
  run_from_zero row27719Orientation.signs 0 box27719_0_gram19_right

private def box27719_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram19_right 0 0 1 6 (88929303352188) false).map Grid.toRows)
private def box27719_0_gram21_left : Option (Grid 12) := box27719_0_gram21_leftRows.map Grid.ofRows
private theorem box27719_0_gram21_left_eq : splitChild? row27719Orientation.signs box27719_0_gram19_right 0 0 1 6 (88929303352188) false = box27719_0_gram21_left := by decide +kernel

private def box27719_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram19_right 0 0 1 6 (88929303352188) true).map Grid.toRows)
private def box27719_0_gram21_right : Option (Grid 12) := box27719_0_gram21_rightRows.map Grid.ofRows
private theorem box27719_0_gram21_right_eq : splitChild? row27719Orientation.signs box27719_0_gram19_right 0 0 1 6 (88929303352188) true = box27719_0_gram21_right := by decide +kernel

private def box27719_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram21_left.bind (run row27719Orientation.signs 20 0x42a7a28382b142b1b261a45121b0b49054903210a386a186b165816386b1b261b061506121606310))).map Grid.toRows)
private def box27719_0_gram22_run0 : Option (Grid 12) := box27719_0_gram22_run0Rows.map Grid.ofRows
private theorem box27719_0_gram22_run0_eq : (box27719_0_gram21_left.bind (run row27719Orientation.signs 20 0x42a7a28382b142b1b261a45121b0b49054903210a386a186b165816386b1b261b061506121606310)) = box27719_0_gram22_run0 := by decide +kernel

private theorem box27719_0_gram22_run : box27719_0_gram21_left.bind (run row27719Orientation.signs 20 0x42a7a28382b142b1b261a45121b0b49054903210a386a186b165816386b1b261b061506121606310) = box27719_0_gram22_run0 :=
  box27719_0_gram22_run0_eq

def box27719_0_gram22 : Tree 12 := .close 20 0x42a7a28382b142b1b261a45121b0b49054903210a386a186b165816386b1b261b061506121606310
private theorem box27719_0_gram22_checked : box27719_0_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram22_run (by decide +kernel)

private def box27719_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram21_right.bind (run row27719Orientation.signs 16 0x42a7a463a25364b142b1b490321043b9a386b365b1655261b061645121606310))).map Grid.toRows)
private def box27719_0_gram23_run0 : Option (Grid 12) := box27719_0_gram23_run0Rows.map Grid.ofRows
private theorem box27719_0_gram23_run0_eq : (box27719_0_gram21_right.bind (run row27719Orientation.signs 16 0x42a7a463a25364b142b1b490321043b9a386b365b1655261b061645121606310)) = box27719_0_gram23_run0 := by decide +kernel

private theorem box27719_0_gram23_run : box27719_0_gram21_right.bind (run row27719Orientation.signs 16 0x42a7a463a25364b142b1b490321043b9a386b365b1655261b061645121606310) = box27719_0_gram23_run0 :=
  box27719_0_gram23_run0_eq

def box27719_0_gram23 : Tree 12 := .close 16 0x42a7a463a25364b142b1b490321043b9a386b365b1655261b061645121606310
private theorem box27719_0_gram23_checked : box27719_0_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram23_run (by decide +kernel)

def box27719_0_gram21 : Tree 12 := .split 0 0x0 1 6 (88929303352188) box27719_0_gram22 box27719_0_gram23
private theorem box27719_0_gram21_checked : box27719_0_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram21_run box27719_0_gram21_left_eq box27719_0_gram21_right_eq box27719_0_gram22_checked box27719_0_gram23_checked

def box27719_0_gram19 : Tree 12 := .split 8 0x86b154b182b6b165b065b26150612160 0 6 (180338888924004) box27719_0_gram20 box27719_0_gram21
private theorem box27719_0_gram19_checked : box27719_0_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram19_run box27719_0_gram19_left_eq box27719_0_gram19_right_eq box27719_0_gram20_checked box27719_0_gram21_checked

def box27719_0_gram15 : Tree 12 := .split 1 0x6120 1 6 (66537904871910) box27719_0_gram16 box27719_0_gram19
private theorem box27719_0_gram15_checked : box27719_0_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram15_run box27719_0_gram15_left_eq box27719_0_gram15_right_eq box27719_0_gram16_checked box27719_0_gram19_checked

def box27719_0_gram7 : Tree 12 := .split 1 0x5061 0 6 (156520458802562) box27719_0_gram8 box27719_0_gram15
private theorem box27719_0_gram7_checked : box27719_0_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram7_run box27719_0_gram7_left_eq box27719_0_gram7_right_eq box27719_0_gram8_checked box27719_0_gram15_checked

private theorem box27719_0_gram24_run : box27719_0_gram6_right.bind (run row27719Orientation.signs 0 0x0) = box27719_0_gram6_right :=
  run_from_zero row27719Orientation.signs 0 box27719_0_gram6_right

private def box27719_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram6_right 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27719_0_gram24_left : Option (Grid 12) := box27719_0_gram24_leftRows.map Grid.ofRows
private theorem box27719_0_gram24_left_eq : splitChild? row27719Orientation.signs box27719_0_gram6_right 0 0 0 6 (156520458802562) false = box27719_0_gram24_left := by decide +kernel

private def box27719_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram6_right 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27719_0_gram24_right : Option (Grid 12) := box27719_0_gram24_rightRows.map Grid.ofRows
private theorem box27719_0_gram24_right_eq : splitChild? row27719Orientation.signs box27719_0_gram6_right 0 0 0 6 (156520458802562) true = box27719_0_gram24_right := by decide +kernel

private def box27719_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram24_left.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_0_gram25_run0 : Option (Grid 12) := box27719_0_gram25_run0Rows.map Grid.ofRows
private theorem box27719_0_gram25_run0_eq : (box27719_0_gram24_left.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_0_gram25_run0 := by decide +kernel

private theorem box27719_0_gram25_run : box27719_0_gram24_left.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_0_gram25_run0 :=
  box27719_0_gram25_run0_eq

private def box27719_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram25_run0 0 0 1 6 (157739010438956) false).map Grid.toRows)
private def box27719_0_gram25_left : Option (Grid 12) := box27719_0_gram25_leftRows.map Grid.ofRows
private theorem box27719_0_gram25_left_eq : splitChild? row27719Orientation.signs box27719_0_gram25_run0 0 0 1 6 (157739010438956) false = box27719_0_gram25_left := by decide +kernel

private def box27719_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram25_run0 0 0 1 6 (157739010438956) true).map Grid.toRows)
private def box27719_0_gram25_right : Option (Grid 12) := box27719_0_gram25_rightRows.map Grid.ofRows
private theorem box27719_0_gram25_right_eq : splitChild? row27719Orientation.signs box27719_0_gram25_run0 0 0 1 6 (157739010438956) true = box27719_0_gram25_right := by decide +kernel

private def box27719_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram25_left.bind (run row27719Orientation.signs 11 0x84b164b1b49084b9b0616451b4905490b165b0615061))).map Grid.toRows)
private def box27719_0_gram26_run0 : Option (Grid 12) := box27719_0_gram26_run0Rows.map Grid.ofRows
private theorem box27719_0_gram26_run0_eq : (box27719_0_gram25_left.bind (run row27719Orientation.signs 11 0x84b164b1b49084b9b0616451b4905490b165b0615061)) = box27719_0_gram26_run0 := by decide +kernel

private theorem box27719_0_gram26_run : box27719_0_gram25_left.bind (run row27719Orientation.signs 11 0x84b164b1b49084b9b0616451b4905490b165b0615061) = box27719_0_gram26_run0 :=
  box27719_0_gram26_run0_eq

private def box27719_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram26_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27719_0_gram26_left : Option (Grid 12) := box27719_0_gram26_leftRows.map Grid.ofRows
private theorem box27719_0_gram26_left_eq : splitChild? row27719Orientation.signs box27719_0_gram26_run0 0 0 0 6 (132702028681120) false = box27719_0_gram26_left := by decide +kernel

private def box27719_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram26_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27719_0_gram26_right : Option (Grid 12) := box27719_0_gram26_rightRows.map Grid.ofRows
private theorem box27719_0_gram26_right_eq : splitChild? row27719Orientation.signs box27719_0_gram26_run0 0 0 0 6 (132702028681120) true = box27719_0_gram26_right := by decide +kernel

private def box27719_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram26_left.bind (run row27719Orientation.signs 11 0x642042a7a486a26384b1b4903210a386b06121606310))).map Grid.toRows)
private def box27719_0_gram27_run0 : Option (Grid 12) := box27719_0_gram27_run0Rows.map Grid.ofRows
private theorem box27719_0_gram27_run0_eq : (box27719_0_gram26_left.bind (run row27719Orientation.signs 11 0x642042a7a486a26384b1b4903210a386b06121606310)) = box27719_0_gram27_run0 := by decide +kernel

private theorem box27719_0_gram27_run : box27719_0_gram26_left.bind (run row27719Orientation.signs 11 0x642042a7a486a26384b1b4903210a386b06121606310) = box27719_0_gram27_run0 :=
  box27719_0_gram27_run0_eq

def box27719_0_gram27 : Tree 12 := .close 11 0x642042a7a486a26384b1b4903210a386b06121606310
private theorem box27719_0_gram27_checked : box27719_0_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram27_run (by decide +kernel)

private def box27719_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram26_right.bind (run row27719Orientation.signs 8 0x642042a7a486a2633250a38652606310))).map Grid.toRows)
private def box27719_0_gram28_run0 : Option (Grid 12) := box27719_0_gram28_run0Rows.map Grid.ofRows
private theorem box27719_0_gram28_run0_eq : (box27719_0_gram26_right.bind (run row27719Orientation.signs 8 0x642042a7a486a2633250a38652606310)) = box27719_0_gram28_run0 := by decide +kernel

private theorem box27719_0_gram28_run : box27719_0_gram26_right.bind (run row27719Orientation.signs 8 0x642042a7a486a2633250a38652606310) = box27719_0_gram28_run0 :=
  box27719_0_gram28_run0_eq

def box27719_0_gram28 : Tree 12 := .close 8 0x642042a7a486a2633250a38652606310
private theorem box27719_0_gram28_checked : box27719_0_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram28_run (by decide +kernel)

def box27719_0_gram26 : Tree 12 := .split 11 0x84b164b1b49084b9b0616451b4905490b165b0615061 0 6 (132702028681120) box27719_0_gram27 box27719_0_gram28
private theorem box27719_0_gram26_checked : box27719_0_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram26_run box27719_0_gram26_left_eq box27719_0_gram26_right_eq box27719_0_gram27_checked box27719_0_gram28_checked

private def box27719_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram25_right.bind (run row27719Orientation.signs 32 0x432121304310321042a743a6a48621b4406284b184b942a7b265a463a2635263b49032502130642042a7a463a26352636451b04154903210a386b165b065506121606310))).map Grid.toRows)
private def box27719_0_gram29_run0 : Option (Grid 12) := box27719_0_gram29_run0Rows.map Grid.ofRows
private theorem box27719_0_gram29_run0_eq : (box27719_0_gram25_right.bind (run row27719Orientation.signs 32 0x432121304310321042a743a6a48621b4406284b184b942a7b265a463a2635263b49032502130642042a7a463a26352636451b04154903210a386b165b065506121606310)) = box27719_0_gram29_run0 := by decide +kernel

private def box27719_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram29_run0.bind (run row27719Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box27719_0_gram29_run32 : Option (Grid 12) := box27719_0_gram29_run32Rows.map Grid.ofRows
private theorem box27719_0_gram29_run32_eq : (box27719_0_gram29_run0.bind (run row27719Orientation.signs 2 0x43212130)) = box27719_0_gram29_run32 := by decide +kernel

private theorem box27719_0_gram29_run : box27719_0_gram25_right.bind (run row27719Orientation.signs 34 0x432121304310321042a743a6a48621b4406284b184b942a7b265a463a2635263b49032502130642042a7a463a26352636451b04154903210a386b165b065506121606310) = box27719_0_gram29_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x432121304310321042a743a6a48621b4406284b184b942a7b265a463a2635263b49032502130642042a7a463a26352636451b04154903210a386b165b065506121606310 box27719_0_gram29_run0_eq (box27719_0_gram29_run32_eq)

def box27719_0_gram29 : Tree 12 := .close 34 0x432121304310321042a743a6a48621b4406284b184b942a7b265a463a2635263b49032502130642042a7a463a26352636451b04154903210a386b165b065506121606310
private theorem box27719_0_gram29_checked : box27719_0_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram29_run (by decide +kernel)

def box27719_0_gram25 : Tree 12 := .split 2 0xb0655061 1 6 (157739010438956) box27719_0_gram26 box27719_0_gram29
private theorem box27719_0_gram25_checked : box27719_0_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram25_run box27719_0_gram25_left_eq box27719_0_gram25_right_eq box27719_0_gram26_checked box27719_0_gram29_checked

private theorem box27719_0_gram30_run : box27719_0_gram24_right.bind (run row27719Orientation.signs 0 0x0) = box27719_0_gram24_right :=
  run_from_zero row27719Orientation.signs 0 box27719_0_gram24_right

private def box27719_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram24_right 0 0 1 6 (157739010438956) false).map Grid.toRows)
private def box27719_0_gram30_left : Option (Grid 12) := box27719_0_gram30_leftRows.map Grid.ofRows
private theorem box27719_0_gram30_left_eq : splitChild? row27719Orientation.signs box27719_0_gram24_right 0 0 1 6 (157739010438956) false = box27719_0_gram30_left := by decide +kernel

private def box27719_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram24_right 0 0 1 6 (157739010438956) true).map Grid.toRows)
private def box27719_0_gram30_right : Option (Grid 12) := box27719_0_gram30_rightRows.map Grid.ofRows
private theorem box27719_0_gram30_right_eq : splitChild? row27719Orientation.signs box27719_0_gram24_right 0 0 1 6 (157739010438956) true = box27719_0_gram30_right := by decide +kernel

private def box27719_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram30_left.bind (run row27719Orientation.signs 4 0xb265b16552612160))).map Grid.toRows)
private def box27719_0_gram31_run0 : Option (Grid 12) := box27719_0_gram31_run0Rows.map Grid.ofRows
private theorem box27719_0_gram31_run0_eq : (box27719_0_gram30_left.bind (run row27719Orientation.signs 4 0xb265b16552612160)) = box27719_0_gram31_run0 := by decide +kernel

private theorem box27719_0_gram31_run : box27719_0_gram30_left.bind (run row27719Orientation.signs 4 0xb265b16552612160) = box27719_0_gram31_run0 :=
  box27719_0_gram31_run0_eq

private def box27719_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram31_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27719_0_gram31_left : Option (Grid 12) := box27719_0_gram31_leftRows.map Grid.ofRows
private theorem box27719_0_gram31_left_eq : splitChild? row27719Orientation.signs box27719_0_gram31_run0 0 0 0 6 (180338888924004) false = box27719_0_gram31_left := by decide +kernel

private def box27719_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram31_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27719_0_gram31_right : Option (Grid 12) := box27719_0_gram31_rightRows.map Grid.ofRows
private theorem box27719_0_gram31_right_eq : splitChild? row27719Orientation.signs box27719_0_gram31_run0 0 0 0 6 (180338888924004) true = box27719_0_gram31_right := by decide +kernel

private def box27719_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram31_left.bind (run row27719Orientation.signs 22 0x604264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310))).map Grid.toRows)
private def box27719_0_gram32_run0 : Option (Grid 12) := box27719_0_gram32_run0Rows.map Grid.ofRows
private theorem box27719_0_gram32_run0_eq : (box27719_0_gram31_left.bind (run row27719Orientation.signs 22 0x604264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310)) = box27719_0_gram32_run0 := by decide +kernel

private theorem box27719_0_gram32_run : box27719_0_gram31_left.bind (run row27719Orientation.signs 22 0x604264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310) = box27719_0_gram32_run0 :=
  box27719_0_gram32_run0_eq

def box27719_0_gram32 : Tree 12 := .close 22 0x604264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310
private theorem box27719_0_gram32_checked : box27719_0_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram32_run (by decide +kernel)

private def box27719_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram31_right.bind (run row27719Orientation.signs 8 0x321043b9a386b365b065506121606310))).map Grid.toRows)
private def box27719_0_gram33_run0 : Option (Grid 12) := box27719_0_gram33_run0Rows.map Grid.ofRows
private theorem box27719_0_gram33_run0_eq : (box27719_0_gram31_right.bind (run row27719Orientation.signs 8 0x321043b9a386b365b065506121606310)) = box27719_0_gram33_run0 := by decide +kernel

private theorem box27719_0_gram33_run : box27719_0_gram31_right.bind (run row27719Orientation.signs 8 0x321043b9a386b365b065506121606310) = box27719_0_gram33_run0 :=
  box27719_0_gram33_run0_eq

private def box27719_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram33_run0 0 0 1 6 (134529856135711) false).map Grid.toRows)
private def box27719_0_gram33_left : Option (Grid 12) := box27719_0_gram33_leftRows.map Grid.ofRows
private theorem box27719_0_gram33_left_eq : splitChild? row27719Orientation.signs box27719_0_gram33_run0 0 0 1 6 (134529856135711) false = box27719_0_gram33_left := by decide +kernel

private def box27719_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram33_run0 0 0 1 6 (134529856135711) true).map Grid.toRows)
private def box27719_0_gram33_right : Option (Grid 12) := box27719_0_gram33_rightRows.map Grid.ofRows
private theorem box27719_0_gram33_right_eq : splitChild? row27719Orientation.signs box27719_0_gram33_run0 0 0 1 6 (134529856135711) true = box27719_0_gram33_right := by decide +kernel

private def box27719_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram33_left.bind (run row27719Orientation.signs 20 0xa274a463a263a47264b142b1b490321042a7a386b165a463a26386b1b261b0616451643121606310))).map Grid.toRows)
private def box27719_0_gram34_run0 : Option (Grid 12) := box27719_0_gram34_run0Rows.map Grid.ofRows
private theorem box27719_0_gram34_run0_eq : (box27719_0_gram33_left.bind (run row27719Orientation.signs 20 0xa274a463a263a47264b142b1b490321042a7a386b165a463a26386b1b261b0616451643121606310)) = box27719_0_gram34_run0 := by decide +kernel

private theorem box27719_0_gram34_run : box27719_0_gram33_left.bind (run row27719Orientation.signs 20 0xa274a463a263a47264b142b1b490321042a7a386b165a463a26386b1b261b0616451643121606310) = box27719_0_gram34_run0 :=
  box27719_0_gram34_run0_eq

def box27719_0_gram34 : Tree 12 := .close 20 0xa274a463a263a47264b142b1b490321042a7a386b165a463a26386b1b261b0616451643121606310
private theorem box27719_0_gram34_checked : box27719_0_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram34_run (by decide +kernel)

private def box27719_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram33_right.bind (run row27719Orientation.signs 12 0xb421b49042a7b165a463a263a653b261b061645164316310))).map Grid.toRows)
private def box27719_0_gram35_run0 : Option (Grid 12) := box27719_0_gram35_run0Rows.map Grid.ofRows
private theorem box27719_0_gram35_run0_eq : (box27719_0_gram33_right.bind (run row27719Orientation.signs 12 0xb421b49042a7b165a463a263a653b261b061645164316310)) = box27719_0_gram35_run0 := by decide +kernel

private theorem box27719_0_gram35_run : box27719_0_gram33_right.bind (run row27719Orientation.signs 12 0xb421b49042a7b165a463a263a653b261b061645164316310) = box27719_0_gram35_run0 :=
  box27719_0_gram35_run0_eq

def box27719_0_gram35 : Tree 12 := .close 12 0xb421b49042a7b165a463a263a653b261b061645164316310
private theorem box27719_0_gram35_checked : box27719_0_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram35_run (by decide +kernel)

def box27719_0_gram33 : Tree 12 := .split 8 0x321043b9a386b365b065506121606310 1 6 (134529856135711) box27719_0_gram34 box27719_0_gram35
private theorem box27719_0_gram33_checked : box27719_0_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram33_run box27719_0_gram33_left_eq box27719_0_gram33_right_eq box27719_0_gram34_checked box27719_0_gram35_checked

def box27719_0_gram31 : Tree 12 := .split 4 0xb265b16552612160 0 6 (180338888924004) box27719_0_gram32 box27719_0_gram33
private theorem box27719_0_gram31_checked : box27719_0_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box27719_0_gram31_run box27719_0_gram31_left_eq box27719_0_gram31_right_eq box27719_0_gram32_checked box27719_0_gram33_checked

private def box27719_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram30_right.bind (run row27719Orientation.signs 2 0xb1655061))).map Grid.toRows)
private def box27719_0_gram36_run0 : Option (Grid 12) := box27719_0_gram36_run0Rows.map Grid.ofRows
private theorem box27719_0_gram36_run0_eq : (box27719_0_gram30_right.bind (run row27719Orientation.signs 2 0xb1655061)) = box27719_0_gram36_run0 := by decide +kernel

private theorem box27719_0_gram36_run : box27719_0_gram30_right.bind (run row27719Orientation.signs 2 0xb1655061) = box27719_0_gram36_run0 :=
  box27719_0_gram36_run0_eq

private def box27719_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram36_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27719_0_gram36_left : Option (Grid 12) := box27719_0_gram36_leftRows.map Grid.ofRows
private theorem box27719_0_gram36_left_eq : splitChild? row27719Orientation.signs box27719_0_gram36_run0 0 0 0 6 (180338888924004) false = box27719_0_gram36_left := by decide +kernel

private def box27719_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram36_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27719_0_gram36_right : Option (Grid 12) := box27719_0_gram36_rightRows.map Grid.ofRows
private theorem box27719_0_gram36_right_eq : splitChild? row27719Orientation.signs box27719_0_gram36_run0 0 0 0 6 (180338888924004) true = box27719_0_gram36_right := by decide +kernel

private def box27719_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram36_left.bind (run row27719Orientation.signs 15 0x642042a7a4634062642042a7a463a263645154903210a386506121606310))).map Grid.toRows)
private def box27719_0_gram37_run0 : Option (Grid 12) := box27719_0_gram37_run0Rows.map Grid.ofRows
private theorem box27719_0_gram37_run0_eq : (box27719_0_gram36_left.bind (run row27719Orientation.signs 15 0x642042a7a4634062642042a7a463a263645154903210a386506121606310)) = box27719_0_gram37_run0 := by decide +kernel

private theorem box27719_0_gram37_run : box27719_0_gram36_left.bind (run row27719Orientation.signs 15 0x642042a7a4634062642042a7a463a263645154903210a386506121606310) = box27719_0_gram37_run0 :=
  box27719_0_gram37_run0_eq

def box27719_0_gram37 : Tree 12 := .close 15 0x642042a7a4634062642042a7a463a263645154903210a386506121606310
private theorem box27719_0_gram37_checked : box27719_0_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram37_run (by decide +kernel)

private def box27719_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram36_right.bind (run row27719Orientation.signs 12 0xb49032102165b06550625263b45154903210a38621606310))).map Grid.toRows)
private def box27719_0_gram38_run0 : Option (Grid 12) := box27719_0_gram38_run0Rows.map Grid.ofRows
private theorem box27719_0_gram38_run0_eq : (box27719_0_gram36_right.bind (run row27719Orientation.signs 12 0xb49032102165b06550625263b45154903210a38621606310)) = box27719_0_gram38_run0 := by decide +kernel

private theorem box27719_0_gram38_run : box27719_0_gram36_right.bind (run row27719Orientation.signs 12 0xb49032102165b06550625263b45154903210a38621606310) = box27719_0_gram38_run0 :=
  box27719_0_gram38_run0_eq

private def box27719_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram38_run0 0 0 1 6 (180948164742201) false).map Grid.toRows)
private def box27719_0_gram38_left : Option (Grid 12) := box27719_0_gram38_leftRows.map Grid.ofRows
private theorem box27719_0_gram38_left_eq : splitChild? row27719Orientation.signs box27719_0_gram38_run0 0 0 1 6 (180948164742201) false = box27719_0_gram38_left := by decide +kernel

private def box27719_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_0_gram38_run0 0 0 1 6 (180948164742201) true).map Grid.toRows)
private def box27719_0_gram38_right : Option (Grid 12) := box27719_0_gram38_rightRows.map Grid.ofRows
private theorem box27719_0_gram38_right_eq : splitChild? row27719Orientation.signs box27719_0_gram38_run0 0 0 1 6 (180948164742201) true = box27719_0_gram38_right := by decide +kernel

private def box27719_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram38_left.bind (run row27719Orientation.signs 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310))).map Grid.toRows)
private def box27719_0_gram39_run0 : Option (Grid 12) := box27719_0_gram39_run0Rows.map Grid.ofRows
private theorem box27719_0_gram39_run0_eq : (box27719_0_gram38_left.bind (run row27719Orientation.signs 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310)) = box27719_0_gram39_run0 := by decide +kernel

private theorem box27719_0_gram39_run : box27719_0_gram38_left.bind (run row27719Orientation.signs 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310) = box27719_0_gram39_run0 :=
  box27719_0_gram39_run0_eq

def box27719_0_gram39 : Tree 12 := .close 17 0xb241b421b4904260b240642042a7b265b165b064a463a2635263b061645121606310
private theorem box27719_0_gram39_checked : box27719_0_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box27719_0_gram39_run (by decide +kernel)

private def box27719_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_0_gram38_right.bind (run row27719Orientation.signs 11 0x6042645142516420542042a7a463a263526364516310))).map Grid.toRows)
private def box27719_0_gram40_run0 : Option (Grid 12) := box27719_0_gram40_run0Rows.map Grid.ofRows
private theorem box27719_0_gram40_run0_eq : (box27719_0_gram38_right.bind (run row27719Orientation.signs 11 0x6042645142516420542042a7a463a263526364516310)) = box27719_0_gram40_run0 := by decide +kernel

private theorem box27719_0_gram40_run : box27719_0_gram38_right.bind (run row27719Orientation.signs 11 0x6042645142516420542042a7a463a263526364516310) = box27719_0_gram40_run0 :=
  box27719_0_gram40_run0_eq

def box27719_0_gram40 : Tree 12 := .close 11 0x6042645142516420542042a7a463a263526364516310
private theorem box27719_0_gram40_checked : box27719_0_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box27719_0_gram40_run (by decide +kernel)

def box27719_0_gram38 : Tree 12 := .split 12 0xb49032102165b06550625263b45154903210a38621606310 1 6 (180948164742201) box27719_0_gram39 box27719_0_gram40
private theorem box27719_0_gram38_checked : box27719_0_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram38_run box27719_0_gram38_left_eq box27719_0_gram38_right_eq box27719_0_gram39_checked box27719_0_gram40_checked

def box27719_0_gram36 : Tree 12 := .split 2 0xb1655061 0 6 (180338888924004) box27719_0_gram37 box27719_0_gram38
private theorem box27719_0_gram36_checked : box27719_0_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram36_run box27719_0_gram36_left_eq box27719_0_gram36_right_eq box27719_0_gram37_checked box27719_0_gram38_checked

def box27719_0_gram30 : Tree 12 := .split 0 0x0 1 6 (157739010438956) box27719_0_gram31 box27719_0_gram36
private theorem box27719_0_gram30_checked : box27719_0_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram30_run box27719_0_gram30_left_eq box27719_0_gram30_right_eq box27719_0_gram31_checked box27719_0_gram36_checked

def box27719_0_gram24 : Tree 12 := .split 0 0x0 0 6 (156520458802562) box27719_0_gram25 box27719_0_gram30
private theorem box27719_0_gram24_checked : box27719_0_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram24_run box27719_0_gram24_left_eq box27719_0_gram24_right_eq box27719_0_gram25_checked box27719_0_gram30_checked

def box27719_0_gram6 : Tree 12 := .split 0 0x0 1 6 (111320701832466) box27719_0_gram7 box27719_0_gram24
private theorem box27719_0_gram6_checked : box27719_0_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_0_gram6_run box27719_0_gram6_left_eq box27719_0_gram6_right_eq box27719_0_gram7_checked box27719_0_gram24_checked

def box27719_0_gram0 : Tree 12 := .split 8 0x2130321052b663a5a95384b1b0412130 0 6 (108883598559678) box27719_0_gram1 box27719_0_gram6
private theorem box27719_0_gram0_checked : box27719_0_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_0_start = true :=
  Tree.checkToFrom_split_eq box27719_0_gram0_run box27719_0_gram0_left_eq box27719_0_gram0_right_eq box27719_0_gram1_checked box27719_0_gram6_checked

def box27719_0 : CoherenceTree 12 := .box box27719_0_gram0

theorem box27719_0_checked : box27719_0.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27719_0_gram0)
    box27719_0_start_eq box27719_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
