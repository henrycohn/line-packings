module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_18_gram60_run0 : Option (Grid 12) := box30328_18_gram60_run0Rows.map Grid.ofRows
private theorem box30328_18_gram60_run0_eq : (box30328_18_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_18_gram60_run0 := by decide +kernel

private theorem box30328_18_gram60_run : box30328_18_gram59_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_18_gram60_run0 :=
  box30328_18_gram60_run0_eq

private def box30328_18_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram60_run0 0 0 0 5 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram60_left : Option (Grid 12) := box30328_18_gram60_leftRows.map Grid.ofRows
private theorem box30328_18_gram60_left_eq : splitChild? row30328Orientation.signs box30328_18_gram60_run0 0 0 0 5 (92309950884086) false = box30328_18_gram60_left := by decide +kernel

private def box30328_18_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram60_run0 0 0 0 5 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram60_right : Option (Grid 12) := box30328_18_gram60_rightRows.map Grid.ofRows
private theorem box30328_18_gram60_right_eq : splitChild? row30328Orientation.signs box30328_18_gram60_run0 0 0 0 5 (92309950884086) true = box30328_18_gram60_right := by decide +kernel

private def box30328_18_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram60_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram61_run0 : Option (Grid 12) := box30328_18_gram61_run0Rows.map Grid.ofRows
private theorem box30328_18_gram61_run0_eq : (box30328_18_gram60_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram61_run0 := by decide +kernel

private theorem box30328_18_gram61_run : box30328_18_gram60_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram61_run0 :=
  box30328_18_gram61_run0_eq

private def box30328_18_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram61_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram61_left : Option (Grid 12) := box30328_18_gram61_leftRows.map Grid.ofRows
private theorem box30328_18_gram61_left_eq : splitChild? row30328Orientation.signs box30328_18_gram61_run0 0 0 0 7 (138304980232201) false = box30328_18_gram61_left := by decide +kernel

private def box30328_18_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram61_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram61_right : Option (Grid 12) := box30328_18_gram61_rightRows.map Grid.ofRows
private theorem box30328_18_gram61_right_eq : splitChild? row30328Orientation.signs box30328_18_gram61_run0 0 0 0 7 (138304980232201) true = box30328_18_gram61_right := by decide +kernel

private theorem box30328_18_gram62_run : box30328_18_gram61_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram61_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram61_left

private def box30328_18_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram61_left 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram62_left : Option (Grid 12) := box30328_18_gram62_leftRows.map Grid.ofRows
private theorem box30328_18_gram62_left_eq : splitChild? row30328Orientation.signs box30328_18_gram61_left 0 0 5 7 (-185923450892641) false = box30328_18_gram62_left := by decide +kernel

private def box30328_18_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram61_left 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram62_right : Option (Grid 12) := box30328_18_gram62_rightRows.map Grid.ofRows
private theorem box30328_18_gram62_right_eq : splitChild? row30328Orientation.signs box30328_18_gram61_left 0 0 5 7 (-185923450892641) true = box30328_18_gram62_right := by decide +kernel

private def box30328_18_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram62_left.bind (run row30328Orientation.signs 32 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a372637265b0a1b0b3a053203120b210321063b853b731b771a5b073a372b3a032a08650b073b3a26572a372a0726072b05232707120312072b5a1b5b2a5ba7532707250))).map Grid.toRows)
private def box30328_18_gram63_run0 : Option (Grid 12) := box30328_18_gram63_run0Rows.map Grid.ofRows
private theorem box30328_18_gram63_run0_eq : (box30328_18_gram62_left.bind (run row30328Orientation.signs 32 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a372637265b0a1b0b3a053203120b210321063b853b731b771a5b073a372b3a032a08650b073b3a26572a372a0726072b05232707120312072b5a1b5b2a5ba7532707250)) = box30328_18_gram63_run0 := by decide +kernel

private def box30328_18_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram63_run0.bind (run row30328Orientation.signs 32 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a3726372))).map Grid.toRows)
private def box30328_18_gram63_run32 : Option (Grid 12) := box30328_18_gram63_run32Rows.map Grid.ofRows
private theorem box30328_18_gram63_run32_eq : (box30328_18_gram63_run0.bind (run row30328Orientation.signs 32 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a3726372)) = box30328_18_gram63_run32 := by decide +kernel

private def box30328_18_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram63_run32.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_18_gram63_run64 : Option (Grid 12) := box30328_18_gram63_run64Rows.map Grid.ofRows
private theorem box30328_18_gram63_run64_eq : (box30328_18_gram63_run32.bind (run row30328Orientation.signs 1 0x7063)) = box30328_18_gram63_run64 := by decide +kernel

private theorem box30328_18_gram63_run : box30328_18_gram62_left.bind (run row30328Orientation.signs 65 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a372637265b0a1b0b3a053203120b210321063b853b731b771a5b073a372b3a032a08650b073b3a26572a372a0726072b05232707120312072b5a1b5b2a5ba7532707250) = box30328_18_gram63_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a372637265b0a1b0b3a053203120b210321063b853b731b771a5b073a372b3a032a08650b073b3a26572a372a0726072b05232707120312072b5a1b5b2a5ba7532707250 box30328_18_gram63_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a3726372 box30328_18_gram63_run32_eq (box30328_18_gram63_run64_eq))

def box30328_18_gram63 : Tree 12 := .close 65 0x7063637260727062763272607630321063b8b38731a560738653a372637260728732a13265b0823053203120321063b853b782b672b531a5b07386538053a372637265b0a1b0b3a053203120b210321063b853b731b771a5b073a372b3a032a08650b073b3a26572a372a0726072b05232707120312072b5a1b5b2a5ba7532707250
private theorem box30328_18_gram63_checked : box30328_18_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram63_run (by decide +kernel)

private def box30328_18_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram62_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram64_run0 : Option (Grid 12) := box30328_18_gram64_run0Rows.map Grid.ofRows
private theorem box30328_18_gram64_run0_eq : (box30328_18_gram62_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75)) = box30328_18_gram64_run0 := by decide +kernel

private theorem box30328_18_gram64_run : box30328_18_gram62_right.bind (run row30328Orientation.signs 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75) = box30328_18_gram64_run0 :=
  box30328_18_gram64_run0_eq

private def box30328_18_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram64_run0 0 0 0 5 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram64_left : Option (Grid 12) := box30328_18_gram64_leftRows.map Grid.ofRows
private theorem box30328_18_gram64_left_eq : splitChild? row30328Orientation.signs box30328_18_gram64_run0 0 0 0 5 (80811193547057) false = box30328_18_gram64_left := by decide +kernel

private def box30328_18_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram64_run0 0 0 0 5 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram64_right : Option (Grid 12) := box30328_18_gram64_rightRows.map Grid.ofRows
private theorem box30328_18_gram64_right_eq : splitChild? row30328Orientation.signs box30328_18_gram64_run0 0 0 0 5 (80811193547057) true = box30328_18_gram64_right := by decide +kernel

private theorem box30328_18_gram65_run : box30328_18_gram64_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram64_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram64_left

private def box30328_18_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram64_left 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram65_left : Option (Grid 12) := box30328_18_gram65_leftRows.map Grid.ofRows
private theorem box30328_18_gram65_left_eq : splitChild? row30328Orientation.signs box30328_18_gram64_left 0 0 0 7 (126806222895172) false = box30328_18_gram65_left := by decide +kernel

private def box30328_18_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram64_left 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram65_right : Option (Grid 12) := box30328_18_gram65_rightRows.map Grid.ofRows
private theorem box30328_18_gram65_right_eq : splitChild? row30328Orientation.signs box30328_18_gram64_left 0 0 0 7 (126806222895172) true = box30328_18_gram65_right := by decide +kernel

private def box30328_18_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram65_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250))).map Grid.toRows)
private def box30328_18_gram66_run0 : Option (Grid 12) := box30328_18_gram66_run0Rows.map Grid.ofRows
private theorem box30328_18_gram66_run0_eq : (box30328_18_gram65_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250)) = box30328_18_gram66_run0 := by decide +kernel

private theorem box30328_18_gram66_run : box30328_18_gram65_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250) = box30328_18_gram66_run0 :=
  box30328_18_gram66_run0_eq

def box30328_18_gram66 : Tree 12 := .close 7 0xb0a5b075b073b3a2a07232707250
private theorem box30328_18_gram66_checked : box30328_18_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram66_run (by decide +kernel)

private def box30328_18_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram65_right.bind (run row30328Orientation.signs 11 0xb0a5b075a075b073a072b3a072a0a073a372a0727230))).map Grid.toRows)
private def box30328_18_gram67_run0 : Option (Grid 12) := box30328_18_gram67_run0Rows.map Grid.ofRows
private theorem box30328_18_gram67_run0_eq : (box30328_18_gram65_right.bind (run row30328Orientation.signs 11 0xb0a5b075a075b073a072b3a072a0a073a372a0727230)) = box30328_18_gram67_run0 := by decide +kernel

private theorem box30328_18_gram67_run : box30328_18_gram65_right.bind (run row30328Orientation.signs 11 0xb0a5b075a075b073a072b3a072a0a073a372a0727230) = box30328_18_gram67_run0 :=
  box30328_18_gram67_run0_eq

def box30328_18_gram67 : Tree 12 := .close 11 0xb0a5b075a075b073a072b3a072a0a073a372a0727230
private theorem box30328_18_gram67_checked : box30328_18_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram67_run (by decide +kernel)

def box30328_18_gram65 : Tree 12 := .split 0 0x0 0 7 (126806222895172) box30328_18_gram66 box30328_18_gram67
private theorem box30328_18_gram65_checked : box30328_18_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram64_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram65_run box30328_18_gram65_left_eq box30328_18_gram65_right_eq box30328_18_gram66_checked box30328_18_gram67_checked

private def box30328_18_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram64_right.bind (run row30328Orientation.signs 32 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150))).map Grid.toRows)
private def box30328_18_gram68_run0 : Option (Grid 12) := box30328_18_gram68_run0Rows.map Grid.ofRows
private theorem box30328_18_gram68_run0_eq : (box30328_18_gram64_right.bind (run row30328Orientation.signs 32 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150)) = box30328_18_gram68_run0 := by decide +kernel

private def box30328_18_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram68_run0.bind (run row30328Orientation.signs 32 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052))).map Grid.toRows)
private def box30328_18_gram68_run32 : Option (Grid 12) := box30328_18_gram68_run32Rows.map Grid.ofRows
private theorem box30328_18_gram68_run32_eq : (box30328_18_gram68_run0.bind (run row30328Orientation.signs 32 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052)) = box30328_18_gram68_run32 := by decide +kernel

private def box30328_18_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram68_run32.bind (run row30328Orientation.signs 21 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5))).map Grid.toRows)
private def box30328_18_gram68_run64 : Option (Grid 12) := box30328_18_gram68_run64Rows.map Grid.ofRows
private theorem box30328_18_gram68_run64_eq : (box30328_18_gram68_run32.bind (run row30328Orientation.signs 21 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5)) = box30328_18_gram68_run64 := by decide +kernel

private theorem box30328_18_gram68_run : box30328_18_gram64_right.bind (run row30328Orientation.signs 85 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150) = box30328_18_gram68_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150 box30328_18_gram68_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052 box30328_18_gram68_run32_eq (box30328_18_gram68_run64_eq))

def box30328_18_gram68 : Tree 12 := .close 85 0x652060b880b66085b0656583b0738653805363726072653232505320b310321063b853b772b5b3a531a5a3726372a1328650b250325053203120321053b731b772b571a5b07380536572a3726072b052a132b3a03250532071203120b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b052b3a02150
private theorem box30328_18_gram68_checked : box30328_18_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram68_run (by decide +kernel)

def box30328_18_gram64 : Tree 12 := .split 15 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5b2a5ba75 0 5 (80811193547057) box30328_18_gram65 box30328_18_gram68
private theorem box30328_18_gram64_checked : box30328_18_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram62_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram64_run box30328_18_gram64_left_eq box30328_18_gram64_right_eq box30328_18_gram65_checked box30328_18_gram68_checked

def box30328_18_gram62 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram63 box30328_18_gram64
private theorem box30328_18_gram62_checked : box30328_18_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram62_run box30328_18_gram62_left_eq box30328_18_gram62_right_eq box30328_18_gram63_checked box30328_18_gram64_checked

private def box30328_18_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram61_right.bind (run row30328Orientation.signs 32 0x7620607363b88653637265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230))).map Grid.toRows)
private def box30328_18_gram69_run0 : Option (Grid 12) := box30328_18_gram69_run0Rows.map Grid.ofRows
private theorem box30328_18_gram69_run0_eq : (box30328_18_gram61_right.bind (run row30328Orientation.signs 32 0x7620607363b88653637265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230)) = box30328_18_gram69_run0 := by decide +kernel

private def box30328_18_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram69_run0.bind (run row30328Orientation.signs 1 0x7620))).map Grid.toRows)
private def box30328_18_gram69_run32 : Option (Grid 12) := box30328_18_gram69_run32Rows.map Grid.ofRows
private theorem box30328_18_gram69_run32_eq : (box30328_18_gram69_run0.bind (run row30328Orientation.signs 1 0x7620)) = box30328_18_gram69_run32 := by decide +kernel

private theorem box30328_18_gram69_run : box30328_18_gram61_right.bind (run row30328Orientation.signs 33 0x7620607363b88653637265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230) = box30328_18_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7620607363b88653637265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230 box30328_18_gram69_run0_eq (box30328_18_gram69_run32_eq)

def box30328_18_gram69 : Tree 12 := .close 33 0x7620607363b88653637265b0b3a03270652072b56073b052b21063b853b7b073b3a0b073b3a2ba72b05286505320b2a7a07380736572a3726372a072607232707230
private theorem box30328_18_gram69_checked : box30328_18_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram69_run (by decide +kernel)

def box30328_18_gram61 : Tree 12 := .split 1 0x2150 0 7 (138304980232201) box30328_18_gram62 box30328_18_gram69
private theorem box30328_18_gram61_checked : box30328_18_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram60_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram61_run box30328_18_gram61_left_eq box30328_18_gram61_right_eq box30328_18_gram62_checked box30328_18_gram69_checked

private def box30328_18_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram60_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_18_gram70_run0 : Option (Grid 12) := box30328_18_gram70_run0Rows.map Grid.ofRows
private theorem box30328_18_gram70_run0_eq : (box30328_18_gram60_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_18_gram70_run0 := by decide +kernel

private theorem box30328_18_gram70_run : box30328_18_gram60_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_18_gram70_run0 :=
  box30328_18_gram70_run0_eq

private def box30328_18_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram70_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram70_left : Option (Grid 12) := box30328_18_gram70_leftRows.map Grid.ofRows
private theorem box30328_18_gram70_left_eq : splitChild? row30328Orientation.signs box30328_18_gram70_run0 0 0 0 7 (138304980232201) false = box30328_18_gram70_left := by decide +kernel

private def box30328_18_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram70_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram70_right : Option (Grid 12) := box30328_18_gram70_rightRows.map Grid.ofRows
private theorem box30328_18_gram70_right_eq : splitChild? row30328Orientation.signs box30328_18_gram70_run0 0 0 0 7 (138304980232201) true = box30328_18_gram70_right := by decide +kernel

private theorem box30328_18_gram71_run : box30328_18_gram70_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram70_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram70_left

private def box30328_18_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram70_left 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram71_left : Option (Grid 12) := box30328_18_gram71_leftRows.map Grid.ofRows
private theorem box30328_18_gram71_left_eq : splitChild? row30328Orientation.signs box30328_18_gram70_left 0 0 5 7 (-185923450892641) false = box30328_18_gram71_left := by decide +kernel

private def box30328_18_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram70_left 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram71_right : Option (Grid 12) := box30328_18_gram71_rightRows.map Grid.ofRows
private theorem box30328_18_gram71_right_eq : splitChild? row30328Orientation.signs box30328_18_gram70_left 0 0 5 7 (-185923450892641) true = box30328_18_gram71_right := by decide +kernel

private def box30328_18_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram71_left.bind (run row30328Orientation.signs 32 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320b210321053b772b531a5b073a372a051a1b0b3a05320b21053b772b5b073b052b3a032a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_18_gram72_run0 : Option (Grid 12) := box30328_18_gram72_run0Rows.map Grid.ofRows
private theorem box30328_18_gram72_run0_eq : (box30328_18_gram71_left.bind (run row30328Orientation.signs 32 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320b210321053b772b531a5b073a372a051a1b0b3a05320b21053b772b5b073b052b3a032a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250)) = box30328_18_gram72_run0 := by decide +kernel

private def box30328_18_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram72_run0.bind (run row30328Orientation.signs 32 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320))).map Grid.toRows)
private def box30328_18_gram72_run32 : Option (Grid 12) := box30328_18_gram72_run32Rows.map Grid.ofRows
private theorem box30328_18_gram72_run32_eq : (box30328_18_gram72_run0.bind (run row30328Orientation.signs 32 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320)) = box30328_18_gram72_run32 := by decide +kernel

private def box30328_18_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram72_run32.bind (run row30328Orientation.signs 4 0x32766073726363b8))).map Grid.toRows)
private def box30328_18_gram72_run64 : Option (Grid 12) := box30328_18_gram72_run64Rows.map Grid.ofRows
private theorem box30328_18_gram72_run64_eq : (box30328_18_gram72_run32.bind (run row30328Orientation.signs 4 0x32766073726363b8)) = box30328_18_gram72_run64 := by decide +kernel

private theorem box30328_18_gram72_run : box30328_18_gram71_left.bind (run row30328Orientation.signs 68 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320b210321053b772b531a5b073a372a051a1b0b3a05320b21053b772b5b073b052b3a032a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250) = box30328_18_gram72_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320b210321053b772b531a5b073a372a051a1b0b3a05320b21053b772b5b073b052b3a032a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250 box30328_18_gram72_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320 box30328_18_gram72_run32_eq (box30328_18_gram72_run64_eq))

private def box30328_18_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram72_run64 0 0 0 5 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram72_left : Option (Grid 12) := box30328_18_gram72_leftRows.map Grid.ofRows
private theorem box30328_18_gram72_left_eq : splitChild? row30328Orientation.signs box30328_18_gram72_run64 0 0 0 5 (103808708221115) false = box30328_18_gram72_left := by decide +kernel

private def box30328_18_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram72_run64 0 0 0 5 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram72_right : Option (Grid 12) := box30328_18_gram72_rightRows.map Grid.ofRows
private theorem box30328_18_gram72_right_eq : splitChild? row30328Orientation.signs box30328_18_gram72_run64 0 0 0 5 (103808708221115) true = box30328_18_gram72_right := by decide +kernel

private def box30328_18_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram72_left.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
private def box30328_18_gram73_run0 : Option (Grid 12) := box30328_18_gram73_run0Rows.map Grid.ofRows
private theorem box30328_18_gram73_run0_eq : (box30328_18_gram72_left.bind (run row30328Orientation.signs 1 0x6320)) = box30328_18_gram73_run0 := by decide +kernel

private theorem box30328_18_gram73_run : box30328_18_gram72_left.bind (run row30328Orientation.signs 1 0x6320) = box30328_18_gram73_run0 :=
  box30328_18_gram73_run0_eq

def box30328_18_gram73 : Tree 12 := .close 1 0x6320
private theorem box30328_18_gram73_checked : box30328_18_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram72_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram73_run (by decide +kernel)

private def box30328_18_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram72_right.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
private def box30328_18_gram74_run0 : Option (Grid 12) := box30328_18_gram74_run0Rows.map Grid.ofRows
private theorem box30328_18_gram74_run0_eq : (box30328_18_gram72_right.bind (run row30328Orientation.signs 1 0x6320)) = box30328_18_gram74_run0 := by decide +kernel

private theorem box30328_18_gram74_run : box30328_18_gram72_right.bind (run row30328Orientation.signs 1 0x6320) = box30328_18_gram74_run0 :=
  box30328_18_gram74_run0_eq

def box30328_18_gram74 : Tree 12 := .close 1 0x6320
private theorem box30328_18_gram74_checked : box30328_18_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram72_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram74_run (by decide +kernel)

def box30328_18_gram72 : Tree 12 := .split 68 0x32766073726363b88672873282b68652825382305320321082b631a5a372637286a05320321031a5a853a3725320321031a5a372a07260525320321072b531a5a6726572a3725320b210321053b772b531a5b073a372a051a1b0b3a05320b21053b772b5b073b052b3a032a0b210b073a372a072b0523270b3a7a8b572b5b2a5ba75a37232707250 0 5 (103808708221115) box30328_18_gram73 box30328_18_gram74
private theorem box30328_18_gram72_checked : box30328_18_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram71_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram72_run box30328_18_gram72_left_eq box30328_18_gram72_right_eq box30328_18_gram73_checked box30328_18_gram74_checked

private def box30328_18_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram71_right.bind (run row30328Orientation.signs 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram75_run0 : Option (Grid 12) := box30328_18_gram75_run0Rows.map Grid.ofRows
private theorem box30328_18_gram75_run0_eq : (box30328_18_gram71_right.bind (run row30328Orientation.signs 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75)) = box30328_18_gram75_run0 := by decide +kernel

private theorem box30328_18_gram75_run : box30328_18_gram71_right.bind (run row30328Orientation.signs 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75) = box30328_18_gram75_run0 :=
  box30328_18_gram75_run0_eq

private def box30328_18_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram75_run0 0 0 0 5 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram75_left : Option (Grid 12) := box30328_18_gram75_leftRows.map Grid.ofRows
private theorem box30328_18_gram75_left_eq : splitChild? row30328Orientation.signs box30328_18_gram75_run0 0 0 0 5 (103808708221115) false = box30328_18_gram75_left := by decide +kernel

private def box30328_18_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram75_run0 0 0 0 5 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram75_right : Option (Grid 12) := box30328_18_gram75_rightRows.map Grid.ofRows
private theorem box30328_18_gram75_right_eq : splitChild? row30328Orientation.signs box30328_18_gram75_run0 0 0 0 5 (103808708221115) true = box30328_18_gram75_right := by decide +kernel

private def box30328_18_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram75_left.bind (run row30328Orientation.signs 32 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150))).map Grid.toRows)
private def box30328_18_gram76_run0 : Option (Grid 12) := box30328_18_gram76_run0Rows.map Grid.ofRows
private theorem box30328_18_gram76_run0_eq : (box30328_18_gram75_left.bind (run row30328Orientation.signs 32 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150)) = box30328_18_gram76_run0 := by decide +kernel

private def box30328_18_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram76_run0.bind (run row30328Orientation.signs 32 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120))).map Grid.toRows)
private def box30328_18_gram76_run32 : Option (Grid 12) := box30328_18_gram76_run32Rows.map Grid.ofRows
private theorem box30328_18_gram76_run32_eq : (box30328_18_gram76_run0.bind (run row30328Orientation.signs 32 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120)) = box30328_18_gram76_run32 := by decide +kernel

private def box30328_18_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram76_run32.bind (run row30328Orientation.signs 14 0x8762873276328230321063b882b672b586538053637265b0b3a08650))).map Grid.toRows)
private def box30328_18_gram76_run64 : Option (Grid 12) := box30328_18_gram76_run64Rows.map Grid.ofRows
private theorem box30328_18_gram76_run64_eq : (box30328_18_gram76_run32.bind (run row30328Orientation.signs 14 0x8762873276328230321063b882b672b586538053637265b0b3a08650)) = box30328_18_gram76_run64 := by decide +kernel

private theorem box30328_18_gram76_run : box30328_18_gram75_left.bind (run row30328Orientation.signs 78 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150) = box30328_18_gram76_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150 box30328_18_gram76_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120 box30328_18_gram76_run32_eq (box30328_18_gram76_run64_eq))

def box30328_18_gram76 : Tree 12 := .close 78 0x8762873276328230321063b882b672b586538053637265b0b3a08650b250315053203120321063b853b731a5b073a372a1726072b3a086505320321053b731b772b571a5b0736572a372a0726072b052a051b3a0b25032505320a120b210321053b731b772b571a5b073a372a172a072b052b3a0327071203120b21072b571a5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b0522150
private theorem box30328_18_gram76_checked : box30328_18_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram75_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram76_run (by decide +kernel)

private def box30328_18_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram75_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372b052b3a03270b21072b5b073b052b3a071203120b210b0522150))).map Grid.toRows)
private def box30328_18_gram77_run0 : Option (Grid 12) := box30328_18_gram77_run0Rows.map Grid.ofRows
private theorem box30328_18_gram77_run0_eq : (box30328_18_gram75_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372b052b3a03270b21072b5b073b052b3a071203120b210b0522150)) = box30328_18_gram77_run0 := by decide +kernel

private def box30328_18_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram77_run0.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372))).map Grid.toRows)
private def box30328_18_gram77_run32 : Option (Grid 12) := box30328_18_gram77_run32Rows.map Grid.ofRows
private theorem box30328_18_gram77_run32_eq : (box30328_18_gram77_run0.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372)) = box30328_18_gram77_run32 := by decide +kernel

private def box30328_18_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram77_run32.bind (run row30328Orientation.signs 22 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b250))).map Grid.toRows)
private def box30328_18_gram77_run64 : Option (Grid 12) := box30328_18_gram77_run64Rows.map Grid.ofRows
private theorem box30328_18_gram77_run64_eq : (box30328_18_gram77_run32.bind (run row30328Orientation.signs 22 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b250)) = box30328_18_gram77_run64 := by decide +kernel

private theorem box30328_18_gram77_run : box30328_18_gram75_right.bind (run row30328Orientation.signs 86 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372b052b3a03270b21072b5b073b052b3a071203120b210b0522150) = box30328_18_gram77_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372b052b3a03270b21072b5b073b052b3a071203120b210b0522150 box30328_18_gram77_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372 box30328_18_gram77_run32_eq (box30328_18_gram77_run64_eq))

def box30328_18_gram77 : Tree 12 := .close 86 0x7632321063b88653637265b0865031505320321063b853b772b531a5b0738053a3726072a132b3a08650b2505320321053b731b772b571a5b0736572a372a172a0726072b3a0b250321031b772b571a5b073a372a172a072b052a051b3a0b210321031b772b571a5b073a372a172a072b052b3a0b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073a372b052b3a03270b21072b5b073b052b3a071203120b210b0522150
private theorem box30328_18_gram77_checked : box30328_18_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram75_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram77_run (by decide +kernel)

def box30328_18_gram75 : Tree 12 := .split 16 0xb073b3a0b073b3a0b073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75 0 5 (103808708221115) box30328_18_gram76 box30328_18_gram77
private theorem box30328_18_gram75_checked : box30328_18_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram75_run box30328_18_gram75_left_eq box30328_18_gram75_right_eq box30328_18_gram76_checked box30328_18_gram77_checked

def box30328_18_gram71 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram72 box30328_18_gram75
private theorem box30328_18_gram71_checked : box30328_18_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram71_run box30328_18_gram71_left_eq box30328_18_gram71_right_eq box30328_18_gram72_checked box30328_18_gram75_checked

private def box30328_18_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram70_right.bind (run row30328Orientation.signs 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_18_gram78_run0 : Option (Grid 12) := box30328_18_gram78_run0Rows.map Grid.ofRows
private theorem box30328_18_gram78_run0_eq : (box30328_18_gram70_right.bind (run row30328Orientation.signs 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230)) = box30328_18_gram78_run0 := by decide +kernel

private theorem box30328_18_gram78_run : box30328_18_gram70_right.bind (run row30328Orientation.signs 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230) = box30328_18_gram78_run0 :=
  box30328_18_gram78_run0_eq

def box30328_18_gram78 : Tree 12 := .close 24 0x763063b8b38786508730652080b6b073607363b8b3a08650b0526052b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_18_gram78_checked : box30328_18_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram70_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram78_run (by decide +kernel)

def box30328_18_gram70 : Tree 12 := .split 2 0x31202150 0 7 (138304980232201) box30328_18_gram71 box30328_18_gram78
private theorem box30328_18_gram70_checked : box30328_18_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram60_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram70_run box30328_18_gram70_left_eq box30328_18_gram70_right_eq box30328_18_gram71_checked box30328_18_gram78_checked

def box30328_18_gram60 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (92309950884086) box30328_18_gram61 box30328_18_gram70
theorem box30328_18_gram60_checked : box30328_18_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram60_run box30328_18_gram60_left_eq box30328_18_gram60_right_eq box30328_18_gram61_checked box30328_18_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
