module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

/-! # Gram checks for row 27029 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27029_7_gram1_run0 : Option (Grid 12) := box27029_7_gram1_run0Rows.map Grid.ofRows
private theorem box27029_7_gram1_run0_eq : (box27029_7_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_7_gram1_run0 := by decide +kernel

private theorem box27029_7_gram1_run : box27029_7_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_7_gram1_run0 :=
  box27029_7_gram1_run0_eq

private def box27029_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram1_run0 0 0 3 11 (-99553524653256) false).map Grid.toRows)
private def box27029_7_gram1_left : Option (Grid 12) := box27029_7_gram1_leftRows.map Grid.ofRows
private theorem box27029_7_gram1_left_eq : splitChild? row27029Orientation.signs box27029_7_gram1_run0 0 0 3 11 (-99553524653256) false = box27029_7_gram1_left := by decide +kernel

private def box27029_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram1_run0 0 0 3 11 (-99553524653256) true).map Grid.toRows)
private def box27029_7_gram1_right : Option (Grid 12) := box27029_7_gram1_rightRows.map Grid.ofRows
private theorem box27029_7_gram1_right_eq : splitChild? row27029Orientation.signs box27029_7_gram1_run0 0 0 3 11 (-99553524653256) true = box27029_7_gram1_right := by decide +kernel

private def box27029_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram1_left.bind (run row27029Orientation.signs 4 0xa053a3b8a3b5b483))).map Grid.toRows)
private def box27029_7_gram2_run0 : Option (Grid 12) := box27029_7_gram2_run0Rows.map Grid.ofRows
private theorem box27029_7_gram2_run0_eq : (box27029_7_gram1_left.bind (run row27029Orientation.signs 4 0xa053a3b8a3b5b483)) = box27029_7_gram2_run0 := by decide +kernel

private theorem box27029_7_gram2_run : box27029_7_gram1_left.bind (run row27029Orientation.signs 4 0xa053a3b8a3b5b483) = box27029_7_gram2_run0 :=
  box27029_7_gram2_run0_eq

private def box27029_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram2_run0 0 0 1 11 (74744955082290) false).map Grid.toRows)
private def box27029_7_gram2_left : Option (Grid 12) := box27029_7_gram2_leftRows.map Grid.ofRows
private theorem box27029_7_gram2_left_eq : splitChild? row27029Orientation.signs box27029_7_gram2_run0 0 0 1 11 (74744955082290) false = box27029_7_gram2_left := by decide +kernel

private def box27029_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram2_run0 0 0 1 11 (74744955082290) true).map Grid.toRows)
private def box27029_7_gram2_right : Option (Grid 12) := box27029_7_gram2_rightRows.map Grid.ofRows
private theorem box27029_7_gram2_right_eq : splitChild? row27029Orientation.signs box27029_7_gram2_run0 0 0 1 11 (74744955082290) true = box27029_7_gram2_right := by decide +kernel

private def box27029_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram2_left.bind (run row27029Orientation.signs 16 0xa143a4b1a481b4718471a45174317410a3b873b8a1b571b5ba75b175b781b751))).map Grid.toRows)
private def box27029_7_gram3_run0 : Option (Grid 12) := box27029_7_gram3_run0Rows.map Grid.ofRows
private theorem box27029_7_gram3_run0_eq : (box27029_7_gram2_left.bind (run row27029Orientation.signs 16 0xa143a4b1a481b4718471a45174317410a3b873b8a1b571b5ba75b175b781b751)) = box27029_7_gram3_run0 := by decide +kernel

private theorem box27029_7_gram3_run : box27029_7_gram2_left.bind (run row27029Orientation.signs 16 0xa143a4b1a481b4718471a45174317410a3b873b8a1b571b5ba75b175b781b751) = box27029_7_gram3_run0 :=
  box27029_7_gram3_run0_eq

def box27029_7_gram3 : Tree 12 := .close 16 0xa143a4b1a481b4718471a45174317410a3b873b8a1b571b5ba75b175b781b751
private theorem box27029_7_gram3_checked : box27029_7_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram3_run (by decide +kernel)

private theorem box27029_7_gram4_run : box27029_7_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_7_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_7_gram2_right

private def box27029_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram2_right 0 0 3 11 (-138756986243494) false).map Grid.toRows)
private def box27029_7_gram4_left : Option (Grid 12) := box27029_7_gram4_leftRows.map Grid.ofRows
private theorem box27029_7_gram4_left_eq : splitChild? row27029Orientation.signs box27029_7_gram2_right 0 0 3 11 (-138756986243494) false = box27029_7_gram4_left := by decide +kernel

private def box27029_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram2_right 0 0 3 11 (-138756986243494) true).map Grid.toRows)
private def box27029_7_gram4_right : Option (Grid 12) := box27029_7_gram4_rightRows.map Grid.ofRows
private theorem box27029_7_gram4_right_eq : splitChild? row27029Orientation.signs box27029_7_gram2_right 0 0 3 11 (-138756986243494) true = box27029_7_gram4_right := by decide +kernel

private def box27029_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_7_gram5_run0 : Option (Grid 12) := box27029_7_gram5_run0Rows.map Grid.ofRows
private theorem box27029_7_gram5_run0_eq : (box27029_7_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_7_gram5_run0 := by decide +kernel

private theorem box27029_7_gram5_run : box27029_7_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_7_gram5_run0 :=
  box27029_7_gram5_run0_eq

def box27029_7_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_7_gram5_checked : box27029_7_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram5_run (by decide +kernel)

private def box27029_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram4_right.bind (run row27029Orientation.signs 3 0xa051a153b041))).map Grid.toRows)
private def box27029_7_gram6_run0 : Option (Grid 12) := box27029_7_gram6_run0Rows.map Grid.ofRows
private theorem box27029_7_gram6_run0_eq : (box27029_7_gram4_right.bind (run row27029Orientation.signs 3 0xa051a153b041)) = box27029_7_gram6_run0 := by decide +kernel

private theorem box27029_7_gram6_run : box27029_7_gram4_right.bind (run row27029Orientation.signs 3 0xa051a153b041) = box27029_7_gram6_run0 :=
  box27029_7_gram6_run0_eq

private def box27029_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram6_run0 0 0 1 11 (96744690967571) false).map Grid.toRows)
private def box27029_7_gram6_left : Option (Grid 12) := box27029_7_gram6_leftRows.map Grid.ofRows
private theorem box27029_7_gram6_left_eq : splitChild? row27029Orientation.signs box27029_7_gram6_run0 0 0 1 11 (96744690967571) false = box27029_7_gram6_left := by decide +kernel

private def box27029_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram6_run0 0 0 1 11 (96744690967571) true).map Grid.toRows)
private def box27029_7_gram6_right : Option (Grid 12) := box27029_7_gram6_rightRows.map Grid.ofRows
private theorem box27029_7_gram6_right_eq : splitChild? row27029Orientation.signs box27029_7_gram6_run0 0 0 1 11 (96744690967571) true = box27029_7_gram6_right := by decide +kernel

private def box27029_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram6_left.bind (run row27029Orientation.signs 16 0xa143a341a431a4b8a3b8ba75a17584b3b751b4a071b5ba75b781b751b431b031))).map Grid.toRows)
private def box27029_7_gram7_run0 : Option (Grid 12) := box27029_7_gram7_run0Rows.map Grid.ofRows
private theorem box27029_7_gram7_run0_eq : (box27029_7_gram6_left.bind (run row27029Orientation.signs 16 0xa143a341a431a4b8a3b8ba75a17584b3b751b4a071b5ba75b781b751b431b031)) = box27029_7_gram7_run0 := by decide +kernel

private theorem box27029_7_gram7_run : box27029_7_gram6_left.bind (run row27029Orientation.signs 16 0xa143a341a431a4b8a3b8ba75a17584b3b751b4a071b5ba75b781b751b431b031) = box27029_7_gram7_run0 :=
  box27029_7_gram7_run0_eq

def box27029_7_gram7 : Tree 12 := .close 16 0xa143a341a431a4b8a3b8ba75a17584b3b751b4a071b5ba75b781b751b431b031
private theorem box27029_7_gram7_checked : box27029_7_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram7_run (by decide +kernel)

private def box27029_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram6_right.bind (run row27029Orientation.signs 7 0xa143a341a4b0a0b1b041b431b031))).map Grid.toRows)
private def box27029_7_gram8_run0 : Option (Grid 12) := box27029_7_gram8_run0Rows.map Grid.ofRows
private theorem box27029_7_gram8_run0_eq : (box27029_7_gram6_right.bind (run row27029Orientation.signs 7 0xa143a341a4b0a0b1b041b431b031)) = box27029_7_gram8_run0 := by decide +kernel

private theorem box27029_7_gram8_run : box27029_7_gram6_right.bind (run row27029Orientation.signs 7 0xa143a341a4b0a0b1b041b431b031) = box27029_7_gram8_run0 :=
  box27029_7_gram8_run0_eq

def box27029_7_gram8 : Tree 12 := .close 7 0xa143a341a4b0a0b1b041b431b031
private theorem box27029_7_gram8_checked : box27029_7_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram8_run (by decide +kernel)

def box27029_7_gram6 : Tree 12 := .split 3 0xa051a153b041 1 11 (96744690967571) box27029_7_gram7 box27029_7_gram8
private theorem box27029_7_gram6_checked : box27029_7_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram6_run box27029_7_gram6_left_eq box27029_7_gram6_right_eq box27029_7_gram7_checked box27029_7_gram8_checked

def box27029_7_gram4 : Tree 12 := .split 0 0x0 3 11 (-138756986243494) box27029_7_gram5 box27029_7_gram6
private theorem box27029_7_gram4_checked : box27029_7_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram4_run box27029_7_gram4_left_eq box27029_7_gram4_right_eq box27029_7_gram5_checked box27029_7_gram6_checked

def box27029_7_gram2 : Tree 12 := .split 4 0xa053a3b8a3b5b483 1 11 (74744955082290) box27029_7_gram3 box27029_7_gram4
private theorem box27029_7_gram2_checked : box27029_7_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram2_run box27029_7_gram2_left_eq box27029_7_gram2_right_eq box27029_7_gram3_checked box27029_7_gram4_checked

private theorem box27029_7_gram9_run : box27029_7_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_7_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_7_gram1_right

private def box27029_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram1_right 0 0 1 11 (74744955082290) false).map Grid.toRows)
private def box27029_7_gram9_left : Option (Grid 12) := box27029_7_gram9_leftRows.map Grid.ofRows
private theorem box27029_7_gram9_left_eq : splitChild? row27029Orientation.signs box27029_7_gram1_right 0 0 1 11 (74744955082290) false = box27029_7_gram9_left := by decide +kernel

private def box27029_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram1_right 0 0 1 11 (74744955082290) true).map Grid.toRows)
private def box27029_7_gram9_right : Option (Grid 12) := box27029_7_gram9_rightRows.map Grid.ofRows
private theorem box27029_7_gram9_right_eq : splitChild? row27029Orientation.signs box27029_7_gram1_right 0 0 1 11 (74744955082290) true = box27029_7_gram9_right := by decide +kernel

private def box27029_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram9_left.bind (run row27029Orientation.signs 32 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b05410b310b210b3a8935454a1b051a3419341b0315021b3a8a8b791a5ba75a175b0a3a3b1a0b1b271b751a45195baa3b8a1b571b521b5ba75b175b781b751b051))).map Grid.toRows)
private def box27029_7_gram10_run0 : Option (Grid 12) := box27029_7_gram10_run0Rows.map Grid.ofRows
private theorem box27029_7_gram10_run0_eq : (box27029_7_gram9_left.bind (run row27029Orientation.signs 32 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b05410b310b210b3a8935454a1b051a3419341b0315021b3a8a8b791a5ba75a175b0a3a3b1a0b1b271b751a45195baa3b8a1b571b521b5ba75b175b781b751b051)) = box27029_7_gram10_run0 := by decide +kernel

private def box27029_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram10_run0.bind (run row27029Orientation.signs 14 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b0))).map Grid.toRows)
private def box27029_7_gram10_run32 : Option (Grid 12) := box27029_7_gram10_run32Rows.map Grid.ofRows
private theorem box27029_7_gram10_run32_eq : (box27029_7_gram10_run0.bind (run row27029Orientation.signs 14 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b0)) = box27029_7_gram10_run32 := by decide +kernel

private theorem box27029_7_gram10_run : box27029_7_gram9_left.bind (run row27029Orientation.signs 46 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b05410b310b210b3a8935454a1b051a3419341b0315021b3a8a8b791a5ba75a175b0a3a3b1a0b1b271b751a45195baa3b8a1b571b521b5ba75b175b781b751b051) = box27029_7_gram10_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b05410b310b210b3a8935454a1b051a3419341b0315021b3a8a8b791a5ba75a175b0a3a3b1a0b1b271b751a45195baa3b8a1b571b521b5ba75b175b781b751b051 box27029_7_gram10_run0_eq (box27029_7_gram10_run32_eq)

def box27029_7_gram10 : Tree 12 := .close 46 0x90b69054b9a395a3904360b26052a3b150b1b271b051b031502121b05410b310b210b3a8935454a1b051a3419341b0315021b3a8a8b791a5ba75a175b0a3a3b1a0b1b271b751a45195baa3b8a1b571b521b5ba75b175b781b751b051
private theorem box27029_7_gram10_checked : box27029_7_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram10_run (by decide +kernel)

private def box27029_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram9_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_7_gram11_run0 : Option (Grid 12) := box27029_7_gram11_run0Rows.map Grid.ofRows
private theorem box27029_7_gram11_run0_eq : (box27029_7_gram9_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_7_gram11_run0 := by decide +kernel

private theorem box27029_7_gram11_run : box27029_7_gram9_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_7_gram11_run0 :=
  box27029_7_gram11_run0_eq

private def box27029_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram11_run0 0 0 3 11 (-60350063063018) false).map Grid.toRows)
private def box27029_7_gram11_left : Option (Grid 12) := box27029_7_gram11_leftRows.map Grid.ofRows
private theorem box27029_7_gram11_left_eq : splitChild? row27029Orientation.signs box27029_7_gram11_run0 0 0 3 11 (-60350063063018) false = box27029_7_gram11_left := by decide +kernel

private def box27029_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram11_run0 0 0 3 11 (-60350063063018) true).map Grid.toRows)
private def box27029_7_gram11_right : Option (Grid 12) := box27029_7_gram11_rightRows.map Grid.ofRows
private theorem box27029_7_gram11_right_eq : splitChild? row27029Orientation.signs box27029_7_gram11_run0 0 0 3 11 (-60350063063018) true = box27029_7_gram11_right := by decide +kernel

private def box27029_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_7_gram12_run0 : Option (Grid 12) := box27029_7_gram12_run0Rows.map Grid.ofRows
private theorem box27029_7_gram12_run0_eq : (box27029_7_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_7_gram12_run0 := by decide +kernel

private theorem box27029_7_gram12_run : box27029_7_gram11_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_7_gram12_run0 :=
  box27029_7_gram12_run0_eq

private def box27029_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram12_run0 0 0 1 11 (96744690967571) false).map Grid.toRows)
private def box27029_7_gram12_left : Option (Grid 12) := box27029_7_gram12_leftRows.map Grid.ofRows
private theorem box27029_7_gram12_left_eq : splitChild? row27029Orientation.signs box27029_7_gram12_run0 0 0 1 11 (96744690967571) false = box27029_7_gram12_left := by decide +kernel

private def box27029_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram12_run0 0 0 1 11 (96744690967571) true).map Grid.toRows)
private def box27029_7_gram12_right : Option (Grid 12) := box27029_7_gram12_rightRows.map Grid.ofRows
private theorem box27029_7_gram12_right_eq : splitChild? row27029Orientation.signs box27029_7_gram12_run0 0 0 1 11 (96744690967571) true = box27029_7_gram12_right := by decide +kernel

private def box27029_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram12_left.bind (run row27029Orientation.signs 6 0xba75a175a1b571b5b781b751))).map Grid.toRows)
private def box27029_7_gram13_run0 : Option (Grid 12) := box27029_7_gram13_run0Rows.map Grid.ofRows
private theorem box27029_7_gram13_run0_eq : (box27029_7_gram12_left.bind (run row27029Orientation.signs 6 0xba75a175a1b571b5b781b751)) = box27029_7_gram13_run0 := by decide +kernel

private theorem box27029_7_gram13_run : box27029_7_gram12_left.bind (run row27029Orientation.signs 6 0xba75a175a1b571b5b781b751) = box27029_7_gram13_run0 :=
  box27029_7_gram13_run0_eq

private def box27029_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram13_run0 0 0 3 11 (-79951793858137) false).map Grid.toRows)
private def box27029_7_gram13_left : Option (Grid 12) := box27029_7_gram13_leftRows.map Grid.ofRows
private theorem box27029_7_gram13_left_eq : splitChild? row27029Orientation.signs box27029_7_gram13_run0 0 0 3 11 (-79951793858137) false = box27029_7_gram13_left := by decide +kernel

private def box27029_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram13_run0 0 0 3 11 (-79951793858137) true).map Grid.toRows)
private def box27029_7_gram13_right : Option (Grid 12) := box27029_7_gram13_rightRows.map Grid.ofRows
private theorem box27029_7_gram13_right_eq : splitChild? row27029Orientation.signs box27029_7_gram13_run0 0 0 3 11 (-79951793858137) true = box27029_7_gram13_right := by decide +kernel

private def box27029_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram13_left.bind (run row27029Orientation.signs 12 0x41a3a341a431a4b3b4a1a341a4b0a3b8b483a0b1b431b031))).map Grid.toRows)
private def box27029_7_gram14_run0 : Option (Grid 12) := box27029_7_gram14_run0Rows.map Grid.ofRows
private theorem box27029_7_gram14_run0_eq : (box27029_7_gram13_left.bind (run row27029Orientation.signs 12 0x41a3a341a431a4b3b4a1a341a4b0a3b8b483a0b1b431b031)) = box27029_7_gram14_run0 := by decide +kernel

private theorem box27029_7_gram14_run : box27029_7_gram13_left.bind (run row27029Orientation.signs 12 0x41a3a341a431a4b3b4a1a341a4b0a3b8b483a0b1b431b031) = box27029_7_gram14_run0 :=
  box27029_7_gram14_run0_eq

def box27029_7_gram14 : Tree 12 := .close 12 0x41a3a341a431a4b3b4a1a341a4b0a3b8b483a0b1b431b031
private theorem box27029_7_gram14_checked : box27029_7_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram14_run (by decide +kernel)

private def box27029_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram13_right.bind (run row27029Orientation.signs 32 0x319491b2b9629352b2818271214042303210b29642953295b9a395a392534231423021303210329593a495a354a1a341a43121b095baa3b8b2a7ba75a17593b4a4b3b431b031a3b871b5b043b4a1b781b451a451543181b353b1b431))).map Grid.toRows)
private def box27029_7_gram15_run0 : Option (Grid 12) := box27029_7_gram15_run0Rows.map Grid.ofRows
private theorem box27029_7_gram15_run0_eq : (box27029_7_gram13_right.bind (run row27029Orientation.signs 32 0x319491b2b9629352b2818271214042303210b29642953295b9a395a392534231423021303210329593a495a354a1a341a43121b095baa3b8b2a7ba75a17593b4a4b3b431b031a3b871b5b043b4a1b781b451a451543181b353b1b431)) = box27029_7_gram15_run0 := by decide +kernel

private def box27029_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram15_run0.bind (run row27029Orientation.signs 14 0x319491b2b9629352b2818271214042303210b29642953295b9a395a3))).map Grid.toRows)
private def box27029_7_gram15_run32 : Option (Grid 12) := box27029_7_gram15_run32Rows.map Grid.ofRows
private theorem box27029_7_gram15_run32_eq : (box27029_7_gram15_run0.bind (run row27029Orientation.signs 14 0x319491b2b9629352b2818271214042303210b29642953295b9a395a3)) = box27029_7_gram15_run32 := by decide +kernel

private theorem box27029_7_gram15_run : box27029_7_gram13_right.bind (run row27029Orientation.signs 46 0x319491b2b9629352b2818271214042303210b29642953295b9a395a392534231423021303210329593a495a354a1a341a43121b095baa3b8b2a7ba75a17593b4a4b3b431b031a3b871b5b043b4a1b781b451a451543181b353b1b431) = box27029_7_gram15_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x319491b2b9629352b2818271214042303210b29642953295b9a395a392534231423021303210329593a495a354a1a341a43121b095baa3b8b2a7ba75a17593b4a4b3b431b031a3b871b5b043b4a1b781b451a451543181b353b1b431 box27029_7_gram15_run0_eq (box27029_7_gram15_run32_eq)

def box27029_7_gram15 : Tree 12 := .close 46 0x319491b2b9629352b2818271214042303210b29642953295b9a395a392534231423021303210329593a495a354a1a341a43121b095baa3b8b2a7ba75a17593b4a4b3b431b031a3b871b5b043b4a1b781b451a451543181b353b1b431
private theorem box27029_7_gram15_checked : box27029_7_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram15_run (by decide +kernel)

def box27029_7_gram13 : Tree 12 := .split 6 0xba75a175a1b571b5b781b751 3 11 (-79951793858137) box27029_7_gram14 box27029_7_gram15
private theorem box27029_7_gram13_checked : box27029_7_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram13_run box27029_7_gram13_left_eq box27029_7_gram13_right_eq box27029_7_gram14_checked box27029_7_gram15_checked

private def box27029_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_7_gram16_run0 : Option (Grid 12) := box27029_7_gram16_run0Rows.map Grid.ofRows
private theorem box27029_7_gram16_run0_eq : (box27029_7_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_7_gram16_run0 := by decide +kernel

private theorem box27029_7_gram16_run : box27029_7_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_7_gram16_run0 :=
  box27029_7_gram16_run0_eq

private def box27029_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram16_run0 0 0 3 11 (-79951793858137) false).map Grid.toRows)
private def box27029_7_gram16_left : Option (Grid 12) := box27029_7_gram16_leftRows.map Grid.ofRows
private theorem box27029_7_gram16_left_eq : splitChild? row27029Orientation.signs box27029_7_gram16_run0 0 0 3 11 (-79951793858137) false = box27029_7_gram16_left := by decide +kernel

private def box27029_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram16_run0 0 0 3 11 (-79951793858137) true).map Grid.toRows)
private def box27029_7_gram16_right : Option (Grid 12) := box27029_7_gram16_rightRows.map Grid.ofRows
private theorem box27029_7_gram16_right_eq : splitChild? row27029Orientation.signs box27029_7_gram16_run0 0 0 3 11 (-79951793858137) true = box27029_7_gram16_right := by decide +kernel

private def box27029_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram16_left.bind (run row27029Orientation.signs 4 0xa053a051a3b8b483))).map Grid.toRows)
private def box27029_7_gram17_run0 : Option (Grid 12) := box27029_7_gram17_run0Rows.map Grid.ofRows
private theorem box27029_7_gram17_run0_eq : (box27029_7_gram16_left.bind (run row27029Orientation.signs 4 0xa053a051a3b8b483)) = box27029_7_gram17_run0 := by decide +kernel

private theorem box27029_7_gram17_run : box27029_7_gram16_left.bind (run row27029Orientation.signs 4 0xa053a051a3b8b483) = box27029_7_gram17_run0 :=
  box27029_7_gram17_run0_eq

private def box27029_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram17_run0 0 0 1 11 (107744558910211) false).map Grid.toRows)
private def box27029_7_gram17_left : Option (Grid 12) := box27029_7_gram17_leftRows.map Grid.ofRows
private theorem box27029_7_gram17_left_eq : splitChild? row27029Orientation.signs box27029_7_gram17_run0 0 0 1 11 (107744558910211) false = box27029_7_gram17_left := by decide +kernel

private def box27029_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram17_run0 0 0 1 11 (107744558910211) true).map Grid.toRows)
private def box27029_7_gram17_right : Option (Grid 12) := box27029_7_gram17_rightRows.map Grid.ofRows
private theorem box27029_7_gram17_right_eq : splitChild? row27029Orientation.signs box27029_7_gram17_run0 0 0 1 11 (107744558910211) true = box27029_7_gram17_right := by decide +kernel

private def box27029_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram17_left.bind (run row27029Orientation.signs 11 0xa1b5ba43a143a341a4b884b3b4a0a1b5a0b1b431b031))).map Grid.toRows)
private def box27029_7_gram18_run0 : Option (Grid 12) := box27029_7_gram18_run0Rows.map Grid.ofRows
private theorem box27029_7_gram18_run0_eq : (box27029_7_gram17_left.bind (run row27029Orientation.signs 11 0xa1b5ba43a143a341a4b884b3b4a0a1b5a0b1b431b031)) = box27029_7_gram18_run0 := by decide +kernel

private theorem box27029_7_gram18_run : box27029_7_gram17_left.bind (run row27029Orientation.signs 11 0xa1b5ba43a143a341a4b884b3b4a0a1b5a0b1b431b031) = box27029_7_gram18_run0 :=
  box27029_7_gram18_run0_eq

def box27029_7_gram18 : Tree 12 := .close 11 0xa1b5ba43a143a341a4b884b3b4a0a1b5a0b1b431b031
private theorem box27029_7_gram18_checked : box27029_7_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram18_run (by decide +kernel)

private def box27029_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram17_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031))).map Grid.toRows)
private def box27029_7_gram19_run0 : Option (Grid 12) := box27029_7_gram19_run0Rows.map Grid.ofRows
private theorem box27029_7_gram19_run0_eq : (box27029_7_gram17_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031)) = box27029_7_gram19_run0 := by decide +kernel

private theorem box27029_7_gram19_run : box27029_7_gram17_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031) = box27029_7_gram19_run0 :=
  box27029_7_gram19_run0_eq

def box27029_7_gram19 : Tree 12 := .close 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031
private theorem box27029_7_gram19_checked : box27029_7_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram19_run (by decide +kernel)

def box27029_7_gram17 : Tree 12 := .split 4 0xa053a051a3b8b483 1 11 (107744558910211) box27029_7_gram18 box27029_7_gram19
private theorem box27029_7_gram17_checked : box27029_7_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram17_run box27029_7_gram17_left_eq box27029_7_gram17_right_eq box27029_7_gram18_checked box27029_7_gram19_checked

private def box27029_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram16_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_7_gram20_run0 : Option (Grid 12) := box27029_7_gram20_run0Rows.map Grid.ofRows
private theorem box27029_7_gram20_run0_eq : (box27029_7_gram16_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_7_gram20_run0 := by decide +kernel

private theorem box27029_7_gram20_run : box27029_7_gram16_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_7_gram20_run0 :=
  box27029_7_gram20_run0_eq

private def box27029_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram20_run0 0 0 1 11 (107744558910211) false).map Grid.toRows)
private def box27029_7_gram20_left : Option (Grid 12) := box27029_7_gram20_leftRows.map Grid.ofRows
private theorem box27029_7_gram20_left_eq : splitChild? row27029Orientation.signs box27029_7_gram20_run0 0 0 1 11 (107744558910211) false = box27029_7_gram20_left := by decide +kernel

private def box27029_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram20_run0 0 0 1 11 (107744558910211) true).map Grid.toRows)
private def box27029_7_gram20_right : Option (Grid 12) := box27029_7_gram20_rightRows.map Grid.ofRows
private theorem box27029_7_gram20_right_eq : splitChild? row27029Orientation.signs box27029_7_gram20_run0 0 0 1 11 (107744558910211) true = box27029_7_gram20_right := by decide +kernel

private def box27029_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram20_left.bind (run row27029Orientation.signs 32 0x92b6b9a39253b281827121303295ba7593a49354a4b395a3b753a3b873a5ba75a3b495a4a4b3b751a341321071b5ba7593b4a4b3b781a341b431a4b021b0b4105410a1b881b3b253a05353b150b1b751b451b031))).map Grid.toRows)
private def box27029_7_gram21_run0 : Option (Grid 12) := box27029_7_gram21_run0Rows.map Grid.ofRows
private theorem box27029_7_gram21_run0_eq : (box27029_7_gram20_left.bind (run row27029Orientation.signs 32 0x92b6b9a39253b281827121303295ba7593a49354a4b395a3b753a3b873a5ba75a3b495a4a4b3b751a341321071b5ba7593b4a4b3b781a341b431a4b021b0b4105410a1b881b3b253a05353b150b1b751b451b031)) = box27029_7_gram21_run0 := by decide +kernel

private def box27029_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram21_run0.bind (run row27029Orientation.signs 10 0x92b6b9a39253b281827121303295ba7593a49354))).map Grid.toRows)
private def box27029_7_gram21_run32 : Option (Grid 12) := box27029_7_gram21_run32Rows.map Grid.ofRows
private theorem box27029_7_gram21_run32_eq : (box27029_7_gram21_run0.bind (run row27029Orientation.signs 10 0x92b6b9a39253b281827121303295ba7593a49354)) = box27029_7_gram21_run32 := by decide +kernel

private theorem box27029_7_gram21_run : box27029_7_gram20_left.bind (run row27029Orientation.signs 42 0x92b6b9a39253b281827121303295ba7593a49354a4b395a3b753a3b873a5ba75a3b495a4a4b3b751a341321071b5ba7593b4a4b3b781a341b431a4b021b0b4105410a1b881b3b253a05353b150b1b751b451b031) = box27029_7_gram21_run32 :=
  run_from_eq row27029Orientation.signs 32 10 0x92b6b9a39253b281827121303295ba7593a49354a4b395a3b753a3b873a5ba75a3b495a4a4b3b751a341321071b5ba7593b4a4b3b781a341b431a4b021b0b4105410a1b881b3b253a05353b150b1b751b451b031 box27029_7_gram21_run0_eq (box27029_7_gram21_run32_eq)

def box27029_7_gram21 : Tree 12 := .close 42 0x92b6b9a39253b281827121303295ba7593a49354a4b395a3b753a3b873a5ba75a3b495a4a4b3b751a341321071b5ba7593b4a4b3b781a341b431a4b021b0b4105410a1b881b3b253a05353b150b1b751b451b031
private theorem box27029_7_gram21_checked : box27029_7_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram21_run (by decide +kernel)

private def box27029_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram20_right.bind (run row27029Orientation.signs 15 0xa1b5ba43a143a3b4a341a4b884b3b431b410b031b05353b150b1b431b031))).map Grid.toRows)
private def box27029_7_gram22_run0 : Option (Grid 12) := box27029_7_gram22_run0Rows.map Grid.ofRows
private theorem box27029_7_gram22_run0_eq : (box27029_7_gram20_right.bind (run row27029Orientation.signs 15 0xa1b5ba43a143a3b4a341a4b884b3b431b410b031b05353b150b1b431b031)) = box27029_7_gram22_run0 := by decide +kernel

private theorem box27029_7_gram22_run : box27029_7_gram20_right.bind (run row27029Orientation.signs 15 0xa1b5ba43a143a3b4a341a4b884b3b431b410b031b05353b150b1b431b031) = box27029_7_gram22_run0 :=
  box27029_7_gram22_run0_eq

def box27029_7_gram22 : Tree 12 := .close 15 0xa1b5ba43a143a3b4a341a4b884b3b431b410b031b05353b150b1b431b031
private theorem box27029_7_gram22_checked : box27029_7_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram22_run (by decide +kernel)

def box27029_7_gram20 : Tree 12 := .split 1 0xa3b8 1 11 (107744558910211) box27029_7_gram21 box27029_7_gram22
private theorem box27029_7_gram20_checked : box27029_7_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram20_run box27029_7_gram20_left_eq box27029_7_gram20_right_eq box27029_7_gram21_checked box27029_7_gram22_checked

def box27029_7_gram16 : Tree 12 := .split 1 0xb051 3 11 (-79951793858137) box27029_7_gram17 box27029_7_gram20
private theorem box27029_7_gram16_checked : box27029_7_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram16_run box27029_7_gram16_left_eq box27029_7_gram16_right_eq box27029_7_gram17_checked box27029_7_gram20_checked

def box27029_7_gram12 : Tree 12 := .split 1 0xa3b5 1 11 (96744690967571) box27029_7_gram13 box27029_7_gram16
private theorem box27029_7_gram12_checked : box27029_7_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram12_run box27029_7_gram12_left_eq box27029_7_gram12_right_eq box27029_7_gram13_checked box27029_7_gram16_checked

private theorem box27029_7_gram23_run : box27029_7_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_7_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_7_gram11_right

private def box27029_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram11_right 0 0 1 11 (96744690967571) false).map Grid.toRows)
private def box27029_7_gram23_left : Option (Grid 12) := box27029_7_gram23_leftRows.map Grid.ofRows
private theorem box27029_7_gram23_left_eq : splitChild? row27029Orientation.signs box27029_7_gram11_right 0 0 1 11 (96744690967571) false = box27029_7_gram23_left := by decide +kernel

private def box27029_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram11_right 0 0 1 11 (96744690967571) true).map Grid.toRows)
private def box27029_7_gram23_right : Option (Grid 12) := box27029_7_gram23_rightRows.map Grid.ofRows
private theorem box27029_7_gram23_right_eq : splitChild? row27029Orientation.signs box27029_7_gram11_right 0 0 1 11 (96744690967571) true = box27029_7_gram23_right := by decide +kernel

private def box27029_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram23_left.bind (run row27029Orientation.signs 20 0xa3b8ba75a17593b4b751b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031))).map Grid.toRows)
private def box27029_7_gram24_run0 : Option (Grid 12) := box27029_7_gram24_run0Rows.map Grid.ofRows
private theorem box27029_7_gram24_run0_eq : (box27029_7_gram23_left.bind (run row27029Orientation.signs 20 0xa3b8ba75a17593b4b751b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031)) = box27029_7_gram24_run0 := by decide +kernel

private theorem box27029_7_gram24_run : box27029_7_gram23_left.bind (run row27029Orientation.signs 20 0xa3b8ba75a17593b4b751b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031) = box27029_7_gram24_run0 :=
  box27029_7_gram24_run0_eq

private def box27029_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram24_run0 0 0 3 11 (-40748332267899) false).map Grid.toRows)
private def box27029_7_gram24_left : Option (Grid 12) := box27029_7_gram24_leftRows.map Grid.ofRows
private theorem box27029_7_gram24_left_eq : splitChild? row27029Orientation.signs box27029_7_gram24_run0 0 0 3 11 (-40748332267899) false = box27029_7_gram24_left := by decide +kernel

private def box27029_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram24_run0 0 0 3 11 (-40748332267899) true).map Grid.toRows)
private def box27029_7_gram24_right : Option (Grid 12) := box27029_7_gram24_rightRows.map Grid.ofRows
private theorem box27029_7_gram24_right_eq : splitChild? row27029Orientation.signs box27029_7_gram24_run0 0 0 3 11 (-40748332267899) true = box27029_7_gram24_right := by decide +kernel

private def box27029_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram24_left.bind (run row27029Orientation.signs 28 0x549295424231214095ba42a992b6ba75b9a3a25392534253b781321095baa4b8a3b893b484b381b3b943a3b153b132b14251b43121b05410))).map Grid.toRows)
private def box27029_7_gram25_run0 : Option (Grid 12) := box27029_7_gram25_run0Rows.map Grid.ofRows
private theorem box27029_7_gram25_run0_eq : (box27029_7_gram24_left.bind (run row27029Orientation.signs 28 0x549295424231214095ba42a992b6ba75b9a3a25392534253b781321095baa4b8a3b893b484b381b3b943a3b153b132b14251b43121b05410)) = box27029_7_gram25_run0 := by decide +kernel

private theorem box27029_7_gram25_run : box27029_7_gram24_left.bind (run row27029Orientation.signs 28 0x549295424231214095ba42a992b6ba75b9a3a25392534253b781321095baa4b8a3b893b484b381b3b943a3b153b132b14251b43121b05410) = box27029_7_gram25_run0 :=
  box27029_7_gram25_run0_eq

def box27029_7_gram25 : Tree 12 := .close 28 0x549295424231214095ba42a992b6ba75b9a3a25392534253b781321095baa4b8a3b893b484b381b3b943a3b153b132b14251b43121b05410
private theorem box27029_7_gram25_checked : box27029_7_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram25_run (by decide +kernel)

private def box27029_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram24_right.bind (run row27029Orientation.signs 24 0x42a992b692549253b943a451a2514231423021305410b210321095ba42b693b4b94332b150b1b431b231b03121b03210))).map Grid.toRows)
private def box27029_7_gram26_run0 : Option (Grid 12) := box27029_7_gram26_run0Rows.map Grid.ofRows
private theorem box27029_7_gram26_run0_eq : (box27029_7_gram24_right.bind (run row27029Orientation.signs 24 0x42a992b692549253b943a451a2514231423021305410b210321095ba42b693b4b94332b150b1b431b231b03121b03210)) = box27029_7_gram26_run0 := by decide +kernel

private theorem box27029_7_gram26_run : box27029_7_gram24_right.bind (run row27029Orientation.signs 24 0x42a992b692549253b943a451a2514231423021305410b210321095ba42b693b4b94332b150b1b431b231b03121b03210) = box27029_7_gram26_run0 :=
  box27029_7_gram26_run0_eq

def box27029_7_gram26 : Tree 12 := .close 24 0x42a992b692549253b943a451a2514231423021305410b210321095ba42b693b4b94332b150b1b431b231b03121b03210
private theorem box27029_7_gram26_checked : box27029_7_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram26_run (by decide +kernel)

def box27029_7_gram24 : Tree 12 := .split 20 0xa3b8ba75a17593b4b751b251b051b431502121b0b210b2a7a1b571b550b1b781b751b451b051b031 3 11 (-40748332267899) box27029_7_gram25 box27029_7_gram26
private theorem box27029_7_gram24_checked : box27029_7_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram24_run box27029_7_gram24_left_eq box27029_7_gram24_right_eq box27029_7_gram25_checked box27029_7_gram26_checked

private def box27029_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram23_right.bind (run row27029Orientation.signs 3 0x61b5b451b051))).map Grid.toRows)
private def box27029_7_gram27_run0 : Option (Grid 12) := box27029_7_gram27_run0Rows.map Grid.ofRows
private theorem box27029_7_gram27_run0_eq : (box27029_7_gram23_right.bind (run row27029Orientation.signs 3 0x61b5b451b051)) = box27029_7_gram27_run0 := by decide +kernel

private theorem box27029_7_gram27_run : box27029_7_gram23_right.bind (run row27029Orientation.signs 3 0x61b5b451b051) = box27029_7_gram27_run0 :=
  box27029_7_gram27_run0_eq

private def box27029_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram27_run0 0 0 3 11 (-40748332267899) false).map Grid.toRows)
private def box27029_7_gram27_left : Option (Grid 12) := box27029_7_gram27_leftRows.map Grid.ofRows
private theorem box27029_7_gram27_left_eq : splitChild? row27029Orientation.signs box27029_7_gram27_run0 0 0 3 11 (-40748332267899) false = box27029_7_gram27_left := by decide +kernel

private def box27029_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram27_run0 0 0 3 11 (-40748332267899) true).map Grid.toRows)
private def box27029_7_gram27_right : Option (Grid 12) := box27029_7_gram27_rightRows.map Grid.ofRows
private theorem box27029_7_gram27_right_eq : splitChild? row27029Orientation.signs box27029_7_gram27_run0 0 0 3 11 (-40748332267899) true = box27029_7_gram27_right := by decide +kernel

private def box27029_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram27_left.bind (run row27029Orientation.signs 3 0x4210b430b031))).map Grid.toRows)
private def box27029_7_gram28_run0 : Option (Grid 12) := box27029_7_gram28_run0Rows.map Grid.ofRows
private theorem box27029_7_gram28_run0_eq : (box27029_7_gram27_left.bind (run row27029Orientation.signs 3 0x4210b430b031)) = box27029_7_gram28_run0 := by decide +kernel

private theorem box27029_7_gram28_run : box27029_7_gram27_left.bind (run row27029Orientation.signs 3 0x4210b430b031) = box27029_7_gram28_run0 :=
  box27029_7_gram28_run0_eq

private def box27029_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram28_run0 0 0 1 11 (107744558910211) false).map Grid.toRows)
private def box27029_7_gram28_left : Option (Grid 12) := box27029_7_gram28_leftRows.map Grid.ofRows
private theorem box27029_7_gram28_left_eq : splitChild? row27029Orientation.signs box27029_7_gram28_run0 0 0 1 11 (107744558910211) false = box27029_7_gram28_left := by decide +kernel

private def box27029_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram28_run0 0 0 1 11 (107744558910211) true).map Grid.toRows)
private def box27029_7_gram28_right : Option (Grid 12) := box27029_7_gram28_rightRows.map Grid.ofRows
private theorem box27029_7_gram28_right_eq : splitChild? row27029Orientation.signs box27029_7_gram28_run0 0 0 1 11 (107744558910211) true = box27029_7_gram28_right := by decide +kernel

private def box27029_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram28_left.bind (run row27029Orientation.signs 32 0xb953b943935295429532324142312140321095ba92b642b693b4b9a3a3b142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b4a394b9438043a3b173b1b7818271b75121b0b21093b484b354b381b3b25353b1b431b031))).map Grid.toRows)
private def box27029_7_gram29_run0 : Option (Grid 12) := box27029_7_gram29_run0Rows.map Grid.ofRows
private theorem box27029_7_gram29_run0_eq : (box27029_7_gram28_left.bind (run row27029Orientation.signs 32 0xb953b943935295429532324142312140321095ba92b642b693b4b9a3a3b142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b4a394b9438043a3b173b1b7818271b75121b0b21093b484b354b381b3b25353b1b431b031)) = box27029_7_gram29_run0 := by decide +kernel

private def box27029_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram29_run0.bind (run row27029Orientation.signs 12 0xb953b943935295429532324142312140321095ba92b642b6))).map Grid.toRows)
private def box27029_7_gram29_run32 : Option (Grid 12) := box27029_7_gram29_run32Rows.map Grid.ofRows
private theorem box27029_7_gram29_run32_eq : (box27029_7_gram29_run0.bind (run row27029Orientation.signs 12 0xb953b943935295429532324142312140321095ba92b642b6)) = box27029_7_gram29_run32 := by decide +kernel

private theorem box27029_7_gram29_run : box27029_7_gram28_left.bind (run row27029Orientation.signs 44 0xb953b943935295429532324142312140321095ba92b642b693b4b9a3a3b142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b4a394b9438043a3b173b1b7818271b75121b0b21093b484b354b381b3b25353b1b431b031) = box27029_7_gram29_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0xb953b943935295429532324142312140321095ba92b642b693b4b9a3a3b142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b4a394b9438043a3b173b1b7818271b75121b0b21093b484b354b381b3b25353b1b431b031 box27029_7_gram29_run0_eq (box27029_7_gram29_run32_eq)

def box27029_7_gram29 : Tree 12 := .close 44 0xb953b943935295429532324142312140321095ba92b642b693b4b9a3a3b142312180321064a9a4b8a3b8a1b8a3b773b5ba7593b4a394b9438043a3b173b1b7818271b75121b0b21093b484b354b381b3b25353b1b431b031
private theorem box27029_7_gram29_checked : box27029_7_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram29_run (by decide +kernel)

private def box27029_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram28_right.bind (run row27029Orientation.signs 32 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b253827121803210a3b8a3b4ba5382712180a3b8ba75a3b4b781a3b7a3b573b571b5ba75b7818271a39481b38143804321b064a9a4b893b484b3b25354b153b1b431b031))).map Grid.toRows)
private def box27029_7_gram30_run0 : Option (Grid 12) := box27029_7_gram30_run0Rows.map Grid.ofRows
private theorem box27029_7_gram30_run0_eq : (box27029_7_gram28_right.bind (run row27029Orientation.signs 32 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b253827121803210a3b8a3b4ba5382712180a3b8ba75a3b4b781a3b7a3b573b571b5ba75b7818271a39481b38143804321b064a9a4b893b484b3b25354b153b1b431b031)) = box27029_7_gram30_run0 := by decide +kernel

private def box27029_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram30_run0.bind (run row27029Orientation.signs 24 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b2538271))).map Grid.toRows)
private def box27029_7_gram30_run32 : Option (Grid 12) := box27029_7_gram30_run32Rows.map Grid.ofRows
private theorem box27029_7_gram30_run32_eq : (box27029_7_gram30_run0.bind (run row27029Orientation.signs 24 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b2538271)) = box27029_7_gram30_run32 := by decide +kernel

private theorem box27029_7_gram30_run : box27029_7_gram28_right.bind (run row27029Orientation.signs 56 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b253827121803210a3b8a3b4ba5382712180a3b8ba75a3b4b781a3b7a3b573b571b5ba75b7818271a39481b38143804321b064a9a4b893b484b3b25354b153b1b431b031) = box27029_7_gram30_run32 :=
  run_from_eq row27029Orientation.signs 32 24 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b253827121803210a3b8a3b4ba5382712180a3b8ba75a3b4b781a3b7a3b573b571b5ba75b7818271a39481b38143804321b064a9a4b893b484b3b25354b153b1b431b031 box27029_7_gram30_run0_eq (box27029_7_gram30_run32_eq)

def box27029_7_gram30 : Tree 12 := .close 56 0x42a992b69253b9439352321092b693549254b9a395a3b253925342312180321095baa3b842b6a3b4b9a3ba53b253827121803210a3b8a3b4ba5382712180a3b8ba75a3b4b781a3b7a3b573b571b5ba75b7818271a39481b38143804321b064a9a4b893b484b3b25354b153b1b431b031
private theorem box27029_7_gram30_checked : box27029_7_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram30_run (by decide +kernel)

def box27029_7_gram28 : Tree 12 := .split 3 0x4210b430b031 1 11 (107744558910211) box27029_7_gram29 box27029_7_gram30
private theorem box27029_7_gram28_checked : box27029_7_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram28_run box27029_7_gram28_left_eq box27029_7_gram28_right_eq box27029_7_gram29_checked box27029_7_gram30_checked

private def box27029_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram27_right.bind (run row27029Orientation.signs 24 0x218082b33210218082b33210218093b482b3328032104283804321b0b21063b484b382b380b3b253605250b1b431b031))).map Grid.toRows)
private def box27029_7_gram31_run0 : Option (Grid 12) := box27029_7_gram31_run0Rows.map Grid.ofRows
private theorem box27029_7_gram31_run0_eq : (box27029_7_gram27_right.bind (run row27029Orientation.signs 24 0x218082b33210218082b33210218093b482b3328032104283804321b0b21063b484b382b380b3b253605250b1b431b031)) = box27029_7_gram31_run0 := by decide +kernel

private theorem box27029_7_gram31_run : box27029_7_gram27_right.bind (run row27029Orientation.signs 24 0x218082b33210218082b33210218093b482b3328032104283804321b0b21063b484b382b380b3b253605250b1b431b031) = box27029_7_gram31_run0 :=
  box27029_7_gram31_run0_eq

private def box27029_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram31_run0 0 0 1 11 (107744558910211) false).map Grid.toRows)
private def box27029_7_gram31_left : Option (Grid 12) := box27029_7_gram31_leftRows.map Grid.ofRows
private theorem box27029_7_gram31_left_eq : splitChild? row27029Orientation.signs box27029_7_gram31_run0 0 0 1 11 (107744558910211) false = box27029_7_gram31_left := by decide +kernel

private def box27029_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_7_gram31_run0 0 0 1 11 (107744558910211) true).map Grid.toRows)
private def box27029_7_gram31_right : Option (Grid 12) := box27029_7_gram31_rightRows.map Grid.ofRows
private theorem box27029_7_gram31_right_eq : splitChild? row27029Orientation.signs box27029_7_gram31_run0 0 0 1 11 (107744558910211) true = box27029_7_gram31_right := by decide +kernel

private def box27029_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram31_left.bind (run row27029Orientation.signs 27 0x42b992b6b29692b4b294b9639253b943635232b14231218092b642b693b463b465b382b3b94365b153b1b251b43161b06320b2103210))).map Grid.toRows)
private def box27029_7_gram32_run0 : Option (Grid 12) := box27029_7_gram32_run0Rows.map Grid.ofRows
private theorem box27029_7_gram32_run0_eq : (box27029_7_gram31_left.bind (run row27029Orientation.signs 27 0x42b992b6b29692b4b294b9639253b943635232b14231218092b642b693b463b465b382b3b94365b153b1b251b43161b06320b2103210)) = box27029_7_gram32_run0 := by decide +kernel

private theorem box27029_7_gram32_run : box27029_7_gram31_left.bind (run row27029Orientation.signs 27 0x42b992b6b29692b4b294b9639253b943635232b14231218092b642b693b463b465b382b3b94365b153b1b251b43161b06320b2103210) = box27029_7_gram32_run0 :=
  box27029_7_gram32_run0_eq

def box27029_7_gram32 : Tree 12 := .close 27 0x42b992b6b29692b4b294b9639253b943635232b14231218092b642b693b463b465b382b3b94365b153b1b251b43161b06320b2103210
private theorem box27029_7_gram32_checked : box27029_7_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram32_run (by decide +kernel)

private def box27029_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram31_right.bind (run row27029Orientation.signs 32 0x321032b993b692b6b29693b4b29492b3b963b9436352423121b0321092b6b26593b465b3b963b943635221806320b21093b463b465b382b3b253b943605265b153b150b1b431b03161b063203210))).map Grid.toRows)
private def box27029_7_gram33_run0 : Option (Grid 12) := box27029_7_gram33_run0Rows.map Grid.ofRows
private theorem box27029_7_gram33_run0_eq : (box27029_7_gram31_right.bind (run row27029Orientation.signs 32 0x321032b993b692b6b29693b4b29492b3b963b9436352423121b0321092b6b26593b465b3b963b943635221806320b21093b463b465b382b3b253b943605265b153b150b1b431b03161b063203210)) = box27029_7_gram33_run0 := by decide +kernel

private def box27029_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram33_run0.bind (run row27029Orientation.signs 7 0x321032b993b692b6b29693b4b294))).map Grid.toRows)
private def box27029_7_gram33_run32 : Option (Grid 12) := box27029_7_gram33_run32Rows.map Grid.ofRows
private theorem box27029_7_gram33_run32_eq : (box27029_7_gram33_run0.bind (run row27029Orientation.signs 7 0x321032b993b692b6b29693b4b294)) = box27029_7_gram33_run32 := by decide +kernel

private theorem box27029_7_gram33_run : box27029_7_gram31_right.bind (run row27029Orientation.signs 39 0x321032b993b692b6b29693b4b29492b3b963b9436352423121b0321092b6b26593b465b3b963b943635221806320b21093b463b465b382b3b253b943605265b153b150b1b431b03161b063203210) = box27029_7_gram33_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x321032b993b692b6b29693b4b29492b3b963b9436352423121b0321092b6b26593b465b3b963b943635221806320b21093b463b465b382b3b253b943605265b153b150b1b431b03161b063203210 box27029_7_gram33_run0_eq (box27029_7_gram33_run32_eq)

def box27029_7_gram33 : Tree 12 := .close 39 0x321032b993b692b6b29693b4b29492b3b963b9436352423121b0321092b6b26593b465b3b963b943635221806320b21093b463b465b382b3b253b943605265b153b150b1b431b03161b063203210
private theorem box27029_7_gram33_checked : box27029_7_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box27029_7_gram33_run (by decide +kernel)

def box27029_7_gram31 : Tree 12 := .split 24 0x218082b33210218082b33210218093b482b3328032104283804321b0b21063b484b382b380b3b253605250b1b431b031 1 11 (107744558910211) box27029_7_gram32 box27029_7_gram33
private theorem box27029_7_gram31_checked : box27029_7_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram31_run box27029_7_gram31_left_eq box27029_7_gram31_right_eq box27029_7_gram32_checked box27029_7_gram33_checked

def box27029_7_gram27 : Tree 12 := .split 3 0x61b5b451b051 3 11 (-40748332267899) box27029_7_gram28 box27029_7_gram31
private theorem box27029_7_gram27_checked : box27029_7_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram27_run box27029_7_gram27_left_eq box27029_7_gram27_right_eq box27029_7_gram28_checked box27029_7_gram31_checked

def box27029_7_gram23 : Tree 12 := .split 0 0x0 1 11 (96744690967571) box27029_7_gram24 box27029_7_gram27
private theorem box27029_7_gram23_checked : box27029_7_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram23_run box27029_7_gram23_left_eq box27029_7_gram23_right_eq box27029_7_gram24_checked box27029_7_gram27_checked

def box27029_7_gram11 : Tree 12 := .split 1 0xb051 3 11 (-60350063063018) box27029_7_gram12 box27029_7_gram23
private theorem box27029_7_gram11_checked : box27029_7_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram11_run box27029_7_gram11_left_eq box27029_7_gram11_right_eq box27029_7_gram12_checked box27029_7_gram23_checked

def box27029_7_gram9 : Tree 12 := .split 0 0x0 1 11 (74744955082290) box27029_7_gram10 box27029_7_gram11
private theorem box27029_7_gram9_checked : box27029_7_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram9_run box27029_7_gram9_left_eq box27029_7_gram9_right_eq box27029_7_gram10_checked box27029_7_gram11_checked

def box27029_7_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-99553524653256) box27029_7_gram2 box27029_7_gram9
theorem box27029_7_gram1_checked : box27029_7_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_7_gram1_run box27029_7_gram1_left_eq box27029_7_gram1_right_eq box27029_7_gram2_checked box27029_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
