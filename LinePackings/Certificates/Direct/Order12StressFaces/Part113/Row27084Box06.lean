module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27084_6_start : Option (Grid 12) := box27084_6_startRows.map Grid.ofRows
private theorem box27084_6_start_eq : (some (angleStart row27084Pattern row27084Cuts (206004498580110, 206373934487043))) = box27084_6_start := by decide +kernel

private def box27084_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_start.bind (run row27084Orientation.signs 15 0xa253b98282913210215064974297a5b3a043b05260529041903150212150))).map Grid.toRows)
private def box27084_6_gram0_run0 : Option (Grid 12) := box27084_6_gram0_run0Rows.map Grid.ofRows
private theorem box27084_6_gram0_run0_eq : (box27084_6_start.bind (run row27084Orientation.signs 15 0xa253b98282913210215064974297a5b3a043b05260529041903150212150)) = box27084_6_gram0_run0 := by decide +kernel

private theorem box27084_6_gram0_run : box27084_6_start.bind (run row27084Orientation.signs 15 0xa253b98282913210215064974297a5b3a043b05260529041903150212150) = box27084_6_gram0_run0 :=
  box27084_6_gram0_run0_eq

private def box27084_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram0_run0 0 0 0 6 (114711474842879) false).map Grid.toRows)
private def box27084_6_gram0_left : Option (Grid 12) := box27084_6_gram0_leftRows.map Grid.ofRows
private theorem box27084_6_gram0_left_eq : splitChild? row27084Orientation.signs box27084_6_gram0_run0 0 0 0 6 (114711474842879) false = box27084_6_gram0_left := by decide +kernel

private def box27084_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram0_run0 0 0 0 6 (114711474842879) true).map Grid.toRows)
private def box27084_6_gram0_right : Option (Grid 12) := box27084_6_gram0_rightRows.map Grid.ofRows
private theorem box27084_6_gram0_right_eq : splitChild? row27084Orientation.signs box27084_6_gram0_run0 0 0 0 6 (114711474842879) true = box27084_6_gram0_right := by decide +kernel

private def box27084_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram0_left.bind (run row27084Orientation.signs 5 0xb98282912190a0629062))).map Grid.toRows)
private def box27084_6_gram1_run0 : Option (Grid 12) := box27084_6_gram1_run0Rows.map Grid.ofRows
private theorem box27084_6_gram1_run0_eq : (box27084_6_gram0_left.bind (run row27084Orientation.signs 5 0xb98282912190a0629062)) = box27084_6_gram1_run0 := by decide +kernel

private theorem box27084_6_gram1_run : box27084_6_gram0_left.bind (run row27084Orientation.signs 5 0xb98282912190a0629062) = box27084_6_gram1_run0 :=
  box27084_6_gram1_run0_eq

private def box27084_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram1_run0 0 0 4 6 (-121260457671213) false).map Grid.toRows)
private def box27084_6_gram1_left : Option (Grid 12) := box27084_6_gram1_leftRows.map Grid.ofRows
private theorem box27084_6_gram1_left_eq : splitChild? row27084Orientation.signs box27084_6_gram1_run0 0 0 4 6 (-121260457671213) false = box27084_6_gram1_left := by decide +kernel

private def box27084_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram1_run0 0 0 4 6 (-121260457671213) true).map Grid.toRows)
private def box27084_6_gram1_right : Option (Grid 12) := box27084_6_gram1_rightRows.map Grid.ofRows
private theorem box27084_6_gram1_right_eq : splitChild? row27084Orientation.signs box27084_6_gram1_run0 0 0 4 6 (-121260457671213) true = box27084_6_gram1_right := by decide +kernel

private def box27084_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram1_left.bind (run row27084Orientation.signs 12 0x90649081649080ba90b6b09660a4b0a3b043a062b4966094))).map Grid.toRows)
private def box27084_6_gram2_run0 : Option (Grid 12) := box27084_6_gram2_run0Rows.map Grid.ofRows
private theorem box27084_6_gram2_run0_eq : (box27084_6_gram1_left.bind (run row27084Orientation.signs 12 0x90649081649080ba90b6b09660a4b0a3b043a062b4966094)) = box27084_6_gram2_run0 := by decide +kernel

private theorem box27084_6_gram2_run : box27084_6_gram1_left.bind (run row27084Orientation.signs 12 0x90649081649080ba90b6b09660a4b0a3b043a062b4966094) = box27084_6_gram2_run0 :=
  box27084_6_gram2_run0_eq

def box27084_6_gram2 : Tree 12 := .close 12 0x90649081649080ba90b6b09660a4b0a3b043a062b4966094
private theorem box27084_6_gram2_checked : box27084_6_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27084_6_gram2_run (by decide +kernel)

private def box27084_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram1_right.bind (run row27084Orientation.signs 7 0xa940a92090a6a09690a4a094a964))).map Grid.toRows)
private def box27084_6_gram3_run0 : Option (Grid 12) := box27084_6_gram3_run0Rows.map Grid.ofRows
private theorem box27084_6_gram3_run0_eq : (box27084_6_gram1_right.bind (run row27084Orientation.signs 7 0xa940a92090a6a09690a4a094a964)) = box27084_6_gram3_run0 := by decide +kernel

private theorem box27084_6_gram3_run : box27084_6_gram1_right.bind (run row27084Orientation.signs 7 0xa940a92090a6a09690a4a094a964) = box27084_6_gram3_run0 :=
  box27084_6_gram3_run0_eq

def box27084_6_gram3 : Tree 12 := .close 7 0xa940a92090a6a09690a4a094a964
private theorem box27084_6_gram3_checked : box27084_6_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27084_6_gram3_run (by decide +kernel)

def box27084_6_gram1 : Tree 12 := .split 5 0xb98282912190a0629062 4 6 (-121260457671213) box27084_6_gram2 box27084_6_gram3
private theorem box27084_6_gram1_checked : box27084_6_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27084_6_gram1_run box27084_6_gram1_left_eq box27084_6_gram1_right_eq box27084_6_gram2_checked box27084_6_gram3_checked

private def box27084_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram0_right.bind (run row27084Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27084_6_gram4_run0 : Option (Grid 12) := box27084_6_gram4_run0Rows.map Grid.ofRows
private theorem box27084_6_gram4_run0_eq : (box27084_6_gram0_right.bind (run row27084Orientation.signs 1 0x6120)) = box27084_6_gram4_run0 := by decide +kernel

private theorem box27084_6_gram4_run : box27084_6_gram0_right.bind (run row27084Orientation.signs 1 0x6120) = box27084_6_gram4_run0 :=
  box27084_6_gram4_run0_eq

private def box27084_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram4_run0 0 0 4 6 (-121260457671213) false).map Grid.toRows)
private def box27084_6_gram4_left : Option (Grid 12) := box27084_6_gram4_leftRows.map Grid.ofRows
private theorem box27084_6_gram4_left_eq : splitChild? row27084Orientation.signs box27084_6_gram4_run0 0 0 4 6 (-121260457671213) false = box27084_6_gram4_left := by decide +kernel

private def box27084_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram4_run0 0 0 4 6 (-121260457671213) true).map Grid.toRows)
private def box27084_6_gram4_right : Option (Grid 12) := box27084_6_gram4_rightRows.map Grid.ofRows
private theorem box27084_6_gram4_right_eq : splitChild? row27084Orientation.signs box27084_6_gram4_run0 0 0 4 6 (-121260457671213) true = box27084_6_gram4_right := by decide +kernel

private def box27084_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram4_left.bind (run row27084Orientation.signs 3 0xb04342a6b496))).map Grid.toRows)
private def box27084_6_gram5_run0 : Option (Grid 12) := box27084_6_gram5_run0Rows.map Grid.ofRows
private theorem box27084_6_gram5_run0_eq : (box27084_6_gram4_left.bind (run row27084Orientation.signs 3 0xb04342a6b496)) = box27084_6_gram5_run0 := by decide +kernel

private theorem box27084_6_gram5_run : box27084_6_gram4_left.bind (run row27084Orientation.signs 3 0xb04342a6b496) = box27084_6_gram5_run0 :=
  box27084_6_gram5_run0_eq

private def box27084_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram5_run0 0 0 0 6 (160542704664961) false).map Grid.toRows)
private def box27084_6_gram5_left : Option (Grid 12) := box27084_6_gram5_leftRows.map Grid.ofRows
private theorem box27084_6_gram5_left_eq : splitChild? row27084Orientation.signs box27084_6_gram5_run0 0 0 0 6 (160542704664961) false = box27084_6_gram5_left := by decide +kernel

private def box27084_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram5_run0 0 0 0 6 (160542704664961) true).map Grid.toRows)
private def box27084_6_gram5_right : Option (Grid 12) := box27084_6_gram5_rightRows.map Grid.ofRows
private theorem box27084_6_gram5_right_eq : splitChild? row27084Orientation.signs box27084_6_gram5_run0 0 0 0 6 (160542704664961) true = box27084_6_gram5_right := by decide +kernel

private def box27084_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram5_left.bind (run row27084Orientation.signs 16 0xb9a8ba98b9868691a940a9b890b661a4b9a39321a940a140a13090b6b0a3a062))).map Grid.toRows)
private def box27084_6_gram6_run0 : Option (Grid 12) := box27084_6_gram6_run0Rows.map Grid.ofRows
private theorem box27084_6_gram6_run0_eq : (box27084_6_gram5_left.bind (run row27084Orientation.signs 16 0xb9a8ba98b9868691a940a9b890b661a4b9a39321a940a140a13090b6b0a3a062)) = box27084_6_gram6_run0 := by decide +kernel

private theorem box27084_6_gram6_run : box27084_6_gram5_left.bind (run row27084Orientation.signs 16 0xb9a8ba98b9868691a940a9b890b661a4b9a39321a940a140a13090b6b0a3a062) = box27084_6_gram6_run0 :=
  box27084_6_gram6_run0_eq

def box27084_6_gram6 : Tree 12 := .close 16 0xb9a8ba98b9868691a940a9b890b661a4b9a39321a940a140a13090b6b0a3a062
private theorem box27084_6_gram6_checked : box27084_6_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27084_6_gram6_run (by decide +kernel)

private def box27084_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram5_right.bind (run row27084Orientation.signs 5 0x42313210216061406120))).map Grid.toRows)
private def box27084_6_gram7_run0 : Option (Grid 12) := box27084_6_gram7_run0Rows.map Grid.ofRows
private theorem box27084_6_gram7_run0_eq : (box27084_6_gram5_right.bind (run row27084Orientation.signs 5 0x42313210216061406120)) = box27084_6_gram7_run0 := by decide +kernel

private theorem box27084_6_gram7_run : box27084_6_gram5_right.bind (run row27084Orientation.signs 5 0x42313210216061406120) = box27084_6_gram7_run0 :=
  box27084_6_gram7_run0_eq

private def box27084_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram7_run0 0 0 4 6 (-163817196079128) false).map Grid.toRows)
private def box27084_6_gram7_left : Option (Grid 12) := box27084_6_gram7_leftRows.map Grid.ofRows
private theorem box27084_6_gram7_left_eq : splitChild? row27084Orientation.signs box27084_6_gram7_run0 0 0 4 6 (-163817196079128) false = box27084_6_gram7_left := by decide +kernel

private def box27084_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram7_run0 0 0 4 6 (-163817196079128) true).map Grid.toRows)
private def box27084_6_gram7_right : Option (Grid 12) := box27084_6_gram7_rightRows.map Grid.ofRows
private theorem box27084_6_gram7_right_eq : splitChild? row27084Orientation.signs box27084_6_gram7_run0 0 0 4 6 (-163817196079128) true = box27084_6_gram7_right := by decide +kernel

private def box27084_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram7_left.bind (run row27084Orientation.signs 27 0x219692a461a421a4a164a1626142a29142616431214042303210a9b863b842a632a6b9866194a964a164869142616341216063406140))).map Grid.toRows)
private def box27084_6_gram8_run0 : Option (Grid 12) := box27084_6_gram8_run0Rows.map Grid.ofRows
private theorem box27084_6_gram8_run0_eq : (box27084_6_gram7_left.bind (run row27084Orientation.signs 27 0x219692a461a421a4a164a1626142a29142616431214042303210a9b863b842a632a6b9866194a964a164869142616341216063406140)) = box27084_6_gram8_run0 := by decide +kernel

private theorem box27084_6_gram8_run : box27084_6_gram7_left.bind (run row27084Orientation.signs 27 0x219692a461a421a4a164a1626142a29142616431214042303210a9b863b842a632a6b9866194a964a164869142616341216063406140) = box27084_6_gram8_run0 :=
  box27084_6_gram8_run0_eq

def box27084_6_gram8 : Tree 12 := .close 27 0x219692a461a421a4a164a1626142a29142616431214042303210a9b863b842a632a6b9866194a964a164869142616341216063406140
private theorem box27084_6_gram8_checked : box27084_6_gram8.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27084_6_gram8_run (by decide +kernel)

private def box27084_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram7_right.bind (run row27084Orientation.signs 6 0x4032324142313240214042a6))).map Grid.toRows)
private def box27084_6_gram9_run0 : Option (Grid 12) := box27084_6_gram9_run0Rows.map Grid.ofRows
private theorem box27084_6_gram9_run0_eq : (box27084_6_gram7_right.bind (run row27084Orientation.signs 6 0x4032324142313240214042a6)) = box27084_6_gram9_run0 := by decide +kernel

private theorem box27084_6_gram9_run : box27084_6_gram7_right.bind (run row27084Orientation.signs 6 0x4032324142313240214042a6) = box27084_6_gram9_run0 :=
  box27084_6_gram9_run0_eq

def box27084_6_gram9 : Tree 12 := .close 6 0x4032324142313240214042a6
private theorem box27084_6_gram9_checked : box27084_6_gram9.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27084_6_gram9_run (by decide +kernel)

def box27084_6_gram7 : Tree 12 := .split 5 0x42313210216061406120 4 6 (-163817196079128) box27084_6_gram8 box27084_6_gram9
private theorem box27084_6_gram7_checked : box27084_6_gram7.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27084_6_gram7_run box27084_6_gram7_left_eq box27084_6_gram7_right_eq box27084_6_gram8_checked box27084_6_gram9_checked

def box27084_6_gram5 : Tree 12 := .split 3 0xb04342a6b496 0 6 (160542704664961) box27084_6_gram6 box27084_6_gram7
private theorem box27084_6_gram5_checked : box27084_6_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27084_6_gram5_run box27084_6_gram5_left_eq box27084_6_gram5_right_eq box27084_6_gram6_checked box27084_6_gram7_checked

private def box27084_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram4_right.bind (run row27084Orientation.signs 4 0xb043b9a8b4a6a964))).map Grid.toRows)
private def box27084_6_gram10_run0 : Option (Grid 12) := box27084_6_gram10_run0Rows.map Grid.ofRows
private theorem box27084_6_gram10_run0_eq : (box27084_6_gram4_right.bind (run row27084Orientation.signs 4 0xb043b9a8b4a6a964)) = box27084_6_gram10_run0 := by decide +kernel

private theorem box27084_6_gram10_run : box27084_6_gram4_right.bind (run row27084Orientation.signs 4 0xb043b9a8b4a6a964) = box27084_6_gram10_run0 :=
  box27084_6_gram10_run0_eq

private def box27084_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram10_run0 0 0 0 6 (160542704664961) false).map Grid.toRows)
private def box27084_6_gram10_left : Option (Grid 12) := box27084_6_gram10_leftRows.map Grid.ofRows
private theorem box27084_6_gram10_left_eq : splitChild? row27084Orientation.signs box27084_6_gram10_run0 0 0 0 6 (160542704664961) false = box27084_6_gram10_left := by decide +kernel

private def box27084_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram10_run0 0 0 0 6 (160542704664961) true).map Grid.toRows)
private def box27084_6_gram10_right : Option (Grid 12) := box27084_6_gram10_rightRows.map Grid.ofRows
private theorem box27084_6_gram10_right_eq : splitChild? row27084Orientation.signs box27084_6_gram10_run0 0 0 0 6 (160542704664961) true = box27084_6_gram10_right := by decide +kernel

private def box27084_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram10_left.bind (run row27084Orientation.signs 7 0xa94090b6b096a09690a4b0a3a062))).map Grid.toRows)
private def box27084_6_gram11_run0 : Option (Grid 12) := box27084_6_gram11_run0Rows.map Grid.ofRows
private theorem box27084_6_gram11_run0_eq : (box27084_6_gram10_left.bind (run row27084Orientation.signs 7 0xa94090b6b096a09690a4b0a3a062)) = box27084_6_gram11_run0 := by decide +kernel

private theorem box27084_6_gram11_run : box27084_6_gram10_left.bind (run row27084Orientation.signs 7 0xa94090b6b096a09690a4b0a3a062) = box27084_6_gram11_run0 :=
  box27084_6_gram11_run0_eq

def box27084_6_gram11 : Tree 12 := .close 7 0xa94090b6b096a09690a4b0a3a062
private theorem box27084_6_gram11_checked : box27084_6_gram11.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27084_6_gram11_run (by decide +kernel)

private theorem box27084_6_gram12_run : box27084_6_gram10_right.bind (run row27084Orientation.signs 0 0x0) = box27084_6_gram10_right :=
  run_from_zero row27084Orientation.signs 0 box27084_6_gram10_right

private def box27084_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram10_right 0 0 4 6 (-78703719263298) false).map Grid.toRows)
private def box27084_6_gram12_left : Option (Grid 12) := box27084_6_gram12_leftRows.map Grid.ofRows
private theorem box27084_6_gram12_left_eq : splitChild? row27084Orientation.signs box27084_6_gram10_right 0 0 4 6 (-78703719263298) false = box27084_6_gram12_left := by decide +kernel

private def box27084_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_6_gram10_right 0 0 4 6 (-78703719263298) true).map Grid.toRows)
private def box27084_6_gram12_right : Option (Grid 12) := box27084_6_gram12_rightRows.map Grid.ofRows
private theorem box27084_6_gram12_right_eq : splitChild? row27084Orientation.signs box27084_6_gram10_right 0 0 4 6 (-78703719263298) true = box27084_6_gram12_right := by decide +kernel

private def box27084_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram12_left.bind (run row27084Orientation.signs 9 0x321032942143324142313240214093a842a6))).map Grid.toRows)
private def box27084_6_gram13_run0 : Option (Grid 12) := box27084_6_gram13_run0Rows.map Grid.ofRows
private theorem box27084_6_gram13_run0_eq : (box27084_6_gram12_left.bind (run row27084Orientation.signs 9 0x321032942143324142313240214093a842a6)) = box27084_6_gram13_run0 := by decide +kernel

private theorem box27084_6_gram13_run : box27084_6_gram12_left.bind (run row27084Orientation.signs 9 0x321032942143324142313240214093a842a6) = box27084_6_gram13_run0 :=
  box27084_6_gram13_run0_eq

def box27084_6_gram13 : Tree 12 := .close 9 0x321032942143324142313240214093a842a6
private theorem box27084_6_gram13_checked : box27084_6_gram13.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27084_6_gram13_run (by decide +kernel)

private def box27084_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_6_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964))).map Grid.toRows)
private def box27084_6_gram14_run0 : Option (Grid 12) := box27084_6_gram14_run0Rows.map Grid.ofRows
private theorem box27084_6_gram14_run0_eq : (box27084_6_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964)) = box27084_6_gram14_run0 := by decide +kernel

private theorem box27084_6_gram14_run : box27084_6_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964) = box27084_6_gram14_run0 :=
  box27084_6_gram14_run0_eq

def box27084_6_gram14 : Tree 12 := .close 2 0xa097a964
private theorem box27084_6_gram14_checked : box27084_6_gram14.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27084_6_gram14_run (by decide +kernel)

def box27084_6_gram12 : Tree 12 := .split 0 0x0 4 6 (-78703719263298) box27084_6_gram13 box27084_6_gram14
private theorem box27084_6_gram12_checked : box27084_6_gram12.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27084_6_gram12_run box27084_6_gram12_left_eq box27084_6_gram12_right_eq box27084_6_gram13_checked box27084_6_gram14_checked

def box27084_6_gram10 : Tree 12 := .split 4 0xb043b9a8b4a6a964 0 6 (160542704664961) box27084_6_gram11 box27084_6_gram12
private theorem box27084_6_gram10_checked : box27084_6_gram10.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27084_6_gram10_run box27084_6_gram10_left_eq box27084_6_gram10_right_eq box27084_6_gram11_checked box27084_6_gram12_checked

def box27084_6_gram4 : Tree 12 := .split 1 0x6120 4 6 (-121260457671213) box27084_6_gram5 box27084_6_gram10
private theorem box27084_6_gram4_checked : box27084_6_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_6_gram4_run box27084_6_gram4_left_eq box27084_6_gram4_right_eq box27084_6_gram5_checked box27084_6_gram10_checked

def box27084_6_gram0 : Tree 12 := .split 15 0xa253b98282913210215064974297a5b3a043b05260529041903150212150 0 6 (114711474842879) box27084_6_gram1 box27084_6_gram4
private theorem box27084_6_gram0_checked : box27084_6_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_6_start = true :=
  Tree.checkToFrom_split_eq box27084_6_gram0_run box27084_6_gram0_left_eq box27084_6_gram0_right_eq box27084_6_gram1_checked box27084_6_gram4_checked

def box27084_6 : CoherenceTree 12 := .box box27084_6_gram0

theorem box27084_6_checked : box27084_6.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27084_6_gram0)
    box27084_6_start_eq box27084_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
