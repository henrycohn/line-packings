module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1538_left.bind (run row27686Orientation.signs 3 0x321021303271))).map Grid.toRows)
private def box27686_28_gram1539_run0 : Option (Grid 12) := box27686_28_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1539_run0_eq : (box27686_28_gram1538_left.bind (run row27686Orientation.signs 3 0x321021303271)) = box27686_28_gram1539_run0 := by decide +kernel

private theorem box27686_28_gram1539_run : box27686_28_gram1538_left.bind (run row27686Orientation.signs 3 0x321021303271) = box27686_28_gram1539_run0 :=
  box27686_28_gram1539_run0_eq

private def box27686_28_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1539_run0 0 0 3 7 (91526551771896) false).map Grid.toRows)
private def box27686_28_gram1539_left : Option (Grid 12) := box27686_28_gram1539_leftRows.map Grid.ofRows
private theorem box27686_28_gram1539_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1539_run0 0 0 3 7 (91526551771896) false = box27686_28_gram1539_left := by decide +kernel

private def box27686_28_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1539_run0 0 0 3 7 (91526551771896) true).map Grid.toRows)
private def box27686_28_gram1539_right : Option (Grid 12) := box27686_28_gram1539_rightRows.map Grid.ofRows
private theorem box27686_28_gram1539_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1539_run0 0 0 3 7 (91526551771896) true = box27686_28_gram1539_right := by decide +kernel

private theorem box27686_28_gram1540_run : box27686_28_gram1539_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1539_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1539_left

private def box27686_28_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1539_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram1540_left : Option (Grid 12) := box27686_28_gram1540_leftRows.map Grid.ofRows
private theorem box27686_28_gram1540_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1539_left 0 0 1 10 (96415740332583) false = box27686_28_gram1540_left := by decide +kernel

private def box27686_28_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1539_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram1540_right : Option (Grid 12) := box27686_28_gram1540_rightRows.map Grid.ofRows
private theorem box27686_28_gram1540_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1539_left 0 0 1 10 (96415740332583) true = box27686_28_gram1540_right := by decide +kernel

private theorem box27686_28_gram1541_run : box27686_28_gram1540_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1540_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1540_left

private def box27686_28_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1540_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1541_left : Option (Grid 12) := box27686_28_gram1541_leftRows.map Grid.ofRows
private theorem box27686_28_gram1541_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1540_left 0 0 1 7 (-95430533265393) false = box27686_28_gram1541_left := by decide +kernel

private def box27686_28_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1540_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1541_right : Option (Grid 12) := box27686_28_gram1541_rightRows.map Grid.ofRows
private theorem box27686_28_gram1541_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1540_left 0 0 1 7 (-95430533265393) true = box27686_28_gram1541_right := by decide +kernel

private def box27686_28_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1541_left.bind (run row27686Orientation.signs 26 0xa32121303210a27121303210213032104031213032104351a051823021303210a2732173507375a154a1a471a371437132717031))).map Grid.toRows)
private def box27686_28_gram1542_run0 : Option (Grid 12) := box27686_28_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1542_run0_eq : (box27686_28_gram1541_left.bind (run row27686Orientation.signs 26 0xa32121303210a27121303210213032104031213032104351a051823021303210a2732173507375a154a1a471a371437132717031)) = box27686_28_gram1542_run0 := by decide +kernel

private theorem box27686_28_gram1542_run : box27686_28_gram1541_left.bind (run row27686Orientation.signs 26 0xa32121303210a27121303210213032104031213032104351a051823021303210a2732173507375a154a1a471a371437132717031) = box27686_28_gram1542_run0 :=
  box27686_28_gram1542_run0_eq

private def box27686_28_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1542_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1542_left : Option (Grid 12) := box27686_28_gram1542_leftRows.map Grid.ofRows
private theorem box27686_28_gram1542_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1542_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1542_left := by decide +kernel

private def box27686_28_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1542_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1542_right : Option (Grid 12) := box27686_28_gram1542_rightRows.map Grid.ofRows
private theorem box27686_28_gram1542_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1542_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1542_right := by decide +kernel

private def box27686_28_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1542_left.bind (run row27686Orientation.signs 21 0x8174817387a1872184a08490983084a78073873282a1827387a08493807387a09830807387a3a0737031))).map Grid.toRows)
private def box27686_28_gram1543_run0 : Option (Grid 12) := box27686_28_gram1543_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1543_run0_eq : (box27686_28_gram1542_left.bind (run row27686Orientation.signs 21 0x8174817387a1872184a08490983084a78073873282a1827387a08493807387a09830807387a3a0737031)) = box27686_28_gram1543_run0 := by decide +kernel

private theorem box27686_28_gram1543_run : box27686_28_gram1542_left.bind (run row27686Orientation.signs 21 0x8174817387a1872184a08490983084a78073873282a1827387a08493807387a09830807387a3a0737031) = box27686_28_gram1543_run0 :=
  box27686_28_gram1543_run0_eq

def box27686_28_gram1543 : Tree 12 := .close 21 0x8174817387a1872184a08490983084a78073873282a1827387a08493807387a09830807387a3a0737031
private theorem box27686_28_gram1543_checked : box27686_28_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1542_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1543_run (by decide +kernel)

private def box27686_28_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1542_right.bind (run row27686Orientation.signs 17 0x907497839083807387a19841403187a084a084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_28_gram1544_run0 : Option (Grid 12) := box27686_28_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1544_run0_eq : (box27686_28_gram1542_right.bind (run row27686Orientation.signs 17 0x907497839083807387a19841403187a084a084a784939173a0738073437187317031)) = box27686_28_gram1544_run0 := by decide +kernel

private theorem box27686_28_gram1544_run : box27686_28_gram1542_right.bind (run row27686Orientation.signs 17 0x907497839083807387a19841403187a084a084a784939173a0738073437187317031) = box27686_28_gram1544_run0 :=
  box27686_28_gram1544_run0_eq

def box27686_28_gram1544 : Tree 12 := .close 17 0x907497839083807387a19841403187a084a084a784939173a0738073437187317031
private theorem box27686_28_gram1544_checked : box27686_28_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1542_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1544_run (by decide +kernel)

def box27686_28_gram1542 : Tree 12 := .split 26 0xa32121303210a27121303210213032104031213032104351a051823021303210a2732173507375a154a1a471a371437132717031 3 7 (79764736570182) box27686_28_gram1543 box27686_28_gram1544
private theorem box27686_28_gram1542_checked : box27686_28_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1541_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1542_run box27686_28_gram1542_left_eq box27686_28_gram1542_right_eq box27686_28_gram1543_checked box27686_28_gram1544_checked

private def box27686_28_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1541_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_28_gram1545_run0 : Option (Grid 12) := box27686_28_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1545_run0_eq : (box27686_28_gram1541_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_28_gram1545_run0 := by decide +kernel

private theorem box27686_28_gram1545_run : box27686_28_gram1541_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_28_gram1545_run0 :=
  box27686_28_gram1545_run0_eq

private def box27686_28_gram1545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1545_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1545_left : Option (Grid 12) := box27686_28_gram1545_leftRows.map Grid.ofRows
private theorem box27686_28_gram1545_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1545_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1545_left := by decide +kernel

private def box27686_28_gram1545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1545_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1545_right : Option (Grid 12) := box27686_28_gram1545_rightRows.map Grid.ofRows
private theorem box27686_28_gram1545_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1545_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1545_right := by decide +kernel

private def box27686_28_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1545_left.bind (run row27686Orientation.signs 4 0x4031849343717031))).map Grid.toRows)
private def box27686_28_gram1546_run0 : Option (Grid 12) := box27686_28_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1546_run0_eq : (box27686_28_gram1545_left.bind (run row27686Orientation.signs 4 0x4031849343717031)) = box27686_28_gram1546_run0 := by decide +kernel

private theorem box27686_28_gram1546_run : box27686_28_gram1545_left.bind (run row27686Orientation.signs 4 0x4031849343717031) = box27686_28_gram1546_run0 :=
  box27686_28_gram1546_run0_eq

private def box27686_28_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1546_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
private def box27686_28_gram1546_left : Option (Grid 12) := box27686_28_gram1546_leftRows.map Grid.ofRows
private theorem box27686_28_gram1546_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1546_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1546_left := by decide +kernel

private def box27686_28_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1546_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
private def box27686_28_gram1546_right : Option (Grid 12) := box27686_28_gram1546_rightRows.map Grid.ofRows
private theorem box27686_28_gram1546_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1546_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1546_right := by decide +kernel

private def box27686_28_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1546_left.bind (run row27686Orientation.signs 9 0x817484a084909830807387a187a3a073a371))).map Grid.toRows)
private def box27686_28_gram1547_run0 : Option (Grid 12) := box27686_28_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1547_run0_eq : (box27686_28_gram1546_left.bind (run row27686Orientation.signs 9 0x817484a084909830807387a187a3a073a371)) = box27686_28_gram1547_run0 := by decide +kernel

private theorem box27686_28_gram1547_run : box27686_28_gram1546_left.bind (run row27686Orientation.signs 9 0x817484a084909830807387a187a3a073a371) = box27686_28_gram1547_run0 :=
  box27686_28_gram1547_run0_eq

def box27686_28_gram1547 : Tree 12 := .close 9 0x817484a084909830807387a187a3a073a371
private theorem box27686_28_gram1547_checked : box27686_28_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1546_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1547_run (by decide +kernel)

private def box27686_28_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1546_right.bind (run row27686Orientation.signs 14 0xa184817484a1a481847184a084909830807387a187a3a073a471a371))).map Grid.toRows)
private def box27686_28_gram1548_run0 : Option (Grid 12) := box27686_28_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1548_run0_eq : (box27686_28_gram1546_right.bind (run row27686Orientation.signs 14 0xa184817484a1a481847184a084909830807387a187a3a073a471a371)) = box27686_28_gram1548_run0 := by decide +kernel

private theorem box27686_28_gram1548_run : box27686_28_gram1546_right.bind (run row27686Orientation.signs 14 0xa184817484a1a481847184a084909830807387a187a3a073a471a371) = box27686_28_gram1548_run0 :=
  box27686_28_gram1548_run0_eq

def box27686_28_gram1548 : Tree 12 := .close 14 0xa184817484a1a481847184a084909830807387a187a3a073a471a371
private theorem box27686_28_gram1548_checked : box27686_28_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1546_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1548_run (by decide +kernel)

def box27686_28_gram1546 : Tree 12 := .split 4 0x4031849343717031 1 10 (85142843986937) box27686_28_gram1547 box27686_28_gram1548
private theorem box27686_28_gram1546_checked : box27686_28_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1545_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1546_run box27686_28_gram1546_left_eq box27686_28_gram1546_right_eq box27686_28_gram1547_checked box27686_28_gram1548_checked

private def box27686_28_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1545_right.bind (run row27686Orientation.signs 4 0x4031504343717031))).map Grid.toRows)
private def box27686_28_gram1549_run0 : Option (Grid 12) := box27686_28_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1549_run0_eq : (box27686_28_gram1545_right.bind (run row27686Orientation.signs 4 0x4031504343717031)) = box27686_28_gram1549_run0 := by decide +kernel

private theorem box27686_28_gram1549_run : box27686_28_gram1545_right.bind (run row27686Orientation.signs 4 0x4031504343717031) = box27686_28_gram1549_run0 :=
  box27686_28_gram1549_run0_eq

private def box27686_28_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1549_run0 0 0 1 10 (85142843986937) false).map Grid.toRows)
private def box27686_28_gram1549_left : Option (Grid 12) := box27686_28_gram1549_leftRows.map Grid.ofRows
private theorem box27686_28_gram1549_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1549_run0 0 0 1 10 (85142843986937) false = box27686_28_gram1549_left := by decide +kernel

private def box27686_28_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1549_run0 0 0 1 10 (85142843986937) true).map Grid.toRows)
private def box27686_28_gram1549_right : Option (Grid 12) := box27686_28_gram1549_rightRows.map Grid.ofRows
private theorem box27686_28_gram1549_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1549_run0 0 0 1 10 (85142843986937) true = box27686_28_gram1549_right := by decide +kernel

private def box27686_28_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1549_left.bind (run row27686Orientation.signs 11 0x874184a0849098308173807387a187a3a073a371a051))).map Grid.toRows)
private def box27686_28_gram1550_run0 : Option (Grid 12) := box27686_28_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1550_run0_eq : (box27686_28_gram1549_left.bind (run row27686Orientation.signs 11 0x874184a0849098308173807387a187a3a073a371a051)) = box27686_28_gram1550_run0 := by decide +kernel

private theorem box27686_28_gram1550_run : box27686_28_gram1549_left.bind (run row27686Orientation.signs 11 0x874184a0849098308173807387a187a3a073a371a051) = box27686_28_gram1550_run0 :=
  box27686_28_gram1550_run0_eq

def box27686_28_gram1550 : Tree 12 := .close 11 0x874184a0849098308173807387a187a3a073a371a051
private theorem box27686_28_gram1550_checked : box27686_28_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1549_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1550_run (by decide +kernel)

private def box27686_28_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1549_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_28_gram1551_run0 : Option (Grid 12) := box27686_28_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1551_run0_eq : (box27686_28_gram1549_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_28_gram1551_run0 := by decide +kernel

private theorem box27686_28_gram1551_run : box27686_28_gram1549_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_28_gram1551_run0 :=
  box27686_28_gram1551_run0_eq

private def box27686_28_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1551_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1551_left : Option (Grid 12) := box27686_28_gram1551_leftRows.map Grid.ofRows
private theorem box27686_28_gram1551_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1551_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1551_left := by decide +kernel

private def box27686_28_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1551_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1551_right : Option (Grid 12) := box27686_28_gram1551_rightRows.map Grid.ofRows
private theorem box27686_28_gram1551_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1551_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1551_right := by decide +kernel

private def box27686_28_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1551_left.bind (run row27686Orientation.signs 18 0x907497839083807387a1403198a0a940984084a787a38493a0738073a371437187317031))).map Grid.toRows)
private def box27686_28_gram1552_run0 : Option (Grid 12) := box27686_28_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1552_run0_eq : (box27686_28_gram1551_left.bind (run row27686Orientation.signs 18 0x907497839083807387a1403198a0a940984084a787a38493a0738073a371437187317031)) = box27686_28_gram1552_run0 := by decide +kernel

private theorem box27686_28_gram1552_run : box27686_28_gram1551_left.bind (run row27686Orientation.signs 18 0x907497839083807387a1403198a0a940984084a787a38493a0738073a371437187317031) = box27686_28_gram1552_run0 :=
  box27686_28_gram1552_run0_eq

def box27686_28_gram1552 : Tree 12 := .close 18 0x907497839083807387a1403198a0a940984084a787a38493a0738073a371437187317031
private theorem box27686_28_gram1552_checked : box27686_28_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1551_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1552_run (by decide +kernel)

private def box27686_28_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1551_right.bind (run row27686Orientation.signs 20 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_28_gram1553_run0 : Option (Grid 12) := box27686_28_gram1553_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1553_run0_eq : (box27686_28_gram1551_right.bind (run row27686Orientation.signs 20 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a371437187317031)) = box27686_28_gram1553_run0 := by decide +kernel

private theorem box27686_28_gram1553_run : box27686_28_gram1551_right.bind (run row27686Orientation.signs 20 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a371437187317031) = box27686_28_gram1553_run0 :=
  box27686_28_gram1553_run0_eq

def box27686_28_gram1553 : Tree 12 := .close 20 0xa0848493807387a184a18471403198a0a940984084a787a380a38493a073a471a371437187317031
private theorem box27686_28_gram1553_checked : box27686_28_gram1553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1551_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1553_run (by decide +kernel)

def box27686_28_gram1551 : Tree 12 := .split 2 0xa051a941 1 7 (-84321838097613) box27686_28_gram1552 box27686_28_gram1553
private theorem box27686_28_gram1551_checked : box27686_28_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1549_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1551_run box27686_28_gram1551_left_eq box27686_28_gram1551_right_eq box27686_28_gram1552_checked box27686_28_gram1553_checked

def box27686_28_gram1549 : Tree 12 := .split 4 0x4031504343717031 1 10 (85142843986937) box27686_28_gram1550 box27686_28_gram1551
private theorem box27686_28_gram1549_checked : box27686_28_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1545_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1549_run box27686_28_gram1549_left_eq box27686_28_gram1549_right_eq box27686_28_gram1550_checked box27686_28_gram1551_checked

def box27686_28_gram1545 : Tree 12 := .split 3 0x435154a1a471 3 7 (79764736570182) box27686_28_gram1546 box27686_28_gram1549
private theorem box27686_28_gram1545_checked : box27686_28_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1541_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1545_run box27686_28_gram1545_left_eq box27686_28_gram1545_right_eq box27686_28_gram1546_checked box27686_28_gram1549_checked

def box27686_28_gram1541 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1542 box27686_28_gram1545
private theorem box27686_28_gram1541_checked : box27686_28_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1540_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1541_run box27686_28_gram1541_left_eq box27686_28_gram1541_right_eq box27686_28_gram1542_checked box27686_28_gram1545_checked

private theorem box27686_28_gram1554_run : box27686_28_gram1540_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1540_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1540_right

private def box27686_28_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1540_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1554_left : Option (Grid 12) := box27686_28_gram1554_leftRows.map Grid.ofRows
private theorem box27686_28_gram1554_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1540_right 0 0 1 7 (-95430533265393) false = box27686_28_gram1554_left := by decide +kernel

private def box27686_28_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1540_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1554_right : Option (Grid 12) := box27686_28_gram1554_rightRows.map Grid.ofRows
private theorem box27686_28_gram1554_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1540_right 0 0 1 7 (-95430533265393) true = box27686_28_gram1554_right := by decide +kernel

private def box27686_28_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1554_left.bind (run row27686Orientation.signs 18 0x321021303210a3414031213032104351a0512173507375a154a1a4714371327187317031))).map Grid.toRows)
private def box27686_28_gram1555_run0 : Option (Grid 12) := box27686_28_gram1555_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1555_run0_eq : (box27686_28_gram1554_left.bind (run row27686Orientation.signs 18 0x321021303210a3414031213032104351a0512173507375a154a1a4714371327187317031)) = box27686_28_gram1555_run0 := by decide +kernel

private theorem box27686_28_gram1555_run : box27686_28_gram1554_left.bind (run row27686Orientation.signs 18 0x321021303210a3414031213032104351a0512173507375a154a1a4714371327187317031) = box27686_28_gram1555_run0 :=
  box27686_28_gram1555_run0_eq

private def box27686_28_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1555_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1555_left : Option (Grid 12) := box27686_28_gram1555_leftRows.map Grid.ofRows
private theorem box27686_28_gram1555_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1555_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1555_left := by decide +kernel

private def box27686_28_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1555_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1555_right : Option (Grid 12) := box27686_28_gram1555_rightRows.map Grid.ofRows
private theorem box27686_28_gram1555_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1555_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1555_right := by decide +kernel

private def box27686_28_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1555_left.bind (run row27686Orientation.signs 32 0x9174917397a191a0a98090a880a4a08491749783807387a084a0a4908490a980a9409840a084807387a084a08490a9809840807387a084a084a78493807387a0a07380737031))).map Grid.toRows)
private def box27686_28_gram1556_run0 : Option (Grid 12) := box27686_28_gram1556_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1556_run0_eq : (box27686_28_gram1555_left.bind (run row27686Orientation.signs 32 0x9174917397a191a0a98090a880a4a08491749783807387a084a0a4908490a980a9409840a084807387a084a08490a9809840807387a084a084a78493807387a0a07380737031)) = box27686_28_gram1556_run0 := by decide +kernel

private def box27686_28_gram1556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1556_run0.bind (run row27686Orientation.signs 3 0x9174917397a1))).map Grid.toRows)
private def box27686_28_gram1556_run32 : Option (Grid 12) := box27686_28_gram1556_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1556_run32_eq : (box27686_28_gram1556_run0.bind (run row27686Orientation.signs 3 0x9174917397a1)) = box27686_28_gram1556_run32 := by decide +kernel

private theorem box27686_28_gram1556_run : box27686_28_gram1555_left.bind (run row27686Orientation.signs 35 0x9174917397a191a0a98090a880a4a08491749783807387a084a0a4908490a980a9409840a084807387a084a08490a9809840807387a084a084a78493807387a0a07380737031) = box27686_28_gram1556_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9174917397a191a0a98090a880a4a08491749783807387a084a0a4908490a980a9409840a084807387a084a08490a9809840807387a084a084a78493807387a0a07380737031 box27686_28_gram1556_run0_eq (box27686_28_gram1556_run32_eq)

def box27686_28_gram1556 : Tree 12 := .close 35 0x9174917397a191a0a98090a880a4a08491749783807387a084a0a4908490a980a9409840a084807387a084a08490a9809840807387a084a084a78493807387a0a07380737031
private theorem box27686_28_gram1556_checked : box27686_28_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1555_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1556_run (by decide +kernel)

private def box27686_28_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1555_right.bind (run row27686Orientation.signs 7 0xa751753171a5a175713232717531))).map Grid.toRows)
private def box27686_28_gram1557_run0 : Option (Grid 12) := box27686_28_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1557_run0_eq : (box27686_28_gram1555_right.bind (run row27686Orientation.signs 7 0xa751753171a5a175713232717531)) = box27686_28_gram1557_run0 := by decide +kernel

private theorem box27686_28_gram1557_run : box27686_28_gram1555_right.bind (run row27686Orientation.signs 7 0xa751753171a5a175713232717531) = box27686_28_gram1557_run0 :=
  box27686_28_gram1557_run0_eq

def box27686_28_gram1557 : Tree 12 := .close 7 0xa751753171a5a175713232717531
private theorem box27686_28_gram1557_checked : box27686_28_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1555_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1557_run (by decide +kernel)

def box27686_28_gram1555 : Tree 12 := .split 18 0x321021303210a3414031213032104351a0512173507375a154a1a4714371327187317031 3 7 (79764736570182) box27686_28_gram1556 box27686_28_gram1557
private theorem box27686_28_gram1555_checked : box27686_28_gram1555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1554_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1555_run box27686_28_gram1555_left_eq box27686_28_gram1555_right_eq box27686_28_gram1556_checked box27686_28_gram1557_checked

private def box27686_28_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1554_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031))).map Grid.toRows)
private def box27686_28_gram1558_run0 : Option (Grid 12) := box27686_28_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1558_run0_eq : (box27686_28_gram1554_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031)) = box27686_28_gram1558_run0 := by decide +kernel

private theorem box27686_28_gram1558_run : box27686_28_gram1554_right.bind (run row27686Orientation.signs 6 0x5073435175a154a1a4717031) = box27686_28_gram1558_run0 :=
  box27686_28_gram1558_run0_eq

private def box27686_28_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1558_run0 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram1558_left : Option (Grid 12) := box27686_28_gram1558_leftRows.map Grid.ofRows
private theorem box27686_28_gram1558_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1558_run0 0 0 3 7 (79764736570182) false = box27686_28_gram1558_left := by decide +kernel

private def box27686_28_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1558_run0 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram1558_right : Option (Grid 12) := box27686_28_gram1558_rightRows.map Grid.ofRows
private theorem box27686_28_gram1558_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1558_run0 0 0 3 7 (79764736570182) true = box27686_28_gram1558_right := by decide +kernel

private def box27686_28_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1558_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_28_gram1559_run0 : Option (Grid 12) := box27686_28_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1559_run0_eq : (box27686_28_gram1558_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_28_gram1559_run0 := by decide +kernel

private theorem box27686_28_gram1559_run : box27686_28_gram1558_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_28_gram1559_run0 :=
  box27686_28_gram1559_run0_eq

private def box27686_28_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1559_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1559_left : Option (Grid 12) := box27686_28_gram1559_leftRows.map Grid.ofRows
private theorem box27686_28_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1559_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1559_left := by decide +kernel

private def box27686_28_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1559_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1559_right : Option (Grid 12) := box27686_28_gram1559_rightRows.map Grid.ofRows
private theorem box27686_28_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1559_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1559_right := by decide +kernel

private def box27686_28_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1559_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_28_gram1560_run0 : Option (Grid 12) := box27686_28_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1560_run0_eq : (box27686_28_gram1559_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_28_gram1560_run0 := by decide +kernel

private theorem box27686_28_gram1560_run : box27686_28_gram1559_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_28_gram1560_run0 :=
  box27686_28_gram1560_run0_eq

private def box27686_28_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1560_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1560_left : Option (Grid 12) := box27686_28_gram1560_leftRows.map Grid.ofRows
private theorem box27686_28_gram1560_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1560_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1560_left := by decide +kernel

private def box27686_28_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1560_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1560_right : Option (Grid 12) := box27686_28_gram1560_rightRows.map Grid.ofRows
private theorem box27686_28_gram1560_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1560_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1560_right := by decide +kernel

private def box27686_28_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1560_left.bind (run row27686Orientation.signs 18 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_28_gram1561_run0 : Option (Grid 12) := box27686_28_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1561_run0_eq : (box27686_28_gram1560_left.bind (run row27686Orientation.signs 18 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a371437187317031)) = box27686_28_gram1561_run0 := by decide +kernel

private theorem box27686_28_gram1561_run : box27686_28_gram1560_left.bind (run row27686Orientation.signs 18 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a371437187317031) = box27686_28_gram1561_run0 :=
  box27686_28_gram1561_run0_eq

def box27686_28_gram1561 : Tree 12 := .close 18 0xa0848493807387a198a084a0a940984084a787a380a38493a073a471a371437187317031
private theorem box27686_28_gram1561_checked : box27686_28_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1560_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1561_run (by decide +kernel)

private def box27686_28_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1560_right.bind (run row27686Orientation.signs 23 0xa81080a4a0848193917384a084909810917484939783807387a198714031974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1562_run0 : Option (Grid 12) := box27686_28_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1562_run0_eq : (box27686_28_gram1560_right.bind (run row27686Orientation.signs 23 0xa81080a4a0848193917384a084909810917484939783807387a198714031974087a3a0739143a471a37143717031)) = box27686_28_gram1562_run0 := by decide +kernel

private theorem box27686_28_gram1562_run : box27686_28_gram1560_right.bind (run row27686Orientation.signs 23 0xa81080a4a0848193917384a084909810917484939783807387a198714031974087a3a0739143a471a37143717031) = box27686_28_gram1562_run0 :=
  box27686_28_gram1562_run0_eq

def box27686_28_gram1562 : Tree 12 := .close 23 0xa81080a4a0848193917384a084909810917484939783807387a198714031974087a3a0739143a471a37143717031
private theorem box27686_28_gram1562_checked : box27686_28_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1560_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1562_run (by decide +kernel)

def box27686_28_gram1560 : Tree 12 := .split 2 0xa051a941 1 7 (-84321838097613) box27686_28_gram1561 box27686_28_gram1562
private theorem box27686_28_gram1560_checked : box27686_28_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1559_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1560_run box27686_28_gram1560_left_eq box27686_28_gram1560_right_eq box27686_28_gram1561_checked box27686_28_gram1562_checked

private def box27686_28_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1559_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_28_gram1563_run0 : Option (Grid 12) := box27686_28_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1563_run0_eq : (box27686_28_gram1559_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_28_gram1563_run0 := by decide +kernel

private theorem box27686_28_gram1563_run : box27686_28_gram1559_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_28_gram1563_run0 :=
  box27686_28_gram1563_run0_eq

private def box27686_28_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1563_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1563_left : Option (Grid 12) := box27686_28_gram1563_leftRows.map Grid.ofRows
private theorem box27686_28_gram1563_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1563_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1563_left := by decide +kernel

private def box27686_28_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1563_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1563_right : Option (Grid 12) := box27686_28_gram1563_rightRows.map Grid.ofRows
private theorem box27686_28_gram1563_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1563_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1563_right := by decide +kernel

private def box27686_28_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1563_left.bind (run row27686Orientation.signs 29 0x9174978387a191a081a0a98090a880a4a08484938193a983807387a198a084a0a940984084a787a380a384939173a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1564_run0 : Option (Grid 12) := box27686_28_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1564_run0_eq : (box27686_28_gram1563_left.bind (run row27686Orientation.signs 29 0x9174978387a191a081a0a98090a880a4a08484938193a983807387a198a084a0a940984084a787a380a384939173a0739143a471a37143717031)) = box27686_28_gram1564_run0 := by decide +kernel

private theorem box27686_28_gram1564_run : box27686_28_gram1563_left.bind (run row27686Orientation.signs 29 0x9174978387a191a081a0a98090a880a4a08484938193a983807387a198a084a0a940984084a787a380a384939173a0739143a471a37143717031) = box27686_28_gram1564_run0 :=
  box27686_28_gram1564_run0_eq

def box27686_28_gram1564 : Tree 12 := .close 29 0x9174978387a191a081a0a98090a880a4a08484938193a983807387a198a084a0a940984084a787a380a384939173a0739143a471a37143717031
private theorem box27686_28_gram1564_checked : box27686_28_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1563_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1564_run (by decide +kernel)

private def box27686_28_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1563_right.bind (run row27686Orientation.signs 32 0x7193978387a19174819397839873917387a18741973184a09174819397838073984387a198a084938193a98398a084a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1565_run0 : Option (Grid 12) := box27686_28_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1565_run0_eq : (box27686_28_gram1563_right.bind (run row27686Orientation.signs 32 0x7193978387a19174819397839873917387a18741973184a09174819397838073984387a198a084938193a98398a084a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_28_gram1565_run0 := by decide +kernel

private def box27686_28_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1565_run0.bind (run row27686Orientation.signs 4 0x7193978387a19174))).map Grid.toRows)
private def box27686_28_gram1565_run32 : Option (Grid 12) := box27686_28_gram1565_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1565_run32_eq : (box27686_28_gram1565_run0.bind (run row27686Orientation.signs 4 0x7193978387a19174)) = box27686_28_gram1565_run32 := by decide +kernel

private theorem box27686_28_gram1565_run : box27686_28_gram1563_right.bind (run row27686Orientation.signs 36 0x7193978387a19174819397839873917387a18741973184a09174819397838073984387a198a084938193a98398a084a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_28_gram1565_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7193978387a19174819397839873917387a18741973184a09174819397838073984387a198a084938193a98398a084a0a940984084a787a380a38493a0739143a471a37143717031 box27686_28_gram1565_run0_eq (box27686_28_gram1565_run32_eq)

def box27686_28_gram1565 : Tree 12 := .close 36 0x7193978387a19174819397839873917387a18741973184a09174819397838073984387a198a084938193a98398a084a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_28_gram1565_checked : box27686_28_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1563_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1565_run (by decide +kernel)

def box27686_28_gram1563 : Tree 12 := .split 2 0xa051a941 1 7 (-84321838097613) box27686_28_gram1564 box27686_28_gram1565
private theorem box27686_28_gram1563_checked : box27686_28_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1559_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1563_run box27686_28_gram1563_left_eq box27686_28_gram1563_right_eq box27686_28_gram1564_checked box27686_28_gram1565_checked

def box27686_28_gram1559 : Tree 12 := .split 4 0x9741403191734371 1 10 (107688636678228) box27686_28_gram1560 box27686_28_gram1563
private theorem box27686_28_gram1559_checked : box27686_28_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1558_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1559_run box27686_28_gram1559_left_eq box27686_28_gram1559_right_eq box27686_28_gram1560_checked box27686_28_gram1563_checked

private def box27686_28_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1558_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_28_gram1566_run0 : Option (Grid 12) := box27686_28_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1566_run0_eq : (box27686_28_gram1558_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_28_gram1566_run0 := by decide +kernel

private theorem box27686_28_gram1566_run : box27686_28_gram1558_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_28_gram1566_run0 :=
  box27686_28_gram1566_run0_eq

private def box27686_28_gram1566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1566_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1566_left : Option (Grid 12) := box27686_28_gram1566_leftRows.map Grid.ofRows
private theorem box27686_28_gram1566_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1566_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1566_left := by decide +kernel

private def box27686_28_gram1566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1566_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1566_right : Option (Grid 12) := box27686_28_gram1566_rightRows.map Grid.ofRows
private theorem box27686_28_gram1566_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1566_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1566_right := by decide +kernel

private def box27686_28_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1566_left.bind (run row27686Orientation.signs 3 0x4031a051a941))).map Grid.toRows)
private def box27686_28_gram1567_run0 : Option (Grid 12) := box27686_28_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1567_run0_eq : (box27686_28_gram1566_left.bind (run row27686Orientation.signs 3 0x4031a051a941)) = box27686_28_gram1567_run0 := by decide +kernel

private theorem box27686_28_gram1567_run : box27686_28_gram1566_left.bind (run row27686Orientation.signs 3 0x4031a051a941) = box27686_28_gram1567_run0 :=
  box27686_28_gram1567_run0_eq

private def box27686_28_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1567_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1567_left : Option (Grid 12) := box27686_28_gram1567_leftRows.map Grid.ofRows
private theorem box27686_28_gram1567_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1567_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1567_left := by decide +kernel

private def box27686_28_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1567_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1567_right : Option (Grid 12) := box27686_28_gram1567_rightRows.map Grid.ofRows
private theorem box27686_28_gram1567_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1567_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1567_right := by decide +kernel

private def box27686_28_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1567_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031))).map Grid.toRows)
private def box27686_28_gram1568_run0 : Option (Grid 12) := box27686_28_gram1568_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1568_run0_eq : (box27686_28_gram1567_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031)) = box27686_28_gram1568_run0 := by decide +kernel

private theorem box27686_28_gram1568_run : box27686_28_gram1567_left.bind (run row27686Orientation.signs 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031) = box27686_28_gram1568_run0 :=
  box27686_28_gram1568_run0_eq

def box27686_28_gram1568 : Tree 12 := .close 18 0x917497839183817387a198a0a9409840983084a787a39173a0738073a471a37187317031
private theorem box27686_28_gram1568_checked : box27686_28_gram1568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1567_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1568_run (by decide +kernel)

private def box27686_28_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1567_right.bind (run row27686Orientation.signs 26 0xa94191a0a490a980981080a4a084917484939783807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1569_run0 : Option (Grid 12) := box27686_28_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1569_run0_eq : (box27686_28_gram1567_right.bind (run row27686Orientation.signs 26 0xa94191a0a490a980981080a4a084917484939783807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_28_gram1569_run0 := by decide +kernel

private theorem box27686_28_gram1569_run : box27686_28_gram1567_right.bind (run row27686Orientation.signs 26 0xa94191a0a490a980981080a4a084917484939783807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_28_gram1569_run0 :=
  box27686_28_gram1569_run0_eq

def box27686_28_gram1569 : Tree 12 := .close 26 0xa94191a0a490a980981080a4a084917484939783807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_28_gram1569_checked : box27686_28_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1567_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1569_run (by decide +kernel)

def box27686_28_gram1567 : Tree 12 := .split 3 0x4031a051a941 1 7 (-84321838097613) box27686_28_gram1568 box27686_28_gram1569
private theorem box27686_28_gram1567_checked : box27686_28_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1566_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1567_run box27686_28_gram1567_left_eq box27686_28_gram1567_right_eq box27686_28_gram1568_checked box27686_28_gram1569_checked

private def box27686_28_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1566_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051))).map Grid.toRows)
private def box27686_28_gram1570_run0 : Option (Grid 12) := box27686_28_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1570_run0_eq : (box27686_28_gram1566_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051)) = box27686_28_gram1570_run0 := by decide +kernel

private theorem box27686_28_gram1570_run : box27686_28_gram1566_right.bind (run row27686Orientation.signs 5 0x4031435175a154a1a051) = box27686_28_gram1570_run0 :=
  box27686_28_gram1570_run0_eq

private def box27686_28_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1570_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1570_left : Option (Grid 12) := box27686_28_gram1570_leftRows.map Grid.ofRows
private theorem box27686_28_gram1570_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1570_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram1570_left := by decide +kernel

private def box27686_28_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1570_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1570_right : Option (Grid 12) := box27686_28_gram1570_rightRows.map Grid.ofRows
private theorem box27686_28_gram1570_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1570_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram1570_right := by decide +kernel

private def box27686_28_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1570_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031))).map Grid.toRows)
private def box27686_28_gram1571_run0 : Option (Grid 12) := box27686_28_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1571_run0_eq : (box27686_28_gram1570_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031)) = box27686_28_gram1571_run0 := by decide +kernel

private theorem box27686_28_gram1571_run : box27686_28_gram1570_left.bind (run row27686Orientation.signs 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031) = box27686_28_gram1571_run0 :=
  box27686_28_gram1571_run0_eq

def box27686_28_gram1571 : Tree 12 := .close 16 0x93a8a39898a3a98398a0a9409830a375a073807375a1a471a371537175317031
private theorem box27686_28_gram1571_checked : box27686_28_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1570_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1571_run (by decide +kernel)

private def box27686_28_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1570_right.bind (run row27686Orientation.signs 20 0x97319174978387a181939174978387a1819398a0a940983087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1572_run0 : Option (Grid 12) := box27686_28_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1572_run0_eq : (box27686_28_gram1570_right.bind (run row27686Orientation.signs 20 0x97319174978387a181939174978387a1819398a0a940983087a380a3a0739143a471a37143717031)) = box27686_28_gram1572_run0 := by decide +kernel

private theorem box27686_28_gram1572_run : box27686_28_gram1570_right.bind (run row27686Orientation.signs 20 0x97319174978387a181939174978387a1819398a0a940983087a380a3a0739143a471a37143717031) = box27686_28_gram1572_run0 :=
  box27686_28_gram1572_run0_eq

def box27686_28_gram1572 : Tree 12 := .close 20 0x97319174978387a181939174978387a1819398a0a940983087a380a3a0739143a471a37143717031
private theorem box27686_28_gram1572_checked : box27686_28_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1570_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1572_run (by decide +kernel)

def box27686_28_gram1570 : Tree 12 := .split 5 0x4031435175a154a1a051 1 7 (-84321838097613) box27686_28_gram1571 box27686_28_gram1572
private theorem box27686_28_gram1570_checked : box27686_28_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1566_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1570_run box27686_28_gram1570_left_eq box27686_28_gram1570_right_eq box27686_28_gram1571_checked box27686_28_gram1572_checked

def box27686_28_gram1566 : Tree 12 := .split 1 0x4371 1 10 (107688636678228) box27686_28_gram1567 box27686_28_gram1570
private theorem box27686_28_gram1566_checked : box27686_28_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1558_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1566_run box27686_28_gram1566_left_eq box27686_28_gram1566_right_eq box27686_28_gram1567_checked box27686_28_gram1570_checked

def box27686_28_gram1558 : Tree 12 := .split 6 0x5073435175a154a1a4717031 3 7 (79764736570182) box27686_28_gram1559 box27686_28_gram1566
private theorem box27686_28_gram1558_checked : box27686_28_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1554_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1558_run box27686_28_gram1558_left_eq box27686_28_gram1558_right_eq box27686_28_gram1559_checked box27686_28_gram1566_checked

def box27686_28_gram1554 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1555 box27686_28_gram1558
private theorem box27686_28_gram1554_checked : box27686_28_gram1554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1540_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1554_run box27686_28_gram1554_left_eq box27686_28_gram1554_right_eq box27686_28_gram1555_checked box27686_28_gram1558_checked

def box27686_28_gram1540 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram1541 box27686_28_gram1554
private theorem box27686_28_gram1540_checked : box27686_28_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1539_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1540_run box27686_28_gram1540_left_eq box27686_28_gram1540_right_eq box27686_28_gram1541_checked box27686_28_gram1554_checked

private def box27686_28_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1539_right.bind (run row27686Orientation.signs 20 0x9231213032108273213032102130321021303210923082302130a273917376536372327175317031))).map Grid.toRows)
private def box27686_28_gram1573_run0 : Option (Grid 12) := box27686_28_gram1573_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1573_run0_eq : (box27686_28_gram1539_right.bind (run row27686Orientation.signs 20 0x9231213032108273213032102130321021303210923082302130a273917376536372327175317031)) = box27686_28_gram1573_run0 := by decide +kernel

private theorem box27686_28_gram1573_run : box27686_28_gram1539_right.bind (run row27686Orientation.signs 20 0x9231213032108273213032102130321021303210923082302130a273917376536372327175317031) = box27686_28_gram1573_run0 :=
  box27686_28_gram1573_run0_eq

private def box27686_28_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1573_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram1573_left : Option (Grid 12) := box27686_28_gram1573_leftRows.map Grid.ofRows
private theorem box27686_28_gram1573_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1573_run0 0 0 1 10 (96415740332583) false = box27686_28_gram1573_left := by decide +kernel

private def box27686_28_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1573_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram1573_right : Option (Grid 12) := box27686_28_gram1573_rightRows.map Grid.ofRows
private theorem box27686_28_gram1573_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1573_run0 0 0 1 10 (96415740332583) true = box27686_28_gram1573_right := by decide +kernel

private def box27686_28_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1573_left.bind (run row27686Orientation.signs 2 0xa0515021))).map Grid.toRows)
private def box27686_28_gram1574_run0 : Option (Grid 12) := box27686_28_gram1574_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1574_run0_eq : (box27686_28_gram1573_left.bind (run row27686Orientation.signs 2 0xa0515021)) = box27686_28_gram1574_run0 := by decide +kernel

private theorem box27686_28_gram1574_run : box27686_28_gram1573_left.bind (run row27686Orientation.signs 2 0xa0515021) = box27686_28_gram1574_run0 :=
  box27686_28_gram1574_run0_eq

private def box27686_28_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1574_run0 0 0 1 7 (-91560166302525) false).map Grid.toRows)
private def box27686_28_gram1574_left : Option (Grid 12) := box27686_28_gram1574_leftRows.map Grid.ofRows
private theorem box27686_28_gram1574_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1574_run0 0 0 1 7 (-91560166302525) false = box27686_28_gram1574_left := by decide +kernel

private def box27686_28_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1574_run0 0 0 1 7 (-91560166302525) true).map Grid.toRows)
private def box27686_28_gram1574_right : Option (Grid 12) := box27686_28_gram1574_rightRows.map Grid.ofRows
private theorem box27686_28_gram1574_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1574_run0 0 0 1 7 (-91560166302525) true = box27686_28_gram1574_right := by decide +kernel

private def box27686_28_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1574_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1575_run0 : Option (Grid 12) := box27686_28_gram1575_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1575_run0_eq : (box27686_28_gram1574_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1575_run0 := by decide +kernel

private theorem box27686_28_gram1575_run : box27686_28_gram1574_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1575_run0 :=
  box27686_28_gram1575_run0_eq

def box27686_28_gram1575 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1575_checked : box27686_28_gram1575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1574_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1575_run (by decide +kernel)

private def box27686_28_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1574_right.bind (run row27686Orientation.signs 26 0xa9719741a98071949174a983978391838173a073807387a1a081a321984084a78493807387a2983282a1a4714371a27187317031))).map Grid.toRows)
private def box27686_28_gram1576_run0 : Option (Grid 12) := box27686_28_gram1576_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1576_run0_eq : (box27686_28_gram1574_right.bind (run row27686Orientation.signs 26 0xa9719741a98071949174a983978391838173a073807387a1a081a321984084a78493807387a2983282a1a4714371a27187317031)) = box27686_28_gram1576_run0 := by decide +kernel

private theorem box27686_28_gram1576_run : box27686_28_gram1574_right.bind (run row27686Orientation.signs 26 0xa9719741a98071949174a983978391838173a073807387a1a081a321984084a78493807387a2983282a1a4714371a27187317031) = box27686_28_gram1576_run0 :=
  box27686_28_gram1576_run0_eq

def box27686_28_gram1576 : Tree 12 := .close 26 0xa9719741a98071949174a983978391838173a073807387a1a081a321984084a78493807387a2983282a1a4714371a27187317031
private theorem box27686_28_gram1576_checked : box27686_28_gram1576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1574_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1576_run (by decide +kernel)

def box27686_28_gram1574 : Tree 12 := .split 2 0xa0515021 1 7 (-91560166302525) box27686_28_gram1575 box27686_28_gram1576
private theorem box27686_28_gram1574_checked : box27686_28_gram1574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1573_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1574_run box27686_28_gram1574_left_eq box27686_28_gram1574_right_eq box27686_28_gram1575_checked box27686_28_gram1576_checked

private def box27686_28_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1573_right.bind (run row27686Orientation.signs 6 0x61736320a0516021507375a1))).map Grid.toRows)
private def box27686_28_gram1577_run0 : Option (Grid 12) := box27686_28_gram1577_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1577_run0_eq : (box27686_28_gram1573_right.bind (run row27686Orientation.signs 6 0x61736320a0516021507375a1)) = box27686_28_gram1577_run0 := by decide +kernel

private theorem box27686_28_gram1577_run : box27686_28_gram1573_right.bind (run row27686Orientation.signs 6 0x61736320a0516021507375a1) = box27686_28_gram1577_run0 :=
  box27686_28_gram1577_run0_eq

private def box27686_28_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1577_run0 0 0 1 7 (-91560166302525) false).map Grid.toRows)
private def box27686_28_gram1577_left : Option (Grid 12) := box27686_28_gram1577_leftRows.map Grid.ofRows
private theorem box27686_28_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1577_run0 0 0 1 7 (-91560166302525) false = box27686_28_gram1577_left := by decide +kernel

private def box27686_28_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1577_run0 0 0 1 7 (-91560166302525) true).map Grid.toRows)
private def box27686_28_gram1577_right : Option (Grid 12) := box27686_28_gram1577_rightRows.map Grid.ofRows
private theorem box27686_28_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1577_run0 0 0 1 7 (-91560166302525) true = box27686_28_gram1577_right := by decide +kernel

private def box27686_28_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1577_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1578_run0 : Option (Grid 12) := box27686_28_gram1578_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1578_run0_eq : (box27686_28_gram1577_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1578_run0 := by decide +kernel

private theorem box27686_28_gram1578_run : box27686_28_gram1577_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1578_run0 :=
  box27686_28_gram1578_run0_eq

def box27686_28_gram1578 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1578_checked : box27686_28_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1577_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1578_run (by decide +kernel)

private def box27686_28_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1577_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a073547143517051a621a321983084a7807375a154a1a4714371a271974187317031))).map Grid.toRows)
private def box27686_28_gram1579_run0 : Option (Grid 12) := box27686_28_gram1579_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1579_run0_eq : (box27686_28_gram1577_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a073547143517051a621a321983084a7807375a154a1a4714371a271974187317031)) = box27686_28_gram1579_run0 := by decide +kernel

private def box27686_28_gram1579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1579_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_28_gram1579_run32 : Option (Grid 12) := box27686_28_gram1579_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1579_run32_eq : (box27686_28_gram1579_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_28_gram1579_run32 := by decide +kernel

private theorem box27686_28_gram1579_run : box27686_28_gram1577_right.bind (run row27686Orientation.signs 43 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a073547143517051a621a321983084a7807375a154a1a4714371a271974187317031) = box27686_28_gram1579_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a073547143517051a621a321983084a7807375a154a1a4714371a271974187317031 box27686_28_gram1579_run0_eq (box27686_28_gram1579_run32_eq)

private def box27686_28_gram1579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1579_run32 0 0 3 7 (103288366973610) false).map Grid.toRows)
private def box27686_28_gram1579_left : Option (Grid 12) := box27686_28_gram1579_leftRows.map Grid.ofRows
private theorem box27686_28_gram1579_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1579_run32 0 0 3 7 (103288366973610) false = box27686_28_gram1579_left := by decide +kernel

private def box27686_28_gram1579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1579_run32 0 0 3 7 (103288366973610) true).map Grid.toRows)
private def box27686_28_gram1579_right : Option (Grid 12) := box27686_28_gram1579_rightRows.map Grid.ofRows
private theorem box27686_28_gram1579_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1579_run32 0 0 3 7 (103288366973610) true = box27686_28_gram1579_right := by decide +kernel

private def box27686_28_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1579_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a084a08490984086b996b8807382a196718621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621))).map Grid.toRows)
private def box27686_28_gram1580_run0 : Option (Grid 12) := box27686_28_gram1580_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1580_run0_eq : (box27686_28_gram1579_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a084a08490984086b996b8807382a196718621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621)) = box27686_28_gram1580_run0 := by decide +kernel

private def box27686_28_gram1580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1580_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a0))).map Grid.toRows)
private def box27686_28_gram1580_run32 : Option (Grid 12) := box27686_28_gram1580_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1580_run32_eq : (box27686_28_gram1580_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a0)) = box27686_28_gram1580_run32 := by decide +kernel

private theorem box27686_28_gram1580_run : box27686_28_gram1579_left.bind (run row27686Orientation.signs 52 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a084a08490984086b996b8807382a196718621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621) = box27686_28_gram1580_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a084a08490984086b996b8807382a196718621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621 box27686_28_gram1580_run0_eq (box27686_28_gram1580_run32_eq)

def box27686_28_gram1580 : Tree 12 := .close 52 0x81628132826186b996b898b661a5827381a28261a621862187a0984086b996b882738073862187a084a08490984086b996b8807382a196718621762187a084a082a08490984061a58073a62187a084a061a58073a62187a0974061a59173a0738073a3717031a621
private theorem box27686_28_gram1580_checked : box27686_28_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1579_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1580_run (by decide +kernel)

private def box27686_28_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1579_right.bind (run row27686Orientation.signs 7 0x70317321213071a5703232717531))).map Grid.toRows)
private def box27686_28_gram1581_run0 : Option (Grid 12) := box27686_28_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1581_run0_eq : (box27686_28_gram1579_right.bind (run row27686Orientation.signs 7 0x70317321213071a5703232717531)) = box27686_28_gram1581_run0 := by decide +kernel

private theorem box27686_28_gram1581_run : box27686_28_gram1579_right.bind (run row27686Orientation.signs 7 0x70317321213071a5703232717531) = box27686_28_gram1581_run0 :=
  box27686_28_gram1581_run0_eq

def box27686_28_gram1581 : Tree 12 := .close 7 0x70317321213071a5703232717531
private theorem box27686_28_gram1581_checked : box27686_28_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1579_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1581_run (by decide +kernel)

def box27686_28_gram1579 : Tree 12 := .split 43 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a584934031a621984061a5849343514031a62184a0984061a58493a073547143517051a621a321983084a7807375a154a1a4714371a271974187317031 3 7 (103288366973610) box27686_28_gram1580 box27686_28_gram1581
private theorem box27686_28_gram1579_checked : box27686_28_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1577_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1579_run box27686_28_gram1579_left_eq box27686_28_gram1579_right_eq box27686_28_gram1580_checked box27686_28_gram1581_checked

def box27686_28_gram1577 : Tree 12 := .split 6 0x61736320a0516021507375a1 1 7 (-91560166302525) box27686_28_gram1578 box27686_28_gram1579
private theorem box27686_28_gram1577_checked : box27686_28_gram1577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1573_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1577_run box27686_28_gram1577_left_eq box27686_28_gram1577_right_eq box27686_28_gram1578_checked box27686_28_gram1579_checked

def box27686_28_gram1573 : Tree 12 := .split 20 0x9231213032108273213032102130321021303210923082302130a273917376536372327175317031 1 10 (96415740332583) box27686_28_gram1574 box27686_28_gram1577
private theorem box27686_28_gram1573_checked : box27686_28_gram1573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1539_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1573_run box27686_28_gram1573_left_eq box27686_28_gram1573_right_eq box27686_28_gram1574_checked box27686_28_gram1577_checked

def box27686_28_gram1539 : Tree 12 := .split 3 0x321021303271 3 7 (91526551771896) box27686_28_gram1540 box27686_28_gram1573
theorem box27686_28_gram1539_checked : box27686_28_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1538_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1539_run box27686_28_gram1539_left_eq box27686_28_gram1539_right_eq box27686_28_gram1540_checked box27686_28_gram1573_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
