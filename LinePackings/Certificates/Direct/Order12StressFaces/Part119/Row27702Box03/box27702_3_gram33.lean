module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds

/-! # Gram checks for row 27702 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram1_right.bind (run row27702Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box27702_3_gram33_run0 : Option (Grid 12) := box27702_3_gram33_run0Rows.map Grid.ofRows
private theorem box27702_3_gram33_run0_eq : (box27702_3_gram1_right.bind (run row27702Orientation.signs 1 0x43b9)) = box27702_3_gram33_run0 := by decide +kernel

private theorem box27702_3_gram33_run : box27702_3_gram1_right.bind (run row27702Orientation.signs 1 0x43b9) = box27702_3_gram33_run0 :=
  box27702_3_gram33_run0_eq

private def box27702_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram33_run0 0 0 1 11 (61036999605240) false).map Grid.toRows)
private def box27702_3_gram33_left : Option (Grid 12) := box27702_3_gram33_leftRows.map Grid.ofRows
private theorem box27702_3_gram33_left_eq : splitChild? row27702Orientation.signs box27702_3_gram33_run0 0 0 1 11 (61036999605240) false = box27702_3_gram33_left := by decide +kernel

private def box27702_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram33_run0 0 0 1 11 (61036999605240) true).map Grid.toRows)
private def box27702_3_gram33_right : Option (Grid 12) := box27702_3_gram33_rightRows.map Grid.ofRows
private theorem box27702_3_gram33_right_eq : splitChild? row27702Orientation.signs box27702_3_gram33_run0 0 0 1 11 (61036999605240) true = box27702_3_gram33_right := by decide +kernel

private theorem box27702_3_gram34_run : box27702_3_gram33_left.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram33_left :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram33_left

private def box27702_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram33_left 0 0 3 11 (-83566488329134) false).map Grid.toRows)
private def box27702_3_gram34_left : Option (Grid 12) := box27702_3_gram34_leftRows.map Grid.ofRows
private theorem box27702_3_gram34_left_eq : splitChild? row27702Orientation.signs box27702_3_gram33_left 0 0 3 11 (-83566488329134) false = box27702_3_gram34_left := by decide +kernel

private def box27702_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram33_left 0 0 3 11 (-83566488329134) true).map Grid.toRows)
private def box27702_3_gram34_right : Option (Grid 12) := box27702_3_gram34_rightRows.map Grid.ofRows
private theorem box27702_3_gram34_right_eq : splitChild? row27702Orientation.signs box27702_3_gram33_left 0 0 3 11 (-83566488329134) true = box27702_3_gram34_right := by decide +kernel

private def box27702_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram34_left.bind (run row27702Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27702_3_gram35_run0 : Option (Grid 12) := box27702_3_gram35_run0Rows.map Grid.ofRows
private theorem box27702_3_gram35_run0_eq : (box27702_3_gram34_left.bind (run row27702Orientation.signs 1 0x63b9)) = box27702_3_gram35_run0 := by decide +kernel

private theorem box27702_3_gram35_run : box27702_3_gram34_left.bind (run row27702Orientation.signs 1 0x63b9) = box27702_3_gram35_run0 :=
  box27702_3_gram35_run0_eq

private def box27702_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram35_run0 0 0 1 11 (38932632380941) false).map Grid.toRows)
private def box27702_3_gram35_left : Option (Grid 12) := box27702_3_gram35_leftRows.map Grid.ofRows
private theorem box27702_3_gram35_left_eq : splitChild? row27702Orientation.signs box27702_3_gram35_run0 0 0 1 11 (38932632380941) false = box27702_3_gram35_left := by decide +kernel

private def box27702_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram35_run0 0 0 1 11 (38932632380941) true).map Grid.toRows)
private def box27702_3_gram35_right : Option (Grid 12) := box27702_3_gram35_rightRows.map Grid.ofRows
private theorem box27702_3_gram35_right_eq : splitChild? row27702Orientation.signs box27702_3_gram35_run0 0 0 1 11 (38932632380941) true = box27702_3_gram35_right := by decide +kernel

private def box27702_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram35_left.bind (run row27702Orientation.signs 20 0x312032b992b6b263b2612130321032b621b06120b2106094b0314031619464b391b39143b04343b1))).map Grid.toRows)
private def box27702_3_gram36_run0 : Option (Grid 12) := box27702_3_gram36_run0Rows.map Grid.ofRows
private theorem box27702_3_gram36_run0_eq : (box27702_3_gram35_left.bind (run row27702Orientation.signs 20 0x312032b992b6b263b2612130321032b621b06120b2106094b0314031619464b391b39143b04343b1)) = box27702_3_gram36_run0 := by decide +kernel

private theorem box27702_3_gram36_run : box27702_3_gram35_left.bind (run row27702Orientation.signs 20 0x312032b992b6b263b2612130321032b621b06120b2106094b0314031619464b391b39143b04343b1) = box27702_3_gram36_run0 :=
  box27702_3_gram36_run0_eq

def box27702_3_gram36 : Tree 12 := .close 20 0x312032b992b6b263b2612130321032b621b06120b2106094b0314031619464b391b39143b04343b1
private theorem box27702_3_gram36_checked : box27702_3_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram36_run (by decide +kernel)

private def box27702_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram35_right.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1))).map Grid.toRows)
private def box27702_3_gram37_run0 : Option (Grid 12) := box27702_3_gram37_run0Rows.map Grid.ofRows
private theorem box27702_3_gram37_run0_eq : (box27702_3_gram35_right.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1)) = box27702_3_gram37_run0 := by decide +kernel

private theorem box27702_3_gram37_run : box27702_3_gram35_right.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1) = box27702_3_gram37_run0 :=
  box27702_3_gram37_run0_eq

private def box27702_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram37_run0 0 0 3 11 (-103849678068653) false).map Grid.toRows)
private def box27702_3_gram37_left : Option (Grid 12) := box27702_3_gram37_leftRows.map Grid.ofRows
private theorem box27702_3_gram37_left_eq : splitChild? row27702Orientation.signs box27702_3_gram37_run0 0 0 3 11 (-103849678068653) false = box27702_3_gram37_left := by decide +kernel

private def box27702_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram37_run0 0 0 3 11 (-103849678068653) true).map Grid.toRows)
private def box27702_3_gram37_right : Option (Grid 12) := box27702_3_gram37_rightRows.map Grid.ofRows
private theorem box27702_3_gram37_right_eq : splitChild? row27702Orientation.signs box27702_3_gram37_run0 0 0 3 11 (-103849678068653) true = box27702_3_gram37_right := by decide +kernel

private def box27702_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram37_left.bind (run row27702Orientation.signs 32 0x42a7a4b3a253a2b152b142b1b26121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b321b063b9a3b891b8a1b598b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_3_gram38_run0 : Option (Grid 12) := box27702_3_gram38_run0Rows.map Grid.ofRows
private theorem box27702_3_gram38_run0_eq : (box27702_3_gram37_left.bind (run row27702Orientation.signs 32 0x42a7a4b3a253a2b152b142b1b26121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b321b063b9a3b891b8a1b598b3ba5343b150b1b031)) = box27702_3_gram38_run0 := by decide +kernel

private def box27702_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram38_run0.bind (run row27702Orientation.signs 2 0x42a7a4b3))).map Grid.toRows)
private def box27702_3_gram38_run32 : Option (Grid 12) := box27702_3_gram38_run32Rows.map Grid.ofRows
private theorem box27702_3_gram38_run32_eq : (box27702_3_gram38_run0.bind (run row27702Orientation.signs 2 0x42a7a4b3)) = box27702_3_gram38_run32 := by decide +kernel

private theorem box27702_3_gram38_run : box27702_3_gram37_left.bind (run row27702Orientation.signs 34 0x42a7a4b3a253a2b152b142b1b26121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b321b063b9a3b891b8a1b598b3ba5343b150b1b031) = box27702_3_gram38_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x42a7a4b3a253a2b152b142b1b26121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b321b063b9a3b891b8a1b598b3ba5343b150b1b031 box27702_3_gram38_run0_eq (box27702_3_gram38_run32_eq)

def box27702_3_gram38 : Tree 12 := .close 34 0x42a7a4b3a253a2b152b142b1b26121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b321b063b9a3b891b8a1b598b3ba5343b150b1b031
private theorem box27702_3_gram38_checked : box27702_3_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram38_run (by decide +kernel)

private def box27702_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram37_right.bind (run row27702Orientation.signs 10 0x321032b992b621b3b26332b1b21063b9b263b031))).map Grid.toRows)
private def box27702_3_gram39_run0 : Option (Grid 12) := box27702_3_gram39_run0Rows.map Grid.ofRows
private theorem box27702_3_gram39_run0_eq : (box27702_3_gram37_right.bind (run row27702Orientation.signs 10 0x321032b992b621b3b26332b1b21063b9b263b031)) = box27702_3_gram39_run0 := by decide +kernel

private theorem box27702_3_gram39_run : box27702_3_gram37_right.bind (run row27702Orientation.signs 10 0x321032b992b621b3b26332b1b21063b9b263b031) = box27702_3_gram39_run0 :=
  box27702_3_gram39_run0_eq

def box27702_3_gram39 : Tree 12 := .close 10 0x321032b992b621b3b26332b1b21063b9b263b031
private theorem box27702_3_gram39_checked : box27702_3_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram39_run (by decide +kernel)

def box27702_3_gram37 : Tree 12 := .split 5 0x321021b0b031b04343b1 3 11 (-103849678068653) box27702_3_gram38 box27702_3_gram39
private theorem box27702_3_gram37_checked : box27702_3_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram37_run box27702_3_gram37_left_eq box27702_3_gram37_right_eq box27702_3_gram38_checked box27702_3_gram39_checked

def box27702_3_gram35 : Tree 12 := .split 1 0x63b9 1 11 (38932632380941) box27702_3_gram36 box27702_3_gram37
private theorem box27702_3_gram35_checked : box27702_3_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram35_run box27702_3_gram35_left_eq box27702_3_gram35_right_eq box27702_3_gram36_checked box27702_3_gram37_checked

private def box27702_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram34_right.bind (run row27702Orientation.signs 23 0xb062b0616031602121306120b21063b932b6609464b361b36143b0439043b341b4314031b21043b964b3b04343b1))).map Grid.toRows)
private def box27702_3_gram40_run0 : Option (Grid 12) := box27702_3_gram40_run0Rows.map Grid.ofRows
private theorem box27702_3_gram40_run0_eq : (box27702_3_gram34_right.bind (run row27702Orientation.signs 23 0xb062b0616031602121306120b21063b932b6609464b361b36143b0439043b341b4314031b21043b964b3b04343b1)) = box27702_3_gram40_run0 := by decide +kernel

private theorem box27702_3_gram40_run : box27702_3_gram34_right.bind (run row27702Orientation.signs 23 0xb062b0616031602121306120b21063b932b6609464b361b36143b0439043b341b4314031b21043b964b3b04343b1) = box27702_3_gram40_run0 :=
  box27702_3_gram40_run0_eq

def box27702_3_gram40 : Tree 12 := .close 23 0xb062b0616031602121306120b21063b932b6609464b361b36143b0439043b341b4314031b21043b964b3b04343b1
private theorem box27702_3_gram40_checked : box27702_3_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram40_run (by decide +kernel)

def box27702_3_gram34 : Tree 12 := .split 0 0x0 3 11 (-83566488329134) box27702_3_gram35 box27702_3_gram40
private theorem box27702_3_gram34_checked : box27702_3_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram34_run box27702_3_gram34_left_eq box27702_3_gram34_right_eq box27702_3_gram35_checked box27702_3_gram40_checked

private def box27702_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram33_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_3_gram41_run0 : Option (Grid 12) := box27702_3_gram41_run0Rows.map Grid.ofRows
private theorem box27702_3_gram41_run0_eq : (box27702_3_gram33_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_3_gram41_run0 := by decide +kernel

private theorem box27702_3_gram41_run : box27702_3_gram33_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_3_gram41_run0 :=
  box27702_3_gram41_run0_eq

private def box27702_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram41_run0 0 0 3 11 (-83566488329134) false).map Grid.toRows)
private def box27702_3_gram41_left : Option (Grid 12) := box27702_3_gram41_leftRows.map Grid.ofRows
private theorem box27702_3_gram41_left_eq : splitChild? row27702Orientation.signs box27702_3_gram41_run0 0 0 3 11 (-83566488329134) false = box27702_3_gram41_left := by decide +kernel

private def box27702_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram41_run0 0 0 3 11 (-83566488329134) true).map Grid.toRows)
private def box27702_3_gram41_right : Option (Grid 12) := box27702_3_gram41_rightRows.map Grid.ofRows
private theorem box27702_3_gram41_right_eq : splitChild? row27702Orientation.signs box27702_3_gram41_run0 0 0 3 11 (-83566488329134) true = box27702_3_gram41_right := by decide +kernel

private def box27702_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram41_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53))).map Grid.toRows)
private def box27702_3_gram42_run0 : Option (Grid 12) := box27702_3_gram42_run0Rows.map Grid.ofRows
private theorem box27702_3_gram42_run0_eq : (box27702_3_gram41_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53)) = box27702_3_gram42_run0 := by decide +kernel

private theorem box27702_3_gram42_run : box27702_3_gram41_left.bind (run row27702Orientation.signs 3 0xa3b8a1b5ba53) = box27702_3_gram42_run0 :=
  box27702_3_gram42_run0_eq

private def box27702_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram42_run0 0 0 1 11 (83141366829539) false).map Grid.toRows)
private def box27702_3_gram42_left : Option (Grid 12) := box27702_3_gram42_leftRows.map Grid.ofRows
private theorem box27702_3_gram42_left_eq : splitChild? row27702Orientation.signs box27702_3_gram42_run0 0 0 1 11 (83141366829539) false = box27702_3_gram42_left := by decide +kernel

private def box27702_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram42_run0 0 0 1 11 (83141366829539) true).map Grid.toRows)
private def box27702_3_gram42_right : Option (Grid 12) := box27702_3_gram42_rightRows.map Grid.ofRows
private theorem box27702_3_gram42_right_eq : splitChild? row27702Orientation.signs box27702_3_gram42_run0 0 0 1 11 (83141366829539) true = box27702_3_gram42_right := by decide +kernel

private theorem box27702_3_gram43_run : box27702_3_gram42_left.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram42_left :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram42_left

private def box27702_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram42_left 0 0 3 11 (-103849678068653) false).map Grid.toRows)
private def box27702_3_gram43_left : Option (Grid 12) := box27702_3_gram43_leftRows.map Grid.ofRows
private theorem box27702_3_gram43_left_eq : splitChild? row27702Orientation.signs box27702_3_gram42_left 0 0 3 11 (-103849678068653) false = box27702_3_gram43_left := by decide +kernel

private def box27702_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram42_left 0 0 3 11 (-103849678068653) true).map Grid.toRows)
private def box27702_3_gram43_right : Option (Grid 12) := box27702_3_gram43_rightRows.map Grid.ofRows
private theorem box27702_3_gram43_right_eq : splitChild? row27702Orientation.signs box27702_3_gram42_left 0 0 3 11 (-103849678068653) true = box27702_3_gram43_right := by decide +kernel

private def box27702_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram43_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_3_gram44_run0 : Option (Grid 12) := box27702_3_gram44_run0Rows.map Grid.ofRows
private theorem box27702_3_gram44_run0_eq : (box27702_3_gram43_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031)) = box27702_3_gram44_run0 := by decide +kernel

private theorem box27702_3_gram44_run : box27702_3_gram43_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031) = box27702_3_gram44_run0 :=
  box27702_3_gram44_run0_eq

private def box27702_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram44_run0 0 0 1 11 (72089183217389) false).map Grid.toRows)
private def box27702_3_gram44_left : Option (Grid 12) := box27702_3_gram44_leftRows.map Grid.ofRows
private theorem box27702_3_gram44_left_eq : splitChild? row27702Orientation.signs box27702_3_gram44_run0 0 0 1 11 (72089183217389) false = box27702_3_gram44_left := by decide +kernel

private def box27702_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram44_run0 0 0 1 11 (72089183217389) true).map Grid.toRows)
private def box27702_3_gram44_right : Option (Grid 12) := box27702_3_gram44_rightRows.map Grid.ofRows
private theorem box27702_3_gram44_right_eq : splitChild? row27702Orientation.signs box27702_3_gram44_run0 0 0 1 11 (72089183217389) true = box27702_3_gram44_right := by decide +kernel

private def box27702_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram44_left.bind (run row27702Orientation.signs 22 0x42a7a25352b142b121b0a2b3b2635263b26152613210a4b861b565b3ba53534121b0849384b154b143b1b031))).map Grid.toRows)
private def box27702_3_gram45_run0 : Option (Grid 12) := box27702_3_gram45_run0Rows.map Grid.ofRows
private theorem box27702_3_gram45_run0_eq : (box27702_3_gram44_left.bind (run row27702Orientation.signs 22 0x42a7a25352b142b121b0a2b3b2635263b26152613210a4b861b565b3ba53534121b0849384b154b143b1b031)) = box27702_3_gram45_run0 := by decide +kernel

private theorem box27702_3_gram45_run : box27702_3_gram44_left.bind (run row27702Orientation.signs 22 0x42a7a25352b142b121b0a2b3b2635263b26152613210a4b861b565b3ba53534121b0849384b154b143b1b031) = box27702_3_gram45_run0 :=
  box27702_3_gram45_run0_eq

def box27702_3_gram45 : Tree 12 := .close 22 0x42a7a25352b142b121b0a2b3b2635263b26152613210a4b861b565b3ba53534121b0849384b154b143b1b031
private theorem box27702_3_gram45_checked : box27702_3_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram45_run (by decide +kernel)

private def box27702_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram44_right.bind (run row27702Orientation.signs 4 0x534184b154b143b1))).map Grid.toRows)
private def box27702_3_gram46_run0 : Option (Grid 12) := box27702_3_gram46_run0Rows.map Grid.ofRows
private theorem box27702_3_gram46_run0_eq : (box27702_3_gram44_right.bind (run row27702Orientation.signs 4 0x534184b154b143b1)) = box27702_3_gram46_run0 := by decide +kernel

private theorem box27702_3_gram46_run : box27702_3_gram44_right.bind (run row27702Orientation.signs 4 0x534184b154b143b1) = box27702_3_gram46_run0 :=
  box27702_3_gram46_run0_eq

private def box27702_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram46_run0 0 0 3 11 (-113991272938412) false).map Grid.toRows)
private def box27702_3_gram46_left : Option (Grid 12) := box27702_3_gram46_leftRows.map Grid.ofRows
private theorem box27702_3_gram46_left_eq : splitChild? row27702Orientation.signs box27702_3_gram46_run0 0 0 3 11 (-113991272938412) false = box27702_3_gram46_left := by decide +kernel

private def box27702_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram46_run0 0 0 3 11 (-113991272938412) true).map Grid.toRows)
private def box27702_3_gram46_right : Option (Grid 12) := box27702_3_gram46_rightRows.map Grid.ofRows
private theorem box27702_3_gram46_right_eq : splitChild? row27702Orientation.signs box27702_3_gram46_run0 0 0 3 11 (-113991272938412) true = box27702_3_gram46_right := by decide +kernel

private def box27702_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram46_left.bind (run row27702Orientation.signs 32 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083b2633210a4b850b121b0b490b06284b1b2615261216061b380b384938193b08390836083ba53809186b963b9a3b852b6a1b561b598b395b365b391b3ba53b031))).map Grid.toRows)
private def box27702_3_gram47_run0 : Option (Grid 12) := box27702_3_gram47_run0Rows.map Grid.ofRows
private theorem box27702_3_gram47_run0_eq : (box27702_3_gram46_left.bind (run row27702Orientation.signs 32 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083b2633210a4b850b121b0b490b06284b1b2615261216061b380b384938193b08390836083ba53809186b963b9a3b852b6a1b561b598b395b365b391b3ba53b031)) = box27702_3_gram47_run0 := by decide +kernel

private def box27702_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram47_run0.bind (run row27702Orientation.signs 12 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083))).map Grid.toRows)
private def box27702_3_gram47_run32 : Option (Grid 12) := box27702_3_gram47_run32Rows.map Grid.ofRows
private theorem box27702_3_gram47_run32_eq : (box27702_3_gram47_run0.bind (run row27702Orientation.signs 12 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083)) = box27702_3_gram47_run32 := by decide +kernel

private theorem box27702_3_gram47_run : box27702_3_gram46_left.bind (run row27702Orientation.signs 44 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083b2633210a4b850b121b0b490b06284b1b2615261216061b380b384938193b08390836083ba53809186b963b9a3b852b6a1b561b598b395b365b391b3ba53b031) = box27702_3_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083b2633210a4b850b121b0b490b06284b1b2615261216061b380b384938193b08390836083ba53809186b963b9a3b852b6a1b561b598b395b365b391b3ba53b031 box27702_3_gram47_run0_eq (box27702_3_gram47_run32_eq)

def box27702_3_gram47 : Tree 12 := .close 44 0xa274a253a472a2b142b021b0b490529042a792b6a2b39083b2633210a4b850b121b0b490b06284b1b2615261216061b380b384938193b08390836083ba53809186b963b9a3b852b6a1b561b598b395b365b391b3ba53b031
private theorem box27702_3_gram47_checked : box27702_3_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram47_run (by decide +kernel)

private def box27702_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram46_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b1b031))).map Grid.toRows)
private def box27702_3_gram48_run0 : Option (Grid 12) := box27702_3_gram48_run0Rows.map Grid.ofRows
private theorem box27702_3_gram48_run0_eq : (box27702_3_gram46_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b1b031)) = box27702_3_gram48_run0 := by decide +kernel

private theorem box27702_3_gram48_run : box27702_3_gram46_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b1b031) = box27702_3_gram48_run0 :=
  box27702_3_gram48_run0_eq

def box27702_3_gram48 : Tree 12 := .close 14 0xb42042a7a2b1b26121b0a4b8a1b561b565b361b38493ba5353b1b031
private theorem box27702_3_gram48_checked : box27702_3_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram48_run (by decide +kernel)

def box27702_3_gram46 : Tree 12 := .split 4 0x534184b154b143b1 3 11 (-113991272938412) box27702_3_gram47 box27702_3_gram48
private theorem box27702_3_gram46_checked : box27702_3_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram46_run box27702_3_gram46_left_eq box27702_3_gram46_right_eq box27702_3_gram47_checked box27702_3_gram48_checked

def box27702_3_gram44 : Tree 12 := .split 7 0x549063b9a3b898b3ba5350b1b031 1 11 (72089183217389) box27702_3_gram45 box27702_3_gram46
private theorem box27702_3_gram44_checked : box27702_3_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram44_run box27702_3_gram44_left_eq box27702_3_gram44_right_eq box27702_3_gram45_checked box27702_3_gram46_checked

private def box27702_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram43_right.bind (run row27702Orientation.signs 32 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b2613261213032106132326121303210ba85613285b184b1326121303210856381632163613252613261321086b365b361b3849321b063b961b598b365b353b1b031))).map Grid.toRows)
private def box27702_3_gram49_run0 : Option (Grid 12) := box27702_3_gram49_run0Rows.map Grid.ofRows
private theorem box27702_3_gram49_run0_eq : (box27702_3_gram43_right.bind (run row27702Orientation.signs 32 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b2613261213032106132326121303210ba85613285b184b1326121303210856381632163613252613261321086b365b361b3849321b063b961b598b365b353b1b031)) = box27702_3_gram49_run0 := by decide +kernel

private def box27702_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram49_run0.bind (run row27702Orientation.signs 25 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b261))).map Grid.toRows)
private def box27702_3_gram49_run32 : Option (Grid 12) := box27702_3_gram49_run32Rows.map Grid.ofRows
private theorem box27702_3_gram49_run32_eq : (box27702_3_gram49_run0.bind (run row27702Orientation.signs 25 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b261)) = box27702_3_gram49_run32 := by decide +kernel

private theorem box27702_3_gram49_run : box27702_3_gram43_right.bind (run row27702Orientation.signs 57 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b2613261213032106132326121303210ba85613285b184b1326121303210856381632163613252613261321086b365b361b3849321b063b961b598b365b353b1b031) = box27702_3_gram49_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b2613261213032106132326121303210ba85613285b184b1326121303210856381632163613252613261321086b365b361b3849321b063b961b598b365b353b1b031 box27702_3_gram49_run0_eq (box27702_3_gram49_run32_eq)

def box27702_3_gram49 : Tree 12 := .close 57 0xa274a263a653a472a632a2b142b1ba8121303210a4b8a3b842a7a1b5ba8565b38563a653a253ba3286b1a2b152b15361b2613261213032106132326121303210ba85613285b184b1326121303210856381632163613252613261321086b365b361b3849321b063b961b598b365b353b1b031
private theorem box27702_3_gram49_checked : box27702_3_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram49_run (by decide +kernel)

def box27702_3_gram43 : Tree 12 := .split 0 0x0 3 11 (-103849678068653) box27702_3_gram44 box27702_3_gram49
private theorem box27702_3_gram43_checked : box27702_3_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram43_run box27702_3_gram43_left_eq box27702_3_gram43_right_eq box27702_3_gram44_checked box27702_3_gram49_checked

private def box27702_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram42_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031))).map Grid.toRows)
private def box27702_3_gram50_run0 : Option (Grid 12) := box27702_3_gram50_run0Rows.map Grid.ofRows
private theorem box27702_3_gram50_run0_eq : (box27702_3_gram42_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031)) = box27702_3_gram50_run0 := by decide +kernel

private theorem box27702_3_gram50_run : box27702_3_gram42_right.bind (run row27702Orientation.signs 5 0x5490a1b550b1b041b031) = box27702_3_gram50_run0 :=
  box27702_3_gram50_run0_eq

private def box27702_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram50_run0 0 0 3 11 (-103849678068653) false).map Grid.toRows)
private def box27702_3_gram50_left : Option (Grid 12) := box27702_3_gram50_leftRows.map Grid.ofRows
private theorem box27702_3_gram50_left_eq : splitChild? row27702Orientation.signs box27702_3_gram50_run0 0 0 3 11 (-103849678068653) false = box27702_3_gram50_left := by decide +kernel

private def box27702_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram50_run0 0 0 3 11 (-103849678068653) true).map Grid.toRows)
private def box27702_3_gram50_right : Option (Grid 12) := box27702_3_gram50_rightRows.map Grid.ofRows
private theorem box27702_3_gram50_right_eq : splitChild? row27702Orientation.signs box27702_3_gram50_run0 0 0 3 11 (-103849678068653) true = box27702_3_gram50_right := by decide +kernel

private def box27702_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram50_left.bind (run row27702Orientation.signs 9 0x809186b963b9a9b8a3b8a1b598b391b3ba53))).map Grid.toRows)
private def box27702_3_gram51_run0 : Option (Grid 12) := box27702_3_gram51_run0Rows.map Grid.ofRows
private theorem box27702_3_gram51_run0_eq : (box27702_3_gram50_left.bind (run row27702Orientation.signs 9 0x809186b963b9a9b8a3b8a1b598b391b3ba53)) = box27702_3_gram51_run0 := by decide +kernel

private theorem box27702_3_gram51_run : box27702_3_gram50_left.bind (run row27702Orientation.signs 9 0x809186b963b9a9b8a3b8a1b598b391b3ba53) = box27702_3_gram51_run0 :=
  box27702_3_gram51_run0_eq

private def box27702_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram51_run0 0 0 1 11 (94193550441688) false).map Grid.toRows)
private def box27702_3_gram51_left : Option (Grid 12) := box27702_3_gram51_leftRows.map Grid.ofRows
private theorem box27702_3_gram51_left_eq : splitChild? row27702Orientation.signs box27702_3_gram51_run0 0 0 1 11 (94193550441688) false = box27702_3_gram51_left := by decide +kernel

private def box27702_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram51_run0 0 0 1 11 (94193550441688) true).map Grid.toRows)
private def box27702_3_gram51_right : Option (Grid 12) := box27702_3_gram51_rightRows.map Grid.ofRows
private theorem box27702_3_gram51_right_eq : splitChild? row27702Orientation.signs box27702_3_gram51_run0 0 0 1 11 (94193550441688) true = box27702_3_gram51_right := by decide +kernel

private def box27702_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram51_left.bind (run row27702Orientation.signs 7 0x534152b084b154b143b150b1b031))).map Grid.toRows)
private def box27702_3_gram52_run0 : Option (Grid 12) := box27702_3_gram52_run0Rows.map Grid.ofRows
private theorem box27702_3_gram52_run0_eq : (box27702_3_gram51_left.bind (run row27702Orientation.signs 7 0x534152b084b154b143b150b1b031)) = box27702_3_gram52_run0 := by decide +kernel

private theorem box27702_3_gram52_run : box27702_3_gram51_left.bind (run row27702Orientation.signs 7 0x534152b084b154b143b150b1b031) = box27702_3_gram52_run0 :=
  box27702_3_gram52_run0_eq

private def box27702_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram52_run0 0 0 3 11 (-113991272938412) false).map Grid.toRows)
private def box27702_3_gram52_left : Option (Grid 12) := box27702_3_gram52_leftRows.map Grid.ofRows
private theorem box27702_3_gram52_left_eq : splitChild? row27702Orientation.signs box27702_3_gram52_run0 0 0 3 11 (-113991272938412) false = box27702_3_gram52_left := by decide +kernel

private def box27702_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram52_run0 0 0 3 11 (-113991272938412) true).map Grid.toRows)
private def box27702_3_gram52_right : Option (Grid 12) := box27702_3_gram52_rightRows.map Grid.ofRows
private theorem box27702_3_gram52_right_eq : splitChild? row27702Orientation.signs box27702_3_gram52_run0 0 0 3 11 (-113991272938412) true = box27702_3_gram52_right := by decide +kernel

private def box27702_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram52_left.bind (run row27702Orientation.signs 18 0xb42042a7a2b3b263ba53b062325063b9a4b8a3b852b665b384936083ba5380b150b1b031))).map Grid.toRows)
private def box27702_3_gram53_run0 : Option (Grid 12) := box27702_3_gram53_run0Rows.map Grid.ofRows
private theorem box27702_3_gram53_run0_eq : (box27702_3_gram52_left.bind (run row27702Orientation.signs 18 0xb42042a7a2b3b263ba53b062325063b9a4b8a3b852b665b384936083ba5380b150b1b031)) = box27702_3_gram53_run0 := by decide +kernel

private theorem box27702_3_gram53_run : box27702_3_gram52_left.bind (run row27702Orientation.signs 18 0xb42042a7a2b3b263ba53b062325063b9a4b8a3b852b665b384936083ba5380b150b1b031) = box27702_3_gram53_run0 :=
  box27702_3_gram53_run0_eq

def box27702_3_gram53 : Tree 12 := .close 18 0xb42042a7a2b3b263ba53b062325063b9a4b8a3b852b665b384936083ba5380b150b1b031
private theorem box27702_3_gram53_checked : box27702_3_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram53_run (by decide +kernel)

private def box27702_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram52_right.bind (run row27702Orientation.signs 32 0x42a7a253a2b142b032b0b490529021903210a4b892b6b263b062b261b49021902160914052b6618461b384939083608380915261645186b963b961b598b365b364b391b361b3ba53))).map Grid.toRows)
private def box27702_3_gram54_run0 : Option (Grid 12) := box27702_3_gram54_run0Rows.map Grid.ofRows
private theorem box27702_3_gram54_run0_eq : (box27702_3_gram52_right.bind (run row27702Orientation.signs 32 0x42a7a253a2b142b032b0b490529021903210a4b892b6b263b062b261b49021902160914052b6618461b384939083608380915261645186b963b961b598b365b364b391b361b3ba53)) = box27702_3_gram54_run0 := by decide +kernel

private def box27702_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram54_run0.bind (run row27702Orientation.signs 4 0x42a7a253a2b142b0))).map Grid.toRows)
private def box27702_3_gram54_run32 : Option (Grid 12) := box27702_3_gram54_run32Rows.map Grid.ofRows
private theorem box27702_3_gram54_run32_eq : (box27702_3_gram54_run0.bind (run row27702Orientation.signs 4 0x42a7a253a2b142b0)) = box27702_3_gram54_run32 := by decide +kernel

private theorem box27702_3_gram54_run : box27702_3_gram52_right.bind (run row27702Orientation.signs 36 0x42a7a253a2b142b032b0b490529021903210a4b892b6b263b062b261b49021902160914052b6618461b384939083608380915261645186b963b961b598b365b364b391b361b3ba53) = box27702_3_gram54_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x42a7a253a2b142b032b0b490529021903210a4b892b6b263b062b261b49021902160914052b6618461b384939083608380915261645186b963b961b598b365b364b391b361b3ba53 box27702_3_gram54_run0_eq (box27702_3_gram54_run32_eq)

def box27702_3_gram54 : Tree 12 := .close 36 0x42a7a253a2b142b032b0b490529021903210a4b892b6b263b062b261b49021902160914052b6618461b384939083608380915261645186b963b961b598b365b364b391b361b3ba53
private theorem box27702_3_gram54_checked : box27702_3_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram54_run (by decide +kernel)

def box27702_3_gram52 : Tree 12 := .split 7 0x534152b084b154b143b150b1b031 3 11 (-113991272938412) box27702_3_gram53 box27702_3_gram54
private theorem box27702_3_gram52_checked : box27702_3_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram52_run box27702_3_gram52_left_eq box27702_3_gram52_right_eq box27702_3_gram53_checked box27702_3_gram54_checked

private def box27702_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram51_right.bind (run row27702Orientation.signs 32 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b892b680b4b261b490216091409083608380b4b49052b6618465b39083ba53a95364815341403152b0a1b564b391b361b380b3849384b154b143b150b1b041b031))).map Grid.toRows)
private def box27702_3_gram55_run0 : Option (Grid 12) := box27702_3_gram55_run0Rows.map Grid.ofRows
private theorem box27702_3_gram55_run0_eq : (box27702_3_gram51_right.bind (run row27702Orientation.signs 32 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b892b680b4b261b490216091409083608380b4b49052b6618465b39083ba53a95364815341403152b0a1b564b391b361b380b3849384b154b143b150b1b041b031)) = box27702_3_gram55_run0 := by decide +kernel

private def box27702_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram55_run0.bind (run row27702Orientation.signs 25 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b8))).map Grid.toRows)
private def box27702_3_gram55_run32 : Option (Grid 12) := box27702_3_gram55_run32Rows.map Grid.ofRows
private theorem box27702_3_gram55_run32_eq : (box27702_3_gram55_run0.bind (run row27702Orientation.signs 25 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b8)) = box27702_3_gram55_run32 := by decide +kernel

private theorem box27702_3_gram55_run : box27702_3_gram51_right.bind (run row27702Orientation.signs 57 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b892b680b4b261b490216091409083608380b4b49052b6618465b39083ba53a95364815341403152b0a1b564b391b361b380b3849384b154b143b150b1b041b031) = box27702_3_gram55_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b892b680b4b261b490216091409083608380b4b49052b6618465b39083ba53a95364815341403152b0a1b564b391b361b380b3849384b154b143b150b1b041b031 box27702_3_gram55_run0_eq (box27702_3_gram55_run32_eq)

def box27702_3_gram55 : Tree 12 := .close 57 0xa274a253a472a29142b032b05290219032b942a792b6b263a29195b092b02190321092b6a981b2612190216090836083a4b892b680b4b261b490216091409083608380b4b49052b6618465b39083ba53a95364815341403152b0a1b564b391b361b380b3849384b154b143b150b1b041b031
private theorem box27702_3_gram55_checked : box27702_3_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram55_run (by decide +kernel)

def box27702_3_gram51 : Tree 12 := .split 9 0x809186b963b9a9b8a3b8a1b598b391b3ba53 1 11 (94193550441688) box27702_3_gram52 box27702_3_gram55
private theorem box27702_3_gram51_checked : box27702_3_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram51_run box27702_3_gram51_left_eq box27702_3_gram51_right_eq box27702_3_gram52_checked box27702_3_gram55_checked

private def box27702_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram50_right.bind (run row27702Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27702_3_gram56_run0 : Option (Grid 12) := box27702_3_gram56_run0Rows.map Grid.ofRows
private theorem box27702_3_gram56_run0_eq : (box27702_3_gram50_right.bind (run row27702Orientation.signs 2 0x63b998b3)) = box27702_3_gram56_run0 := by decide +kernel

private theorem box27702_3_gram56_run : box27702_3_gram50_right.bind (run row27702Orientation.signs 2 0x63b998b3) = box27702_3_gram56_run0 :=
  box27702_3_gram56_run0_eq

private def box27702_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram56_run0 0 0 1 11 (94193550441688) false).map Grid.toRows)
private def box27702_3_gram56_left : Option (Grid 12) := box27702_3_gram56_leftRows.map Grid.ofRows
private theorem box27702_3_gram56_left_eq : splitChild? row27702Orientation.signs box27702_3_gram56_run0 0 0 1 11 (94193550441688) false = box27702_3_gram56_left := by decide +kernel

private def box27702_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram56_run0 0 0 1 11 (94193550441688) true).map Grid.toRows)
private def box27702_3_gram56_right : Option (Grid 12) := box27702_3_gram56_rightRows.map Grid.ofRows
private theorem box27702_3_gram56_right_eq : splitChild? row27702Orientation.signs box27702_3_gram56_run0 0 0 1 11 (94193550441688) true = box27702_3_gram56_right := by decide +kernel

private def box27702_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram56_left.bind (run row27702Orientation.signs 29 0xb2633210326121b0b26361323210326121b0b2638163526132613210a9b8a4b8ba8561b3856321b0823061b565b3849384b153b143b180b1b031))).map Grid.toRows)
private def box27702_3_gram57_run0 : Option (Grid 12) := box27702_3_gram57_run0Rows.map Grid.ofRows
private theorem box27702_3_gram57_run0_eq : (box27702_3_gram56_left.bind (run row27702Orientation.signs 29 0xb2633210326121b0b26361323210326121b0b2638163526132613210a9b8a4b8ba8561b3856321b0823061b565b3849384b153b143b180b1b031)) = box27702_3_gram57_run0 := by decide +kernel

private theorem box27702_3_gram57_run : box27702_3_gram56_left.bind (run row27702Orientation.signs 29 0xb2633210326121b0b26361323210326121b0b2638163526132613210a9b8a4b8ba8561b3856321b0823061b565b3849384b153b143b180b1b031) = box27702_3_gram57_run0 :=
  box27702_3_gram57_run0_eq

private def box27702_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram57_run0 0 0 3 11 (-93708083198894) false).map Grid.toRows)
private def box27702_3_gram57_left : Option (Grid 12) := box27702_3_gram57_leftRows.map Grid.ofRows
private theorem box27702_3_gram57_left_eq : splitChild? row27702Orientation.signs box27702_3_gram57_run0 0 0 3 11 (-93708083198894) false = box27702_3_gram57_left := by decide +kernel

private def box27702_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram57_run0 0 0 3 11 (-93708083198894) true).map Grid.toRows)
private def box27702_3_gram57_right : Option (Grid 12) := box27702_3_gram57_rightRows.map Grid.ofRows
private theorem box27702_3_gram57_right_eq : splitChild? row27702Orientation.signs box27702_3_gram57_run0 0 0 3 11 (-93708083198894) true = box27702_3_gram57_right := by decide +kernel

private def box27702_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram57_left.bind (run row27702Orientation.signs 32 0x4290924042a792b692b3b2639053a472a28182613261403142b021b0321086b963b9a4b8a1b598b395b381b361b38493b263ba5353b143b1a2b182b150b1b03121b0))).map Grid.toRows)
private def box27702_3_gram58_run0 : Option (Grid 12) := box27702_3_gram58_run0Rows.map Grid.ofRows
private theorem box27702_3_gram58_run0_eq : (box27702_3_gram57_left.bind (run row27702Orientation.signs 32 0x4290924042a792b692b3b2639053a472a28182613261403142b021b0321086b963b9a4b8a1b598b395b381b361b38493b263ba5353b143b1a2b182b150b1b03121b0)) = box27702_3_gram58_run0 := by decide +kernel

private def box27702_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram58_run0.bind (run row27702Orientation.signs 1 0x4290))).map Grid.toRows)
private def box27702_3_gram58_run32 : Option (Grid 12) := box27702_3_gram58_run32Rows.map Grid.ofRows
private theorem box27702_3_gram58_run32_eq : (box27702_3_gram58_run0.bind (run row27702Orientation.signs 1 0x4290)) = box27702_3_gram58_run32 := by decide +kernel

private theorem box27702_3_gram58_run : box27702_3_gram57_left.bind (run row27702Orientation.signs 33 0x4290924042a792b692b3b2639053a472a28182613261403142b021b0321086b963b9a4b8a1b598b395b381b361b38493b263ba5353b143b1a2b182b150b1b03121b0) = box27702_3_gram58_run32 :=
  run_from_eq row27702Orientation.signs 32 1 0x4290924042a792b692b3b2639053a472a28182613261403142b021b0321086b963b9a4b8a1b598b395b381b361b38493b263ba5353b143b1a2b182b150b1b03121b0 box27702_3_gram58_run0_eq (box27702_3_gram58_run32_eq)

def box27702_3_gram58 : Tree 12 := .close 33 0x4290924042a792b692b3b2639053a472a28182613261403142b021b0321086b963b9a4b8a1b598b395b381b361b38493b263ba5353b143b1a2b182b150b1b03121b0
private theorem box27702_3_gram58_checked : box27702_3_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram58_run (by decide +kernel)

private def box27702_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram57_right.bind (run row27702Orientation.signs 32 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b14391a2818261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3b263a2539053613253b1a2b152b132b150b1b031))).map Grid.toRows)
private def box27702_3_gram59_run0 : Option (Grid 12) := box27702_3_gram59_run0Rows.map Grid.ofRows
private theorem box27702_3_gram59_run0_eq : (box27702_3_gram57_right.bind (run row27702Orientation.signs 32 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b14391a2818261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3b263a2539053613253b1a2b152b132b150b1b031)) = box27702_3_gram59_run0 := by decide +kernel

private def box27702_3_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram59_run0.bind (run row27702Orientation.signs 13 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b1))).map Grid.toRows)
private def box27702_3_gram59_run32 : Option (Grid 12) := box27702_3_gram59_run32Rows.map Grid.ofRows
private theorem box27702_3_gram59_run32_eq : (box27702_3_gram59_run0.bind (run row27702Orientation.signs 13 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b1)) = box27702_3_gram59_run32 := by decide +kernel

private theorem box27702_3_gram59_run : box27702_3_gram57_right.bind (run row27702Orientation.signs 45 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b14391a2818261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3b263a2539053613253b1a2b152b132b150b1b031) = box27702_3_gram59_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b14391a2818261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3b263a2539053613253b1a2b152b132b150b1b031 box27702_3_gram59_run0_eq (box27702_3_gram59_run32_eq)

def box27702_3_gram59 : Tree 12 := .close 45 0x208682a5a2b4ba84a27486b384938563b2635263a47252b142b14391a2818261326121b0a49086b963b9a9b842a7a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3b263a2539053613253b1a2b152b132b150b1b031
private theorem box27702_3_gram59_checked : box27702_3_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram59_run (by decide +kernel)

def box27702_3_gram57 : Tree 12 := .split 29 0xb2633210326121b0b26361323210326121b0b2638163526132613210a9b8a4b8ba8561b3856321b0823061b565b3849384b153b143b180b1b031 3 11 (-93708083198894) box27702_3_gram58 box27702_3_gram59
private theorem box27702_3_gram57_checked : box27702_3_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram57_run box27702_3_gram57_left_eq box27702_3_gram57_right_eq box27702_3_gram58_checked box27702_3_gram59_checked

private def box27702_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram56_right.bind (run row27702Orientation.signs 7 0x5341a1b584b154b143b1ba81b041))).map Grid.toRows)
private def box27702_3_gram60_run0 : Option (Grid 12) := box27702_3_gram60_run0Rows.map Grid.ofRows
private theorem box27702_3_gram60_run0_eq : (box27702_3_gram56_right.bind (run row27702Orientation.signs 7 0x5341a1b584b154b143b1ba81b041)) = box27702_3_gram60_run0 := by decide +kernel

private theorem box27702_3_gram60_run : box27702_3_gram56_right.bind (run row27702Orientation.signs 7 0x5341a1b584b154b143b1ba81b041) = box27702_3_gram60_run0 :=
  box27702_3_gram60_run0_eq

private def box27702_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram60_run0 0 0 3 11 (-93708083198894) false).map Grid.toRows)
private def box27702_3_gram60_left : Option (Grid 12) := box27702_3_gram60_leftRows.map Grid.ofRows
private theorem box27702_3_gram60_left_eq : splitChild? row27702Orientation.signs box27702_3_gram60_run0 0 0 3 11 (-93708083198894) false = box27702_3_gram60_left := by decide +kernel

private def box27702_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram60_run0 0 0 3 11 (-93708083198894) true).map Grid.toRows)
private def box27702_3_gram60_right : Option (Grid 12) := box27702_3_gram60_rightRows.map Grid.ofRows
private theorem box27702_3_gram60_right_eq : splitChild? row27702Orientation.signs box27702_3_gram60_run0 0 0 3 11 (-93708083198894) true = box27702_3_gram60_right := by decide +kernel

private def box27702_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram60_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b1b490219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403163b998b386b364b391b343b1b031))).map Grid.toRows)
private def box27702_3_gram61_run0 : Option (Grid 12) := box27702_3_gram61_run0Rows.map Grid.ofRows
private theorem box27702_3_gram61_run0_eq : (box27702_3_gram60_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b1b490219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403163b998b386b364b391b343b1b031)) = box27702_3_gram61_run0 := by decide +kernel

private def box27702_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram61_run0.bind (run row27702Orientation.signs 2 0xb42042a7))).map Grid.toRows)
private def box27702_3_gram61_run32 : Option (Grid 12) := box27702_3_gram61_run32Rows.map Grid.ofRows
private theorem box27702_3_gram61_run32_eq : (box27702_3_gram61_run0.bind (run row27702Orientation.signs 2 0xb42042a7)) = box27702_3_gram61_run32 := by decide +kernel

private theorem box27702_3_gram61_run : box27702_3_gram60_left.bind (run row27702Orientation.signs 34 0xb42042a7b263a2b1b490219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403163b998b386b364b391b343b1b031) = box27702_3_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb42042a7b263a2b1b490219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403163b998b386b364b391b343b1b031 box27702_3_gram61_run0_eq (box27702_3_gram61_run32_eq)

def box27702_3_gram61 : Tree 12 := .close 34 0xb42042a7b263a2b1b490219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403163b998b386b364b391b343b1b031
private theorem box27702_3_gram61_checked : box27702_3_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram61_run (by decide +kernel)

private def box27702_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram60_right.bind (run row27702Orientation.signs 24 0x42a7a472a2b1ba81a481b26142b021b0a4b8a1b5ba8561b384938563b26386b963b961b598b386b365b381b353b1b031))).map Grid.toRows)
private def box27702_3_gram62_run0 : Option (Grid 12) := box27702_3_gram62_run0Rows.map Grid.ofRows
private theorem box27702_3_gram62_run0_eq : (box27702_3_gram60_right.bind (run row27702Orientation.signs 24 0x42a7a472a2b1ba81a481b26142b021b0a4b8a1b5ba8561b384938563b26386b963b961b598b386b365b381b353b1b031)) = box27702_3_gram62_run0 := by decide +kernel

private theorem box27702_3_gram62_run : box27702_3_gram60_right.bind (run row27702Orientation.signs 24 0x42a7a472a2b1ba81a481b26142b021b0a4b8a1b5ba8561b384938563b26386b963b961b598b386b365b381b353b1b031) = box27702_3_gram62_run0 :=
  box27702_3_gram62_run0_eq

def box27702_3_gram62 : Tree 12 := .close 24 0x42a7a472a2b1ba81a481b26142b021b0a4b8a1b5ba8561b384938563b26386b963b961b598b386b365b381b353b1b031
private theorem box27702_3_gram62_checked : box27702_3_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram62_run (by decide +kernel)

def box27702_3_gram60 : Tree 12 := .split 7 0x5341a1b584b154b143b1ba81b041 3 11 (-93708083198894) box27702_3_gram61 box27702_3_gram62
private theorem box27702_3_gram60_checked : box27702_3_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram60_run box27702_3_gram60_left_eq box27702_3_gram60_right_eq box27702_3_gram61_checked box27702_3_gram62_checked

def box27702_3_gram56 : Tree 12 := .split 2 0x63b998b3 1 11 (94193550441688) box27702_3_gram57 box27702_3_gram60
private theorem box27702_3_gram56_checked : box27702_3_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram56_run box27702_3_gram56_left_eq box27702_3_gram56_right_eq box27702_3_gram57_checked box27702_3_gram60_checked

def box27702_3_gram50 : Tree 12 := .split 5 0x5490a1b550b1b041b031 3 11 (-103849678068653) box27702_3_gram51 box27702_3_gram56
private theorem box27702_3_gram50_checked : box27702_3_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram50_run box27702_3_gram50_left_eq box27702_3_gram50_right_eq box27702_3_gram51_checked box27702_3_gram56_checked

def box27702_3_gram42 : Tree 12 := .split 3 0xa3b8a1b5ba53 1 11 (83141366829539) box27702_3_gram43 box27702_3_gram50
private theorem box27702_3_gram42_checked : box27702_3_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram42_run box27702_3_gram42_left_eq box27702_3_gram42_right_eq box27702_3_gram43_checked box27702_3_gram50_checked

private def box27702_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram41_right.bind (run row27702Orientation.signs 4 0x63b9b38663b9b386))).map Grid.toRows)
private def box27702_3_gram63_run0 : Option (Grid 12) := box27702_3_gram63_run0Rows.map Grid.ofRows
private theorem box27702_3_gram63_run0_eq : (box27702_3_gram41_right.bind (run row27702Orientation.signs 4 0x63b9b38663b9b386)) = box27702_3_gram63_run0 := by decide +kernel

private theorem box27702_3_gram63_run : box27702_3_gram41_right.bind (run row27702Orientation.signs 4 0x63b9b38663b9b386) = box27702_3_gram63_run0 :=
  box27702_3_gram63_run0_eq

private def box27702_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram63_run0 0 0 1 11 (83141366829539) false).map Grid.toRows)
private def box27702_3_gram63_left : Option (Grid 12) := box27702_3_gram63_leftRows.map Grid.ofRows
private theorem box27702_3_gram63_left_eq : splitChild? row27702Orientation.signs box27702_3_gram63_run0 0 0 1 11 (83141366829539) false = box27702_3_gram63_left := by decide +kernel

private def box27702_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram63_run0 0 0 1 11 (83141366829539) true).map Grid.toRows)
private def box27702_3_gram63_right : Option (Grid 12) := box27702_3_gram63_rightRows.map Grid.ofRows
private theorem box27702_3_gram63_right_eq : splitChild? row27702Orientation.signs box27702_3_gram63_run0 0 0 1 11 (83141366829539) true = box27702_3_gram63_right := by decide +kernel

private def box27702_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram63_left.bind (run row27702Orientation.signs 15 0x21b992b6b26391b291322130321092b6b2632130321032b621b0b210b031))).map Grid.toRows)
private def box27702_3_gram64_run0 : Option (Grid 12) := box27702_3_gram64_run0Rows.map Grid.ofRows
private theorem box27702_3_gram64_run0_eq : (box27702_3_gram63_left.bind (run row27702Orientation.signs 15 0x21b992b6b26391b291322130321092b6b2632130321032b621b0b210b031)) = box27702_3_gram64_run0 := by decide +kernel

private theorem box27702_3_gram64_run : box27702_3_gram63_left.bind (run row27702Orientation.signs 15 0x21b992b6b26391b291322130321092b6b2632130321032b621b0b210b031) = box27702_3_gram64_run0 :=
  box27702_3_gram64_run0_eq

def box27702_3_gram64 : Tree 12 := .close 15 0x21b992b6b26391b291322130321092b6b2632130321032b621b0b210b031
private theorem box27702_3_gram64_checked : box27702_3_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram64_run (by decide +kernel)

private def box27702_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram63_right.bind (run row27702Orientation.signs 10 0x3210526121b0b03161b8a1b561b565b3ba81b041))).map Grid.toRows)
private def box27702_3_gram65_run0 : Option (Grid 12) := box27702_3_gram65_run0Rows.map Grid.ofRows
private theorem box27702_3_gram65_run0_eq : (box27702_3_gram63_right.bind (run row27702Orientation.signs 10 0x3210526121b0b03161b8a1b561b565b3ba81b041)) = box27702_3_gram65_run0 := by decide +kernel

private theorem box27702_3_gram65_run : box27702_3_gram63_right.bind (run row27702Orientation.signs 10 0x3210526121b0b03161b8a1b561b565b3ba81b041) = box27702_3_gram65_run0 :=
  box27702_3_gram65_run0_eq

private def box27702_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram65_run0 0 0 3 11 (-64758989185459) false).map Grid.toRows)
private def box27702_3_gram65_left : Option (Grid 12) := box27702_3_gram65_leftRows.map Grid.ofRows
private theorem box27702_3_gram65_left_eq : splitChild? row27702Orientation.signs box27702_3_gram65_run0 0 0 3 11 (-64758989185459) false = box27702_3_gram65_left := by decide +kernel

private def box27702_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram65_run0 0 0 3 11 (-64758989185459) true).map Grid.toRows)
private def box27702_3_gram65_right : Option (Grid 12) := box27702_3_gram65_rightRows.map Grid.ofRows
private theorem box27702_3_gram65_right_eq : splitChild? row27702Orientation.signs box27702_3_gram65_run0 0 0 3 11 (-64758989185459) true = box27702_3_gram65_right := by decide +kernel

private def box27702_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram65_left.bind (run row27702Orientation.signs 32 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1ba81a281536182613261502121303210526381636132a2b1326121303210a9b8ba858563b263326121b086b365b361b3b26363b982b698b380b353b150b1b031))).map Grid.toRows)
private def box27702_3_gram66_run0 : Option (Grid 12) := box27702_3_gram66_run0Rows.map Grid.ofRows
private theorem box27702_3_gram66_run0_eq : (box27702_3_gram65_left.bind (run row27702Orientation.signs 32 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1ba81a281536182613261502121303210526381636132a2b1326121303210a9b8ba858563b263326121b086b365b361b3b26363b982b698b380b353b150b1b031)) = box27702_3_gram66_run0 := by decide +kernel

private def box27702_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram66_run0.bind (run row27702Orientation.signs 32 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1))).map Grid.toRows)
private def box27702_3_gram66_run32 : Option (Grid 12) := box27702_3_gram66_run32Rows.map Grid.ofRows
private theorem box27702_3_gram66_run32_eq : (box27702_3_gram66_run0.bind (run row27702Orientation.signs 32 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1)) = box27702_3_gram66_run32 := by decide +kernel

private def box27702_3_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram66_run32.bind (run row27702Orientation.signs 13 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095))).map Grid.toRows)
private def box27702_3_gram66_run64 : Option (Grid 12) := box27702_3_gram66_run64Rows.map Grid.ofRows
private theorem box27702_3_gram66_run64_eq : (box27702_3_gram66_run32.bind (run row27702Orientation.signs 13 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095)) = box27702_3_gram66_run64 := by decide +kernel

private theorem box27702_3_gram66_run : box27702_3_gram65_left.bind (run row27702Orientation.signs 77 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1ba81a281536182613261502121303210526381636132a2b1326121303210a9b8ba858563b263326121b086b365b361b3b26363b982b698b380b353b150b1b031) = box27702_3_gram66_run64 :=
  run_from_eq row27702Orientation.signs 32 45 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1ba81a281536182613261502121303210526381636132a2b1326121303210a9b8ba858563b263326121b086b365b361b3b26363b982b698b380b353b150b1b031 box27702_3_gram66_run0_eq (run_from_eq row27702Orientation.signs 32 13 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1 box27702_3_gram66_run32_eq (box27702_3_gram66_run64_eq))

def box27702_3_gram66 : Tree 12 := .close 77 0xa274a472a28182614231a490a94021303210a9b842a7a1b5a095ba8585638163905343b2a182a082a47261328032a281536182613261ba215021a49021303210a9b842a7a09565b3b263526381639053a082a0726132803242b1ba81a281536182613261502121303210526381636132a2b1326121303210a9b8ba858563b263326121b086b365b361b3b26363b982b698b380b353b150b1b031
private theorem box27702_3_gram66_checked : box27702_3_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram66_run (by decide +kernel)

private def box27702_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram65_right.bind (run row27702Orientation.signs 7 0x312032b6b386b263b21063b8b031))).map Grid.toRows)
private def box27702_3_gram67_run0 : Option (Grid 12) := box27702_3_gram67_run0Rows.map Grid.ofRows
private theorem box27702_3_gram67_run0_eq : (box27702_3_gram65_right.bind (run row27702Orientation.signs 7 0x312032b6b386b263b21063b8b031)) = box27702_3_gram67_run0 := by decide +kernel

private theorem box27702_3_gram67_run : box27702_3_gram65_right.bind (run row27702Orientation.signs 7 0x312032b6b386b263b21063b8b031) = box27702_3_gram67_run0 :=
  box27702_3_gram67_run0_eq

def box27702_3_gram67 : Tree 12 := .close 7 0x312032b6b386b263b21063b8b031
private theorem box27702_3_gram67_checked : box27702_3_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram67_run (by decide +kernel)

def box27702_3_gram65 : Tree 12 := .split 10 0x3210526121b0b03161b8a1b561b565b3ba81b041 3 11 (-64758989185459) box27702_3_gram66 box27702_3_gram67
private theorem box27702_3_gram65_checked : box27702_3_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram65_run box27702_3_gram65_left_eq box27702_3_gram65_right_eq box27702_3_gram66_checked box27702_3_gram67_checked

def box27702_3_gram63 : Tree 12 := .split 4 0x63b9b38663b9b386 1 11 (83141366829539) box27702_3_gram64 box27702_3_gram65
private theorem box27702_3_gram63_checked : box27702_3_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram63_run box27702_3_gram63_left_eq box27702_3_gram63_right_eq box27702_3_gram64_checked box27702_3_gram65_checked

def box27702_3_gram41 : Tree 12 := .split 1 0xb041 3 11 (-83566488329134) box27702_3_gram42 box27702_3_gram63
private theorem box27702_3_gram41_checked : box27702_3_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram41_run box27702_3_gram41_left_eq box27702_3_gram41_right_eq box27702_3_gram42_checked box27702_3_gram63_checked

def box27702_3_gram33 : Tree 12 := .split 1 0x43b9 1 11 (61036999605240) box27702_3_gram34 box27702_3_gram41
theorem box27702_3_gram33_checked : box27702_3_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram33_run box27702_3_gram33_left_eq box27702_3_gram33_right_eq box27702_3_gram34_checked box27702_3_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
