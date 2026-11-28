module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04.Bounds

/-! # Gram checks for row 27702 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram1_right.bind (run row27702Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box27702_4_gram33_run0 : Option (Grid 12) := box27702_4_gram33_run0Rows.map Grid.ofRows
private theorem box27702_4_gram33_run0_eq : (box27702_4_gram1_right.bind (run row27702Orientation.signs 1 0x43b9)) = box27702_4_gram33_run0 := by decide +kernel

private theorem box27702_4_gram33_run : box27702_4_gram1_right.bind (run row27702Orientation.signs 1 0x43b9) = box27702_4_gram33_run0 :=
  box27702_4_gram33_run0_eq

private def box27702_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram33_run0 0 0 1 11 (61669135916082) false).map Grid.toRows)
private def box27702_4_gram33_left : Option (Grid 12) := box27702_4_gram33_leftRows.map Grid.ofRows
private theorem box27702_4_gram33_left_eq : splitChild? row27702Orientation.signs box27702_4_gram33_run0 0 0 1 11 (61669135916082) false = box27702_4_gram33_left := by decide +kernel

private def box27702_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram33_run0 0 0 1 11 (61669135916082) true).map Grid.toRows)
private def box27702_4_gram33_right : Option (Grid 12) := box27702_4_gram33_rightRows.map Grid.ofRows
private theorem box27702_4_gram33_right_eq : splitChild? row27702Orientation.signs box27702_4_gram33_run0 0 0 1 11 (61669135916082) true = box27702_4_gram33_right := by decide +kernel

private theorem box27702_4_gram34_run : box27702_4_gram33_left.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram33_left :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram33_left

private def box27702_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram33_left 0 0 3 11 (-84221221598421) false).map Grid.toRows)
private def box27702_4_gram34_left : Option (Grid 12) := box27702_4_gram34_leftRows.map Grid.ofRows
private theorem box27702_4_gram34_left_eq : splitChild? row27702Orientation.signs box27702_4_gram33_left 0 0 3 11 (-84221221598421) false = box27702_4_gram34_left := by decide +kernel

private def box27702_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram33_left 0 0 3 11 (-84221221598421) true).map Grid.toRows)
private def box27702_4_gram34_right : Option (Grid 12) := box27702_4_gram34_rightRows.map Grid.ofRows
private theorem box27702_4_gram34_right_eq : splitChild? row27702Orientation.signs box27702_4_gram33_left 0 0 3 11 (-84221221598421) true = box27702_4_gram34_right := by decide +kernel

private def box27702_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram34_left.bind (run row27702Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27702_4_gram35_run0 : Option (Grid 12) := box27702_4_gram35_run0Rows.map Grid.ofRows
private theorem box27702_4_gram35_run0_eq : (box27702_4_gram34_left.bind (run row27702Orientation.signs 1 0x63b9)) = box27702_4_gram35_run0 := by decide +kernel

private theorem box27702_4_gram35_run : box27702_4_gram34_left.bind (run row27702Orientation.signs 1 0x63b9) = box27702_4_gram35_run0 :=
  box27702_4_gram35_run0_eq

private def box27702_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram35_run0 0 0 1 11 (39787037921996) false).map Grid.toRows)
private def box27702_4_gram35_left : Option (Grid 12) := box27702_4_gram35_leftRows.map Grid.ofRows
private theorem box27702_4_gram35_left_eq : splitChild? row27702Orientation.signs box27702_4_gram35_run0 0 0 1 11 (39787037921996) false = box27702_4_gram35_left := by decide +kernel

private def box27702_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram35_run0 0 0 1 11 (39787037921996) true).map Grid.toRows)
private def box27702_4_gram35_right : Option (Grid 12) := box27702_4_gram35_rightRows.map Grid.ofRows
private theorem box27702_4_gram35_right_eq : splitChild? row27702Orientation.signs box27702_4_gram35_run0 0 0 1 11 (39787037921996) true = box27702_4_gram35_right := by decide +kernel

private def box27702_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram35_left.bind (run row27702Orientation.signs 20 0x321021b661322130321032b992b6b263213032b992b6b296321092b621b0b21061b3b031b04343b1))).map Grid.toRows)
private def box27702_4_gram36_run0 : Option (Grid 12) := box27702_4_gram36_run0Rows.map Grid.ofRows
private theorem box27702_4_gram36_run0_eq : (box27702_4_gram35_left.bind (run row27702Orientation.signs 20 0x321021b661322130321032b992b6b263213032b992b6b296321092b621b0b21061b3b031b04343b1)) = box27702_4_gram36_run0 := by decide +kernel

private theorem box27702_4_gram36_run : box27702_4_gram35_left.bind (run row27702Orientation.signs 20 0x321021b661322130321032b992b6b263213032b992b6b296321092b621b0b21061b3b031b04343b1) = box27702_4_gram36_run0 :=
  box27702_4_gram36_run0_eq

def box27702_4_gram36 : Tree 12 := .close 20 0x321021b661322130321032b992b6b263213032b992b6b296321092b621b0b21061b3b031b04343b1
private theorem box27702_4_gram36_checked : box27702_4_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram36_run (by decide +kernel)

private def box27702_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram35_right.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1))).map Grid.toRows)
private def box27702_4_gram37_run0 : Option (Grid 12) := box27702_4_gram37_run0Rows.map Grid.ofRows
private theorem box27702_4_gram37_run0_eq : (box27702_4_gram35_right.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1)) = box27702_4_gram37_run0 := by decide +kernel

private theorem box27702_4_gram37_run : box27702_4_gram35_right.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1) = box27702_4_gram37_run0 :=
  box27702_4_gram37_run0_eq

private def box27702_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram37_run0 0 0 3 11 (-104456861777547) false).map Grid.toRows)
private def box27702_4_gram37_left : Option (Grid 12) := box27702_4_gram37_leftRows.map Grid.ofRows
private theorem box27702_4_gram37_left_eq : splitChild? row27702Orientation.signs box27702_4_gram37_run0 0 0 3 11 (-104456861777547) false = box27702_4_gram37_left := by decide +kernel

private def box27702_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram37_run0 0 0 3 11 (-104456861777547) true).map Grid.toRows)
private def box27702_4_gram37_right : Option (Grid 12) := box27702_4_gram37_rightRows.map Grid.ofRows
private theorem box27702_4_gram37_right_eq : splitChild? row27702Orientation.signs box27702_4_gram37_run0 0 0 3 11 (-104456861777547) true = box27702_4_gram37_right := by decide +kernel

private def box27702_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram37_left.bind (run row27702Orientation.signs 32 0xb4212130321042a7a4b3a253a2b152b1b261326121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b3859321b063b9a3b891b8a1b598b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_4_gram38_run0 : Option (Grid 12) := box27702_4_gram38_run0Rows.map Grid.ofRows
private theorem box27702_4_gram38_run0_eq : (box27702_4_gram37_left.bind (run row27702Orientation.signs 32 0xb4212130321042a7a4b3a253a2b152b1b261326121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b3859321b063b9a3b891b8a1b598b3ba5343b150b1b031)) = box27702_4_gram38_run0 := by decide +kernel

private def box27702_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram38_run0.bind (run row27702Orientation.signs 6 0xb4212130321042a7a4b3a253))).map Grid.toRows)
private def box27702_4_gram38_run32 : Option (Grid 12) := box27702_4_gram38_run32Rows.map Grid.ofRows
private theorem box27702_4_gram38_run32_eq : (box27702_4_gram38_run0.bind (run row27702Orientation.signs 6 0xb4212130321042a7a4b3a253)) = box27702_4_gram38_run32 := by decide +kernel

private theorem box27702_4_gram38_run : box27702_4_gram37_left.bind (run row27702Orientation.signs 38 0xb4212130321042a7a4b3a253a2b152b1b261326121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b3859321b063b9a3b891b8a1b598b3ba5343b150b1b031) = box27702_4_gram38_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0xb4212130321042a7a4b3a253a2b152b1b261326121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b3859321b063b9a3b891b8a1b598b3ba5343b150b1b031 box27702_4_gram38_run0_eq (box27702_4_gram38_run32_eq)

def box27702_4_gram38 : Tree 12 := .close 38 0xb4212130321042a7a4b3a253a2b152b1b261326121303210ba855263613285b1326152b021b061b3819361938563b263321065b391b3859321b063b9a3b891b8a1b598b3ba5343b150b1b031
private theorem box27702_4_gram38_checked : box27702_4_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram38_run (by decide +kernel)

private def box27702_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram37_right.bind (run row27702Orientation.signs 7 0x312032b992b6b263b21063b9b031))).map Grid.toRows)
private def box27702_4_gram39_run0 : Option (Grid 12) := box27702_4_gram39_run0Rows.map Grid.ofRows
private theorem box27702_4_gram39_run0_eq : (box27702_4_gram37_right.bind (run row27702Orientation.signs 7 0x312032b992b6b263b21063b9b031)) = box27702_4_gram39_run0 := by decide +kernel

private theorem box27702_4_gram39_run : box27702_4_gram37_right.bind (run row27702Orientation.signs 7 0x312032b992b6b263b21063b9b031) = box27702_4_gram39_run0 :=
  box27702_4_gram39_run0_eq

def box27702_4_gram39 : Tree 12 := .close 7 0x312032b992b6b263b21063b9b031
private theorem box27702_4_gram39_checked : box27702_4_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram39_run (by decide +kernel)

def box27702_4_gram37 : Tree 12 := .split 5 0x321021b0b031b04343b1 3 11 (-104456861777547) box27702_4_gram38 box27702_4_gram39
private theorem box27702_4_gram37_checked : box27702_4_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram37_run box27702_4_gram37_left_eq box27702_4_gram37_right_eq box27702_4_gram38_checked box27702_4_gram39_checked

def box27702_4_gram35 : Tree 12 := .split 1 0x63b9 1 11 (39787037921996) box27702_4_gram36 box27702_4_gram37
private theorem box27702_4_gram35_checked : box27702_4_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram35_run box27702_4_gram35_left_eq box27702_4_gram35_right_eq box27702_4_gram36_checked box27702_4_gram37_checked

private def box27702_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram34_right.bind (run row27702Orientation.signs 20 0x321032b621b621306120b21063b932b66194609464b3b0439043b341b4314031b21043b9b04343b1))).map Grid.toRows)
private def box27702_4_gram40_run0 : Option (Grid 12) := box27702_4_gram40_run0Rows.map Grid.ofRows
private theorem box27702_4_gram40_run0_eq : (box27702_4_gram34_right.bind (run row27702Orientation.signs 20 0x321032b621b621306120b21063b932b66194609464b3b0439043b341b4314031b21043b9b04343b1)) = box27702_4_gram40_run0 := by decide +kernel

private theorem box27702_4_gram40_run : box27702_4_gram34_right.bind (run row27702Orientation.signs 20 0x321032b621b621306120b21063b932b66194609464b3b0439043b341b4314031b21043b9b04343b1) = box27702_4_gram40_run0 :=
  box27702_4_gram40_run0_eq

def box27702_4_gram40 : Tree 12 := .close 20 0x321032b621b621306120b21063b932b66194609464b3b0439043b341b4314031b21043b9b04343b1
private theorem box27702_4_gram40_checked : box27702_4_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram40_run (by decide +kernel)

def box27702_4_gram34 : Tree 12 := .split 0 0x0 3 11 (-84221221598421) box27702_4_gram35 box27702_4_gram40
private theorem box27702_4_gram34_checked : box27702_4_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram34_run box27702_4_gram34_left_eq box27702_4_gram34_right_eq box27702_4_gram35_checked box27702_4_gram40_checked

private def box27702_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram33_right.bind (run row27702Orientation.signs 2 0x61b8b041))).map Grid.toRows)
private def box27702_4_gram41_run0 : Option (Grid 12) := box27702_4_gram41_run0Rows.map Grid.ofRows
private theorem box27702_4_gram41_run0_eq : (box27702_4_gram33_right.bind (run row27702Orientation.signs 2 0x61b8b041)) = box27702_4_gram41_run0 := by decide +kernel

private theorem box27702_4_gram41_run : box27702_4_gram33_right.bind (run row27702Orientation.signs 2 0x61b8b041) = box27702_4_gram41_run0 :=
  box27702_4_gram41_run0_eq

private def box27702_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram41_run0 0 0 3 11 (-84221221598421) false).map Grid.toRows)
private def box27702_4_gram41_left : Option (Grid 12) := box27702_4_gram41_leftRows.map Grid.ofRows
private theorem box27702_4_gram41_left_eq : splitChild? row27702Orientation.signs box27702_4_gram41_run0 0 0 3 11 (-84221221598421) false = box27702_4_gram41_left := by decide +kernel

private def box27702_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram41_run0 0 0 3 11 (-84221221598421) true).map Grid.toRows)
private def box27702_4_gram41_right : Option (Grid 12) := box27702_4_gram41_rightRows.map Grid.ofRows
private theorem box27702_4_gram41_right_eq : splitChild? row27702Orientation.signs box27702_4_gram41_run0 0 0 3 11 (-84221221598421) true = box27702_4_gram41_right := by decide +kernel

private def box27702_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram41_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_4_gram42_run0 : Option (Grid 12) := box27702_4_gram42_run0Rows.map Grid.ofRows
private theorem box27702_4_gram42_run0_eq : (box27702_4_gram41_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_4_gram42_run0 := by decide +kernel

private theorem box27702_4_gram42_run : box27702_4_gram41_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_4_gram42_run0 :=
  box27702_4_gram42_run0_eq

private def box27702_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram42_run0 0 0 1 11 (83551233910168) false).map Grid.toRows)
private def box27702_4_gram42_left : Option (Grid 12) := box27702_4_gram42_leftRows.map Grid.ofRows
private theorem box27702_4_gram42_left_eq : splitChild? row27702Orientation.signs box27702_4_gram42_run0 0 0 1 11 (83551233910168) false = box27702_4_gram42_left := by decide +kernel

private def box27702_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram42_run0 0 0 1 11 (83551233910168) true).map Grid.toRows)
private def box27702_4_gram42_right : Option (Grid 12) := box27702_4_gram42_rightRows.map Grid.ofRows
private theorem box27702_4_gram42_right_eq : splitChild? row27702Orientation.signs box27702_4_gram42_run0 0 0 1 11 (83551233910168) true = box27702_4_gram42_right := by decide +kernel

private theorem box27702_4_gram43_run : box27702_4_gram42_left.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram42_left :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram42_left

private def box27702_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram42_left 0 0 3 11 (-104456861777547) false).map Grid.toRows)
private def box27702_4_gram43_left : Option (Grid 12) := box27702_4_gram43_leftRows.map Grid.ofRows
private theorem box27702_4_gram43_left_eq : splitChild? row27702Orientation.signs box27702_4_gram42_left 0 0 3 11 (-104456861777547) false = box27702_4_gram43_left := by decide +kernel

private def box27702_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram42_left 0 0 3 11 (-104456861777547) true).map Grid.toRows)
private def box27702_4_gram43_right : Option (Grid 12) := box27702_4_gram43_rightRows.map Grid.ofRows
private theorem box27702_4_gram43_right_eq : splitChild? row27702Orientation.signs box27702_4_gram42_left 0 0 3 11 (-104456861777547) true = box27702_4_gram43_right := by decide +kernel

private def box27702_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram43_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_4_gram44_run0 : Option (Grid 12) := box27702_4_gram44_run0Rows.map Grid.ofRows
private theorem box27702_4_gram44_run0_eq : (box27702_4_gram43_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031)) = box27702_4_gram44_run0 := by decide +kernel

private theorem box27702_4_gram44_run : box27702_4_gram43_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031) = box27702_4_gram44_run0 :=
  box27702_4_gram44_run0_eq

private def box27702_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram44_run0 0 0 1 11 (72610184913125) false).map Grid.toRows)
private def box27702_4_gram44_left : Option (Grid 12) := box27702_4_gram44_leftRows.map Grid.ofRows
private theorem box27702_4_gram44_left_eq : splitChild? row27702Orientation.signs box27702_4_gram44_run0 0 0 1 11 (72610184913125) false = box27702_4_gram44_left := by decide +kernel

private def box27702_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram44_run0 0 0 1 11 (72610184913125) true).map Grid.toRows)
private def box27702_4_gram44_right : Option (Grid 12) := box27702_4_gram44_rightRows.map Grid.ofRows
private theorem box27702_4_gram44_right_eq : splitChild? row27702Orientation.signs box27702_4_gram44_run0 0 0 1 11 (72610184913125) true = box27702_4_gram44_right := by decide +kernel

private def box27702_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram44_left.bind (run row27702Orientation.signs 24 0xb42042a7a253a2b152b121b0b2635263b26152613210a4b8a1b561b565b3ba5353b1534121b0849384b154b143b1b031))).map Grid.toRows)
private def box27702_4_gram45_run0 : Option (Grid 12) := box27702_4_gram45_run0Rows.map Grid.ofRows
private theorem box27702_4_gram45_run0_eq : (box27702_4_gram44_left.bind (run row27702Orientation.signs 24 0xb42042a7a253a2b152b121b0b2635263b26152613210a4b8a1b561b565b3ba5353b1534121b0849384b154b143b1b031)) = box27702_4_gram45_run0 := by decide +kernel

private theorem box27702_4_gram45_run : box27702_4_gram44_left.bind (run row27702Orientation.signs 24 0xb42042a7a253a2b152b121b0b2635263b26152613210a4b8a1b561b565b3ba5353b1534121b0849384b154b143b1b031) = box27702_4_gram45_run0 :=
  box27702_4_gram45_run0_eq

def box27702_4_gram45 : Tree 12 := .close 24 0xb42042a7a253a2b152b121b0b2635263b26152613210a4b8a1b561b565b3ba5353b1534121b0849384b154b143b1b031
private theorem box27702_4_gram45_checked : box27702_4_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram45_run (by decide +kernel)

private def box27702_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram44_right.bind (run row27702Orientation.signs 5 0x5341849384b154b143b1))).map Grid.toRows)
private def box27702_4_gram46_run0 : Option (Grid 12) := box27702_4_gram46_run0Rows.map Grid.ofRows
private theorem box27702_4_gram46_run0_eq : (box27702_4_gram44_right.bind (run row27702Orientation.signs 5 0x5341849384b154b143b1)) = box27702_4_gram46_run0 := by decide +kernel

private theorem box27702_4_gram46_run : box27702_4_gram44_right.bind (run row27702Orientation.signs 5 0x5341849384b154b143b1) = box27702_4_gram46_run0 :=
  box27702_4_gram46_run0_eq

private def box27702_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram46_run0 0 0 3 11 (-114574681867110) false).map Grid.toRows)
private def box27702_4_gram46_left : Option (Grid 12) := box27702_4_gram46_leftRows.map Grid.ofRows
private theorem box27702_4_gram46_left_eq : splitChild? row27702Orientation.signs box27702_4_gram46_run0 0 0 3 11 (-114574681867110) false = box27702_4_gram46_left := by decide +kernel

private def box27702_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram46_run0 0 0 3 11 (-114574681867110) true).map Grid.toRows)
private def box27702_4_gram46_right : Option (Grid 12) := box27702_4_gram46_rightRows.map Grid.ofRows
private theorem box27702_4_gram46_right_eq : splitChild? row27702Orientation.signs box27702_4_gram46_run0 0 0 3 11 (-114574681867110) true = box27702_4_gram46_right := by decide +kernel

private def box27702_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram46_left.bind (run row27702Orientation.signs 32 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b121b0b49080b39083b06284b1b26152612160a1b5618461b380b384938193b0836083ba538091645186b963b9a3b852b698b395b365b364b391b361b3ba53b031))).map Grid.toRows)
private def box27702_4_gram47_run0 : Option (Grid 12) := box27702_4_gram47_run0Rows.map Grid.ofRows
private theorem box27702_4_gram47_run0_eq : (box27702_4_gram46_left.bind (run row27702Orientation.signs 32 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b121b0b49080b39083b06284b1b26152612160a1b5618461b380b384938193b0836083ba538091645186b963b9a3b852b698b395b365b364b391b361b3ba53b031)) = box27702_4_gram47_run0 := by decide +kernel

private def box27702_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram47_run0.bind (run row27702Orientation.signs 22 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b1))).map Grid.toRows)
private def box27702_4_gram47_run32 : Option (Grid 12) := box27702_4_gram47_run32Rows.map Grid.ofRows
private theorem box27702_4_gram47_run32_eq : (box27702_4_gram47_run0.bind (run row27702Orientation.signs 22 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b1)) = box27702_4_gram47_run32 := by decide +kernel

private theorem box27702_4_gram47_run : box27702_4_gram46_left.bind (run row27702Orientation.signs 54 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b121b0b49080b39083b06284b1b26152612160a1b5618461b380b384938193b0836083ba538091645186b963b9a3b852b698b395b365b364b391b361b3ba53b031) = box27702_4_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 22 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b121b0b49080b39083b06284b1b26152612160a1b5618461b380b384938193b0836083ba538091645186b963b9a3b852b698b395b365b364b391b361b3ba53b031 box27702_4_gram47_run0_eq (box27702_4_gram47_run32_eq)

def box27702_4_gram47 : Tree 12 := .close 54 0xa274a253a472a2b142b032b021b0b490529032b942a792b6a2b3b263b062b2613210a4b861849083608350b121b0b49080b39083b06284b1b26152612160a1b5618461b380b384938193b0836083ba538091645186b963b9a3b852b698b395b365b364b391b361b3ba53b031
private theorem box27702_4_gram47_checked : box27702_4_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram47_run (by decide +kernel)

private def box27702_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram46_right.bind (run row27702Orientation.signs 20 0xb24121b0b490b24042a79083a2b180b1b26121b0a4b8a1b561b598b365b381b361b3ba5353b1b031))).map Grid.toRows)
private def box27702_4_gram48_run0 : Option (Grid 12) := box27702_4_gram48_run0Rows.map Grid.ofRows
private theorem box27702_4_gram48_run0_eq : (box27702_4_gram46_right.bind (run row27702Orientation.signs 20 0xb24121b0b490b24042a79083a2b180b1b26121b0a4b8a1b561b598b365b381b361b3ba5353b1b031)) = box27702_4_gram48_run0 := by decide +kernel

private theorem box27702_4_gram48_run : box27702_4_gram46_right.bind (run row27702Orientation.signs 20 0xb24121b0b490b24042a79083a2b180b1b26121b0a4b8a1b561b598b365b381b361b3ba5353b1b031) = box27702_4_gram48_run0 :=
  box27702_4_gram48_run0_eq

def box27702_4_gram48 : Tree 12 := .close 20 0xb24121b0b490b24042a79083a2b180b1b26121b0a4b8a1b561b598b365b381b361b3ba5353b1b031
private theorem box27702_4_gram48_checked : box27702_4_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram48_run (by decide +kernel)

def box27702_4_gram46 : Tree 12 := .split 5 0x5341849384b154b143b1 3 11 (-114574681867110) box27702_4_gram47 box27702_4_gram48
private theorem box27702_4_gram46_checked : box27702_4_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram46_run box27702_4_gram46_left_eq box27702_4_gram46_right_eq box27702_4_gram47_checked box27702_4_gram48_checked

def box27702_4_gram44 : Tree 12 := .split 7 0x549063b9a3b898b3ba5350b1b031 1 11 (72610184913125) box27702_4_gram45 box27702_4_gram46
private theorem box27702_4_gram44_checked : box27702_4_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram44_run box27702_4_gram44_left_eq box27702_4_gram44_right_eq box27702_4_gram45_checked box27702_4_gram46_checked

private def box27702_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram43_right.bind (run row27702Orientation.signs 32 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210a2b3b2636132326121303210ba85613285b184b132612130321081636132326121b08563b263321082b686b365b361b3849321b063b961b598b365b353b1b031))).map Grid.toRows)
private def box27702_4_gram49_run0 : Option (Grid 12) := box27702_4_gram49_run0Rows.map Grid.ofRows
private theorem box27702_4_gram49_run0_eq : (box27702_4_gram43_right.bind (run row27702Orientation.signs 32 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210a2b3b2636132326121303210ba85613285b184b132612130321081636132326121b08563b263321082b686b365b361b3849321b063b961b598b365b353b1b031)) = box27702_4_gram49_run0 := by decide +kernel

private def box27702_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram49_run0.bind (run row27702Orientation.signs 18 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210))).map Grid.toRows)
private def box27702_4_gram49_run32 : Option (Grid 12) := box27702_4_gram49_run32Rows.map Grid.ofRows
private theorem box27702_4_gram49_run32_eq : (box27702_4_gram49_run0.bind (run row27702Orientation.signs 18 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210)) = box27702_4_gram49_run32 := by decide +kernel

private theorem box27702_4_gram49_run : box27702_4_gram43_right.bind (run row27702Orientation.signs 50 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210a2b3b2636132326121303210ba85613285b184b132612130321081636132326121b08563b263321082b686b365b361b3849321b063b961b598b365b353b1b031) = box27702_4_gram49_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210a2b3b2636132326121303210ba85613285b184b132612130321081636132326121b08563b263321082b686b365b361b3849321b063b961b598b365b353b1b031 box27702_4_gram49_run0_eq (box27702_4_gram49_run32_eq)

def box27702_4_gram49 : Tree 12 := .close 50 0x42a7a47242b1a281a4b8a1b5ba85a2b385638163ba3286b182b1b2618261326121303210a2b3b2636132326121303210ba85613285b184b132612130321081636132326121b08563b263321082b686b365b361b3849321b063b961b598b365b353b1b031
private theorem box27702_4_gram49_checked : box27702_4_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram49_run (by decide +kernel)

def box27702_4_gram43 : Tree 12 := .split 0 0x0 3 11 (-104456861777547) box27702_4_gram44 box27702_4_gram49
private theorem box27702_4_gram43_checked : box27702_4_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram43_run box27702_4_gram43_left_eq box27702_4_gram43_right_eq box27702_4_gram44_checked box27702_4_gram49_checked

private def box27702_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram42_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_4_gram50_run0 : Option (Grid 12) := box27702_4_gram50_run0Rows.map Grid.ofRows
private theorem box27702_4_gram50_run0_eq : (box27702_4_gram42_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_4_gram50_run0 := by decide +kernel

private theorem box27702_4_gram50_run : box27702_4_gram42_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_4_gram50_run0 :=
  box27702_4_gram50_run0_eq

private def box27702_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram50_run0 0 0 3 11 (-104456861777547) false).map Grid.toRows)
private def box27702_4_gram50_left : Option (Grid 12) := box27702_4_gram50_leftRows.map Grid.ofRows
private theorem box27702_4_gram50_left_eq : splitChild? row27702Orientation.signs box27702_4_gram50_run0 0 0 3 11 (-104456861777547) false = box27702_4_gram50_left := by decide +kernel

private def box27702_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram50_run0 0 0 3 11 (-104456861777547) true).map Grid.toRows)
private def box27702_4_gram50_right : Option (Grid 12) := box27702_4_gram50_rightRows.map Grid.ofRows
private theorem box27702_4_gram50_right_eq : splitChild? row27702Orientation.signs box27702_4_gram50_run0 0 0 3 11 (-104456861777547) true = box27702_4_gram50_right := by decide +kernel

private def box27702_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram50_left.bind (run row27702Orientation.signs 8 0x809186b963b9a9b8a3b898b391b3ba53))).map Grid.toRows)
private def box27702_4_gram51_run0 : Option (Grid 12) := box27702_4_gram51_run0Rows.map Grid.ofRows
private theorem box27702_4_gram51_run0_eq : (box27702_4_gram50_left.bind (run row27702Orientation.signs 8 0x809186b963b9a9b8a3b898b391b3ba53)) = box27702_4_gram51_run0 := by decide +kernel

private theorem box27702_4_gram51_run : box27702_4_gram50_left.bind (run row27702Orientation.signs 8 0x809186b963b9a9b8a3b898b391b3ba53) = box27702_4_gram51_run0 :=
  box27702_4_gram51_run0_eq

private def box27702_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram51_run0 0 0 1 11 (94492282907211) false).map Grid.toRows)
private def box27702_4_gram51_left : Option (Grid 12) := box27702_4_gram51_leftRows.map Grid.ofRows
private theorem box27702_4_gram51_left_eq : splitChild? row27702Orientation.signs box27702_4_gram51_run0 0 0 1 11 (94492282907211) false = box27702_4_gram51_left := by decide +kernel

private def box27702_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram51_run0 0 0 1 11 (94492282907211) true).map Grid.toRows)
private def box27702_4_gram51_right : Option (Grid 12) := box27702_4_gram51_rightRows.map Grid.ofRows
private theorem box27702_4_gram51_right_eq : splitChild? row27702Orientation.signs box27702_4_gram51_run0 0 0 1 11 (94492282907211) true = box27702_4_gram51_right := by decide +kernel

private def box27702_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram51_left.bind (run row27702Orientation.signs 7 0x534152b0849354b143b150b1b031))).map Grid.toRows)
private def box27702_4_gram52_run0 : Option (Grid 12) := box27702_4_gram52_run0Rows.map Grid.ofRows
private theorem box27702_4_gram52_run0_eq : (box27702_4_gram51_left.bind (run row27702Orientation.signs 7 0x534152b0849354b143b150b1b031)) = box27702_4_gram52_run0 := by decide +kernel

private theorem box27702_4_gram52_run : box27702_4_gram51_left.bind (run row27702Orientation.signs 7 0x534152b0849354b143b150b1b031) = box27702_4_gram52_run0 :=
  box27702_4_gram52_run0_eq

private def box27702_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram52_run0 0 0 3 11 (-114574681867110) false).map Grid.toRows)
private def box27702_4_gram52_left : Option (Grid 12) := box27702_4_gram52_leftRows.map Grid.ofRows
private theorem box27702_4_gram52_left_eq : splitChild? row27702Orientation.signs box27702_4_gram52_run0 0 0 3 11 (-114574681867110) false = box27702_4_gram52_left := by decide +kernel

private def box27702_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram52_run0 0 0 3 11 (-114574681867110) true).map Grid.toRows)
private def box27702_4_gram52_right : Option (Grid 12) := box27702_4_gram52_rightRows.map Grid.ofRows
private theorem box27702_4_gram52_right_eq : splitChild? row27702Orientation.signs box27702_4_gram52_run0 0 0 3 11 (-114574681867110) true = box27702_4_gram52_right := by decide +kernel

private def box27702_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram52_left.bind (run row27702Orientation.signs 14 0xb42042a7a2b3b263ba53325063b9a4b8a3b852b665b3ba5350b1b031))).map Grid.toRows)
private def box27702_4_gram53_run0 : Option (Grid 12) := box27702_4_gram53_run0Rows.map Grid.ofRows
private theorem box27702_4_gram53_run0_eq : (box27702_4_gram52_left.bind (run row27702Orientation.signs 14 0xb42042a7a2b3b263ba53325063b9a4b8a3b852b665b3ba5350b1b031)) = box27702_4_gram53_run0 := by decide +kernel

private theorem box27702_4_gram53_run : box27702_4_gram52_left.bind (run row27702Orientation.signs 14 0xb42042a7a2b3b263ba53325063b9a4b8a3b852b665b3ba5350b1b031) = box27702_4_gram53_run0 :=
  box27702_4_gram53_run0_eq

def box27702_4_gram53 : Tree 12 := .close 14 0xb42042a7a2b3b263ba53325063b9a4b8a3b852b665b3ba5350b1b031
private theorem box27702_4_gram53_checked : box27702_4_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram53_run (by decide +kernel)

private def box27702_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram52_right.bind (run row27702Orientation.signs 32 0x42a7a253a2b142b0b490529021903210a4b892b6b263b062b261b4902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b361b380b3ba53))).map Grid.toRows)
private def box27702_4_gram54_run0 : Option (Grid 12) := box27702_4_gram54_run0Rows.map Grid.ofRows
private theorem box27702_4_gram54_run0_eq : (box27702_4_gram52_right.bind (run row27702Orientation.signs 32 0x42a7a253a2b142b0b490529021903210a4b892b6b263b062b261b4902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b361b380b3ba53)) = box27702_4_gram54_run0 := by decide +kernel

private def box27702_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram54_run0.bind (run row27702Orientation.signs 3 0x42a7a253a2b1))).map Grid.toRows)
private def box27702_4_gram54_run32 : Option (Grid 12) := box27702_4_gram54_run32Rows.map Grid.ofRows
private theorem box27702_4_gram54_run32_eq : (box27702_4_gram54_run0.bind (run row27702Orientation.signs 3 0x42a7a253a2b1)) = box27702_4_gram54_run32 := by decide +kernel

private theorem box27702_4_gram54_run : box27702_4_gram52_right.bind (run row27702Orientation.signs 35 0x42a7a253a2b142b0b490529021903210a4b892b6b263b062b261b4902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b361b380b3ba53) = box27702_4_gram54_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x42a7a253a2b142b0b490529021903210a4b892b6b263b062b261b4902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b361b380b3ba53 box27702_4_gram54_run0_eq (box27702_4_gram54_run32_eq)

def box27702_4_gram54 : Tree 12 := .close 35 0x42a7a253a2b142b0b490529021903210a4b892b6b263b062b261b4902160914052b6618465b361b3849390836083526186b963b9a1b5618498b395b365b364b361b380b3ba53
private theorem box27702_4_gram54_checked : box27702_4_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram54_run (by decide +kernel)

def box27702_4_gram52 : Tree 12 := .split 7 0x534152b0849354b143b150b1b031 3 11 (-114574681867110) box27702_4_gram53 box27702_4_gram54
private theorem box27702_4_gram52_checked : box27702_4_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram52_run box27702_4_gram52_left_eq box27702_4_gram52_right_eq box27702_4_gram53_checked box27702_4_gram54_checked

private def box27702_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram51_right.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b892b69083b263b261b49021603250914052b680b4618465b35341403195b052b0a1b564b391b361b380b3b49384939083608360b254b143b180b150b1b041b031))).map Grid.toRows)
private def box27702_4_gram55_run0 : Option (Grid 12) := box27702_4_gram55_run0Rows.map Grid.ofRows
private theorem box27702_4_gram55_run0_eq : (box27702_4_gram51_right.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b892b69083b263b261b49021603250914052b680b4618465b35341403195b052b0a1b564b391b361b380b3b49384939083608360b254b143b180b150b1b041b031)) = box27702_4_gram55_run0 := by decide +kernel

private def box27702_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram55_run0.bind (run row27702Orientation.signs 13 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b8))).map Grid.toRows)
private def box27702_4_gram55_run32 : Option (Grid 12) := box27702_4_gram55_run32Rows.map Grid.ofRows
private theorem box27702_4_gram55_run32_eq : (box27702_4_gram55_run0.bind (run row27702Orientation.signs 13 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b8)) = box27702_4_gram55_run32 := by decide +kernel

private theorem box27702_4_gram55_run : box27702_4_gram51_right.bind (run row27702Orientation.signs 45 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b892b69083b263b261b49021603250914052b680b4618465b35341403195b052b0a1b564b391b361b380b3b49384939083608360b254b143b180b150b1b041b031) = box27702_4_gram55_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b892b69083b263b261b49021603250914052b680b4618465b35341403195b052b0a1b564b391b361b380b3b49384939083608360b254b143b180b150b1b041b031 box27702_4_gram55_run0_eq (box27702_4_gram55_run32_eq)

def box27702_4_gram55 : Tree 12 := .close 45 0x32a5a274a253a472a291a98142b032b0b4905290219032b9a4b892b69083b263b261b49021603250914052b680b4618465b35341403195b052b0a1b564b391b361b380b3b49384939083608360b254b143b180b150b1b041b031
private theorem box27702_4_gram55_checked : box27702_4_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram55_run (by decide +kernel)

def box27702_4_gram51 : Tree 12 := .split 8 0x809186b963b9a9b8a3b898b391b3ba53 1 11 (94492282907211) box27702_4_gram52 box27702_4_gram55
private theorem box27702_4_gram51_checked : box27702_4_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram51_run box27702_4_gram51_left_eq box27702_4_gram51_right_eq box27702_4_gram52_checked box27702_4_gram55_checked

private def box27702_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram50_right.bind (run row27702Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27702_4_gram56_run0 : Option (Grid 12) := box27702_4_gram56_run0Rows.map Grid.ofRows
private theorem box27702_4_gram56_run0_eq : (box27702_4_gram50_right.bind (run row27702Orientation.signs 2 0x63b998b3)) = box27702_4_gram56_run0 := by decide +kernel

private theorem box27702_4_gram56_run : box27702_4_gram50_right.bind (run row27702Orientation.signs 2 0x63b998b3) = box27702_4_gram56_run0 :=
  box27702_4_gram56_run0_eq

private def box27702_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram56_run0 0 0 1 11 (94492282907211) false).map Grid.toRows)
private def box27702_4_gram56_left : Option (Grid 12) := box27702_4_gram56_leftRows.map Grid.ofRows
private theorem box27702_4_gram56_left_eq : splitChild? row27702Orientation.signs box27702_4_gram56_run0 0 0 1 11 (94492282907211) false = box27702_4_gram56_left := by decide +kernel

private def box27702_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram56_run0 0 0 1 11 (94492282907211) true).map Grid.toRows)
private def box27702_4_gram56_right : Option (Grid 12) := box27702_4_gram56_rightRows.map Grid.ofRows
private theorem box27702_4_gram56_right_eq : splitChild? row27702Orientation.signs box27702_4_gram56_run0 0 0 1 11 (94492282907211) true = box27702_4_gram56_right := by decide +kernel

private def box27702_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram56_left.bind (run row27702Orientation.signs 11 0x21b0b2633210a9b8526121b061b565b384b153b1b031))).map Grid.toRows)
private def box27702_4_gram57_run0 : Option (Grid 12) := box27702_4_gram57_run0Rows.map Grid.ofRows
private theorem box27702_4_gram57_run0_eq : (box27702_4_gram56_left.bind (run row27702Orientation.signs 11 0x21b0b2633210a9b8526121b061b565b384b153b1b031)) = box27702_4_gram57_run0 := by decide +kernel

private theorem box27702_4_gram57_run : box27702_4_gram56_left.bind (run row27702Orientation.signs 11 0x21b0b2633210a9b8526121b061b565b384b153b1b031) = box27702_4_gram57_run0 :=
  box27702_4_gram57_run0_eq

private def box27702_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram57_run0 0 0 3 11 (-94339041687984) false).map Grid.toRows)
private def box27702_4_gram57_left : Option (Grid 12) := box27702_4_gram57_leftRows.map Grid.ofRows
private theorem box27702_4_gram57_left_eq : splitChild? row27702Orientation.signs box27702_4_gram57_run0 0 0 3 11 (-94339041687984) false = box27702_4_gram57_left := by decide +kernel

private def box27702_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram57_run0 0 0 3 11 (-94339041687984) true).map Grid.toRows)
private def box27702_4_gram57_right : Option (Grid 12) := box27702_4_gram57_rightRows.map Grid.ofRows
private theorem box27702_4_gram57_right_eq : splitChild? row27702Orientation.signs box27702_4_gram57_run0 0 0 3 11 (-94339041687984) true = box27702_4_gram57_right := by decide +kernel

private def box27702_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram57_left.bind (run row27702Orientation.signs 32 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8592b391b38563b263a253a2b152b1b261326142b021b086b963b9a4b8a3b891b6a1b5ba8598b361b384938563b263ba5353b143b1b0313210))).map Grid.toRows)
private def box27702_4_gram58_run0 : Option (Grid 12) := box27702_4_gram58_run0Rows.map Grid.ofRows
private theorem box27702_4_gram58_run0_eq : (box27702_4_gram57_left.bind (run row27702Orientation.signs 32 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8592b391b38563b263a253a2b152b1b261326142b021b086b963b9a4b8a3b891b6a1b5ba8598b361b384938563b263ba5353b143b1b0313210)) = box27702_4_gram58_run0 := by decide +kernel

private def box27702_4_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram58_run0.bind (run row27702Orientation.signs 7 0xa9729742a2b19241ba2121b0b240))).map Grid.toRows)
private def box27702_4_gram58_run32 : Option (Grid 12) := box27702_4_gram58_run32Rows.map Grid.ofRows
private theorem box27702_4_gram58_run32_eq : (box27702_4_gram58_run0.bind (run row27702Orientation.signs 7 0xa9729742a2b19241ba2121b0b240)) = box27702_4_gram58_run32 := by decide +kernel

private theorem box27702_4_gram58_run : box27702_4_gram57_left.bind (run row27702Orientation.signs 39 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8592b391b38563b263a253a2b152b1b261326142b021b086b963b9a4b8a3b891b6a1b5ba8598b361b384938563b263ba5353b143b1b0313210) = box27702_4_gram58_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8592b391b38563b263a253a2b152b1b261326142b021b086b963b9a4b8a3b891b6a1b5ba8598b361b384938563b263ba5353b143b1b0313210 box27702_4_gram58_run0_eq (box27702_4_gram58_run32_eq)

def box27702_4_gram58 : Tree 12 := .close 39 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8592b391b38563b263a253a2b152b1b261326142b021b086b963b9a4b8a3b891b6a1b5ba8598b361b384938563b263ba5353b143b1b0313210
private theorem box27702_4_gram58_checked : box27702_4_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram58_run (by decide +kernel)

private def box27702_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram57_right.bind (run row27702Orientation.signs 32 0x924042a792b692b3b2639053a47242b1a28182613261403121b0a49086b963b9a9b8a1b5a0b5a095ba8598b395b385b3a2b381b361b38563b2638263ba53905353b143b132b150b1b0313210))).map Grid.toRows)
private def box27702_4_gram59_run0 : Option (Grid 12) := box27702_4_gram59_run0Rows.map Grid.ofRows
private theorem box27702_4_gram59_run0_eq : (box27702_4_gram57_right.bind (run row27702Orientation.signs 32 0x924042a792b692b3b2639053a47242b1a28182613261403121b0a49086b963b9a9b8a1b5a0b5a095ba8598b395b385b3a2b381b361b38563b2638263ba53905353b143b132b150b1b0313210)) = box27702_4_gram59_run0 := by decide +kernel

private def box27702_4_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram59_run0.bind (run row27702Orientation.signs 6 0x924042a792b692b3b2639053))).map Grid.toRows)
private def box27702_4_gram59_run32 : Option (Grid 12) := box27702_4_gram59_run32Rows.map Grid.ofRows
private theorem box27702_4_gram59_run32_eq : (box27702_4_gram59_run0.bind (run row27702Orientation.signs 6 0x924042a792b692b3b2639053)) = box27702_4_gram59_run32 := by decide +kernel

private theorem box27702_4_gram59_run : box27702_4_gram57_right.bind (run row27702Orientation.signs 38 0x924042a792b692b3b2639053a47242b1a28182613261403121b0a49086b963b9a9b8a1b5a0b5a095ba8598b395b385b3a2b381b361b38563b2638263ba53905353b143b132b150b1b0313210) = box27702_4_gram59_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x924042a792b692b3b2639053a47242b1a28182613261403121b0a49086b963b9a9b8a1b5a0b5a095ba8598b395b385b3a2b381b361b38563b2638263ba53905353b143b132b150b1b0313210 box27702_4_gram59_run0_eq (box27702_4_gram59_run32_eq)

def box27702_4_gram59 : Tree 12 := .close 38 0x924042a792b692b3b2639053a47242b1a28182613261403121b0a49086b963b9a9b8a1b5a0b5a095ba8598b395b385b3a2b381b361b38563b2638263ba53905353b143b132b150b1b0313210
private theorem box27702_4_gram59_checked : box27702_4_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram59_run (by decide +kernel)

def box27702_4_gram57 : Tree 12 := .split 11 0x21b0b2633210a9b8526121b061b565b384b153b1b031 3 11 (-94339041687984) box27702_4_gram58 box27702_4_gram59
private theorem box27702_4_gram57_checked : box27702_4_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram57_run box27702_4_gram57_left_eq box27702_4_gram57_right_eq box27702_4_gram58_checked box27702_4_gram59_checked

private def box27702_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram56_right.bind (run row27702Orientation.signs 7 0x5341a1b584b154b143b1ba81b041))).map Grid.toRows)
private def box27702_4_gram60_run0 : Option (Grid 12) := box27702_4_gram60_run0Rows.map Grid.ofRows
private theorem box27702_4_gram60_run0_eq : (box27702_4_gram56_right.bind (run row27702Orientation.signs 7 0x5341a1b584b154b143b1ba81b041)) = box27702_4_gram60_run0 := by decide +kernel

private theorem box27702_4_gram60_run : box27702_4_gram56_right.bind (run row27702Orientation.signs 7 0x5341a1b584b154b143b1ba81b041) = box27702_4_gram60_run0 :=
  box27702_4_gram60_run0_eq

private def box27702_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram60_run0 0 0 3 11 (-94339041687984) false).map Grid.toRows)
private def box27702_4_gram60_left : Option (Grid 12) := box27702_4_gram60_leftRows.map Grid.ofRows
private theorem box27702_4_gram60_left_eq : splitChild? row27702Orientation.signs box27702_4_gram60_run0 0 0 3 11 (-94339041687984) false = box27702_4_gram60_left := by decide +kernel

private def box27702_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram60_run0 0 0 3 11 (-94339041687984) true).map Grid.toRows)
private def box27702_4_gram60_right : Option (Grid 12) := box27702_4_gram60_rightRows.map Grid.ofRows
private theorem box27702_4_gram60_right_eq : splitChild? row27702Orientation.signs box27702_4_gram60_run0 0 0 3 11 (-94339041687984) true = box27702_4_gram60_right := by decide +kernel

private def box27702_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram60_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b132b0219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403186b963b998b364b391b380b343b1b031))).map Grid.toRows)
private def box27702_4_gram61_run0 : Option (Grid 12) := box27702_4_gram61_run0Rows.map Grid.ofRows
private theorem box27702_4_gram61_run0_eq : (box27702_4_gram60_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b132b0219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403186b963b998b364b391b380b343b1b031)) = box27702_4_gram61_run0 := by decide +kernel

private def box27702_4_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram61_run0.bind (run row27702Orientation.signs 3 0xb42042a7b263))).map Grid.toRows)
private def box27702_4_gram61_run32 : Option (Grid 12) := box27702_4_gram61_run32Rows.map Grid.ofRows
private theorem box27702_4_gram61_run32_eq : (box27702_4_gram61_run0.bind (run row27702Orientation.signs 3 0xb42042a7b263)) = box27702_4_gram61_run32 := by decide +kernel

private theorem box27702_4_gram61_run : box27702_4_gram60_left.bind (run row27702Orientation.signs 35 0xb42042a7b263a2b132b0219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403186b963b998b364b391b380b343b1b031) = box27702_4_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xb42042a7b263a2b132b0219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403186b963b998b364b391b380b343b1b031 box27702_4_gram61_run0_eq (box27702_4_gram61_run32_eq)

def box27702_4_gram61 : Tree 12 := .close 35 0xb42042a7b263a2b132b0219091403210a4b892b6ba8590838563b263b261b4902160618486b365b361b380b38493908360838091403186b963b998b364b391b380b343b1b031
private theorem box27702_4_gram61_checked : box27702_4_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram61_run (by decide +kernel)

private def box27702_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram60_right.bind (run row27702Orientation.signs 23 0xb42042a7a472a2b1b26142b021b0a4b8a1b5ba8561b384938563b263b26121b086b963b961b598b365b353b1b031))).map Grid.toRows)
private def box27702_4_gram62_run0 : Option (Grid 12) := box27702_4_gram62_run0Rows.map Grid.ofRows
private theorem box27702_4_gram62_run0_eq : (box27702_4_gram60_right.bind (run row27702Orientation.signs 23 0xb42042a7a472a2b1b26142b021b0a4b8a1b5ba8561b384938563b263b26121b086b963b961b598b365b353b1b031)) = box27702_4_gram62_run0 := by decide +kernel

private theorem box27702_4_gram62_run : box27702_4_gram60_right.bind (run row27702Orientation.signs 23 0xb42042a7a472a2b1b26142b021b0a4b8a1b5ba8561b384938563b263b26121b086b963b961b598b365b353b1b031) = box27702_4_gram62_run0 :=
  box27702_4_gram62_run0_eq

def box27702_4_gram62 : Tree 12 := .close 23 0xb42042a7a472a2b1b26142b021b0a4b8a1b5ba8561b384938563b263b26121b086b963b961b598b365b353b1b031
private theorem box27702_4_gram62_checked : box27702_4_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram62_run (by decide +kernel)

def box27702_4_gram60 : Tree 12 := .split 7 0x5341a1b584b154b143b1ba81b041 3 11 (-94339041687984) box27702_4_gram61 box27702_4_gram62
private theorem box27702_4_gram60_checked : box27702_4_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram60_run box27702_4_gram60_left_eq box27702_4_gram60_right_eq box27702_4_gram61_checked box27702_4_gram62_checked

def box27702_4_gram56 : Tree 12 := .split 2 0x63b998b3 1 11 (94492282907211) box27702_4_gram57 box27702_4_gram60
private theorem box27702_4_gram56_checked : box27702_4_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram56_run box27702_4_gram56_left_eq box27702_4_gram56_right_eq box27702_4_gram57_checked box27702_4_gram60_checked

def box27702_4_gram50 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-104456861777547) box27702_4_gram51 box27702_4_gram56
private theorem box27702_4_gram50_checked : box27702_4_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram50_run box27702_4_gram50_left_eq box27702_4_gram50_right_eq box27702_4_gram51_checked box27702_4_gram56_checked

def box27702_4_gram42 : Tree 12 := .split 2 0xa3b8ba53 1 11 (83551233910168) box27702_4_gram43 box27702_4_gram50
private theorem box27702_4_gram42_checked : box27702_4_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram42_run box27702_4_gram42_left_eq box27702_4_gram42_right_eq box27702_4_gram43_checked box27702_4_gram50_checked

private def box27702_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram41_right.bind (run row27702Orientation.signs 12 0x63b9b38686b963b9b38698b386b963b9b38698b363b9b386))).map Grid.toRows)
private def box27702_4_gram63_run0 : Option (Grid 12) := box27702_4_gram63_run0Rows.map Grid.ofRows
private theorem box27702_4_gram63_run0_eq : (box27702_4_gram41_right.bind (run row27702Orientation.signs 12 0x63b9b38686b963b9b38698b386b963b9b38698b363b9b386)) = box27702_4_gram63_run0 := by decide +kernel

private theorem box27702_4_gram63_run : box27702_4_gram41_right.bind (run row27702Orientation.signs 12 0x63b9b38686b963b9b38698b386b963b9b38698b363b9b386) = box27702_4_gram63_run0 :=
  box27702_4_gram63_run0_eq

private def box27702_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram63_run0 0 0 1 11 (83551233910168) false).map Grid.toRows)
private def box27702_4_gram63_left : Option (Grid 12) := box27702_4_gram63_leftRows.map Grid.ofRows
private theorem box27702_4_gram63_left_eq : splitChild? row27702Orientation.signs box27702_4_gram63_run0 0 0 1 11 (83551233910168) false = box27702_4_gram63_left := by decide +kernel

private def box27702_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram63_run0 0 0 1 11 (83551233910168) true).map Grid.toRows)
private def box27702_4_gram63_right : Option (Grid 12) := box27702_4_gram63_rightRows.map Grid.ofRows
private theorem box27702_4_gram63_right_eq : splitChild? row27702Orientation.signs box27702_4_gram63_run0 0 0 1 11 (83551233910168) true = box27702_4_gram63_right := by decide +kernel

private def box27702_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram63_left.bind (run row27702Orientation.signs 32 0x219391b2b1929132b261b23192312130321092b691b6b2639132613232612130321091b861b892b632b6b26381632130321032b661b321b0b21061b565b3b031))).map Grid.toRows)
private def box27702_4_gram64_run0 : Option (Grid 12) := box27702_4_gram64_run0Rows.map Grid.ofRows
private theorem box27702_4_gram64_run0_eq : (box27702_4_gram63_left.bind (run row27702Orientation.signs 32 0x219391b2b1929132b261b23192312130321092b691b6b2639132613232612130321091b861b892b632b6b26381632130321032b661b321b0b21061b565b3b031)) = box27702_4_gram64_run0 := by decide +kernel

private theorem box27702_4_gram64_run : box27702_4_gram63_left.bind (run row27702Orientation.signs 32 0x219391b2b1929132b261b23192312130321092b691b6b2639132613232612130321091b861b892b632b6b26381632130321032b661b321b0b21061b565b3b031) = box27702_4_gram64_run0 :=
  box27702_4_gram64_run0_eq

def box27702_4_gram64 : Tree 12 := .close 32 0x219391b2b1929132b261b23192312130321092b691b6b2639132613232612130321091b861b892b632b6b26381632130321032b661b321b0b21061b565b3b031
private theorem box27702_4_gram64_checked : box27702_4_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram64_run (by decide +kernel)

private def box27702_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram63_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041))).map Grid.toRows)
private def box27702_4_gram65_run0 : Option (Grid 12) := box27702_4_gram65_run0Rows.map Grid.ofRows
private theorem box27702_4_gram65_run0_eq : (box27702_4_gram63_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041)) = box27702_4_gram65_run0 := by decide +kernel

private theorem box27702_4_gram65_run : box27702_4_gram63_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041) = box27702_4_gram65_run0 :=
  box27702_4_gram65_run0_eq

private def box27702_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram65_run0 0 0 3 11 (-65506848940068) false).map Grid.toRows)
private def box27702_4_gram65_left : Option (Grid 12) := box27702_4_gram65_leftRows.map Grid.ofRows
private theorem box27702_4_gram65_left_eq : splitChild? row27702Orientation.signs box27702_4_gram65_run0 0 0 3 11 (-65506848940068) false = box27702_4_gram65_left := by decide +kernel

private def box27702_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram65_run0 0 0 3 11 (-65506848940068) true).map Grid.toRows)
private def box27702_4_gram65_right : Option (Grid 12) := box27702_4_gram65_rightRows.map Grid.ofRows
private theorem box27702_4_gram65_right_eq : splitChild? row27702Orientation.signs box27702_4_gram65_run0 0 0 3 11 (-65506848940068) true = box27702_4_gram65_right := by decide +kernel

private def box27702_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram65_left.bind (run row27702Orientation.signs 32 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130321091b661323261213032106132a2b1ba81326121303210b26381635261326121b0321082b686b365b361b3b26321b063b961b598b365b380b353b150b1b031))).map Grid.toRows)
private def box27702_4_gram66_run0 : Option (Grid 12) := box27702_4_gram66_run0Rows.map Grid.ofRows
private theorem box27702_4_gram66_run0_eq : (box27702_4_gram65_left.bind (run row27702Orientation.signs 32 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130321091b661323261213032106132a2b1ba81326121303210b26381635261326121b0321082b686b365b361b3b26321b063b961b598b365b380b353b150b1b031)) = box27702_4_gram66_run0 := by decide +kernel

private def box27702_4_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram66_run0.bind (run row27702Orientation.signs 32 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130))).map Grid.toRows)
private def box27702_4_gram66_run32 : Option (Grid 12) := box27702_4_gram66_run32Rows.map Grid.ofRows
private theorem box27702_4_gram66_run32_eq : (box27702_4_gram66_run0.bind (run row27702Orientation.signs 32 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130)) = box27702_4_gram66_run32 := by decide +kernel

private def box27702_4_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram66_run32.bind (run row27702Orientation.signs 27 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba85))).map Grid.toRows)
private def box27702_4_gram66_run64 : Option (Grid 12) := box27702_4_gram66_run64Rows.map Grid.ofRows
private theorem box27702_4_gram66_run64_eq : (box27702_4_gram66_run32.bind (run row27702Orientation.signs 27 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba85)) = box27702_4_gram66_run64 := by decide +kernel

private theorem box27702_4_gram66_run : box27702_4_gram65_left.bind (run row27702Orientation.signs 91 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130321091b661323261213032106132a2b1ba81326121303210b26381635261326121b0321082b686b365b361b3b26321b063b961b598b365b380b353b150b1b031) = box27702_4_gram66_run64 :=
  run_from_eq row27702Orientation.signs 32 59 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130321091b661323261213032106132a2b1ba81326121303210b26381635261326121b0321082b686b365b361b3b26321b063b961b598b365b380b353b150b1b031 box27702_4_gram66_run0_eq (run_from_eq row27702Orientation.signs 32 27 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130 box27702_4_gram66_run32_eq (box27702_4_gram66_run64_eq))

def box27702_4_gram66 : Tree 12 := .close 91 0xa9729742a2819241423121303210a9b842a7a1b5ba8592b38563a472a2815361826132614231ba21a49021303210a9b8a1b5a095ba8565b38563b2638163905343b2a182a08261328032a281536182613261ba21502121303210a9b842a765b391b3b26352638163a0726132a2815361826132612130321091b661323261213032106132a2b1ba81326121303210b26381635261326121b0321082b686b365b361b3b26321b063b961b598b365b380b353b150b1b031
private theorem box27702_4_gram66_checked : box27702_4_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram66_run (by decide +kernel)

private def box27702_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram65_right.bind (run row27702Orientation.signs 32 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6b386a295ba85926598b361b321b38563b2635263816353b132b15261403121b0b210521086b943b9a9b863b861b8b39861b598b365b3b26353b143b150b1b031))).map Grid.toRows)
private def box27702_4_gram67_run0 : Option (Grid 12) := box27702_4_gram67_run0Rows.map Grid.ofRows
private theorem box27702_4_gram67_run0_eq : (box27702_4_gram65_right.bind (run row27702Orientation.signs 32 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6b386a295ba85926598b361b321b38563b2635263816353b132b15261403121b0b210521086b943b9a9b863b861b8b39861b598b365b3b26353b143b150b1b031)) = box27702_4_gram67_run0 := by decide +kernel

private def box27702_4_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram67_run0.bind (run row27702Orientation.signs 23 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6))).map Grid.toRows)
private def box27702_4_gram67_run32 : Option (Grid 12) := box27702_4_gram67_run32Rows.map Grid.ofRows
private theorem box27702_4_gram67_run32_eq : (box27702_4_gram67_run0.bind (run row27702Orientation.signs 23 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6)) = box27702_4_gram67_run32 := by decide +kernel

private theorem box27702_4_gram67_run : box27702_4_gram65_right.bind (run row27702Orientation.signs 55 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6b386a295ba85926598b361b321b38563b2635263816353b132b15261403121b0b210521086b943b9a9b863b861b8b39861b598b365b3b26353b143b150b1b031) = box27702_4_gram67_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6b386a295ba85926598b361b321b38563b2635263816353b132b15261403121b0b210521086b943b9a9b863b861b8b39861b598b365b3b26353b143b150b1b031 box27702_4_gram67_run0_eq (box27702_4_gram67_run32_eq)

def box27702_4_gram67 : Tree 12 := .close 55 0xa074a4b3ba83ba53a053a382a0827082a472a0728032a281536182613261423150212130321086b9a3b861b832b6b386a295ba85926598b361b321b38563b2635263816353b132b15261403121b0b210521086b943b9a9b863b861b8b39861b598b365b3b26353b143b150b1b031
private theorem box27702_4_gram67_checked : box27702_4_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram67_run (by decide +kernel)

def box27702_4_gram65 : Tree 12 := .split 6 0x321021b0b031a1b5ba81b041 3 11 (-65506848940068) box27702_4_gram66 box27702_4_gram67
private theorem box27702_4_gram65_checked : box27702_4_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram65_run box27702_4_gram65_left_eq box27702_4_gram65_right_eq box27702_4_gram66_checked box27702_4_gram67_checked

def box27702_4_gram63 : Tree 12 := .split 12 0x63b9b38686b963b9b38698b386b963b9b38698b363b9b386 1 11 (83551233910168) box27702_4_gram64 box27702_4_gram65
private theorem box27702_4_gram63_checked : box27702_4_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram63_run box27702_4_gram63_left_eq box27702_4_gram63_right_eq box27702_4_gram64_checked box27702_4_gram65_checked

def box27702_4_gram41 : Tree 12 := .split 2 0x61b8b041 3 11 (-84221221598421) box27702_4_gram42 box27702_4_gram63
private theorem box27702_4_gram41_checked : box27702_4_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram41_run box27702_4_gram41_left_eq box27702_4_gram41_right_eq box27702_4_gram42_checked box27702_4_gram63_checked

def box27702_4_gram33 : Tree 12 := .split 1 0x43b9 1 11 (61669135916082) box27702_4_gram34 box27702_4_gram41
theorem box27702_4_gram33_checked : box27702_4_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram33_run box27702_4_gram33_left_eq box27702_4_gram33_right_eq box27702_4_gram34_checked box27702_4_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
