module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_2_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram310_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_2_gram382_run0 : Option (Grid 12) := box27034_2_gram382_run0Rows.map Grid.ofRows
private theorem box27034_2_gram382_run0_eq : (box27034_2_gram310_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_2_gram382_run0 := by decide +kernel

private theorem box27034_2_gram382_run : box27034_2_gram310_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_2_gram382_run0 :=
  box27034_2_gram382_run0_eq

private def box27034_2_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram382_run0 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box27034_2_gram382_left : Option (Grid 12) := box27034_2_gram382_leftRows.map Grid.ofRows
private theorem box27034_2_gram382_left_eq : splitChild? row27034Orientation.signs box27034_2_gram382_run0 0 0 4 6 (-110324860391599) false = box27034_2_gram382_left := by decide +kernel

private def box27034_2_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram382_run0 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box27034_2_gram382_right : Option (Grid 12) := box27034_2_gram382_rightRows.map Grid.ofRows
private theorem box27034_2_gram382_right_eq : splitChild? row27034Orientation.signs box27034_2_gram382_run0 0 0 4 6 (-110324860391599) true = box27034_2_gram382_right := by decide +kernel

private def box27034_2_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram382_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_2_gram383_run0 : Option (Grid 12) := box27034_2_gram383_run0Rows.map Grid.ofRows
private theorem box27034_2_gram383_run0_eq : (box27034_2_gram382_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_2_gram383_run0 := by decide +kernel

private theorem box27034_2_gram383_run : box27034_2_gram382_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_2_gram383_run0 :=
  box27034_2_gram383_run0_eq

private def box27034_2_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram383_run0 0 0 0 11 (157202243916071) false).map Grid.toRows)
private def box27034_2_gram383_left : Option (Grid 12) := box27034_2_gram383_leftRows.map Grid.ofRows
private theorem box27034_2_gram383_left_eq : splitChild? row27034Orientation.signs box27034_2_gram383_run0 0 0 0 11 (157202243916071) false = box27034_2_gram383_left := by decide +kernel

private def box27034_2_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram383_run0 0 0 0 11 (157202243916071) true).map Grid.toRows)
private def box27034_2_gram383_right : Option (Grid 12) := box27034_2_gram383_rightRows.map Grid.ofRows
private theorem box27034_2_gram383_right_eq : splitChild? row27034Orientation.signs box27034_2_gram383_run0 0 0 0 11 (157202243916071) true = box27034_2_gram383_right := by decide +kernel

private theorem box27034_2_gram384_run : box27034_2_gram383_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram383_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram383_left

private def box27034_2_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram383_left 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram384_left : Option (Grid 12) := box27034_2_gram384_leftRows.map Grid.ofRows
private theorem box27034_2_gram384_left_eq : splitChild? row27034Orientation.signs box27034_2_gram383_left 0 0 0 6 (157610525625455) false = box27034_2_gram384_left := by decide +kernel

private def box27034_2_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram383_left 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram384_right : Option (Grid 12) := box27034_2_gram384_rightRows.map Grid.ofRows
private theorem box27034_2_gram384_right_eq : splitChild? row27034Orientation.signs box27034_2_gram383_left 0 0 0 6 (157610525625455) true = box27034_2_gram384_right := by decide +kernel

private theorem box27034_2_gram385_run : box27034_2_gram384_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram384_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram384_left

private def box27034_2_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram384_left 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram385_left : Option (Grid 12) := box27034_2_gram385_leftRows.map Grid.ofRows
private theorem box27034_2_gram385_left_eq : splitChild? row27034Orientation.signs box27034_2_gram384_left 0 0 4 6 (-157610525625456) false = box27034_2_gram385_left := by decide +kernel

private def box27034_2_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram384_left 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram385_right : Option (Grid 12) := box27034_2_gram385_rightRows.map Grid.ofRows
private theorem box27034_2_gram385_right_eq : splitChild? row27034Orientation.signs box27034_2_gram384_left 0 0 4 6 (-157610525625456) true = box27034_2_gram385_right := by decide +kernel

private def box27034_2_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram385_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_2_gram386_run0 : Option (Grid 12) := box27034_2_gram386_run0Rows.map Grid.ofRows
private theorem box27034_2_gram386_run0_eq : (box27034_2_gram385_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_2_gram386_run0 := by decide +kernel

private theorem box27034_2_gram386_run : box27034_2_gram385_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_2_gram386_run0 :=
  box27034_2_gram386_run0_eq

private def box27034_2_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram386_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram386_left : Option (Grid 12) := box27034_2_gram386_leftRows.map Grid.ofRows
private theorem box27034_2_gram386_left_eq : splitChild? row27034Orientation.signs box27034_2_gram386_run0 0 0 0 11 (133355270444450) false = box27034_2_gram386_left := by decide +kernel

private def box27034_2_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram386_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram386_right : Option (Grid 12) := box27034_2_gram386_rightRows.map Grid.ofRows
private theorem box27034_2_gram386_right_eq : splitChild? row27034Orientation.signs box27034_2_gram386_run0 0 0 0 11 (133355270444450) true = box27034_2_gram386_right := by decide +kernel

private def box27034_2_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram386_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_2_gram387_run0 : Option (Grid 12) := box27034_2_gram387_run0Rows.map Grid.ofRows
private theorem box27034_2_gram387_run0_eq : (box27034_2_gram386_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_2_gram387_run0 := by decide +kernel

private theorem box27034_2_gram387_run : box27034_2_gram386_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_2_gram387_run0 :=
  box27034_2_gram387_run0_eq

private def box27034_2_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram387_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram387_left : Option (Grid 12) := box27034_2_gram387_leftRows.map Grid.ofRows
private theorem box27034_2_gram387_left_eq : splitChild? row27034Orientation.signs box27034_2_gram387_run0 0 0 0 6 (133967693008527) false = box27034_2_gram387_left := by decide +kernel

private def box27034_2_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram387_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram387_right : Option (Grid 12) := box27034_2_gram387_rightRows.map Grid.ofRows
private theorem box27034_2_gram387_right_eq : splitChild? row27034Orientation.signs box27034_2_gram387_run0 0 0 0 6 (133967693008527) true = box27034_2_gram387_right := by decide +kernel

private def box27034_2_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram387_left.bind (run row27034Orientation.signs 28 0x429692b492b3b9634231632132406140214042306420632032109364324142312140429692b3b9634231b410b310321021b0b120b2606340))).map Grid.toRows)
private def box27034_2_gram388_run0 : Option (Grid 12) := box27034_2_gram388_run0Rows.map Grid.ofRows
private theorem box27034_2_gram388_run0_eq : (box27034_2_gram387_left.bind (run row27034Orientation.signs 28 0x429692b492b3b9634231632132406140214042306420632032109364324142312140429692b3b9634231b410b310321021b0b120b2606340)) = box27034_2_gram388_run0 := by decide +kernel

private theorem box27034_2_gram388_run : box27034_2_gram387_left.bind (run row27034Orientation.signs 28 0x429692b492b3b9634231632132406140214042306420632032109364324142312140429692b3b9634231b410b310321021b0b120b2606340) = box27034_2_gram388_run0 :=
  box27034_2_gram388_run0_eq

def box27034_2_gram388 : Tree 12 := .close 28 0x429692b492b3b9634231632132406140214042306420632032109364324142312140429692b3b9634231b410b310321021b0b120b2606340
private theorem box27034_2_gram388_checked : box27034_2_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram387_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram388_run (by decide +kernel)

private def box27034_2_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram387_right.bind (run row27034Orientation.signs 16 0x324042303210429692b432412140b410429692b3b9634231b260b16063406120))).map Grid.toRows)
private def box27034_2_gram389_run0 : Option (Grid 12) := box27034_2_gram389_run0Rows.map Grid.ofRows
private theorem box27034_2_gram389_run0_eq : (box27034_2_gram387_right.bind (run row27034Orientation.signs 16 0x324042303210429692b432412140b410429692b3b9634231b260b16063406120)) = box27034_2_gram389_run0 := by decide +kernel

private theorem box27034_2_gram389_run : box27034_2_gram387_right.bind (run row27034Orientation.signs 16 0x324042303210429692b432412140b410429692b3b9634231b260b16063406120) = box27034_2_gram389_run0 :=
  box27034_2_gram389_run0_eq

def box27034_2_gram389 : Tree 12 := .close 16 0x324042303210429692b432412140b410429692b3b9634231b260b16063406120
private theorem box27034_2_gram389_checked : box27034_2_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram387_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram389_run (by decide +kernel)

def box27034_2_gram387 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (133967693008527) box27034_2_gram388 box27034_2_gram389
private theorem box27034_2_gram387_checked : box27034_2_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram387_run box27034_2_gram387_left_eq box27034_2_gram387_right_eq box27034_2_gram388_checked box27034_2_gram389_checked

private def box27034_2_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram386_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_2_gram390_run0 : Option (Grid 12) := box27034_2_gram390_run0Rows.map Grid.ofRows
private theorem box27034_2_gram390_run0_eq : (box27034_2_gram386_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_2_gram390_run0 := by decide +kernel

private theorem box27034_2_gram390_run : box27034_2_gram386_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_2_gram390_run0 :=
  box27034_2_gram390_run0_eq

private def box27034_2_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram390_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram390_left : Option (Grid 12) := box27034_2_gram390_leftRows.map Grid.ofRows
private theorem box27034_2_gram390_left_eq : splitChild? row27034Orientation.signs box27034_2_gram390_run0 0 0 0 6 (133967693008527) false = box27034_2_gram390_left := by decide +kernel

private def box27034_2_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram390_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram390_right : Option (Grid 12) := box27034_2_gram390_rightRows.map Grid.ofRows
private theorem box27034_2_gram390_right_eq : splitChild? row27034Orientation.signs box27034_2_gram390_run0 0 0 0 6 (133967693008527) true = box27034_2_gram390_right := by decide +kernel

private def box27034_2_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram390_left.bind (run row27034Orientation.signs 27 0x42303210429692b4b9633241423163402140b410b3103210429692b3b96342312140b120b3103210429692b3b963423121b0b260b160))).map Grid.toRows)
private def box27034_2_gram391_run0 : Option (Grid 12) := box27034_2_gram391_run0Rows.map Grid.ofRows
private theorem box27034_2_gram391_run0_eq : (box27034_2_gram390_left.bind (run row27034Orientation.signs 27 0x42303210429692b4b9633241423163402140b410b3103210429692b3b96342312140b120b3103210429692b3b963423121b0b260b160)) = box27034_2_gram391_run0 := by decide +kernel

private theorem box27034_2_gram391_run : box27034_2_gram390_left.bind (run row27034Orientation.signs 27 0x42303210429692b4b9633241423163402140b410b3103210429692b3b96342312140b120b3103210429692b3b963423121b0b260b160) = box27034_2_gram391_run0 :=
  box27034_2_gram391_run0_eq

def box27034_2_gram391 : Tree 12 := .close 27 0x42303210429692b4b9633241423163402140b410b3103210429692b3b96342312140b120b3103210429692b3b963423121b0b260b160
private theorem box27034_2_gram391_checked : box27034_2_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram390_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram391_run (by decide +kernel)

private def box27034_2_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram390_right.bind (run row27034Orientation.signs 17 0x42303210429692b4324142312140b410429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_2_gram392_run0 : Option (Grid 12) := box27034_2_gram392_run0Rows.map Grid.ofRows
private theorem box27034_2_gram392_run0_eq : (box27034_2_gram390_right.bind (run row27034Orientation.signs 17 0x42303210429692b4324142312140b410429692b3b963423121b0b260b16063406120)) = box27034_2_gram392_run0 := by decide +kernel

private theorem box27034_2_gram392_run : box27034_2_gram390_right.bind (run row27034Orientation.signs 17 0x42303210429692b4324142312140b410429692b3b963423121b0b260b16063406120) = box27034_2_gram392_run0 :=
  box27034_2_gram392_run0_eq

def box27034_2_gram392 : Tree 12 := .close 17 0x42303210429692b4324142312140b410429692b3b963423121b0b260b16063406120
private theorem box27034_2_gram392_checked : box27034_2_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram390_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram392_run (by decide +kernel)

def box27034_2_gram390 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (133967693008527) box27034_2_gram391 box27034_2_gram392
private theorem box27034_2_gram390_checked : box27034_2_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram390_run box27034_2_gram390_left_eq box27034_2_gram390_right_eq box27034_2_gram391_checked box27034_2_gram392_checked

def box27034_2_gram386 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (133355270444450) box27034_2_gram387 box27034_2_gram390
private theorem box27034_2_gram386_checked : box27034_2_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram385_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram386_run box27034_2_gram386_left_eq box27034_2_gram386_right_eq box27034_2_gram387_checked box27034_2_gram390_checked

private theorem box27034_2_gram393_run : box27034_2_gram385_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram385_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram385_right

private def box27034_2_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram385_right 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram393_left : Option (Grid 12) := box27034_2_gram393_leftRows.map Grid.ofRows
private theorem box27034_2_gram393_left_eq : splitChild? row27034Orientation.signs box27034_2_gram385_right 0 0 0 11 (133355270444450) false = box27034_2_gram393_left := by decide +kernel

private def box27034_2_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram385_right 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram393_right : Option (Grid 12) := box27034_2_gram393_rightRows.map Grid.ofRows
private theorem box27034_2_gram393_right_eq : splitChild? row27034Orientation.signs box27034_2_gram385_right 0 0 0 11 (133355270444450) true = box27034_2_gram393_right := by decide +kernel

private def box27034_2_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram393_left.bind (run row27034Orientation.signs 11 0x423121b0b1204210321090b621b0b260b430b130b310))).map Grid.toRows)
private def box27034_2_gram394_run0 : Option (Grid 12) := box27034_2_gram394_run0Rows.map Grid.ofRows
private theorem box27034_2_gram394_run0_eq : (box27034_2_gram393_left.bind (run row27034Orientation.signs 11 0x423121b0b1204210321090b621b0b260b430b130b310)) = box27034_2_gram394_run0 := by decide +kernel

private theorem box27034_2_gram394_run : box27034_2_gram393_left.bind (run row27034Orientation.signs 11 0x423121b0b1204210321090b621b0b260b430b130b310) = box27034_2_gram394_run0 :=
  box27034_2_gram394_run0_eq

private def box27034_2_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram394_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram394_left : Option (Grid 12) := box27034_2_gram394_leftRows.map Grid.ofRows
private theorem box27034_2_gram394_left_eq : splitChild? row27034Orientation.signs box27034_2_gram394_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram394_left := by decide +kernel

private def box27034_2_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram394_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram394_right : Option (Grid 12) := box27034_2_gram394_rightRows.map Grid.ofRows
private theorem box27034_2_gram394_right_eq : splitChild? row27034Orientation.signs box27034_2_gram394_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram394_right := by decide +kernel

private def box27034_2_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram394_left.bind (run row27034Orientation.signs 9 0x6420429692b3b96332109364639442606340))).map Grid.toRows)
private def box27034_2_gram395_run0 : Option (Grid 12) := box27034_2_gram395_run0Rows.map Grid.ofRows
private theorem box27034_2_gram395_run0_eq : (box27034_2_gram394_left.bind (run row27034Orientation.signs 9 0x6420429692b3b96332109364639442606340)) = box27034_2_gram395_run0 := by decide +kernel

private theorem box27034_2_gram395_run : box27034_2_gram394_left.bind (run row27034Orientation.signs 9 0x6420429692b3b96332109364639442606340) = box27034_2_gram395_run0 :=
  box27034_2_gram395_run0_eq

def box27034_2_gram395 : Tree 12 := .close 9 0x6420429692b3b96332109364639442606340
private theorem box27034_2_gram395_checked : box27034_2_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram395_run (by decide +kernel)

private def box27034_2_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram394_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_2_gram396_run0 : Option (Grid 12) := box27034_2_gram396_run0Rows.map Grid.ofRows
private theorem box27034_2_gram396_run0_eq : (box27034_2_gram394_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_2_gram396_run0 := by decide +kernel

private theorem box27034_2_gram396_run : box27034_2_gram394_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_2_gram396_run0 :=
  box27034_2_gram396_run0_eq

private def box27034_2_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram396_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27034_2_gram396_left : Option (Grid 12) := box27034_2_gram396_leftRows.map Grid.ofRows
private theorem box27034_2_gram396_left_eq : splitChild? row27034Orientation.signs box27034_2_gram396_run0 0 0 0 6 (133967693008527) false = box27034_2_gram396_left := by decide +kernel

private def box27034_2_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram396_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27034_2_gram396_right : Option (Grid 12) := box27034_2_gram396_rightRows.map Grid.ofRows
private theorem box27034_2_gram396_right_eq : splitChild? row27034Orientation.signs box27034_2_gram396_run0 0 0 0 6 (133967693008527) true = box27034_2_gram396_right := by decide +kernel

private def box27034_2_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram396_left.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_2_gram397_run0 : Option (Grid 12) := box27034_2_gram397_run0Rows.map Grid.ofRows
private theorem box27034_2_gram397_run0_eq : (box27034_2_gram396_left.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_2_gram397_run0 := by decide +kernel

private theorem box27034_2_gram397_run : box27034_2_gram396_left.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_2_gram397_run0 :=
  box27034_2_gram397_run0_eq

def box27034_2_gram397 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_2_gram397_checked : box27034_2_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram396_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram397_run (by decide +kernel)

private def box27034_2_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram396_right.bind (run row27034Orientation.signs 14 0x209690b4b06492b3b963b4639063b321b260b1602160634061406120))).map Grid.toRows)
private def box27034_2_gram398_run0 : Option (Grid 12) := box27034_2_gram398_run0Rows.map Grid.ofRows
private theorem box27034_2_gram398_run0_eq : (box27034_2_gram396_right.bind (run row27034Orientation.signs 14 0x209690b4b06492b3b963b4639063b321b260b1602160634061406120)) = box27034_2_gram398_run0 := by decide +kernel

private theorem box27034_2_gram398_run : box27034_2_gram396_right.bind (run row27034Orientation.signs 14 0x209690b4b06492b3b963b4639063b321b260b1602160634061406120) = box27034_2_gram398_run0 :=
  box27034_2_gram398_run0_eq

def box27034_2_gram398 : Tree 12 := .close 14 0x209690b4b06492b3b963b4639063b321b260b1602160634061406120
private theorem box27034_2_gram398_checked : box27034_2_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram396_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram398_run (by decide +kernel)

def box27034_2_gram396 : Tree 12 := .split 2 0x93646340 0 6 (133967693008527) box27034_2_gram397 box27034_2_gram398
private theorem box27034_2_gram396_checked : box27034_2_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram394_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram396_run box27034_2_gram396_left_eq box27034_2_gram396_right_eq box27034_2_gram397_checked box27034_2_gram398_checked

def box27034_2_gram394 : Tree 12 := .split 11 0x423121b0b1204210321090b621b0b260b430b130b310 4 6 (-133967693008528) box27034_2_gram395 box27034_2_gram396
private theorem box27034_2_gram394_checked : box27034_2_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram393_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram394_run box27034_2_gram394_left_eq box27034_2_gram394_right_eq box27034_2_gram395_checked box27034_2_gram396_checked

private def box27034_2_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram393_right.bind (run row27034Orientation.signs 11 0xb3103210423121b0b1204210321021b0b260b430b130))).map Grid.toRows)
private def box27034_2_gram399_run0 : Option (Grid 12) := box27034_2_gram399_run0Rows.map Grid.ofRows
private theorem box27034_2_gram399_run0_eq : (box27034_2_gram393_right.bind (run row27034Orientation.signs 11 0xb3103210423121b0b1204210321021b0b260b430b130)) = box27034_2_gram399_run0 := by decide +kernel

private theorem box27034_2_gram399_run : box27034_2_gram393_right.bind (run row27034Orientation.signs 11 0xb3103210423121b0b1204210321021b0b260b430b130) = box27034_2_gram399_run0 :=
  box27034_2_gram399_run0_eq

private def box27034_2_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram399_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram399_left : Option (Grid 12) := box27034_2_gram399_leftRows.map Grid.ofRows
private theorem box27034_2_gram399_left_eq : splitChild? row27034Orientation.signs box27034_2_gram399_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram399_left := by decide +kernel

private def box27034_2_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram399_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram399_right : Option (Grid 12) := box27034_2_gram399_rightRows.map Grid.ofRows
private theorem box27034_2_gram399_right_eq : splitChild? row27034Orientation.signs box27034_2_gram399_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram399_right := by decide +kernel

private def box27034_2_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram399_left.bind (run row27034Orientation.signs 9 0x432142603240429692b3b963936463946340))).map Grid.toRows)
private def box27034_2_gram400_run0 : Option (Grid 12) := box27034_2_gram400_run0Rows.map Grid.ofRows
private theorem box27034_2_gram400_run0_eq : (box27034_2_gram399_left.bind (run row27034Orientation.signs 9 0x432142603240429692b3b963936463946340)) = box27034_2_gram400_run0 := by decide +kernel

private theorem box27034_2_gram400_run : box27034_2_gram399_left.bind (run row27034Orientation.signs 9 0x432142603240429692b3b963936463946340) = box27034_2_gram400_run0 :=
  box27034_2_gram400_run0_eq

def box27034_2_gram400 : Tree 12 := .close 9 0x432142603240429692b3b963936463946340
private theorem box27034_2_gram400_checked : box27034_2_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram399_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram400_run (by decide +kernel)

private def box27034_2_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram399_right.bind (run row27034Orientation.signs 4 0x642042b6b4604260))).map Grid.toRows)
private def box27034_2_gram401_run0 : Option (Grid 12) := box27034_2_gram401_run0Rows.map Grid.ofRows
private theorem box27034_2_gram401_run0_eq : (box27034_2_gram399_right.bind (run row27034Orientation.signs 4 0x642042b6b4604260)) = box27034_2_gram401_run0 := by decide +kernel

private theorem box27034_2_gram401_run : box27034_2_gram399_right.bind (run row27034Orientation.signs 4 0x642042b6b4604260) = box27034_2_gram401_run0 :=
  box27034_2_gram401_run0_eq

def box27034_2_gram401 : Tree 12 := .close 4 0x642042b6b4604260
private theorem box27034_2_gram401_checked : box27034_2_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram399_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram401_run (by decide +kernel)

def box27034_2_gram399 : Tree 12 := .split 11 0xb3103210423121b0b1204210321021b0b260b430b130 4 6 (-133967693008528) box27034_2_gram400 box27034_2_gram401
private theorem box27034_2_gram399_checked : box27034_2_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram393_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram399_run box27034_2_gram399_left_eq box27034_2_gram399_right_eq box27034_2_gram400_checked box27034_2_gram401_checked

def box27034_2_gram393 : Tree 12 := .split 0 0x0 0 11 (133355270444450) box27034_2_gram394 box27034_2_gram399
private theorem box27034_2_gram393_checked : box27034_2_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram385_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram393_run box27034_2_gram393_left_eq box27034_2_gram393_right_eq box27034_2_gram394_checked box27034_2_gram399_checked

def box27034_2_gram385 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27034_2_gram386 box27034_2_gram393
private theorem box27034_2_gram385_checked : box27034_2_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram384_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram385_run box27034_2_gram385_left_eq box27034_2_gram385_right_eq box27034_2_gram386_checked box27034_2_gram393_checked

private def box27034_2_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram384_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_2_gram402_run0 : Option (Grid 12) := box27034_2_gram402_run0Rows.map Grid.ofRows
private theorem box27034_2_gram402_run0_eq : (box27034_2_gram384_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_2_gram402_run0 := by decide +kernel

private theorem box27034_2_gram402_run : box27034_2_gram384_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_2_gram402_run0 :=
  box27034_2_gram402_run0_eq

private def box27034_2_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram402_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram402_left : Option (Grid 12) := box27034_2_gram402_leftRows.map Grid.ofRows
private theorem box27034_2_gram402_left_eq : splitChild? row27034Orientation.signs box27034_2_gram402_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram402_left := by decide +kernel

private def box27034_2_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram402_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram402_right : Option (Grid 12) := box27034_2_gram402_rightRows.map Grid.ofRows
private theorem box27034_2_gram402_right_eq : splitChild? row27034Orientation.signs box27034_2_gram402_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram402_right := by decide +kernel

private def box27034_2_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram402_left.bind (run row27034Orientation.signs 8 0x32109364b49642966394216063406140))).map Grid.toRows)
private def box27034_2_gram403_run0 : Option (Grid 12) := box27034_2_gram403_run0Rows.map Grid.ofRows
private theorem box27034_2_gram403_run0_eq : (box27034_2_gram402_left.bind (run row27034Orientation.signs 8 0x32109364b49642966394216063406140)) = box27034_2_gram403_run0 := by decide +kernel

private theorem box27034_2_gram403_run : box27034_2_gram402_left.bind (run row27034Orientation.signs 8 0x32109364b49642966394216063406140) = box27034_2_gram403_run0 :=
  box27034_2_gram403_run0_eq

private def box27034_2_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram403_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram403_left : Option (Grid 12) := box27034_2_gram403_leftRows.map Grid.ofRows
private theorem box27034_2_gram403_left_eq : splitChild? row27034Orientation.signs box27034_2_gram403_run0 0 0 0 11 (133355270444450) false = box27034_2_gram403_left := by decide +kernel

private def box27034_2_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram403_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram403_right : Option (Grid 12) := box27034_2_gram403_rightRows.map Grid.ofRows
private theorem box27034_2_gram403_right_eq : splitChild? row27034Orientation.signs box27034_2_gram403_run0 0 0 0 11 (133355270444450) true = box27034_2_gram403_right := by decide +kernel

private def box27034_2_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram403_left.bind (run row27034Orientation.signs 17 0x42303210429692b432412140b410429692b34231b1203210b96321b0b260b140b310))).map Grid.toRows)
private def box27034_2_gram404_run0 : Option (Grid 12) := box27034_2_gram404_run0Rows.map Grid.ofRows
private theorem box27034_2_gram404_run0_eq : (box27034_2_gram403_left.bind (run row27034Orientation.signs 17 0x42303210429692b432412140b410429692b34231b1203210b96321b0b260b140b310)) = box27034_2_gram404_run0 := by decide +kernel

private theorem box27034_2_gram404_run : box27034_2_gram403_left.bind (run row27034Orientation.signs 17 0x42303210429692b432412140b410429692b34231b1203210b96321b0b260b140b310) = box27034_2_gram404_run0 :=
  box27034_2_gram404_run0_eq

def box27034_2_gram404 : Tree 12 := .close 17 0x42303210429692b432412140b410429692b34231b1203210b96321b0b260b140b310
private theorem box27034_2_gram404_checked : box27034_2_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram403_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram404_run (by decide +kernel)

private def box27034_2_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram403_right.bind (run row27034Orientation.signs 17 0x324042303210429692b3324142312140b310429692b3b963423121b0b260b120b310))).map Grid.toRows)
private def box27034_2_gram405_run0 : Option (Grid 12) := box27034_2_gram405_run0Rows.map Grid.ofRows
private theorem box27034_2_gram405_run0_eq : (box27034_2_gram403_right.bind (run row27034Orientation.signs 17 0x324042303210429692b3324142312140b310429692b3b963423121b0b260b120b310)) = box27034_2_gram405_run0 := by decide +kernel

private theorem box27034_2_gram405_run : box27034_2_gram403_right.bind (run row27034Orientation.signs 17 0x324042303210429692b3324142312140b310429692b3b963423121b0b260b120b310) = box27034_2_gram405_run0 :=
  box27034_2_gram405_run0_eq

def box27034_2_gram405 : Tree 12 := .close 17 0x324042303210429692b3324142312140b310429692b3b963423121b0b260b120b310
private theorem box27034_2_gram405_checked : box27034_2_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram405_run (by decide +kernel)

def box27034_2_gram403 : Tree 12 := .split 8 0x32109364b49642966394216063406140 0 11 (133355270444450) box27034_2_gram404 box27034_2_gram405
private theorem box27034_2_gram403_checked : box27034_2_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram402_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram403_run box27034_2_gram403_left_eq box27034_2_gram403_right_eq box27034_2_gram404_checked box27034_2_gram405_checked

private def box27034_2_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram402_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_2_gram406_run0 : Option (Grid 12) := box27034_2_gram406_run0Rows.map Grid.ofRows
private theorem box27034_2_gram406_run0_eq : (box27034_2_gram402_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_2_gram406_run0 := by decide +kernel

private theorem box27034_2_gram406_run : box27034_2_gram402_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_2_gram406_run0 :=
  box27034_2_gram406_run0_eq

private def box27034_2_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram406_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram406_left : Option (Grid 12) := box27034_2_gram406_leftRows.map Grid.ofRows
private theorem box27034_2_gram406_left_eq : splitChild? row27034Orientation.signs box27034_2_gram406_run0 0 0 0 11 (133355270444450) false = box27034_2_gram406_left := by decide +kernel

private def box27034_2_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram406_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram406_right : Option (Grid 12) := box27034_2_gram406_rightRows.map Grid.ofRows
private theorem box27034_2_gram406_right_eq : splitChild? row27034Orientation.signs box27034_2_gram406_run0 0 0 0 11 (133355270444450) true = box27034_2_gram406_right := by decide +kernel

private def box27034_2_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram406_left.bind (run row27034Orientation.signs 5 0x42314210321021b0b130))).map Grid.toRows)
private def box27034_2_gram407_run0 : Option (Grid 12) := box27034_2_gram407_run0Rows.map Grid.ofRows
private theorem box27034_2_gram407_run0_eq : (box27034_2_gram406_left.bind (run row27034Orientation.signs 5 0x42314210321021b0b130)) = box27034_2_gram407_run0 := by decide +kernel

private theorem box27034_2_gram407_run : box27034_2_gram406_left.bind (run row27034Orientation.signs 5 0x42314210321021b0b130) = box27034_2_gram407_run0 :=
  box27034_2_gram407_run0_eq

private def box27034_2_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram407_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram407_left : Option (Grid 12) := box27034_2_gram407_leftRows.map Grid.ofRows
private theorem box27034_2_gram407_left_eq : splitChild? row27034Orientation.signs box27034_2_gram407_run0 0 0 0 6 (181253358242383) false = box27034_2_gram407_left := by decide +kernel

private def box27034_2_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram407_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram407_right : Option (Grid 12) := box27034_2_gram407_rightRows.map Grid.ofRows
private theorem box27034_2_gram407_right_eq : splitChild? row27034Orientation.signs box27034_2_gram407_run0 0 0 0 6 (181253358242383) true = box27034_2_gram407_right := by decide +kernel

private def box27034_2_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram407_left.bind (run row27034Orientation.signs 12 0x62406420429692b3b963b31093646310b2604260b1606140))).map Grid.toRows)
private def box27034_2_gram408_run0 : Option (Grid 12) := box27034_2_gram408_run0Rows.map Grid.ofRows
private theorem box27034_2_gram408_run0_eq : (box27034_2_gram407_left.bind (run row27034Orientation.signs 12 0x62406420429692b3b963b31093646310b2604260b1606140)) = box27034_2_gram408_run0 := by decide +kernel

private theorem box27034_2_gram408_run : box27034_2_gram407_left.bind (run row27034Orientation.signs 12 0x62406420429692b3b963b31093646310b2604260b1606140) = box27034_2_gram408_run0 :=
  box27034_2_gram408_run0_eq

def box27034_2_gram408 : Tree 12 := .close 12 0x62406420429692b3b963b31093646310b2604260b1606140
private theorem box27034_2_gram408_checked : box27034_2_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram407_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram408_run (by decide +kernel)

private def box27034_2_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram407_right.bind (run row27034Orientation.signs 17 0x4321324021403210429692b3b96321b0b120b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_2_gram409_run0 : Option (Grid 12) := box27034_2_gram409_run0Rows.map Grid.ofRows
private theorem box27034_2_gram409_run0_eq : (box27034_2_gram407_right.bind (run row27034Orientation.signs 17 0x4321324021403210429692b3b96321b0b120b3103210936421b0b260b16063406120)) = box27034_2_gram409_run0 := by decide +kernel

private theorem box27034_2_gram409_run : box27034_2_gram407_right.bind (run row27034Orientation.signs 17 0x4321324021403210429692b3b96321b0b120b3103210936421b0b260b16063406120) = box27034_2_gram409_run0 :=
  box27034_2_gram409_run0_eq

def box27034_2_gram409 : Tree 12 := .close 17 0x4321324021403210429692b3b96321b0b120b3103210936421b0b260b16063406120
private theorem box27034_2_gram409_checked : box27034_2_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram407_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram409_run (by decide +kernel)

def box27034_2_gram407 : Tree 12 := .split 5 0x42314210321021b0b130 0 6 (181253358242383) box27034_2_gram408 box27034_2_gram409
private theorem box27034_2_gram407_checked : box27034_2_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram406_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram407_run box27034_2_gram407_left_eq box27034_2_gram407_right_eq box27034_2_gram408_checked box27034_2_gram409_checked

private def box27034_2_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram406_right.bind (run row27034Orientation.signs 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130))).map Grid.toRows)
private def box27034_2_gram410_run0 : Option (Grid 12) := box27034_2_gram410_run0Rows.map Grid.ofRows
private theorem box27034_2_gram410_run0_eq : (box27034_2_gram406_right.bind (run row27034Orientation.signs 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130)) = box27034_2_gram410_run0 := by decide +kernel

private theorem box27034_2_gram410_run : box27034_2_gram406_right.bind (run row27034Orientation.signs 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130) = box27034_2_gram410_run0 :=
  box27034_2_gram410_run0_eq

def box27034_2_gram410 : Tree 12 := .close 25 0x321032402140429692b3324142312140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130
private theorem box27034_2_gram410_checked : box27034_2_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram406_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram410_run (by decide +kernel)

def box27034_2_gram406 : Tree 12 := .split 2 0x93646340 0 11 (133355270444450) box27034_2_gram407 box27034_2_gram410
private theorem box27034_2_gram406_checked : box27034_2_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram402_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram406_run box27034_2_gram406_left_eq box27034_2_gram406_right_eq box27034_2_gram407_checked box27034_2_gram410_checked

def box27034_2_gram402 : Tree 12 := .split 3 0xb120b2606120 4 6 (-157610525625456) box27034_2_gram403 box27034_2_gram406
private theorem box27034_2_gram402_checked : box27034_2_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram384_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram402_run box27034_2_gram402_left_eq box27034_2_gram402_right_eq box27034_2_gram403_checked box27034_2_gram406_checked

def box27034_2_gram384 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box27034_2_gram385 box27034_2_gram402
private theorem box27034_2_gram384_checked : box27034_2_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram383_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram384_run box27034_2_gram384_left_eq box27034_2_gram384_right_eq box27034_2_gram385_checked box27034_2_gram402_checked

private def box27034_2_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram383_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_2_gram411_run0 : Option (Grid 12) := box27034_2_gram411_run0Rows.map Grid.ofRows
private theorem box27034_2_gram411_run0_eq : (box27034_2_gram383_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_2_gram411_run0 := by decide +kernel

private theorem box27034_2_gram411_run : box27034_2_gram383_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_2_gram411_run0 :=
  box27034_2_gram411_run0_eq

private def box27034_2_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram411_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram411_left : Option (Grid 12) := box27034_2_gram411_leftRows.map Grid.ofRows
private theorem box27034_2_gram411_left_eq : splitChild? row27034Orientation.signs box27034_2_gram411_run0 0 0 0 6 (157610525625455) false = box27034_2_gram411_left := by decide +kernel

private def box27034_2_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram411_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram411_right : Option (Grid 12) := box27034_2_gram411_rightRows.map Grid.ofRows
private theorem box27034_2_gram411_right_eq : splitChild? row27034Orientation.signs box27034_2_gram411_run0 0 0 0 6 (157610525625455) true = box27034_2_gram411_right := by decide +kernel

private def box27034_2_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram411_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_2_gram412_run0 : Option (Grid 12) := box27034_2_gram412_run0Rows.map Grid.ofRows
private theorem box27034_2_gram412_run0_eq : (box27034_2_gram411_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_2_gram412_run0 := by decide +kernel

private theorem box27034_2_gram412_run : box27034_2_gram411_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_2_gram412_run0 :=
  box27034_2_gram412_run0_eq

private def box27034_2_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram412_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram412_left : Option (Grid 12) := box27034_2_gram412_leftRows.map Grid.ofRows
private theorem box27034_2_gram412_left_eq : splitChild? row27034Orientation.signs box27034_2_gram412_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram412_left := by decide +kernel

private def box27034_2_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram412_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram412_right : Option (Grid 12) := box27034_2_gram412_rightRows.map Grid.ofRows
private theorem box27034_2_gram412_right_eq : splitChild? row27034Orientation.signs box27034_2_gram412_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram412_right := by decide +kernel

private def box27034_2_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram412_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_2_gram413_run0 : Option (Grid 12) := box27034_2_gram413_run0Rows.map Grid.ofRows
private theorem box27034_2_gram413_run0_eq : (box27034_2_gram412_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_2_gram413_run0 := by decide +kernel

private theorem box27034_2_gram413_run : box27034_2_gram412_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_2_gram413_run0 :=
  box27034_2_gram413_run0_eq

private def box27034_2_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram413_run0 0 0 0 11 (181049217387691) false).map Grid.toRows)
private def box27034_2_gram413_left : Option (Grid 12) := box27034_2_gram413_leftRows.map Grid.ofRows
private theorem box27034_2_gram413_left_eq : splitChild? row27034Orientation.signs box27034_2_gram413_run0 0 0 0 11 (181049217387691) false = box27034_2_gram413_left := by decide +kernel

private def box27034_2_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram413_run0 0 0 0 11 (181049217387691) true).map Grid.toRows)
private def box27034_2_gram413_right : Option (Grid 12) := box27034_2_gram413_rightRows.map Grid.ofRows
private theorem box27034_2_gram413_right_eq : splitChild? row27034Orientation.signs box27034_2_gram413_run0 0 0 0 11 (181049217387691) true = box27034_2_gram413_right := by decide +kernel

private def box27034_2_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram413_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130))).map Grid.toRows)
private def box27034_2_gram414_run0 : Option (Grid 12) := box27034_2_gram414_run0Rows.map Grid.ofRows
private theorem box27034_2_gram414_run0_eq : (box27034_2_gram413_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130)) = box27034_2_gram414_run0 := by decide +kernel

private theorem box27034_2_gram414_run : box27034_2_gram413_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130) = box27034_2_gram414_run0 :=
  box27034_2_gram414_run0_eq

def box27034_2_gram414 : Tree 12 := .close 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130
private theorem box27034_2_gram414_checked : box27034_2_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram413_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram414_run (by decide +kernel)

private def box27034_2_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram413_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_2_gram415_run0 : Option (Grid 12) := box27034_2_gram415_run0Rows.map Grid.ofRows
private theorem box27034_2_gram415_run0_eq : (box27034_2_gram413_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_2_gram415_run0 := by decide +kernel

private theorem box27034_2_gram415_run : box27034_2_gram413_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_2_gram415_run0 :=
  box27034_2_gram415_run0_eq

def box27034_2_gram415 : Tree 12 := .close 1 0xb180
private theorem box27034_2_gram415_checked : box27034_2_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram413_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram415_run (by decide +kernel)

def box27034_2_gram413 : Tree 12 := .split 3 0x936463946340 0 11 (181049217387691) box27034_2_gram414 box27034_2_gram415
private theorem box27034_2_gram413_checked : box27034_2_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram412_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram413_run box27034_2_gram413_left_eq box27034_2_gram413_right_eq box27034_2_gram414_checked box27034_2_gram415_checked

private theorem box27034_2_gram416_run : box27034_2_gram412_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram412_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram412_right

private def box27034_2_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram412_right 0 0 0 11 (181049217387691) false).map Grid.toRows)
private def box27034_2_gram416_left : Option (Grid 12) := box27034_2_gram416_leftRows.map Grid.ofRows
private theorem box27034_2_gram416_left_eq : splitChild? row27034Orientation.signs box27034_2_gram412_right 0 0 0 11 (181049217387691) false = box27034_2_gram416_left := by decide +kernel

private def box27034_2_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram412_right 0 0 0 11 (181049217387691) true).map Grid.toRows)
private def box27034_2_gram416_right : Option (Grid 12) := box27034_2_gram416_rightRows.map Grid.ofRows
private theorem box27034_2_gram416_right_eq : splitChild? row27034Orientation.signs box27034_2_gram412_right 0 0 0 11 (181049217387691) true = box27034_2_gram416_right := by decide +kernel

private def box27034_2_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram416_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260))).map Grid.toRows)
private def box27034_2_gram417_run0 : Option (Grid 12) := box27034_2_gram417_run0Rows.map Grid.ofRows
private theorem box27034_2_gram417_run0_eq : (box27034_2_gram416_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260)) = box27034_2_gram417_run0 := by decide +kernel

private theorem box27034_2_gram417_run : box27034_2_gram416_left.bind (run row27034Orientation.signs 11 0x6042423121b03240b1204210321042b621b0b460b260) = box27034_2_gram417_run0 :=
  box27034_2_gram417_run0_eq

def box27034_2_gram417 : Tree 12 := .close 11 0x6042423121b03240b1204210321042b621b0b460b260
private theorem box27034_2_gram417_checked : box27034_2_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram416_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram417_run (by decide +kernel)

private def box27034_2_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram416_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_2_gram418_run0 : Option (Grid 12) := box27034_2_gram418_run0Rows.map Grid.ofRows
private theorem box27034_2_gram418_run0_eq : (box27034_2_gram416_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_2_gram418_run0 := by decide +kernel

private theorem box27034_2_gram418_run : box27034_2_gram416_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_2_gram418_run0 :=
  box27034_2_gram418_run0_eq

def box27034_2_gram418 : Tree 12 := .close 1 0xb180
private theorem box27034_2_gram418_checked : box27034_2_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram416_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram418_run (by decide +kernel)

def box27034_2_gram416 : Tree 12 := .split 0 0x0 0 11 (181049217387691) box27034_2_gram417 box27034_2_gram418
private theorem box27034_2_gram416_checked : box27034_2_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram412_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram416_run box27034_2_gram416_left_eq box27034_2_gram416_right_eq box27034_2_gram417_checked box27034_2_gram418_checked

def box27034_2_gram412 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-157610525625456) box27034_2_gram413 box27034_2_gram416
private theorem box27034_2_gram412_checked : box27034_2_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram411_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram412_run box27034_2_gram412_left_eq box27034_2_gram412_right_eq box27034_2_gram413_checked box27034_2_gram416_checked

private def box27034_2_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram411_right.bind (run row27034Orientation.signs 12 0x4261213032b661b0b210b143b410b310b1206310b2606120))).map Grid.toRows)
private def box27034_2_gram419_run0 : Option (Grid 12) := box27034_2_gram419_run0Rows.map Grid.ofRows
private theorem box27034_2_gram419_run0_eq : (box27034_2_gram411_right.bind (run row27034Orientation.signs 12 0x4261213032b661b0b210b143b410b310b1206310b2606120)) = box27034_2_gram419_run0 := by decide +kernel

private theorem box27034_2_gram419_run : box27034_2_gram411_right.bind (run row27034Orientation.signs 12 0x4261213032b661b0b210b143b410b310b1206310b2606120) = box27034_2_gram419_run0 :=
  box27034_2_gram419_run0_eq

private def box27034_2_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram419_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram419_left : Option (Grid 12) := box27034_2_gram419_leftRows.map Grid.ofRows
private theorem box27034_2_gram419_left_eq : splitChild? row27034Orientation.signs box27034_2_gram419_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram419_left := by decide +kernel

private def box27034_2_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram419_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram419_right : Option (Grid 12) := box27034_2_gram419_rightRows.map Grid.ofRows
private theorem box27034_2_gram419_right_eq : splitChild? row27034Orientation.signs box27034_2_gram419_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram419_right := by decide +kernel

private def box27034_2_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram419_left.bind (run row27034Orientation.signs 20 0x42303210429692b33241214042303210429692b3b963b26142312130321032b66394936463406140))).map Grid.toRows)
private def box27034_2_gram420_run0 : Option (Grid 12) := box27034_2_gram420_run0Rows.map Grid.ofRows
private theorem box27034_2_gram420_run0_eq : (box27034_2_gram419_left.bind (run row27034Orientation.signs 20 0x42303210429692b33241214042303210429692b3b963b26142312130321032b66394936463406140)) = box27034_2_gram420_run0 := by decide +kernel

private theorem box27034_2_gram420_run : box27034_2_gram419_left.bind (run row27034Orientation.signs 20 0x42303210429692b33241214042303210429692b3b963b26142312130321032b66394936463406140) = box27034_2_gram420_run0 :=
  box27034_2_gram420_run0_eq

def box27034_2_gram420 : Tree 12 := .close 20 0x42303210429692b33241214042303210429692b3b963b26142312130321032b66394936463406140
private theorem box27034_2_gram420_checked : box27034_2_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram419_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram420_run (by decide +kernel)

private def box27034_2_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram419_right.bind (run row27034Orientation.signs 8 0x423032103241214042b6423121303210))).map Grid.toRows)
private def box27034_2_gram421_run0 : Option (Grid 12) := box27034_2_gram421_run0Rows.map Grid.ofRows
private theorem box27034_2_gram421_run0_eq : (box27034_2_gram419_right.bind (run row27034Orientation.signs 8 0x423032103241214042b6423121303210)) = box27034_2_gram421_run0 := by decide +kernel

private theorem box27034_2_gram421_run : box27034_2_gram419_right.bind (run row27034Orientation.signs 8 0x423032103241214042b6423121303210) = box27034_2_gram421_run0 :=
  box27034_2_gram421_run0_eq

def box27034_2_gram421 : Tree 12 := .close 8 0x423032103241214042b6423121303210
private theorem box27034_2_gram421_checked : box27034_2_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram419_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram421_run (by decide +kernel)

def box27034_2_gram419 : Tree 12 := .split 12 0x4261213032b661b0b210b143b410b310b1206310b2606120 4 6 (-157610525625456) box27034_2_gram420 box27034_2_gram421
private theorem box27034_2_gram419_checked : box27034_2_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram411_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram419_run box27034_2_gram419_left_eq box27034_2_gram419_right_eq box27034_2_gram420_checked box27034_2_gram421_checked

def box27034_2_gram411 : Tree 12 := .split 1 0xb430 0 6 (157610525625455) box27034_2_gram412 box27034_2_gram419
private theorem box27034_2_gram411_checked : box27034_2_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram383_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram411_run box27034_2_gram411_left_eq box27034_2_gram411_right_eq box27034_2_gram412_checked box27034_2_gram419_checked

def box27034_2_gram383 : Tree 12 := .split 1 0x6394 0 11 (157202243916071) box27034_2_gram384 box27034_2_gram411
private theorem box27034_2_gram383_checked : box27034_2_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram382_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram383_run box27034_2_gram383_left_eq box27034_2_gram383_right_eq box27034_2_gram384_checked box27034_2_gram411_checked

private theorem box27034_2_gram422_run : box27034_2_gram382_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram382_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram382_right

private def box27034_2_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram382_right 0 0 0 11 (157202243916071) false).map Grid.toRows)
private def box27034_2_gram422_left : Option (Grid 12) := box27034_2_gram422_leftRows.map Grid.ofRows
private theorem box27034_2_gram422_left_eq : splitChild? row27034Orientation.signs box27034_2_gram382_right 0 0 0 11 (157202243916071) false = box27034_2_gram422_left := by decide +kernel

private def box27034_2_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram382_right 0 0 0 11 (157202243916071) true).map Grid.toRows)
private def box27034_2_gram422_right : Option (Grid 12) := box27034_2_gram422_rightRows.map Grid.ofRows
private theorem box27034_2_gram422_right_eq : splitChild? row27034Orientation.signs box27034_2_gram382_right 0 0 0 11 (157202243916071) true = box27034_2_gram422_right := by decide +kernel

private def box27034_2_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram422_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_2_gram423_run0 : Option (Grid 12) := box27034_2_gram423_run0Rows.map Grid.ofRows
private theorem box27034_2_gram423_run0_eq : (box27034_2_gram422_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_2_gram423_run0 := by decide +kernel

private theorem box27034_2_gram423_run : box27034_2_gram422_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_2_gram423_run0 :=
  box27034_2_gram423_run0_eq

private def box27034_2_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram423_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram423_left : Option (Grid 12) := box27034_2_gram423_leftRows.map Grid.ofRows
private theorem box27034_2_gram423_left_eq : splitChild? row27034Orientation.signs box27034_2_gram423_run0 0 0 0 6 (157610525625455) false = box27034_2_gram423_left := by decide +kernel

private def box27034_2_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram423_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram423_right : Option (Grid 12) := box27034_2_gram423_rightRows.map Grid.ofRows
private theorem box27034_2_gram423_right_eq : splitChild? row27034Orientation.signs box27034_2_gram423_run0 0 0 0 6 (157610525625455) true = box27034_2_gram423_right := by decide +kernel

private def box27034_2_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram423_left.bind (run row27034Orientation.signs 4 0x6320321021b0b260))).map Grid.toRows)
private def box27034_2_gram424_run0 : Option (Grid 12) := box27034_2_gram424_run0Rows.map Grid.ofRows
private theorem box27034_2_gram424_run0_eq : (box27034_2_gram423_left.bind (run row27034Orientation.signs 4 0x6320321021b0b260)) = box27034_2_gram424_run0 := by decide +kernel

private theorem box27034_2_gram424_run : box27034_2_gram423_left.bind (run row27034Orientation.signs 4 0x6320321021b0b260) = box27034_2_gram424_run0 :=
  box27034_2_gram424_run0_eq

private def box27034_2_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram424_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram424_left : Option (Grid 12) := box27034_2_gram424_leftRows.map Grid.ofRows
private theorem box27034_2_gram424_left_eq : splitChild? row27034Orientation.signs box27034_2_gram424_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram424_left := by decide +kernel

private def box27034_2_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram424_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram424_right : Option (Grid 12) := box27034_2_gram424_rightRows.map Grid.ofRows
private theorem box27034_2_gram424_right_eq : splitChild? row27034Orientation.signs box27034_2_gram424_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram424_right := by decide +kernel

private def box27034_2_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram424_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_2_gram425_run0 : Option (Grid 12) := box27034_2_gram425_run0Rows.map Grid.ofRows
private theorem box27034_2_gram425_run0_eq : (box27034_2_gram424_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_2_gram425_run0 := by decide +kernel

private theorem box27034_2_gram425_run : box27034_2_gram424_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_2_gram425_run0 :=
  box27034_2_gram425_run0_eq

private def box27034_2_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram425_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram425_left : Option (Grid 12) := box27034_2_gram425_leftRows.map Grid.ofRows
private theorem box27034_2_gram425_left_eq : splitChild? row27034Orientation.signs box27034_2_gram425_run0 0 0 0 11 (133355270444450) false = box27034_2_gram425_left := by decide +kernel

private def box27034_2_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram425_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram425_right : Option (Grid 12) := box27034_2_gram425_rightRows.map Grid.ofRows
private theorem box27034_2_gram425_right_eq : splitChild? row27034Orientation.signs box27034_2_gram425_run0 0 0 0 11 (133355270444450) true = box27034_2_gram425_right := by decide +kernel

private def box27034_2_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram425_left.bind (run row27034Orientation.signs 18 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430))).map Grid.toRows)
private def box27034_2_gram426_run0 : Option (Grid 12) := box27034_2_gram426_run0Rows.map Grid.ofRows
private theorem box27034_2_gram426_run0_eq : (box27034_2_gram425_left.bind (run row27034Orientation.signs 18 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430)) = box27034_2_gram426_run0 := by decide +kernel

private theorem box27034_2_gram426_run : box27034_2_gram425_left.bind (run row27034Orientation.signs 18 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430) = box27034_2_gram426_run0 :=
  box27034_2_gram426_run0_eq

def box27034_2_gram426 : Tree 12 := .close 18 0x4032326163413241423161b021b03240b1406320b1204210321042b621b0b460b260b430
private theorem box27034_2_gram426_checked : box27034_2_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram425_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram426_run (by decide +kernel)

private def box27034_2_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram425_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b310))).map Grid.toRows)
private def box27034_2_gram427_run0 : Option (Grid 12) := box27034_2_gram427_run0Rows.map Grid.ofRows
private theorem box27034_2_gram427_run0_eq : (box27034_2_gram425_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b310)) = box27034_2_gram427_run0 := by decide +kernel

private theorem box27034_2_gram427_run : box27034_2_gram425_right.bind (run row27034Orientation.signs 18 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b310) = box27034_2_gram427_run0 :=
  box27034_2_gram427_run0_eq

def box27034_2_gram427 : Tree 12 := .close 18 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b310
private theorem box27034_2_gram427_checked : box27034_2_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram425_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram427_run (by decide +kernel)

def box27034_2_gram425 : Tree 12 := .split 1 0x6340 0 11 (133355270444450) box27034_2_gram426 box27034_2_gram427
private theorem box27034_2_gram425_checked : box27034_2_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram424_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram425_run box27034_2_gram425_left_eq box27034_2_gram425_right_eq box27034_2_gram426_checked box27034_2_gram427_checked

private def box27034_2_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram424_right.bind (run row27034Orientation.signs 9 0x643161b0b1606340b14063106143b4606340))).map Grid.toRows)
private def box27034_2_gram428_run0 : Option (Grid 12) := box27034_2_gram428_run0Rows.map Grid.ofRows
private theorem box27034_2_gram428_run0_eq : (box27034_2_gram424_right.bind (run row27034Orientation.signs 9 0x643161b0b1606340b14063106143b4606340)) = box27034_2_gram428_run0 := by decide +kernel

private theorem box27034_2_gram428_run : box27034_2_gram424_right.bind (run row27034Orientation.signs 9 0x643161b0b1606340b14063106143b4606340) = box27034_2_gram428_run0 :=
  box27034_2_gram428_run0_eq

def box27034_2_gram428 : Tree 12 := .close 9 0x643161b0b1606340b14063106143b4606340
private theorem box27034_2_gram428_checked : box27034_2_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram424_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram428_run (by decide +kernel)

def box27034_2_gram424 : Tree 12 := .split 4 0x6320321021b0b260 4 6 (-63039195157743) box27034_2_gram425 box27034_2_gram428
private theorem box27034_2_gram424_checked : box27034_2_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram423_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram424_run box27034_2_gram424_left_eq box27034_2_gram424_right_eq box27034_2_gram425_checked box27034_2_gram428_checked

private def box27034_2_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram423_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120))).map Grid.toRows)
private def box27034_2_gram429_run0 : Option (Grid 12) := box27034_2_gram429_run0Rows.map Grid.ofRows
private theorem box27034_2_gram429_run0_eq : (box27034_2_gram423_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120)) = box27034_2_gram429_run0 := by decide +kernel

private theorem box27034_2_gram429_run : box27034_2_gram423_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120) = box27034_2_gram429_run0 :=
  box27034_2_gram429_run0_eq

private def box27034_2_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram429_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram429_left : Option (Grid 12) := box27034_2_gram429_leftRows.map Grid.ofRows
private theorem box27034_2_gram429_left_eq : splitChild? row27034Orientation.signs box27034_2_gram429_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram429_left := by decide +kernel

private def box27034_2_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram429_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram429_right : Option (Grid 12) := box27034_2_gram429_rightRows.map Grid.ofRows
private theorem box27034_2_gram429_right_eq : splitChild? row27034Orientation.signs box27034_2_gram429_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram429_right := by decide +kernel

private def box27034_2_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram429_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_2_gram430_run0 : Option (Grid 12) := box27034_2_gram430_run0Rows.map Grid.ofRows
private theorem box27034_2_gram430_run0_eq : (box27034_2_gram429_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_2_gram430_run0 := by decide +kernel

private theorem box27034_2_gram430_run : box27034_2_gram429_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_2_gram430_run0 :=
  box27034_2_gram430_run0_eq

private def box27034_2_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram430_run0 0 0 0 11 (133355270444450) false).map Grid.toRows)
private def box27034_2_gram430_left : Option (Grid 12) := box27034_2_gram430_leftRows.map Grid.ofRows
private theorem box27034_2_gram430_left_eq : splitChild? row27034Orientation.signs box27034_2_gram430_run0 0 0 0 11 (133355270444450) false = box27034_2_gram430_left := by decide +kernel

private def box27034_2_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram430_run0 0 0 0 11 (133355270444450) true).map Grid.toRows)
private def box27034_2_gram430_right : Option (Grid 12) := box27034_2_gram430_rightRows.map Grid.ofRows
private theorem box27034_2_gram430_right_eq : splitChild? row27034Orientation.signs box27034_2_gram430_run0 0 0 0 11 (133355270444450) true = box27034_2_gram430_right := by decide +kernel

private def box27034_2_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram430_left.bind (run row27034Orientation.signs 5 0x4231321061b021b0b130))).map Grid.toRows)
private def box27034_2_gram431_run0 : Option (Grid 12) := box27034_2_gram431_run0Rows.map Grid.ofRows
private theorem box27034_2_gram431_run0_eq : (box27034_2_gram430_left.bind (run row27034Orientation.signs 5 0x4231321061b021b0b130)) = box27034_2_gram431_run0 := by decide +kernel

private theorem box27034_2_gram431_run : box27034_2_gram430_left.bind (run row27034Orientation.signs 5 0x4231321061b021b0b130) = box27034_2_gram431_run0 :=
  box27034_2_gram431_run0_eq

private def box27034_2_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram431_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram431_left : Option (Grid 12) := box27034_2_gram431_leftRows.map Grid.ofRows
private theorem box27034_2_gram431_left_eq : splitChild? row27034Orientation.signs box27034_2_gram431_run0 0 0 0 6 (181253358242383) false = box27034_2_gram431_left := by decide +kernel

private def box27034_2_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram431_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram431_right : Option (Grid 12) := box27034_2_gram431_rightRows.map Grid.ofRows
private theorem box27034_2_gram431_right_eq : splitChild? row27034Orientation.signs box27034_2_gram431_run0 0 0 0 6 (181253358242383) true = box27034_2_gram431_right := by decide +kernel

private def box27034_2_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram431_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310))).map Grid.toRows)
private def box27034_2_gram432_run0 : Option (Grid 12) := box27034_2_gram432_run0Rows.map Grid.ofRows
private theorem box27034_2_gram432_run0_eq : (box27034_2_gram431_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310)) = box27034_2_gram432_run0 := by decide +kernel

private theorem box27034_2_gram432_run : box27034_2_gram431_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310) = box27034_2_gram432_run0 :=
  box27034_2_gram432_run0_eq

def box27034_2_gram432 : Tree 12 := .close 12 0x6420429692b3b963b32121b0b2604260b160634061406310
private theorem box27034_2_gram432_checked : box27034_2_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram431_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram432_run (by decide +kernel)

private def box27034_2_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram431_right.bind (run row27034Orientation.signs 16 0x6420429692b3b96342b0b4606340b410b31063109364b260b160634061406120))).map Grid.toRows)
private def box27034_2_gram433_run0 : Option (Grid 12) := box27034_2_gram433_run0Rows.map Grid.ofRows
private theorem box27034_2_gram433_run0_eq : (box27034_2_gram431_right.bind (run row27034Orientation.signs 16 0x6420429692b3b96342b0b4606340b410b31063109364b260b160634061406120)) = box27034_2_gram433_run0 := by decide +kernel

private theorem box27034_2_gram433_run : box27034_2_gram431_right.bind (run row27034Orientation.signs 16 0x6420429692b3b96342b0b4606340b410b31063109364b260b160634061406120) = box27034_2_gram433_run0 :=
  box27034_2_gram433_run0_eq

def box27034_2_gram433 : Tree 12 := .close 16 0x6420429692b3b96342b0b4606340b410b31063109364b260b160634061406120
private theorem box27034_2_gram433_checked : box27034_2_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram431_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram433_run (by decide +kernel)

def box27034_2_gram431 : Tree 12 := .split 5 0x4231321061b021b0b130 0 6 (181253358242383) box27034_2_gram432 box27034_2_gram433
private theorem box27034_2_gram431_checked : box27034_2_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram430_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram431_run box27034_2_gram431_left_eq box27034_2_gram431_right_eq box27034_2_gram432_checked box27034_2_gram433_checked

private def box27034_2_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram430_right.bind (run row27034Orientation.signs 4 0xb310b430b130b120))).map Grid.toRows)
private def box27034_2_gram434_run0 : Option (Grid 12) := box27034_2_gram434_run0Rows.map Grid.ofRows
private theorem box27034_2_gram434_run0_eq : (box27034_2_gram430_right.bind (run row27034Orientation.signs 4 0xb310b430b130b120)) = box27034_2_gram434_run0 := by decide +kernel

private theorem box27034_2_gram434_run : box27034_2_gram430_right.bind (run row27034Orientation.signs 4 0xb310b430b130b120) = box27034_2_gram434_run0 :=
  box27034_2_gram434_run0_eq

private def box27034_2_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram434_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27034_2_gram434_left : Option (Grid 12) := box27034_2_gram434_leftRows.map Grid.ofRows
private theorem box27034_2_gram434_left_eq : splitChild? row27034Orientation.signs box27034_2_gram434_run0 0 0 0 6 (181253358242383) false = box27034_2_gram434_left := by decide +kernel

private def box27034_2_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram434_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27034_2_gram434_right : Option (Grid 12) := box27034_2_gram434_rightRows.map Grid.ofRows
private theorem box27034_2_gram434_right_eq : splitChild? row27034Orientation.signs box27034_2_gram434_run0 0 0 0 6 (181253358242383) true = box27034_2_gram434_right := by decide +kernel

private def box27034_2_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram434_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_2_gram435_run0 : Option (Grid 12) := box27034_2_gram435_run0Rows.map Grid.ofRows
private theorem box27034_2_gram435_run0_eq : (box27034_2_gram434_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_2_gram435_run0 := by decide +kernel

private theorem box27034_2_gram435_run : box27034_2_gram434_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_2_gram435_run0 :=
  box27034_2_gram435_run0_eq

def box27034_2_gram435 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_2_gram435_checked : box27034_2_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram434_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram435_run (by decide +kernel)

private def box27034_2_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram434_right.bind (run row27034Orientation.signs 8 0xb640b430b410b064b431b16061406120))).map Grid.toRows)
private def box27034_2_gram436_run0 : Option (Grid 12) := box27034_2_gram436_run0Rows.map Grid.ofRows
private theorem box27034_2_gram436_run0_eq : (box27034_2_gram434_right.bind (run row27034Orientation.signs 8 0xb640b430b410b064b431b16061406120)) = box27034_2_gram436_run0 := by decide +kernel

private theorem box27034_2_gram436_run : box27034_2_gram434_right.bind (run row27034Orientation.signs 8 0xb640b430b410b064b431b16061406120) = box27034_2_gram436_run0 :=
  box27034_2_gram436_run0_eq

def box27034_2_gram436 : Tree 12 := .close 8 0xb640b430b410b064b431b16061406120
private theorem box27034_2_gram436_checked : box27034_2_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram434_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram436_run (by decide +kernel)

def box27034_2_gram434 : Tree 12 := .split 4 0xb310b430b130b120 0 6 (181253358242383) box27034_2_gram435 box27034_2_gram436
private theorem box27034_2_gram434_checked : box27034_2_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram430_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram434_run box27034_2_gram434_left_eq box27034_2_gram434_right_eq box27034_2_gram435_checked box27034_2_gram436_checked

def box27034_2_gram430 : Tree 12 := .split 2 0x93646340 0 11 (133355270444450) box27034_2_gram431 box27034_2_gram434
private theorem box27034_2_gram430_checked : box27034_2_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram429_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram430_run box27034_2_gram430_left_eq box27034_2_gram430_right_eq box27034_2_gram431_checked box27034_2_gram434_checked

private def box27034_2_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram429_right.bind (run row27034Orientation.signs 8 0x423121b042603240b140214042b6b460))).map Grid.toRows)
private def box27034_2_gram437_run0 : Option (Grid 12) := box27034_2_gram437_run0Rows.map Grid.ofRows
private theorem box27034_2_gram437_run0_eq : (box27034_2_gram429_right.bind (run row27034Orientation.signs 8 0x423121b042603240b140214042b6b460)) = box27034_2_gram437_run0 := by decide +kernel

private theorem box27034_2_gram437_run : box27034_2_gram429_right.bind (run row27034Orientation.signs 8 0x423121b042603240b140214042b6b460) = box27034_2_gram437_run0 :=
  box27034_2_gram437_run0_eq

def box27034_2_gram437 : Tree 12 := .close 8 0x423121b042603240b140214042b6b460
private theorem box27034_2_gram437_checked : box27034_2_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram429_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram437_run (by decide +kernel)

def box27034_2_gram429 : Tree 12 := .split 5 0x421021b0b120b2606120 4 6 (-63039195157743) box27034_2_gram430 box27034_2_gram437
private theorem box27034_2_gram429_checked : box27034_2_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram423_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram429_run box27034_2_gram429_left_eq box27034_2_gram429_right_eq box27034_2_gram430_checked box27034_2_gram437_checked

def box27034_2_gram423 : Tree 12 := .split 1 0xb430 0 6 (157610525625455) box27034_2_gram424 box27034_2_gram429
private theorem box27034_2_gram423_checked : box27034_2_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram422_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram423_run box27034_2_gram423_left_eq box27034_2_gram423_right_eq box27034_2_gram424_checked box27034_2_gram429_checked

private def box27034_2_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram422_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120))).map Grid.toRows)
private def box27034_2_gram438_run0 : Option (Grid 12) := box27034_2_gram438_run0Rows.map Grid.ofRows
private theorem box27034_2_gram438_run0_eq : (box27034_2_gram422_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120)) = box27034_2_gram438_run0 := by decide +kernel

private theorem box27034_2_gram438_run : box27034_2_gram422_right.bind (run row27034Orientation.signs 5 0xb210b143b310b430b120) = box27034_2_gram438_run0 :=
  box27034_2_gram438_run0_eq

private def box27034_2_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram438_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27034_2_gram438_left : Option (Grid 12) := box27034_2_gram438_leftRows.map Grid.ofRows
private theorem box27034_2_gram438_left_eq : splitChild? row27034Orientation.signs box27034_2_gram438_run0 0 0 0 6 (157610525625455) false = box27034_2_gram438_left := by decide +kernel

private def box27034_2_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram438_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27034_2_gram438_right : Option (Grid 12) := box27034_2_gram438_rightRows.map Grid.ofRows
private theorem box27034_2_gram438_right_eq : splitChild? row27034Orientation.signs box27034_2_gram438_run0 0 0 0 6 (157610525625455) true = box27034_2_gram438_right := by decide +kernel

private def box27034_2_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram438_left.bind (run row27034Orientation.signs 7 0x61b0b210b143b310b120b2606320))).map Grid.toRows)
private def box27034_2_gram439_run0 : Option (Grid 12) := box27034_2_gram439_run0Rows.map Grid.ofRows
private theorem box27034_2_gram439_run0_eq : (box27034_2_gram438_left.bind (run row27034Orientation.signs 7 0x61b0b210b143b310b120b2606320)) = box27034_2_gram439_run0 := by decide +kernel

private theorem box27034_2_gram439_run : box27034_2_gram438_left.bind (run row27034Orientation.signs 7 0x61b0b210b143b310b120b2606320) = box27034_2_gram439_run0 :=
  box27034_2_gram439_run0_eq

private def box27034_2_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram439_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram439_left : Option (Grid 12) := box27034_2_gram439_leftRows.map Grid.ofRows
private theorem box27034_2_gram439_left_eq : splitChild? row27034Orientation.signs box27034_2_gram439_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram439_left := by decide +kernel

private def box27034_2_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram439_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram439_right : Option (Grid 12) := box27034_2_gram439_rightRows.map Grid.ofRows
private theorem box27034_2_gram439_right_eq : splitChild? row27034Orientation.signs box27034_2_gram439_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram439_right := by decide +kernel

private def box27034_2_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram439_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6))).map Grid.toRows)
private def box27034_2_gram440_run0 : Option (Grid 12) := box27034_2_gram440_run0Rows.map Grid.ofRows
private theorem box27034_2_gram440_run0_eq : (box27034_2_gram439_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6)) = box27034_2_gram440_run0 := by decide +kernel

private theorem box27034_2_gram440_run : box27034_2_gram439_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6) = box27034_2_gram440_run0 :=
  box27034_2_gram440_run0_eq

def box27034_2_gram440 : Tree 12 := .close 5 0x423132402140426042b6
private theorem box27034_2_gram440_checked : box27034_2_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram439_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram440_run (by decide +kernel)

private def box27034_2_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram439_right.bind (run row27034Orientation.signs 13 0x43616341643161b0b1606340631063b4b463b1436143b4606340))).map Grid.toRows)
private def box27034_2_gram441_run0 : Option (Grid 12) := box27034_2_gram441_run0Rows.map Grid.ofRows
private theorem box27034_2_gram441_run0_eq : (box27034_2_gram439_right.bind (run row27034Orientation.signs 13 0x43616341643161b0b1606340631063b4b463b1436143b4606340)) = box27034_2_gram441_run0 := by decide +kernel

private theorem box27034_2_gram441_run : box27034_2_gram439_right.bind (run row27034Orientation.signs 13 0x43616341643161b0b1606340631063b4b463b1436143b4606340) = box27034_2_gram441_run0 :=
  box27034_2_gram441_run0_eq

def box27034_2_gram441 : Tree 12 := .close 13 0x43616341643161b0b1606340631063b4b463b1436143b4606340
private theorem box27034_2_gram441_checked : box27034_2_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram441_run (by decide +kernel)

def box27034_2_gram439 : Tree 12 := .split 7 0x61b0b210b143b310b120b2606320 4 6 (-63039195157743) box27034_2_gram440 box27034_2_gram441
private theorem box27034_2_gram439_checked : box27034_2_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram438_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram439_run box27034_2_gram439_left_eq box27034_2_gram439_right_eq box27034_2_gram440_checked box27034_2_gram441_checked

private def box27034_2_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram438_right.bind (run row27034Orientation.signs 30 0x6042423121b0324021404230b120b210321042b621b021406420b21042b6b1436420b410b310b210421042b6b143b43121b0b120b310b260b1606120))).map Grid.toRows)
private def box27034_2_gram442_run0 : Option (Grid 12) := box27034_2_gram442_run0Rows.map Grid.ofRows
private theorem box27034_2_gram442_run0_eq : (box27034_2_gram438_right.bind (run row27034Orientation.signs 30 0x6042423121b0324021404230b120b210321042b621b021406420b21042b6b1436420b410b310b210421042b6b143b43121b0b120b310b260b1606120)) = box27034_2_gram442_run0 := by decide +kernel

private theorem box27034_2_gram442_run : box27034_2_gram438_right.bind (run row27034Orientation.signs 30 0x6042423121b0324021404230b120b210321042b621b021406420b21042b6b1436420b410b310b210421042b6b143b43121b0b120b310b260b1606120) = box27034_2_gram442_run0 :=
  box27034_2_gram442_run0_eq

def box27034_2_gram442 : Tree 12 := .close 30 0x6042423121b0324021404230b120b210321042b621b021406420b21042b6b1436420b410b310b210421042b6b143b43121b0b120b310b260b1606120
private theorem box27034_2_gram442_checked : box27034_2_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram442_run (by decide +kernel)

def box27034_2_gram438 : Tree 12 := .split 5 0xb210b143b310b430b120 0 6 (157610525625455) box27034_2_gram439 box27034_2_gram442
private theorem box27034_2_gram438_checked : box27034_2_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram422_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram438_run box27034_2_gram438_left_eq box27034_2_gram438_right_eq box27034_2_gram439_checked box27034_2_gram442_checked

def box27034_2_gram422 : Tree 12 := .split 0 0x0 0 11 (157202243916071) box27034_2_gram423 box27034_2_gram438
private theorem box27034_2_gram422_checked : box27034_2_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram382_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram422_run box27034_2_gram422_left_eq box27034_2_gram422_right_eq box27034_2_gram423_checked box27034_2_gram438_checked

def box27034_2_gram382 : Tree 12 := .split 1 0x6120 4 6 (-110324860391599) box27034_2_gram383 box27034_2_gram422
theorem box27034_2_gram382_checked : box27034_2_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram310_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram382_run box27034_2_gram382_left_eq box27034_2_gram382_right_eq box27034_2_gram383_checked box27034_2_gram422_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
