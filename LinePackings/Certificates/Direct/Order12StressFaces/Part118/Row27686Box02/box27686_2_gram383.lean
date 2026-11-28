module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram383_run : box27686_2_gram382_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram382_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram382_left

private def box27686_2_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram382_left 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram383_left : Option (Grid 12) := box27686_2_gram383_leftRows.map Grid.ofRows
private theorem box27686_2_gram383_left_eq : splitChild? row27686Orientation.signs box27686_2_gram382_left 0 0 1 10 (62096059921958) false = box27686_2_gram383_left := by decide +kernel

private def box27686_2_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram382_left 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram383_right : Option (Grid 12) := box27686_2_gram383_rightRows.map Grid.ofRows
private theorem box27686_2_gram383_right_eq : splitChild? row27686Orientation.signs box27686_2_gram382_left 0 0 1 10 (62096059921958) true = box27686_2_gram383_right := by decide +kernel

private theorem box27686_2_gram384_run : box27686_2_gram383_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram383_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram383_left

private def box27686_2_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram383_left 0 0 3 7 (83039566869948) false).map Grid.toRows)
private def box27686_2_gram384_left : Option (Grid 12) := box27686_2_gram384_leftRows.map Grid.ofRows
private theorem box27686_2_gram384_left_eq : splitChild? row27686Orientation.signs box27686_2_gram383_left 0 0 3 7 (83039566869948) false = box27686_2_gram384_left := by decide +kernel

private def box27686_2_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram383_left 0 0 3 7 (83039566869948) true).map Grid.toRows)
private def box27686_2_gram384_right : Option (Grid 12) := box27686_2_gram384_rightRows.map Grid.ofRows
private theorem box27686_2_gram384_right_eq : splitChild? row27686Orientation.signs box27686_2_gram383_left 0 0 3 7 (83039566869948) true = box27686_2_gram384_right := by decide +kernel

private theorem box27686_2_gram385_run : box27686_2_gram384_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram384_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram384_left

private def box27686_2_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram384_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram385_left : Option (Grid 12) := box27686_2_gram385_leftRows.map Grid.ofRows
private theorem box27686_2_gram385_left_eq : splitChild? row27686Orientation.signs box27686_2_gram384_left 0 0 1 7 (-85803722768117) false = box27686_2_gram385_left := by decide +kernel

private def box27686_2_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram384_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram385_right : Option (Grid 12) := box27686_2_gram385_rightRows.map Grid.ofRows
private theorem box27686_2_gram385_right_eq : splitChild? row27686Orientation.signs box27686_2_gram384_left 0 0 1 7 (-85803722768117) true = box27686_2_gram385_right := by decide +kernel

private def box27686_2_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram385_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_2_gram386_run0 : Option (Grid 12) := box27686_2_gram386_run0Rows.map Grid.ofRows
private theorem box27686_2_gram386_run0_eq : (box27686_2_gram385_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_2_gram386_run0 := by decide +kernel

private theorem box27686_2_gram386_run : box27686_2_gram385_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_2_gram386_run0 :=
  box27686_2_gram386_run0_eq

private def box27686_2_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram386_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram386_left : Option (Grid 12) := box27686_2_gram386_leftRows.map Grid.ofRows
private theorem box27686_2_gram386_left_eq : splitChild? row27686Orientation.signs box27686_2_gram386_run0 0 0 1 10 (38388397075799) false = box27686_2_gram386_left := by decide +kernel

private def box27686_2_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram386_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram386_right : Option (Grid 12) := box27686_2_gram386_rightRows.map Grid.ofRows
private theorem box27686_2_gram386_right_eq : splitChild? row27686Orientation.signs box27686_2_gram386_run0 0 0 1 10 (38388397075799) true = box27686_2_gram386_right := by decide +kernel

private def box27686_2_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram386_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram387_run0 : Option (Grid 12) := box27686_2_gram387_run0Rows.map Grid.ofRows
private theorem box27686_2_gram387_run0_eq : (box27686_2_gram386_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_2_gram387_run0 := by decide +kernel

private theorem box27686_2_gram387_run : box27686_2_gram386_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_2_gram387_run0 :=
  box27686_2_gram387_run0_eq

def box27686_2_gram387 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_2_gram387_checked : box27686_2_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram387_run (by decide +kernel)

private def box27686_2_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram386_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram388_run0 : Option (Grid 12) := box27686_2_gram388_run0Rows.map Grid.ofRows
private theorem box27686_2_gram388_run0_eq : (box27686_2_gram386_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_2_gram388_run0 := by decide +kernel

private theorem box27686_2_gram388_run : box27686_2_gram386_right.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_2_gram388_run0 :=
  box27686_2_gram388_run0_eq

def box27686_2_gram388 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_2_gram388_checked : box27686_2_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram388_run (by decide +kernel)

def box27686_2_gram386 : Tree 12 := .split 1 0x7031 1 10 (38388397075799) box27686_2_gram387 box27686_2_gram388
private theorem box27686_2_gram386_checked : box27686_2_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram385_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram386_run box27686_2_gram386_left_eq box27686_2_gram386_right_eq box27686_2_gram387_checked box27686_2_gram388_checked

private def box27686_2_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram385_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_2_gram389_run0 : Option (Grid 12) := box27686_2_gram389_run0Rows.map Grid.ofRows
private theorem box27686_2_gram389_run0_eq : (box27686_2_gram385_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_2_gram389_run0 := by decide +kernel

private theorem box27686_2_gram389_run : box27686_2_gram385_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_2_gram389_run0 :=
  box27686_2_gram389_run0_eq

def box27686_2_gram389 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_2_gram389_checked : box27686_2_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram385_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram389_run (by decide +kernel)

def box27686_2_gram385 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram386 box27686_2_gram389
private theorem box27686_2_gram385_checked : box27686_2_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram384_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram385_run box27686_2_gram385_left_eq box27686_2_gram385_right_eq box27686_2_gram386_checked box27686_2_gram389_checked

private def box27686_2_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram384_right.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_2_gram390_run0 : Option (Grid 12) := box27686_2_gram390_run0Rows.map Grid.ofRows
private theorem box27686_2_gram390_run0_eq : (box27686_2_gram384_right.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_2_gram390_run0 := by decide +kernel

private theorem box27686_2_gram390_run : box27686_2_gram384_right.bind (run row27686Orientation.signs 2 0x32102130) = box27686_2_gram390_run0 :=
  box27686_2_gram390_run0_eq

private def box27686_2_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram390_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram390_left : Option (Grid 12) := box27686_2_gram390_leftRows.map Grid.ofRows
private theorem box27686_2_gram390_left_eq : splitChild? row27686Orientation.signs box27686_2_gram390_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram390_left := by decide +kernel

private def box27686_2_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram390_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram390_right : Option (Grid 12) := box27686_2_gram390_rightRows.map Grid.ofRows
private theorem box27686_2_gram390_right_eq : splitChild? row27686Orientation.signs box27686_2_gram390_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram390_right := by decide +kernel

private def box27686_2_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram390_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731))).map Grid.toRows)
private def box27686_2_gram391_run0 : Option (Grid 12) := box27686_2_gram391_run0Rows.map Grid.ofRows
private theorem box27686_2_gram391_run0_eq : (box27686_2_gram390_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731)) = box27686_2_gram391_run0 := by decide +kernel

private theorem box27686_2_gram391_run : box27686_2_gram390_left.bind (run row27686Orientation.signs 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731) = box27686_2_gram391_run0 :=
  box27686_2_gram391_run0_eq

def box27686_2_gram391 : Tree 12 := .close 16 0x873287a182a1a281a2718271327187312130321071a881a78273217332718731
private theorem box27686_2_gram391_checked : box27686_2_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram390_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram391_run (by decide +kernel)

private def box27686_2_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram390_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_2_gram392_run0 : Option (Grid 12) := box27686_2_gram392_run0Rows.map Grid.ofRows
private theorem box27686_2_gram392_run0_eq : (box27686_2_gram390_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_2_gram392_run0 := by decide +kernel

private theorem box27686_2_gram392_run : box27686_2_gram390_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_2_gram392_run0 :=
  box27686_2_gram392_run0_eq

def box27686_2_gram392 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_2_gram392_checked : box27686_2_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram392_run (by decide +kernel)

def box27686_2_gram390 : Tree 12 := .split 2 0x32102130 1 7 (-85803722768117) box27686_2_gram391 box27686_2_gram392
private theorem box27686_2_gram390_checked : box27686_2_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram384_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram390_run box27686_2_gram390_left_eq box27686_2_gram390_right_eq box27686_2_gram391_checked box27686_2_gram392_checked

def box27686_2_gram384 : Tree 12 := .split 0 0x0 3 7 (83039566869948) box27686_2_gram385 box27686_2_gram390
private theorem box27686_2_gram384_checked : box27686_2_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram384_run box27686_2_gram384_left_eq box27686_2_gram384_right_eq box27686_2_gram385_checked box27686_2_gram390_checked

private def box27686_2_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram383_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_2_gram393_run0 : Option (Grid 12) := box27686_2_gram393_run0Rows.map Grid.ofRows
private theorem box27686_2_gram393_run0_eq : (box27686_2_gram383_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_2_gram393_run0 := by decide +kernel

private theorem box27686_2_gram393_run : box27686_2_gram383_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_2_gram393_run0 :=
  box27686_2_gram393_run0_eq

private def box27686_2_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram393_run0 0 0 3 7 (83039566869948) false).map Grid.toRows)
private def box27686_2_gram393_left : Option (Grid 12) := box27686_2_gram393_leftRows.map Grid.ofRows
private theorem box27686_2_gram393_left_eq : splitChild? row27686Orientation.signs box27686_2_gram393_run0 0 0 3 7 (83039566869948) false = box27686_2_gram393_left := by decide +kernel

private def box27686_2_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram393_run0 0 0 3 7 (83039566869948) true).map Grid.toRows)
private def box27686_2_gram393_right : Option (Grid 12) := box27686_2_gram393_rightRows.map Grid.ofRows
private theorem box27686_2_gram393_right_eq : splitChild? row27686Orientation.signs box27686_2_gram393_run0 0 0 3 7 (83039566869948) true = box27686_2_gram393_right := by decide +kernel

private theorem box27686_2_gram394_run : box27686_2_gram393_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram393_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram393_left

private def box27686_2_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram393_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram394_left : Option (Grid 12) := box27686_2_gram394_leftRows.map Grid.ofRows
private theorem box27686_2_gram394_left_eq : splitChild? row27686Orientation.signs box27686_2_gram393_left 0 0 1 7 (-85803722768117) false = box27686_2_gram394_left := by decide +kernel

private def box27686_2_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram393_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram394_right : Option (Grid 12) := box27686_2_gram394_rightRows.map Grid.ofRows
private theorem box27686_2_gram394_right_eq : splitChild? row27686Orientation.signs box27686_2_gram393_left 0 0 1 7 (-85803722768117) true = box27686_2_gram394_right := by decide +kernel

private def box27686_2_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram394_left.bind (run row27686Orientation.signs 9 0x97404031437143515471a94175a197317031))).map Grid.toRows)
private def box27686_2_gram395_run0 : Option (Grid 12) := box27686_2_gram395_run0Rows.map Grid.ofRows
private theorem box27686_2_gram395_run0_eq : (box27686_2_gram394_left.bind (run row27686Orientation.signs 9 0x97404031437143515471a94175a197317031)) = box27686_2_gram395_run0 := by decide +kernel

private theorem box27686_2_gram395_run : box27686_2_gram394_left.bind (run row27686Orientation.signs 9 0x97404031437143515471a94175a197317031) = box27686_2_gram395_run0 :=
  box27686_2_gram395_run0_eq

private def box27686_2_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram395_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram395_left : Option (Grid 12) := box27686_2_gram395_leftRows.map Grid.ofRows
private theorem box27686_2_gram395_left_eq : splitChild? row27686Orientation.signs box27686_2_gram395_run0 0 0 1 10 (85803722768117) false = box27686_2_gram395_left := by decide +kernel

private def box27686_2_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram395_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram395_right : Option (Grid 12) := box27686_2_gram395_rightRows.map Grid.ofRows
private theorem box27686_2_gram395_right_eq : splitChild? row27686Orientation.signs box27686_2_gram395_run0 0 0 1 10 (85803722768117) true = box27686_2_gram395_right := by decide +kernel

private def box27686_2_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram395_left.bind (run row27686Orientation.signs 15 0xa490a980a94098309087807387a187a3a983a073a051a341507375a1a471))).map Grid.toRows)
private def box27686_2_gram396_run0 : Option (Grid 12) := box27686_2_gram396_run0Rows.map Grid.ofRows
private theorem box27686_2_gram396_run0_eq : (box27686_2_gram395_left.bind (run row27686Orientation.signs 15 0xa490a980a94098309087807387a187a3a983a073a051a341507375a1a471)) = box27686_2_gram396_run0 := by decide +kernel

private theorem box27686_2_gram396_run : box27686_2_gram395_left.bind (run row27686Orientation.signs 15 0xa490a980a94098309087807387a187a3a983a073a051a341507375a1a471) = box27686_2_gram396_run0 :=
  box27686_2_gram396_run0_eq

def box27686_2_gram396 : Tree 12 := .close 15 0xa490a980a94098309087807387a187a3a983a073a051a341507375a1a471
private theorem box27686_2_gram396_checked : box27686_2_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram395_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram396_run (by decide +kernel)

private def box27686_2_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram395_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_2_gram397_run0 : Option (Grid 12) := box27686_2_gram397_run0Rows.map Grid.ofRows
private theorem box27686_2_gram397_run0_eq : (box27686_2_gram395_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_2_gram397_run0 := by decide +kernel

private theorem box27686_2_gram397_run : box27686_2_gram395_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_2_gram397_run0 :=
  box27686_2_gram397_run0_eq

private def box27686_2_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram397_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram397_left : Option (Grid 12) := box27686_2_gram397_leftRows.map Grid.ofRows
private theorem box27686_2_gram397_left_eq : splitChild? row27686Orientation.signs box27686_2_gram397_run0 0 0 3 7 (70909319857051) false = box27686_2_gram397_left := by decide +kernel

private def box27686_2_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram397_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram397_right : Option (Grid 12) := box27686_2_gram397_rightRows.map Grid.ofRows
private theorem box27686_2_gram397_right_eq : splitChild? row27686Orientation.signs box27686_2_gram397_run0 0 0 3 7 (70909319857051) true = box27686_2_gram397_right := by decide +kernel

private def box27686_2_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram397_left.bind (run row27686Orientation.signs 18 0x40a8a0988493a9838473a073807387a19871a341a940974087a39173a073a37143717031))).map Grid.toRows)
private def box27686_2_gram398_run0 : Option (Grid 12) := box27686_2_gram398_run0Rows.map Grid.ofRows
private theorem box27686_2_gram398_run0_eq : (box27686_2_gram397_left.bind (run row27686Orientation.signs 18 0x40a8a0988493a9838473a073807387a19871a341a940974087a39173a073a37143717031)) = box27686_2_gram398_run0 := by decide +kernel

private theorem box27686_2_gram398_run : box27686_2_gram397_left.bind (run row27686Orientation.signs 18 0x40a8a0988493a9838473a073807387a19871a341a940974087a39173a073a37143717031) = box27686_2_gram398_run0 :=
  box27686_2_gram398_run0_eq

def box27686_2_gram398 : Tree 12 := .close 18 0x40a8a0988493a9838473a073807387a19871a341a940974087a39173a073a37143717031
private theorem box27686_2_gram398_checked : box27686_2_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram397_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram398_run (by decide +kernel)

private def box27686_2_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram397_right.bind (run row27686Orientation.signs 17 0x9074978387a198a087a0a940984084a787a38493a983a0738073a371437187317031))).map Grid.toRows)
private def box27686_2_gram399_run0 : Option (Grid 12) := box27686_2_gram399_run0Rows.map Grid.ofRows
private theorem box27686_2_gram399_run0_eq : (box27686_2_gram397_right.bind (run row27686Orientation.signs 17 0x9074978387a198a087a0a940984084a787a38493a983a0738073a371437187317031)) = box27686_2_gram399_run0 := by decide +kernel

private theorem box27686_2_gram399_run : box27686_2_gram397_right.bind (run row27686Orientation.signs 17 0x9074978387a198a087a0a940984084a787a38493a983a0738073a371437187317031) = box27686_2_gram399_run0 :=
  box27686_2_gram399_run0_eq

def box27686_2_gram399 : Tree 12 := .close 17 0x9074978387a198a087a0a940984084a787a38493a983a0738073a371437187317031
private theorem box27686_2_gram399_checked : box27686_2_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram397_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram399_run (by decide +kernel)

def box27686_2_gram397 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (70909319857051) box27686_2_gram398 box27686_2_gram399
private theorem box27686_2_gram397_checked : box27686_2_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram395_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram397_run box27686_2_gram397_left_eq box27686_2_gram397_right_eq box27686_2_gram398_checked box27686_2_gram399_checked

def box27686_2_gram395 : Tree 12 := .split 9 0x97404031437143515471a94175a197317031 1 10 (85803722768117) box27686_2_gram396 box27686_2_gram397
private theorem box27686_2_gram395_checked : box27686_2_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram395_run box27686_2_gram395_left_eq box27686_2_gram395_right_eq box27686_2_gram396_checked box27686_2_gram397_checked

private def box27686_2_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram394_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_2_gram400_run0 : Option (Grid 12) := box27686_2_gram400_run0Rows.map Grid.ofRows
private theorem box27686_2_gram400_run0_eq : (box27686_2_gram394_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_2_gram400_run0 := by decide +kernel

private theorem box27686_2_gram400_run : box27686_2_gram394_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_2_gram400_run0 :=
  box27686_2_gram400_run0_eq

private def box27686_2_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram400_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram400_left : Option (Grid 12) := box27686_2_gram400_leftRows.map Grid.ofRows
private theorem box27686_2_gram400_left_eq : splitChild? row27686Orientation.signs box27686_2_gram400_run0 0 0 1 10 (85803722768117) false = box27686_2_gram400_left := by decide +kernel

private def box27686_2_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram400_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram400_right : Option (Grid 12) := box27686_2_gram400_rightRows.map Grid.ofRows
private theorem box27686_2_gram400_right_eq : splitChild? row27686Orientation.signs box27686_2_gram400_run0 0 0 1 10 (85803722768117) true = box27686_2_gram400_right := by decide +kernel

private def box27686_2_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram400_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram401_run0 : Option (Grid 12) := box27686_2_gram401_run0Rows.map Grid.ofRows
private theorem box27686_2_gram401_run0_eq : (box27686_2_gram400_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_2_gram401_run0 := by decide +kernel

private theorem box27686_2_gram401_run : box27686_2_gram400_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_2_gram401_run0 :=
  box27686_2_gram401_run0_eq

def box27686_2_gram401 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_2_gram401_checked : box27686_2_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram400_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram401_run (by decide +kernel)

private def box27686_2_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram400_right.bind (run row27686Orientation.signs 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471))).map Grid.toRows)
private def box27686_2_gram402_run0 : Option (Grid 12) := box27686_2_gram402_run0Rows.map Grid.ofRows
private theorem box27686_2_gram402_run0_eq : (box27686_2_gram400_right.bind (run row27686Orientation.signs 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471)) = box27686_2_gram402_run0 := by decide +kernel

private theorem box27686_2_gram402_run : box27686_2_gram400_right.bind (run row27686Orientation.signs 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471) = box27686_2_gram402_run0 :=
  box27686_2_gram402_run0_eq

def box27686_2_gram402 : Tree 12 := .close 17 0x817487418490984084a58573807387a187a3a341403184934371435175a154a1a471
private theorem box27686_2_gram402_checked : box27686_2_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram400_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram402_run (by decide +kernel)

def box27686_2_gram400 : Tree 12 := .split 2 0x84717031 1 10 (85803722768117) box27686_2_gram401 box27686_2_gram402
private theorem box27686_2_gram400_checked : box27686_2_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram400_run box27686_2_gram400_left_eq box27686_2_gram400_right_eq box27686_2_gram401_checked box27686_2_gram402_checked

def box27686_2_gram394 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram395 box27686_2_gram400
private theorem box27686_2_gram394_checked : box27686_2_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram393_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram394_run box27686_2_gram394_left_eq box27686_2_gram394_right_eq box27686_2_gram395_checked box27686_2_gram400_checked

private def box27686_2_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram393_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_2_gram403_run0 : Option (Grid 12) := box27686_2_gram403_run0Rows.map Grid.ofRows
private theorem box27686_2_gram403_run0_eq : (box27686_2_gram393_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_2_gram403_run0 := by decide +kernel

private theorem box27686_2_gram403_run : box27686_2_gram393_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_2_gram403_run0 :=
  box27686_2_gram403_run0_eq

private def box27686_2_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram403_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram403_left : Option (Grid 12) := box27686_2_gram403_leftRows.map Grid.ofRows
private theorem box27686_2_gram403_left_eq : splitChild? row27686Orientation.signs box27686_2_gram403_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram403_left := by decide +kernel

private def box27686_2_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram403_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram403_right : Option (Grid 12) := box27686_2_gram403_rightRows.map Grid.ofRows
private theorem box27686_2_gram403_right_eq : splitChild? row27686Orientation.signs box27686_2_gram403_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram403_right := by decide +kernel

private def box27686_2_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram403_left.bind (run row27686Orientation.signs 32 0x874184a0a490849084a7a983827398a0a490a9409840a983a0734031a321984021303210a27143512130321084935471a05198302130321084a7a27321738073507375a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_2_gram404_run0 : Option (Grid 12) := box27686_2_gram404_run0Rows.map Grid.ofRows
private theorem box27686_2_gram404_run0_eq : (box27686_2_gram403_left.bind (run row27686Orientation.signs 32 0x874184a0a490849084a7a983827398a0a490a9409840a983a0734031a321984021303210a27143512130321084935471a05198302130321084a7a27321738073507375a1a471a3714371327187317031)) = box27686_2_gram404_run0 := by decide +kernel

private def box27686_2_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram404_run0.bind (run row27686Orientation.signs 8 0x874184a0a490849084a7a983827398a0))).map Grid.toRows)
private def box27686_2_gram404_run32 : Option (Grid 12) := box27686_2_gram404_run32Rows.map Grid.ofRows
private theorem box27686_2_gram404_run32_eq : (box27686_2_gram404_run0.bind (run row27686Orientation.signs 8 0x874184a0a490849084a7a983827398a0)) = box27686_2_gram404_run32 := by decide +kernel

private theorem box27686_2_gram404_run : box27686_2_gram403_left.bind (run row27686Orientation.signs 40 0x874184a0a490849084a7a983827398a0a490a9409840a983a0734031a321984021303210a27143512130321084935471a05198302130321084a7a27321738073507375a1a471a3714371327187317031) = box27686_2_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x874184a0a490849084a7a983827398a0a490a9409840a983a0734031a321984021303210a27143512130321084935471a05198302130321084a7a27321738073507375a1a471a3714371327187317031 box27686_2_gram404_run0_eq (box27686_2_gram404_run32_eq)

private def box27686_2_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram404_run32 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram404_left : Option (Grid 12) := box27686_2_gram404_leftRows.map Grid.ofRows
private theorem box27686_2_gram404_left_eq : splitChild? row27686Orientation.signs box27686_2_gram404_run32 0 0 1 10 (85803722768117) false = box27686_2_gram404_left := by decide +kernel

private def box27686_2_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram404_run32 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram404_right : Option (Grid 12) := box27686_2_gram404_rightRows.map Grid.ofRows
private theorem box27686_2_gram404_right_eq : splitChild? row27686Orientation.signs box27686_2_gram404_run32 0 0 1 10 (85803722768117) true = box27686_2_gram404_right := by decide +kernel

private def box27686_2_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram404_left.bind (run row27686Orientation.signs 3 0x873287a182a1))).map Grid.toRows)
private def box27686_2_gram405_run0 : Option (Grid 12) := box27686_2_gram405_run0Rows.map Grid.ofRows
private theorem box27686_2_gram405_run0_eq : (box27686_2_gram404_left.bind (run row27686Orientation.signs 3 0x873287a182a1)) = box27686_2_gram405_run0 := by decide +kernel

private theorem box27686_2_gram405_run : box27686_2_gram404_left.bind (run row27686Orientation.signs 3 0x873287a182a1) = box27686_2_gram405_run0 :=
  box27686_2_gram405_run0_eq

def box27686_2_gram405 : Tree 12 := .close 3 0x873287a182a1
private theorem box27686_2_gram405_checked : box27686_2_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram404_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram405_run (by decide +kernel)

private def box27686_2_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram404_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a341))).map Grid.toRows)
private def box27686_2_gram406_run0 : Option (Grid 12) := box27686_2_gram406_run0Rows.map Grid.ofRows
private theorem box27686_2_gram406_run0_eq : (box27686_2_gram404_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a341)) = box27686_2_gram406_run0 := by decide +kernel

private theorem box27686_2_gram406_run : box27686_2_gram404_right.bind (run row27686Orientation.signs 9 0x40a8a073807387a282a1a471a271a051a341) = box27686_2_gram406_run0 :=
  box27686_2_gram406_run0_eq

def box27686_2_gram406 : Tree 12 := .close 9 0x40a8a073807387a282a1a471a271a051a341
private theorem box27686_2_gram406_checked : box27686_2_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram404_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram406_run (by decide +kernel)

def box27686_2_gram404 : Tree 12 := .split 40 0x874184a0a490849084a7a983827398a0a490a9409840a983a0734031a321984021303210a27143512130321084935471a05198302130321084a7a27321738073507375a1a471a3714371327187317031 1 10 (85803722768117) box27686_2_gram405 box27686_2_gram406
private theorem box27686_2_gram404_checked : box27686_2_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram403_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram404_run box27686_2_gram404_left_eq box27686_2_gram404_right_eq box27686_2_gram405_checked box27686_2_gram406_checked

private def box27686_2_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram403_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_2_gram407_run0 : Option (Grid 12) := box27686_2_gram407_run0Rows.map Grid.ofRows
private theorem box27686_2_gram407_run0_eq : (box27686_2_gram403_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_2_gram407_run0 := by decide +kernel

private theorem box27686_2_gram407_run : box27686_2_gram403_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_2_gram407_run0 :=
  box27686_2_gram407_run0_eq

private def box27686_2_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram407_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram407_left : Option (Grid 12) := box27686_2_gram407_leftRows.map Grid.ofRows
private theorem box27686_2_gram407_left_eq : splitChild? row27686Orientation.signs box27686_2_gram407_run0 0 0 1 10 (85803722768117) false = box27686_2_gram407_left := by decide +kernel

private def box27686_2_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram407_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram407_right : Option (Grid 12) := box27686_2_gram407_rightRows.map Grid.ofRows
private theorem box27686_2_gram407_right_eq : splitChild? row27686Orientation.signs box27686_2_gram407_run0 0 0 1 10 (85803722768117) true = box27686_2_gram407_right := by decide +kernel

private def box27686_2_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram407_left.bind (run row27686Orientation.signs 7 0x87418490984084a78493807387a1))).map Grid.toRows)
private def box27686_2_gram408_run0 : Option (Grid 12) := box27686_2_gram408_run0Rows.map Grid.ofRows
private theorem box27686_2_gram408_run0_eq : (box27686_2_gram407_left.bind (run row27686Orientation.signs 7 0x87418490984084a78493807387a1)) = box27686_2_gram408_run0 := by decide +kernel

private theorem box27686_2_gram408_run : box27686_2_gram407_left.bind (run row27686Orientation.signs 7 0x87418490984084a78493807387a1) = box27686_2_gram408_run0 :=
  box27686_2_gram408_run0_eq

def box27686_2_gram408 : Tree 12 := .close 7 0x87418490984084a78493807387a1
private theorem box27686_2_gram408_checked : box27686_2_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram408_run (by decide +kernel)

private def box27686_2_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram407_right.bind (run row27686Orientation.signs 12 0x98408493a05140319840849343515073547184a775a1a471))).map Grid.toRows)
private def box27686_2_gram409_run0 : Option (Grid 12) := box27686_2_gram409_run0Rows.map Grid.ofRows
private theorem box27686_2_gram409_run0_eq : (box27686_2_gram407_right.bind (run row27686Orientation.signs 12 0x98408493a05140319840849343515073547184a775a1a471)) = box27686_2_gram409_run0 := by decide +kernel

private theorem box27686_2_gram409_run : box27686_2_gram407_right.bind (run row27686Orientation.signs 12 0x98408493a05140319840849343515073547184a775a1a471) = box27686_2_gram409_run0 :=
  box27686_2_gram409_run0_eq

private def box27686_2_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram409_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram409_left : Option (Grid 12) := box27686_2_gram409_leftRows.map Grid.ofRows
private theorem box27686_2_gram409_left_eq : splitChild? row27686Orientation.signs box27686_2_gram409_run0 0 0 3 7 (95169813882844) false = box27686_2_gram409_left := by decide +kernel

private def box27686_2_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram409_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram409_right : Option (Grid 12) := box27686_2_gram409_rightRows.map Grid.ofRows
private theorem box27686_2_gram409_right_eq : splitChild? row27686Orientation.signs box27686_2_gram409_run0 0 0 3 7 (95169813882844) true = box27686_2_gram409_right := by decide +kernel

private def box27686_2_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram409_left.bind (run row27686Orientation.signs 17 0x31949174978387a1874198a084a08490a940984084a787a3a983a0738073a3717031))).map Grid.toRows)
private def box27686_2_gram410_run0 : Option (Grid 12) := box27686_2_gram410_run0Rows.map Grid.ofRows
private theorem box27686_2_gram410_run0_eq : (box27686_2_gram409_left.bind (run row27686Orientation.signs 17 0x31949174978387a1874198a084a08490a940984084a787a3a983a0738073a3717031)) = box27686_2_gram410_run0 := by decide +kernel

private theorem box27686_2_gram410_run : box27686_2_gram409_left.bind (run row27686Orientation.signs 17 0x31949174978387a1874198a084a08490a940984084a787a3a983a0738073a3717031) = box27686_2_gram410_run0 :=
  box27686_2_gram410_run0_eq

def box27686_2_gram410 : Tree 12 := .close 17 0x31949174978387a1874198a084a08490a940984084a787a3a983a0738073a3717031
private theorem box27686_2_gram410_checked : box27686_2_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram409_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram410_run (by decide +kernel)

private def box27686_2_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram409_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_2_gram411_run0 : Option (Grid 12) := box27686_2_gram411_run0Rows.map Grid.ofRows
private theorem box27686_2_gram411_run0_eq : (box27686_2_gram409_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_2_gram411_run0 := by decide +kernel

private theorem box27686_2_gram411_run : box27686_2_gram409_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_2_gram411_run0 :=
  box27686_2_gram411_run0_eq

def box27686_2_gram411 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_2_gram411_checked : box27686_2_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram409_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram411_run (by decide +kernel)

def box27686_2_gram409 : Tree 12 := .split 12 0x98408493a05140319840849343515073547184a775a1a471 3 7 (95169813882844) box27686_2_gram410 box27686_2_gram411
private theorem box27686_2_gram409_checked : box27686_2_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram407_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram409_run box27686_2_gram409_left_eq box27686_2_gram409_right_eq box27686_2_gram410_checked box27686_2_gram411_checked

def box27686_2_gram407 : Tree 12 := .split 4 0x8073437187317031 1 10 (85803722768117) box27686_2_gram408 box27686_2_gram409
private theorem box27686_2_gram407_checked : box27686_2_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram403_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram407_run box27686_2_gram407_left_eq box27686_2_gram407_right_eq box27686_2_gram408_checked box27686_2_gram409_checked

def box27686_2_gram403 : Tree 12 := .split 1 0xa941 1 7 (-85803722768117) box27686_2_gram404 box27686_2_gram407
private theorem box27686_2_gram403_checked : box27686_2_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram393_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram403_run box27686_2_gram403_left_eq box27686_2_gram403_right_eq box27686_2_gram404_checked box27686_2_gram407_checked

def box27686_2_gram393 : Tree 12 := .split 1 0xa471 3 7 (83039566869948) box27686_2_gram394 box27686_2_gram403
private theorem box27686_2_gram393_checked : box27686_2_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram393_run box27686_2_gram393_left_eq box27686_2_gram393_right_eq box27686_2_gram394_checked box27686_2_gram403_checked

def box27686_2_gram383 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram384 box27686_2_gram393
theorem box27686_2_gram383_checked : box27686_2_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram383_run box27686_2_gram383_left_eq box27686_2_gram383_right_eq box27686_2_gram384_checked box27686_2_gram393_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
