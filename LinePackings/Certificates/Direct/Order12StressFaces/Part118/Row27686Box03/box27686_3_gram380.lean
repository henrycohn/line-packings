module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram380_run : box27686_3_gram379_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram379_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram379_left

private def box27686_3_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram379_left 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram380_left : Option (Grid 12) := box27686_3_gram380_leftRows.map Grid.ofRows
private theorem box27686_3_gram380_left_eq : splitChild? row27686Orientation.signs box27686_3_gram379_left 0 0 1 10 (62544355963930) false = box27686_3_gram380_left := by decide +kernel

private def box27686_3_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram379_left 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram380_right : Option (Grid 12) := box27686_3_gram380_rightRows.map Grid.ofRows
private theorem box27686_3_gram380_right_eq : splitChild? row27686Orientation.signs box27686_3_gram379_left 0 0 1 10 (62544355963930) true = box27686_3_gram380_right := by decide +kernel

private theorem box27686_3_gram381_run : box27686_3_gram380_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram380_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram380_left

private def box27686_3_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram380_left 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram381_left : Option (Grid 12) := box27686_3_gram381_leftRows.map Grid.ofRows
private theorem box27686_3_gram381_left_eq : splitChild? row27686Orientation.signs box27686_3_gram380_left 0 0 3 7 (34890056494875) false = box27686_3_gram381_left := by decide +kernel

private def box27686_3_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram380_left 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram381_right : Option (Grid 12) := box27686_3_gram381_rightRows.map Grid.ofRows
private theorem box27686_3_gram381_right_eq : splitChild? row27686Orientation.signs box27686_3_gram380_left 0 0 3 7 (34890056494875) true = box27686_3_gram381_right := by decide +kernel

private theorem box27686_3_gram382_run : box27686_3_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram381_left

private def box27686_3_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram381_left 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram382_left : Option (Grid 12) := box27686_3_gram382_leftRows.map Grid.ofRows
private theorem box27686_3_gram382_left_eq : splitChild? row27686Orientation.signs box27686_3_gram381_left 0 0 1 7 (-86208089128673) false = box27686_3_gram382_left := by decide +kernel

private def box27686_3_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram381_left 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram382_right : Option (Grid 12) := box27686_3_gram382_rightRows.map Grid.ofRows
private theorem box27686_3_gram382_right_eq : splitChild? row27686Orientation.signs box27686_3_gram381_left 0 0 1 7 (-86208089128673) true = box27686_3_gram382_right := by decide +kernel

private def box27686_3_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram382_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram383_run0 : Option (Grid 12) := box27686_3_gram383_run0Rows.map Grid.ofRows
private theorem box27686_3_gram383_run0_eq : (box27686_3_gram382_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram383_run0 := by decide +kernel

private theorem box27686_3_gram383_run : box27686_3_gram382_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram383_run0 :=
  box27686_3_gram383_run0_eq

private def box27686_3_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram383_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram383_left : Option (Grid 12) := box27686_3_gram383_leftRows.map Grid.ofRows
private theorem box27686_3_gram383_left_eq : splitChild? row27686Orientation.signs box27686_3_gram383_run0 0 0 1 10 (38880622799189) false = box27686_3_gram383_left := by decide +kernel

private def box27686_3_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram383_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram383_right : Option (Grid 12) := box27686_3_gram383_rightRows.map Grid.ofRows
private theorem box27686_3_gram383_right_eq : splitChild? row27686Orientation.signs box27686_3_gram383_run0 0 0 1 10 (38880622799189) true = box27686_3_gram383_right := by decide +kernel

private def box27686_3_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram383_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram384_run0 : Option (Grid 12) := box27686_3_gram384_run0Rows.map Grid.ofRows
private theorem box27686_3_gram384_run0_eq : (box27686_3_gram383_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_3_gram384_run0 := by decide +kernel

private theorem box27686_3_gram384_run : box27686_3_gram383_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_3_gram384_run0 :=
  box27686_3_gram384_run0_eq

def box27686_3_gram384 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_3_gram384_checked : box27686_3_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram384_run (by decide +kernel)

private def box27686_3_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram383_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram385_run0 : Option (Grid 12) := box27686_3_gram385_run0Rows.map Grid.ofRows
private theorem box27686_3_gram385_run0_eq : (box27686_3_gram383_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_3_gram385_run0 := by decide +kernel

private theorem box27686_3_gram385_run : box27686_3_gram383_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_3_gram385_run0 :=
  box27686_3_gram385_run0_eq

def box27686_3_gram385 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_3_gram385_checked : box27686_3_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram383_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram385_run (by decide +kernel)

def box27686_3_gram383 : Tree 12 := .split 2 0x84717031 1 10 (38880622799189) box27686_3_gram384 box27686_3_gram385
private theorem box27686_3_gram383_checked : box27686_3_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram383_run box27686_3_gram383_left_eq box27686_3_gram383_right_eq box27686_3_gram384_checked box27686_3_gram385_checked

private def box27686_3_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram382_right.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_3_gram386_run0 : Option (Grid 12) := box27686_3_gram386_run0Rows.map Grid.ofRows
private theorem box27686_3_gram386_run0_eq : (box27686_3_gram382_right.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a1a47184717031)) = box27686_3_gram386_run0 := by decide +kernel

private theorem box27686_3_gram386_run : box27686_3_gram382_right.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a1a47184717031) = box27686_3_gram386_run0 :=
  box27686_3_gram386_run0_eq

def box27686_3_gram386 : Tree 12 := .close 11 0x87a187418490984084a78173807387a1a47184717031
private theorem box27686_3_gram386_checked : box27686_3_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram386_run (by decide +kernel)

def box27686_3_gram382 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram383 box27686_3_gram386
private theorem box27686_3_gram382_checked : box27686_3_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram382_run box27686_3_gram382_left_eq box27686_3_gram382_right_eq box27686_3_gram383_checked box27686_3_gram386_checked

private theorem box27686_3_gram387_run : box27686_3_gram381_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram381_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram381_right

private def box27686_3_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram381_right 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram387_left : Option (Grid 12) := box27686_3_gram387_leftRows.map Grid.ofRows
private theorem box27686_3_gram387_left_eq : splitChild? row27686Orientation.signs box27686_3_gram381_right 0 0 1 7 (-86208089128673) false = box27686_3_gram387_left := by decide +kernel

private def box27686_3_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram381_right 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram387_right : Option (Grid 12) := box27686_3_gram387_rightRows.map Grid.ofRows
private theorem box27686_3_gram387_right_eq : splitChild? row27686Orientation.signs box27686_3_gram381_right 0 0 1 7 (-86208089128673) true = box27686_3_gram387_right := by decide +kernel

private def box27686_3_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram387_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram388_run0 : Option (Grid 12) := box27686_3_gram388_run0Rows.map Grid.ofRows
private theorem box27686_3_gram388_run0_eq : (box27686_3_gram387_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram388_run0 := by decide +kernel

private theorem box27686_3_gram388_run : box27686_3_gram387_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram388_run0 :=
  box27686_3_gram388_run0_eq

private def box27686_3_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram388_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram388_left : Option (Grid 12) := box27686_3_gram388_leftRows.map Grid.ofRows
private theorem box27686_3_gram388_left_eq : splitChild? row27686Orientation.signs box27686_3_gram388_run0 0 0 1 10 (38880622799189) false = box27686_3_gram388_left := by decide +kernel

private def box27686_3_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram388_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram388_right : Option (Grid 12) := box27686_3_gram388_rightRows.map Grid.ofRows
private theorem box27686_3_gram388_right_eq : splitChild? row27686Orientation.signs box27686_3_gram388_run0 0 0 1 10 (38880622799189) true = box27686_3_gram388_right := by decide +kernel

private def box27686_3_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram388_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram389_run0 : Option (Grid 12) := box27686_3_gram389_run0Rows.map Grid.ofRows
private theorem box27686_3_gram389_run0_eq : (box27686_3_gram388_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_3_gram389_run0 := by decide +kernel

private theorem box27686_3_gram389_run : box27686_3_gram388_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_3_gram389_run0 :=
  box27686_3_gram389_run0_eq

def box27686_3_gram389 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_3_gram389_checked : box27686_3_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram389_run (by decide +kernel)

private def box27686_3_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram388_right.bind (run row27686Orientation.signs 7 0x87418490983084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram390_run0 : Option (Grid 12) := box27686_3_gram390_run0Rows.map Grid.ofRows
private theorem box27686_3_gram390_run0_eq : (box27686_3_gram388_right.bind (run row27686Orientation.signs 7 0x87418490983084a7807387a1a471)) = box27686_3_gram390_run0 := by decide +kernel

private theorem box27686_3_gram390_run : box27686_3_gram388_right.bind (run row27686Orientation.signs 7 0x87418490983084a7807387a1a471) = box27686_3_gram390_run0 :=
  box27686_3_gram390_run0_eq

def box27686_3_gram390 : Tree 12 := .close 7 0x87418490983084a7807387a1a471
private theorem box27686_3_gram390_checked : box27686_3_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram388_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram390_run (by decide +kernel)

def box27686_3_gram388 : Tree 12 := .split 2 0x84717031 1 10 (38880622799189) box27686_3_gram389 box27686_3_gram390
private theorem box27686_3_gram388_checked : box27686_3_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram387_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram388_run box27686_3_gram388_left_eq box27686_3_gram388_right_eq box27686_3_gram389_checked box27686_3_gram390_checked

private def box27686_3_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram387_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_3_gram391_run0 : Option (Grid 12) := box27686_3_gram391_run0Rows.map Grid.ofRows
private theorem box27686_3_gram391_run0_eq : (box27686_3_gram387_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_3_gram391_run0 := by decide +kernel

private theorem box27686_3_gram391_run : box27686_3_gram387_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_3_gram391_run0 :=
  box27686_3_gram391_run0_eq

def box27686_3_gram391 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_3_gram391_checked : box27686_3_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram387_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram391_run (by decide +kernel)

def box27686_3_gram387 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram388 box27686_3_gram391
private theorem box27686_3_gram387_checked : box27686_3_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram387_run box27686_3_gram387_left_eq box27686_3_gram387_right_eq box27686_3_gram388_checked box27686_3_gram391_checked

def box27686_3_gram381 : Tree 12 := .split 0 0x0 3 7 (34890056494875) box27686_3_gram382 box27686_3_gram387
private theorem box27686_3_gram381_checked : box27686_3_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram380_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram381_run box27686_3_gram381_left_eq box27686_3_gram381_right_eq box27686_3_gram382_checked box27686_3_gram387_checked

private def box27686_3_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram380_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_3_gram392_run0 : Option (Grid 12) := box27686_3_gram392_run0Rows.map Grid.ofRows
private theorem box27686_3_gram392_run0_eq : (box27686_3_gram380_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_3_gram392_run0 := by decide +kernel

private theorem box27686_3_gram392_run : box27686_3_gram380_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_3_gram392_run0 :=
  box27686_3_gram392_run0_eq

private def box27686_3_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram392_run0 0 0 3 7 (34890056494875) false).map Grid.toRows)
private def box27686_3_gram392_left : Option (Grid 12) := box27686_3_gram392_leftRows.map Grid.ofRows
private theorem box27686_3_gram392_left_eq : splitChild? row27686Orientation.signs box27686_3_gram392_run0 0 0 3 7 (34890056494875) false = box27686_3_gram392_left := by decide +kernel

private def box27686_3_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram392_run0 0 0 3 7 (34890056494875) true).map Grid.toRows)
private def box27686_3_gram392_right : Option (Grid 12) := box27686_3_gram392_rightRows.map Grid.ofRows
private theorem box27686_3_gram392_right_eq : splitChild? row27686Orientation.signs box27686_3_gram392_run0 0 0 3 7 (34890056494875) true = box27686_3_gram392_right := by decide +kernel

private theorem box27686_3_gram393_run : box27686_3_gram392_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram392_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram392_left

private def box27686_3_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram392_left 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram393_left : Option (Grid 12) := box27686_3_gram393_leftRows.map Grid.ofRows
private theorem box27686_3_gram393_left_eq : splitChild? row27686Orientation.signs box27686_3_gram392_left 0 0 1 7 (-86208089128673) false = box27686_3_gram393_left := by decide +kernel

private def box27686_3_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram392_left 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram393_right : Option (Grid 12) := box27686_3_gram393_rightRows.map Grid.ofRows
private theorem box27686_3_gram393_right_eq : splitChild? row27686Orientation.signs box27686_3_gram392_left 0 0 1 7 (-86208089128673) true = box27686_3_gram393_right := by decide +kernel

private def box27686_3_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram393_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031))).map Grid.toRows)
private def box27686_3_gram394_run0 : Option (Grid 12) := box27686_3_gram394_run0Rows.map Grid.ofRows
private theorem box27686_3_gram394_run0_eq : (box27686_3_gram393_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031)) = box27686_3_gram394_run0 := by decide +kernel

private theorem box27686_3_gram394_run : box27686_3_gram393_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031) = box27686_3_gram394_run0 :=
  box27686_3_gram394_run0_eq

private def box27686_3_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram394_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram394_left : Option (Grid 12) := box27686_3_gram394_leftRows.map Grid.ofRows
private theorem box27686_3_gram394_left_eq : splitChild? row27686Orientation.signs box27686_3_gram394_run0 0 0 1 10 (86208089128671) false = box27686_3_gram394_left := by decide +kernel

private def box27686_3_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram394_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram394_right : Option (Grid 12) := box27686_3_gram394_rightRows.map Grid.ofRows
private theorem box27686_3_gram394_right_eq : splitChild? row27686Orientation.signs box27686_3_gram394_run0 0 0 1 10 (86208089128671) true = box27686_3_gram394_right := by decide +kernel

private def box27686_3_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram394_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371))).map Grid.toRows)
private def box27686_3_gram395_run0 : Option (Grid 12) := box27686_3_gram395_run0Rows.map Grid.ofRows
private theorem box27686_3_gram395_run0_eq : (box27686_3_gram394_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371)) = box27686_3_gram395_run0 := by decide +kernel

private theorem box27686_3_gram395_run : box27686_3_gram394_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371) = box27686_3_gram395_run0 :=
  box27686_3_gram395_run0_eq

def box27686_3_gram395 : Tree 12 := .close 8 0x8741849098408473807387a187a3a371
private theorem box27686_3_gram395_checked : box27686_3_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram395_run (by decide +kernel)

private def box27686_3_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram394_right.bind (run row27686Orientation.signs 14 0x9174978391809840847585738473807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_3_gram396_run0 : Option (Grid 12) := box27686_3_gram396_run0Rows.map Grid.ofRows
private theorem box27686_3_gram396_run0_eq : (box27686_3_gram394_right.bind (run row27686Orientation.signs 14 0x9174978391809840847585738473807387a187a375a154a1a471a341)) = box27686_3_gram396_run0 := by decide +kernel

private theorem box27686_3_gram396_run : box27686_3_gram394_right.bind (run row27686Orientation.signs 14 0x9174978391809840847585738473807387a187a375a154a1a471a341) = box27686_3_gram396_run0 :=
  box27686_3_gram396_run0_eq

def box27686_3_gram396 : Tree 12 := .close 14 0x9174978391809840847585738473807387a187a375a154a1a471a341
private theorem box27686_3_gram396_checked : box27686_3_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram396_run (by decide +kernel)

def box27686_3_gram394 : Tree 12 := .split 6 0x8493437143515471a3717031 1 10 (86208089128671) box27686_3_gram395 box27686_3_gram396
private theorem box27686_3_gram394_checked : box27686_3_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram393_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram394_run box27686_3_gram394_left_eq box27686_3_gram394_right_eq box27686_3_gram395_checked box27686_3_gram396_checked

private def box27686_3_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram393_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram397_run0 : Option (Grid 12) := box27686_3_gram397_run0Rows.map Grid.ofRows
private theorem box27686_3_gram397_run0_eq : (box27686_3_gram393_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram397_run0 := by decide +kernel

private theorem box27686_3_gram397_run : box27686_3_gram393_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram397_run0 :=
  box27686_3_gram397_run0_eq

private def box27686_3_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram397_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram397_left : Option (Grid 12) := box27686_3_gram397_leftRows.map Grid.ofRows
private theorem box27686_3_gram397_left_eq : splitChild? row27686Orientation.signs box27686_3_gram397_run0 0 0 1 10 (86208089128671) false = box27686_3_gram397_left := by decide +kernel

private def box27686_3_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram397_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram397_right : Option (Grid 12) := box27686_3_gram397_rightRows.map Grid.ofRows
private theorem box27686_3_gram397_right_eq : splitChild? row27686Orientation.signs box27686_3_gram397_run0 0 0 1 10 (86208089128671) true = box27686_3_gram397_right := by decide +kernel

private def box27686_3_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram397_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_3_gram398_run0 : Option (Grid 12) := box27686_3_gram398_run0Rows.map Grid.ofRows
private theorem box27686_3_gram398_run0_eq : (box27686_3_gram397_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471)) = box27686_3_gram398_run0 := by decide +kernel

private theorem box27686_3_gram398_run : box27686_3_gram397_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471) = box27686_3_gram398_run0 :=
  box27686_3_gram398_run0_eq

def box27686_3_gram398 : Tree 12 := .close 12 0x981091749783807387a19840983084a78173807387a1a471
private theorem box27686_3_gram398_checked : box27686_3_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram397_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram398_run (by decide +kernel)

private def box27686_3_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram397_right.bind (run row27686Orientation.signs 32 0x9187719491749783917387a1879197318190981091749783807387a1973198408173807387a1847184a5849385738173914387a153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_3_gram399_run0 : Option (Grid 12) := box27686_3_gram399_run0Rows.map Grid.ofRows
private theorem box27686_3_gram399_run0_eq : (box27686_3_gram397_right.bind (run row27686Orientation.signs 32 0x9187719491749783917387a1879197318190981091749783807387a1973198408173807387a1847184a5849385738173914387a153714371437587a375a154a1a471a371)) = box27686_3_gram399_run0 := by decide +kernel

private def box27686_3_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram399_run0.bind (run row27686Orientation.signs 2 0x91877194))).map Grid.toRows)
private def box27686_3_gram399_run32 : Option (Grid 12) := box27686_3_gram399_run32Rows.map Grid.ofRows
private theorem box27686_3_gram399_run32_eq : (box27686_3_gram399_run0.bind (run row27686Orientation.signs 2 0x91877194)) = box27686_3_gram399_run32 := by decide +kernel

private theorem box27686_3_gram399_run : box27686_3_gram397_right.bind (run row27686Orientation.signs 34 0x9187719491749783917387a1879197318190981091749783807387a1973198408173807387a1847184a5849385738173914387a153714371437587a375a154a1a471a371) = box27686_3_gram399_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9187719491749783917387a1879197318190981091749783807387a1973198408173807387a1847184a5849385738173914387a153714371437587a375a154a1a471a371 box27686_3_gram399_run0_eq (box27686_3_gram399_run32_eq)

def box27686_3_gram399 : Tree 12 := .close 34 0x9187719491749783917387a1879197318190981091749783807387a1973198408173807387a1847184a5849385738173914387a153714371437587a375a154a1a471a371
private theorem box27686_3_gram399_checked : box27686_3_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram397_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram399_run (by decide +kernel)

def box27686_3_gram397 : Tree 12 := .split 2 0x84717031 1 10 (86208089128671) box27686_3_gram398 box27686_3_gram399
private theorem box27686_3_gram397_checked : box27686_3_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram393_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram397_run box27686_3_gram397_left_eq box27686_3_gram397_right_eq box27686_3_gram398_checked box27686_3_gram399_checked

def box27686_3_gram393 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram394 box27686_3_gram397
private theorem box27686_3_gram393_checked : box27686_3_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram392_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram393_run box27686_3_gram393_left_eq box27686_3_gram393_right_eq box27686_3_gram394_checked box27686_3_gram397_checked

private theorem box27686_3_gram400_run : box27686_3_gram392_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram392_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram392_right

private def box27686_3_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram392_right 0 0 1 7 (-86208089128673) false).map Grid.toRows)
private def box27686_3_gram400_left : Option (Grid 12) := box27686_3_gram400_leftRows.map Grid.ofRows
private theorem box27686_3_gram400_left_eq : splitChild? row27686Orientation.signs box27686_3_gram392_right 0 0 1 7 (-86208089128673) false = box27686_3_gram400_left := by decide +kernel

private def box27686_3_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram392_right 0 0 1 7 (-86208089128673) true).map Grid.toRows)
private def box27686_3_gram400_right : Option (Grid 12) := box27686_3_gram400_rightRows.map Grid.ofRows
private theorem box27686_3_gram400_right_eq : splitChild? row27686Orientation.signs box27686_3_gram392_right 0 0 1 7 (-86208089128673) true = box27686_3_gram400_right := by decide +kernel

private def box27686_3_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram400_left.bind (run row27686Orientation.signs 11 0x9740974191404031914343714351a941a47154717031))).map Grid.toRows)
private def box27686_3_gram401_run0 : Option (Grid 12) := box27686_3_gram401_run0Rows.map Grid.ofRows
private theorem box27686_3_gram401_run0_eq : (box27686_3_gram400_left.bind (run row27686Orientation.signs 11 0x9740974191404031914343714351a941a47154717031)) = box27686_3_gram401_run0 := by decide +kernel

private theorem box27686_3_gram401_run : box27686_3_gram400_left.bind (run row27686Orientation.signs 11 0x9740974191404031914343714351a941a47154717031) = box27686_3_gram401_run0 :=
  box27686_3_gram401_run0_eq

private def box27686_3_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram401_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram401_left : Option (Grid 12) := box27686_3_gram401_leftRows.map Grid.ofRows
private theorem box27686_3_gram401_left_eq : splitChild? row27686Orientation.signs box27686_3_gram401_run0 0 0 1 10 (86208089128671) false = box27686_3_gram401_left := by decide +kernel

private def box27686_3_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram401_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram401_right : Option (Grid 12) := box27686_3_gram401_rightRows.map Grid.ofRows
private theorem box27686_3_gram401_right_eq : splitChild? row27686Orientation.signs box27686_3_gram401_run0 0 0 1 10 (86208089128671) true = box27686_3_gram401_right := by decide +kernel

private def box27686_3_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram401_left.bind (run row27686Orientation.signs 13 0x918791a49174a983978387a19871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_3_gram402_run0 : Option (Grid 12) := box27686_3_gram402_run0Rows.map Grid.ofRows
private theorem box27686_3_gram402_run0_eq : (box27686_3_gram401_left.bind (run row27686Orientation.signs 13 0x918791a49174a983978387a19871a341a94087a3a073a471a341)) = box27686_3_gram402_run0 := by decide +kernel

private theorem box27686_3_gram402_run : box27686_3_gram401_left.bind (run row27686Orientation.signs 13 0x918791a49174a983978387a19871a341a94087a3a073a471a341) = box27686_3_gram402_run0 :=
  box27686_3_gram402_run0_eq

def box27686_3_gram402 : Tree 12 := .close 13 0x918791a49174a983978387a19871a341a94087a3a073a471a341
private theorem box27686_3_gram402_checked : box27686_3_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram402_run (by decide +kernel)

private def box27686_3_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram401_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341))).map Grid.toRows)
private def box27686_3_gram403_run0 : Option (Grid 12) := box27686_3_gram403_run0Rows.map Grid.ofRows
private theorem box27686_3_gram403_run0_eq : (box27686_3_gram401_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341)) = box27686_3_gram403_run0 := by decide +kernel

private theorem box27686_3_gram403_run : box27686_3_gram401_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341) = box27686_3_gram403_run0 :=
  box27686_3_gram403_run0_eq

def box27686_3_gram403 : Tree 12 := .close 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341
private theorem box27686_3_gram403_checked : box27686_3_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram401_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram403_run (by decide +kernel)

def box27686_3_gram401 : Tree 12 := .split 11 0x9740974191404031914343714351a941a47154717031 1 10 (86208089128671) box27686_3_gram402 box27686_3_gram403
private theorem box27686_3_gram401_checked : box27686_3_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram401_run box27686_3_gram401_left_eq box27686_3_gram401_right_eq box27686_3_gram402_checked box27686_3_gram403_checked

private def box27686_3_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram400_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram404_run0 : Option (Grid 12) := box27686_3_gram404_run0Rows.map Grid.ofRows
private theorem box27686_3_gram404_run0_eq : (box27686_3_gram400_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram404_run0 := by decide +kernel

private theorem box27686_3_gram404_run : box27686_3_gram400_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram404_run0 :=
  box27686_3_gram404_run0_eq

private def box27686_3_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram404_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram404_left : Option (Grid 12) := box27686_3_gram404_leftRows.map Grid.ofRows
private theorem box27686_3_gram404_left_eq : splitChild? row27686Orientation.signs box27686_3_gram404_run0 0 0 1 10 (86208089128671) false = box27686_3_gram404_left := by decide +kernel

private def box27686_3_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram404_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram404_right : Option (Grid 12) := box27686_3_gram404_rightRows.map Grid.ofRows
private theorem box27686_3_gram404_right_eq : splitChild? row27686Orientation.signs box27686_3_gram404_run0 0 0 1 10 (86208089128671) true = box27686_3_gram404_right := by decide +kernel

private def box27686_3_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram404_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_3_gram405_run0 : Option (Grid 12) := box27686_3_gram405_run0Rows.map Grid.ofRows
private theorem box27686_3_gram405_run0_eq : (box27686_3_gram404_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_3_gram405_run0 := by decide +kernel

private theorem box27686_3_gram405_run : box27686_3_gram404_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_3_gram405_run0 :=
  box27686_3_gram405_run0_eq

def box27686_3_gram405 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_3_gram405_checked : box27686_3_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram404_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram405_run (by decide +kernel)

private def box27686_3_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram404_right.bind (run row27686Orientation.signs 21 0x817487a1849081909810917497834031984084a584938573807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_3_gram406_run0 : Option (Grid 12) := box27686_3_gram406_run0Rows.map Grid.ofRows
private theorem box27686_3_gram406_run0_eq : (box27686_3_gram404_right.bind (run row27686Orientation.signs 21 0x817487a1849081909810917497834031984084a584938573807387a14371437587a375a154a1a471a371)) = box27686_3_gram406_run0 := by decide +kernel

private theorem box27686_3_gram406_run : box27686_3_gram404_right.bind (run row27686Orientation.signs 21 0x817487a1849081909810917497834031984084a584938573807387a14371437587a375a154a1a471a371) = box27686_3_gram406_run0 :=
  box27686_3_gram406_run0_eq

def box27686_3_gram406 : Tree 12 := .close 21 0x817487a1849081909810917497834031984084a584938573807387a14371437587a375a154a1a471a371
private theorem box27686_3_gram406_checked : box27686_3_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram404_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram406_run (by decide +kernel)

def box27686_3_gram404 : Tree 12 := .split 2 0x84717031 1 10 (86208089128671) box27686_3_gram405 box27686_3_gram406
private theorem box27686_3_gram404_checked : box27686_3_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram404_run box27686_3_gram404_left_eq box27686_3_gram404_right_eq box27686_3_gram405_checked box27686_3_gram406_checked

def box27686_3_gram400 : Tree 12 := .split 0 0x0 1 7 (-86208089128673) box27686_3_gram401 box27686_3_gram404
private theorem box27686_3_gram400_checked : box27686_3_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram392_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram400_run box27686_3_gram400_left_eq box27686_3_gram400_right_eq box27686_3_gram401_checked box27686_3_gram404_checked

def box27686_3_gram392 : Tree 12 := .split 1 0x75a1 3 7 (34890056494875) box27686_3_gram393 box27686_3_gram400
private theorem box27686_3_gram392_checked : box27686_3_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram380_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram392_run box27686_3_gram392_left_eq box27686_3_gram392_right_eq box27686_3_gram393_checked box27686_3_gram400_checked

def box27686_3_gram380 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram381 box27686_3_gram392
theorem box27686_3_gram380_checked : box27686_3_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram379_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram380_run box27686_3_gram380_left_eq box27686_3_gram380_right_eq box27686_3_gram381_checked box27686_3_gram392_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
