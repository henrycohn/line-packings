module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram380_run : box27686_4_gram379_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram379_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram379_left

private def box27686_4_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram379_left 0 0 1 10 (62993015669375) false).map Grid.toRows)
private def box27686_4_gram380_left : Option (Grid 12) := box27686_4_gram380_leftRows.map Grid.ofRows
private theorem box27686_4_gram380_left_eq : splitChild? row27686Orientation.signs box27686_4_gram379_left 0 0 1 10 (62993015669375) false = box27686_4_gram380_left := by decide +kernel

private def box27686_4_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram379_left 0 0 1 10 (62993015669375) true).map Grid.toRows)
private def box27686_4_gram380_right : Option (Grid 12) := box27686_4_gram380_rightRows.map Grid.ofRows
private theorem box27686_4_gram380_right_eq : splitChild? row27686Orientation.signs box27686_4_gram379_left 0 0 1 10 (62993015669375) true = box27686_4_gram380_right := by decide +kernel

private theorem box27686_4_gram381_run : box27686_4_gram380_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram380_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram380_left

private def box27686_4_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram380_left 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram381_left : Option (Grid 12) := box27686_4_gram381_leftRows.map Grid.ofRows
private theorem box27686_4_gram381_left_eq : splitChild? row27686Orientation.signs box27686_4_gram380_left 0 0 3 7 (35262457621391) false = box27686_4_gram381_left := by decide +kernel

private def box27686_4_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram380_left 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram381_right : Option (Grid 12) := box27686_4_gram381_rightRows.map Grid.ofRows
private theorem box27686_4_gram381_right_eq : splitChild? row27686Orientation.signs box27686_4_gram380_left 0 0 3 7 (35262457621391) true = box27686_4_gram381_right := by decide +kernel

private theorem box27686_4_gram382_run : box27686_4_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram381_left

private def box27686_4_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram381_left 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram382_left : Option (Grid 12) := box27686_4_gram382_leftRows.map Grid.ofRows
private theorem box27686_4_gram382_left_eq : splitChild? row27686Orientation.signs box27686_4_gram381_left 0 0 1 7 (-86612758542121) false = box27686_4_gram382_left := by decide +kernel

private def box27686_4_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram381_left 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram382_right : Option (Grid 12) := box27686_4_gram382_rightRows.map Grid.ofRows
private theorem box27686_4_gram382_right_eq : splitChild? row27686Orientation.signs box27686_4_gram381_left 0 0 1 7 (-86612758542121) true = box27686_4_gram382_right := by decide +kernel

private def box27686_4_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram382_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram383_run0 : Option (Grid 12) := box27686_4_gram383_run0Rows.map Grid.ofRows
private theorem box27686_4_gram383_run0_eq : (box27686_4_gram382_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram383_run0 := by decide +kernel

private theorem box27686_4_gram383_run : box27686_4_gram382_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram383_run0 :=
  box27686_4_gram383_run0_eq

private def box27686_4_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram383_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram383_left : Option (Grid 12) := box27686_4_gram383_leftRows.map Grid.ofRows
private theorem box27686_4_gram383_left_eq : splitChild? row27686Orientation.signs box27686_4_gram383_run0 0 0 1 10 (39373272796630) false = box27686_4_gram383_left := by decide +kernel

private def box27686_4_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram383_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram383_right : Option (Grid 12) := box27686_4_gram383_rightRows.map Grid.ofRows
private theorem box27686_4_gram383_right_eq : splitChild? row27686Orientation.signs box27686_4_gram383_run0 0 0 1 10 (39373272796630) true = box27686_4_gram383_right := by decide +kernel

private def box27686_4_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram383_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram384_run0 : Option (Grid 12) := box27686_4_gram384_run0Rows.map Grid.ofRows
private theorem box27686_4_gram384_run0_eq : (box27686_4_gram383_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_4_gram384_run0 := by decide +kernel

private theorem box27686_4_gram384_run : box27686_4_gram383_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_4_gram384_run0 :=
  box27686_4_gram384_run0_eq

def box27686_4_gram384 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_4_gram384_checked : box27686_4_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram384_run (by decide +kernel)

private def box27686_4_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram383_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_4_gram385_run0 : Option (Grid 12) := box27686_4_gram385_run0Rows.map Grid.ofRows
private theorem box27686_4_gram385_run0_eq : (box27686_4_gram383_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371)) = box27686_4_gram385_run0 := by decide +kernel

private theorem box27686_4_gram385_run : box27686_4_gram383_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a471a371) = box27686_4_gram385_run0 :=
  box27686_4_gram385_run0_eq

def box27686_4_gram385 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a471a371
private theorem box27686_4_gram385_checked : box27686_4_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram383_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram385_run (by decide +kernel)

def box27686_4_gram383 : Tree 12 := .split 2 0x84717031 1 10 (39373272796630) box27686_4_gram384 box27686_4_gram385
private theorem box27686_4_gram383_checked : box27686_4_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram383_run box27686_4_gram383_left_eq box27686_4_gram383_right_eq box27686_4_gram384_checked box27686_4_gram385_checked

private def box27686_4_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram382_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_4_gram386_run0 : Option (Grid 12) := box27686_4_gram386_run0Rows.map Grid.ofRows
private theorem box27686_4_gram386_run0_eq : (box27686_4_gram382_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031)) = box27686_4_gram386_run0 := by decide +kernel

private theorem box27686_4_gram386_run : box27686_4_gram382_right.bind (run row27686Orientation.signs 11 0x9174978397419180984084a7807387a1a47184717031) = box27686_4_gram386_run0 :=
  box27686_4_gram386_run0_eq

def box27686_4_gram386 : Tree 12 := .close 11 0x9174978397419180984084a7807387a1a47184717031
private theorem box27686_4_gram386_checked : box27686_4_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram386_run (by decide +kernel)

def box27686_4_gram382 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram383 box27686_4_gram386
private theorem box27686_4_gram382_checked : box27686_4_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram382_run box27686_4_gram382_left_eq box27686_4_gram382_right_eq box27686_4_gram383_checked box27686_4_gram386_checked

private theorem box27686_4_gram387_run : box27686_4_gram381_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram381_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram381_right

private def box27686_4_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram381_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram387_left : Option (Grid 12) := box27686_4_gram387_leftRows.map Grid.ofRows
private theorem box27686_4_gram387_left_eq : splitChild? row27686Orientation.signs box27686_4_gram381_right 0 0 1 7 (-86612758542121) false = box27686_4_gram387_left := by decide +kernel

private def box27686_4_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram381_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram387_right : Option (Grid 12) := box27686_4_gram387_rightRows.map Grid.ofRows
private theorem box27686_4_gram387_right_eq : splitChild? row27686Orientation.signs box27686_4_gram381_right 0 0 1 7 (-86612758542121) true = box27686_4_gram387_right := by decide +kernel

private def box27686_4_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram387_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_4_gram388_run0 : Option (Grid 12) := box27686_4_gram388_run0Rows.map Grid.ofRows
private theorem box27686_4_gram388_run0_eq : (box27686_4_gram387_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_4_gram388_run0 := by decide +kernel

private theorem box27686_4_gram388_run : box27686_4_gram387_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_4_gram388_run0 :=
  box27686_4_gram388_run0_eq

private def box27686_4_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram388_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram388_left : Option (Grid 12) := box27686_4_gram388_leftRows.map Grid.ofRows
private theorem box27686_4_gram388_left_eq : splitChild? row27686Orientation.signs box27686_4_gram388_run0 0 0 1 10 (39373272796630) false = box27686_4_gram388_left := by decide +kernel

private def box27686_4_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram388_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram388_right : Option (Grid 12) := box27686_4_gram388_rightRows.map Grid.ofRows
private theorem box27686_4_gram388_right_eq : splitChild? row27686Orientation.signs box27686_4_gram388_run0 0 0 1 10 (39373272796630) true = box27686_4_gram388_right := by decide +kernel

private def box27686_4_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram388_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram389_run0 : Option (Grid 12) := box27686_4_gram389_run0Rows.map Grid.ofRows
private theorem box27686_4_gram389_run0_eq : (box27686_4_gram388_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_4_gram389_run0 := by decide +kernel

private theorem box27686_4_gram389_run : box27686_4_gram388_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_4_gram389_run0 :=
  box27686_4_gram389_run0_eq

def box27686_4_gram389 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_4_gram389_checked : box27686_4_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram389_run (by decide +kernel)

private def box27686_4_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram388_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_4_gram390_run0 : Option (Grid 12) := box27686_4_gram390_run0Rows.map Grid.ofRows
private theorem box27686_4_gram390_run0_eq : (box27686_4_gram388_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_4_gram390_run0 := by decide +kernel

private theorem box27686_4_gram390_run : box27686_4_gram388_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_4_gram390_run0 :=
  box27686_4_gram390_run0_eq

private def box27686_4_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram390_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram390_left : Option (Grid 12) := box27686_4_gram390_leftRows.map Grid.ofRows
private theorem box27686_4_gram390_left_eq : splitChild? row27686Orientation.signs box27686_4_gram390_run0 0 0 3 7 (47365958713137) false = box27686_4_gram390_left := by decide +kernel

private def box27686_4_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram390_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram390_right : Option (Grid 12) := box27686_4_gram390_rightRows.map Grid.ofRows
private theorem box27686_4_gram390_right_eq : splitChild? row27686Orientation.signs box27686_4_gram390_run0 0 0 3 7 (47365958713137) true = box27686_4_gram390_right := by decide +kernel

private def box27686_4_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram390_left.bind (run row27686Orientation.signs 10 0x8490984084a7807387a1403187a38493a3714371))).map Grid.toRows)
private def box27686_4_gram391_run0 : Option (Grid 12) := box27686_4_gram391_run0Rows.map Grid.ofRows
private theorem box27686_4_gram391_run0_eq : (box27686_4_gram390_left.bind (run row27686Orientation.signs 10 0x8490984084a7807387a1403187a38493a3714371)) = box27686_4_gram391_run0 := by decide +kernel

private theorem box27686_4_gram391_run : box27686_4_gram390_left.bind (run row27686Orientation.signs 10 0x8490984084a7807387a1403187a38493a3714371) = box27686_4_gram391_run0 :=
  box27686_4_gram391_run0_eq

def box27686_4_gram391 : Tree 12 := .close 10 0x8490984084a7807387a1403187a38493a3714371
private theorem box27686_4_gram391_checked : box27686_4_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram390_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram391_run (by decide +kernel)

private def box27686_4_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram390_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_4_gram392_run0 : Option (Grid 12) := box27686_4_gram392_run0Rows.map Grid.ofRows
private theorem box27686_4_gram392_run0_eq : (box27686_4_gram390_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031)) = box27686_4_gram392_run0 := by decide +kernel

private theorem box27686_4_gram392_run : box27686_4_gram390_right.bind (run row27686Orientation.signs 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031) = box27686_4_gram392_run0 :=
  box27686_4_gram392_run0_eq

def box27686_4_gram392 : Tree 12 := .close 17 0xa980a9409840a983a0838473a073807387a1a941a341403187a38493a37143717031
private theorem box27686_4_gram392_checked : box27686_4_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram392_run (by decide +kernel)

def box27686_4_gram390 : Tree 12 := .split 3 0x435154a1a471 3 7 (47365958713137) box27686_4_gram391 box27686_4_gram392
private theorem box27686_4_gram390_checked : box27686_4_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram388_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram390_run box27686_4_gram390_left_eq box27686_4_gram390_right_eq box27686_4_gram391_checked box27686_4_gram392_checked

def box27686_4_gram388 : Tree 12 := .split 1 0x7031 1 10 (39373272796630) box27686_4_gram389 box27686_4_gram390
private theorem box27686_4_gram388_checked : box27686_4_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram387_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram388_run box27686_4_gram388_left_eq box27686_4_gram388_right_eq box27686_4_gram389_checked box27686_4_gram390_checked

private def box27686_4_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram387_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_4_gram393_run0 : Option (Grid 12) := box27686_4_gram393_run0Rows.map Grid.ofRows
private theorem box27686_4_gram393_run0_eq : (box27686_4_gram387_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_4_gram393_run0 := by decide +kernel

private theorem box27686_4_gram393_run : box27686_4_gram387_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_4_gram393_run0 :=
  box27686_4_gram393_run0_eq

def box27686_4_gram393 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_4_gram393_checked : box27686_4_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram387_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram393_run (by decide +kernel)

def box27686_4_gram387 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram388 box27686_4_gram393
private theorem box27686_4_gram387_checked : box27686_4_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram387_run box27686_4_gram387_left_eq box27686_4_gram387_right_eq box27686_4_gram388_checked box27686_4_gram393_checked

def box27686_4_gram381 : Tree 12 := .split 0 0x0 3 7 (35262457621391) box27686_4_gram382 box27686_4_gram387
private theorem box27686_4_gram381_checked : box27686_4_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram380_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram381_run box27686_4_gram381_left_eq box27686_4_gram381_right_eq box27686_4_gram382_checked box27686_4_gram387_checked

private def box27686_4_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram380_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_4_gram394_run0 : Option (Grid 12) := box27686_4_gram394_run0Rows.map Grid.ofRows
private theorem box27686_4_gram394_run0_eq : (box27686_4_gram380_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_4_gram394_run0 := by decide +kernel

private theorem box27686_4_gram394_run : box27686_4_gram380_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_4_gram394_run0 :=
  box27686_4_gram394_run0_eq

private def box27686_4_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram394_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram394_left : Option (Grid 12) := box27686_4_gram394_leftRows.map Grid.ofRows
private theorem box27686_4_gram394_left_eq : splitChild? row27686Orientation.signs box27686_4_gram394_run0 0 0 3 7 (35262457621391) false = box27686_4_gram394_left := by decide +kernel

private def box27686_4_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram394_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram394_right : Option (Grid 12) := box27686_4_gram394_rightRows.map Grid.ofRows
private theorem box27686_4_gram394_right_eq : splitChild? row27686Orientation.signs box27686_4_gram394_run0 0 0 3 7 (35262457621391) true = box27686_4_gram394_right := by decide +kernel

private theorem box27686_4_gram395_run : box27686_4_gram394_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram394_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram394_left

private def box27686_4_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram394_left 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram395_left : Option (Grid 12) := box27686_4_gram395_leftRows.map Grid.ofRows
private theorem box27686_4_gram395_left_eq : splitChild? row27686Orientation.signs box27686_4_gram394_left 0 0 1 7 (-86612758542121) false = box27686_4_gram395_left := by decide +kernel

private def box27686_4_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram394_left 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram395_right : Option (Grid 12) := box27686_4_gram395_rightRows.map Grid.ofRows
private theorem box27686_4_gram395_right_eq : splitChild? row27686Orientation.signs box27686_4_gram394_left 0 0 1 7 (-86612758542121) true = box27686_4_gram395_right := by decide +kernel

private def box27686_4_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram395_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031))).map Grid.toRows)
private def box27686_4_gram396_run0 : Option (Grid 12) := box27686_4_gram396_run0Rows.map Grid.ofRows
private theorem box27686_4_gram396_run0_eq : (box27686_4_gram395_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031)) = box27686_4_gram396_run0 := by decide +kernel

private theorem box27686_4_gram396_run : box27686_4_gram395_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031) = box27686_4_gram396_run0 :=
  box27686_4_gram396_run0_eq

private def box27686_4_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram396_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram396_left : Option (Grid 12) := box27686_4_gram396_leftRows.map Grid.ofRows
private theorem box27686_4_gram396_left_eq : splitChild? row27686Orientation.signs box27686_4_gram396_run0 0 0 1 10 (86612758542120) false = box27686_4_gram396_left := by decide +kernel

private def box27686_4_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram396_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram396_right : Option (Grid 12) := box27686_4_gram396_rightRows.map Grid.ofRows
private theorem box27686_4_gram396_right_eq : splitChild? row27686Orientation.signs box27686_4_gram396_run0 0 0 1 10 (86612758542120) true = box27686_4_gram396_right := by decide +kernel

private def box27686_4_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram396_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_4_gram397_run0 : Option (Grid 12) := box27686_4_gram397_run0Rows.map Grid.ofRows
private theorem box27686_4_gram397_run0_eq : (box27686_4_gram396_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_4_gram397_run0 := by decide +kernel

private theorem box27686_4_gram397_run : box27686_4_gram396_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_4_gram397_run0 :=
  box27686_4_gram397_run0_eq

def box27686_4_gram397 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_4_gram397_checked : box27686_4_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram397_run (by decide +kernel)

private def box27686_4_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram396_right.bind (run row27686Orientation.signs 14 0x9174978391809840847585738473807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_4_gram398_run0 : Option (Grid 12) := box27686_4_gram398_run0Rows.map Grid.ofRows
private theorem box27686_4_gram398_run0_eq : (box27686_4_gram396_right.bind (run row27686Orientation.signs 14 0x9174978391809840847585738473807387a187a375a154a1a471a341)) = box27686_4_gram398_run0 := by decide +kernel

private theorem box27686_4_gram398_run : box27686_4_gram396_right.bind (run row27686Orientation.signs 14 0x9174978391809840847585738473807387a187a375a154a1a471a341) = box27686_4_gram398_run0 :=
  box27686_4_gram398_run0_eq

def box27686_4_gram398 : Tree 12 := .close 14 0x9174978391809840847585738473807387a187a375a154a1a471a341
private theorem box27686_4_gram398_checked : box27686_4_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram396_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram398_run (by decide +kernel)

def box27686_4_gram396 : Tree 12 := .split 6 0x8493437143515471a3717031 1 10 (86612758542120) box27686_4_gram397 box27686_4_gram398
private theorem box27686_4_gram396_checked : box27686_4_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram396_run box27686_4_gram396_left_eq box27686_4_gram396_right_eq box27686_4_gram397_checked box27686_4_gram398_checked

private def box27686_4_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram395_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram399_run0 : Option (Grid 12) := box27686_4_gram399_run0Rows.map Grid.ofRows
private theorem box27686_4_gram399_run0_eq : (box27686_4_gram395_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram399_run0 := by decide +kernel

private theorem box27686_4_gram399_run : box27686_4_gram395_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram399_run0 :=
  box27686_4_gram399_run0_eq

private def box27686_4_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram399_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram399_left : Option (Grid 12) := box27686_4_gram399_leftRows.map Grid.ofRows
private theorem box27686_4_gram399_left_eq : splitChild? row27686Orientation.signs box27686_4_gram399_run0 0 0 1 10 (86612758542120) false = box27686_4_gram399_left := by decide +kernel

private def box27686_4_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram399_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram399_right : Option (Grid 12) := box27686_4_gram399_rightRows.map Grid.ofRows
private theorem box27686_4_gram399_right_eq : splitChild? row27686Orientation.signs box27686_4_gram399_run0 0 0 1 10 (86612758542120) true = box27686_4_gram399_right := by decide +kernel

private def box27686_4_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram399_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_4_gram400_run0 : Option (Grid 12) := box27686_4_gram400_run0Rows.map Grid.ofRows
private theorem box27686_4_gram400_run0_eq : (box27686_4_gram399_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471)) = box27686_4_gram400_run0 := by decide +kernel

private theorem box27686_4_gram400_run : box27686_4_gram399_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471) = box27686_4_gram400_run0 :=
  box27686_4_gram400_run0_eq

def box27686_4_gram400 : Tree 12 := .close 12 0x981091749783807387a19840983084a78173807387a1a471
private theorem box27686_4_gram400_checked : box27686_4_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram400_run (by decide +kernel)

private def box27686_4_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram399_right.bind (run row27686Orientation.signs 32 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174978390839173807387a1809198409174849397838173807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_4_gram401_run0 : Option (Grid 12) := box27686_4_gram401_run0Rows.map Grid.ofRows
private theorem box27686_4_gram401_run0_eq : (box27686_4_gram399_right.bind (run row27686Orientation.signs 32 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174978390839173807387a1809198409174849397838173807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371)) = box27686_4_gram401_run0 := by decide +kernel

private def box27686_4_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram401_run0.bind (run row27686Orientation.signs 19 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174))).map Grid.toRows)
private def box27686_4_gram401_run32 : Option (Grid 12) := box27686_4_gram401_run32Rows.map Grid.ofRows
private theorem box27686_4_gram401_run32_eq : (box27686_4_gram401_run0.bind (run row27686Orientation.signs 19 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174)) = box27686_4_gram401_run32 := by decide +kernel

private theorem box27686_4_gram401_run : box27686_4_gram399_right.bind (run row27686Orientation.signs 51 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174978390839173807387a1809198409174849397838173807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371) = box27686_4_gram401_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174978390839173807387a1809198409174849397838173807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371 box27686_4_gram401_run0_eq (box27686_4_gram401_run32_eq)

def box27686_4_gram401 : Tree 12 := .close 51 0xa980a91090a8a098a08791749783a08390839873807387a18791a0918091a971973181909174978390839173807387a1809198409174849397838173807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371
private theorem box27686_4_gram401_checked : box27686_4_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram399_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram401_run (by decide +kernel)

def box27686_4_gram399 : Tree 12 := .split 2 0x84717031 1 10 (86612758542120) box27686_4_gram400 box27686_4_gram401
private theorem box27686_4_gram399_checked : box27686_4_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram395_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram399_run box27686_4_gram399_left_eq box27686_4_gram399_right_eq box27686_4_gram400_checked box27686_4_gram401_checked

def box27686_4_gram395 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram396 box27686_4_gram399
private theorem box27686_4_gram395_checked : box27686_4_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram395_run box27686_4_gram395_left_eq box27686_4_gram395_right_eq box27686_4_gram396_checked box27686_4_gram399_checked

private theorem box27686_4_gram402_run : box27686_4_gram394_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram394_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram394_right

private def box27686_4_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram394_right 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram402_left : Option (Grid 12) := box27686_4_gram402_leftRows.map Grid.ofRows
private theorem box27686_4_gram402_left_eq : splitChild? row27686Orientation.signs box27686_4_gram394_right 0 0 1 7 (-86612758542121) false = box27686_4_gram402_left := by decide +kernel

private def box27686_4_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram394_right 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram402_right : Option (Grid 12) := box27686_4_gram402_rightRows.map Grid.ofRows
private theorem box27686_4_gram402_right_eq : splitChild? row27686Orientation.signs box27686_4_gram394_right 0 0 1 7 (-86612758542121) true = box27686_4_gram402_right := by decide +kernel

private def box27686_4_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram402_left.bind (run row27686Orientation.signs 11 0x9173974097419140403143714351a941a47154717031))).map Grid.toRows)
private def box27686_4_gram403_run0 : Option (Grid 12) := box27686_4_gram403_run0Rows.map Grid.ofRows
private theorem box27686_4_gram403_run0_eq : (box27686_4_gram402_left.bind (run row27686Orientation.signs 11 0x9173974097419140403143714351a941a47154717031)) = box27686_4_gram403_run0 := by decide +kernel

private theorem box27686_4_gram403_run : box27686_4_gram402_left.bind (run row27686Orientation.signs 11 0x9173974097419140403143714351a941a47154717031) = box27686_4_gram403_run0 :=
  box27686_4_gram403_run0_eq

private def box27686_4_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram403_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram403_left : Option (Grid 12) := box27686_4_gram403_leftRows.map Grid.ofRows
private theorem box27686_4_gram403_left_eq : splitChild? row27686Orientation.signs box27686_4_gram403_run0 0 0 1 10 (86612758542120) false = box27686_4_gram403_left := by decide +kernel

private def box27686_4_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram403_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram403_right : Option (Grid 12) := box27686_4_gram403_rightRows.map Grid.ofRows
private theorem box27686_4_gram403_right_eq : splitChild? row27686Orientation.signs box27686_4_gram403_run0 0 0 1 10 (86612758542120) true = box27686_4_gram403_right := by decide +kernel

private def box27686_4_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram403_left.bind (run row27686Orientation.signs 18 0x10a881978097918790a4a0949174a9839783807387a19871a341a94087a3a073a471a341))).map Grid.toRows)
private def box27686_4_gram404_run0 : Option (Grid 12) := box27686_4_gram404_run0Rows.map Grid.ofRows
private theorem box27686_4_gram404_run0_eq : (box27686_4_gram403_left.bind (run row27686Orientation.signs 18 0x10a881978097918790a4a0949174a9839783807387a19871a341a94087a3a073a471a341)) = box27686_4_gram404_run0 := by decide +kernel

private theorem box27686_4_gram404_run : box27686_4_gram403_left.bind (run row27686Orientation.signs 18 0x10a881978097918790a4a0949174a9839783807387a19871a341a94087a3a073a471a341) = box27686_4_gram404_run0 :=
  box27686_4_gram404_run0_eq

def box27686_4_gram404 : Tree 12 := .close 18 0x10a881978097918790a4a0949174a9839783807387a19871a341a94087a3a073a471a341
private theorem box27686_4_gram404_checked : box27686_4_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram403_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram404_run (by decide +kernel)

private def box27686_4_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram403_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341))).map Grid.toRows)
private def box27686_4_gram405_run0 : Option (Grid 12) := box27686_4_gram405_run0Rows.map Grid.ofRows
private theorem box27686_4_gram405_run0_eq : (box27686_4_gram403_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341)) = box27686_4_gram405_run0 := by decide +kernel

private theorem box27686_4_gram405_run : box27686_4_gram403_right.bind (run row27686Orientation.signs 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341) = box27686_4_gram405_run0 :=
  box27686_4_gram405_run0_eq

def box27686_4_gram405 : Tree 12 := .close 17 0x90a890a4a094a983a073807387a19871a051a341a94087a3a073507375a1a471a341
private theorem box27686_4_gram405_checked : box27686_4_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram403_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram405_run (by decide +kernel)

def box27686_4_gram403 : Tree 12 := .split 11 0x9173974097419140403143714351a941a47154717031 1 10 (86612758542120) box27686_4_gram404 box27686_4_gram405
private theorem box27686_4_gram403_checked : box27686_4_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram402_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram403_run box27686_4_gram403_left_eq box27686_4_gram403_right_eq box27686_4_gram404_checked box27686_4_gram405_checked

private def box27686_4_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram402_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram406_run0 : Option (Grid 12) := box27686_4_gram406_run0Rows.map Grid.ofRows
private theorem box27686_4_gram406_run0_eq : (box27686_4_gram402_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram406_run0 := by decide +kernel

private theorem box27686_4_gram406_run : box27686_4_gram402_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram406_run0 :=
  box27686_4_gram406_run0_eq

private def box27686_4_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram406_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram406_left : Option (Grid 12) := box27686_4_gram406_leftRows.map Grid.ofRows
private theorem box27686_4_gram406_left_eq : splitChild? row27686Orientation.signs box27686_4_gram406_run0 0 0 1 10 (86612758542120) false = box27686_4_gram406_left := by decide +kernel

private def box27686_4_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram406_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram406_right : Option (Grid 12) := box27686_4_gram406_rightRows.map Grid.ofRows
private theorem box27686_4_gram406_right_eq : splitChild? row27686Orientation.signs box27686_4_gram406_run0 0 0 1 10 (86612758542120) true = box27686_4_gram406_right := by decide +kernel

private def box27686_4_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram406_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_4_gram407_run0 : Option (Grid 12) := box27686_4_gram407_run0Rows.map Grid.ofRows
private theorem box27686_4_gram407_run0_eq : (box27686_4_gram406_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_4_gram407_run0 := by decide +kernel

private theorem box27686_4_gram407_run : box27686_4_gram406_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_4_gram407_run0 :=
  box27686_4_gram407_run0_eq

def box27686_4_gram407 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_4_gram407_checked : box27686_4_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram406_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram407_run (by decide +kernel)

private def box27686_4_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram406_right.bind (run row27686Orientation.signs 25 0xa184817487a1a4818471849081909810917497834031984084a584938573807387a154714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_4_gram408_run0 : Option (Grid 12) := box27686_4_gram408_run0Rows.map Grid.ofRows
private theorem box27686_4_gram408_run0_eq : (box27686_4_gram406_right.bind (run row27686Orientation.signs 25 0xa184817487a1a4818471849081909810917497834031984084a584938573807387a154714371437587a375a154a1a471a371)) = box27686_4_gram408_run0 := by decide +kernel

private theorem box27686_4_gram408_run : box27686_4_gram406_right.bind (run row27686Orientation.signs 25 0xa184817487a1a4818471849081909810917497834031984084a584938573807387a154714371437587a375a154a1a471a371) = box27686_4_gram408_run0 :=
  box27686_4_gram408_run0_eq

def box27686_4_gram408 : Tree 12 := .close 25 0xa184817487a1a4818471849081909810917497834031984084a584938573807387a154714371437587a375a154a1a471a371
private theorem box27686_4_gram408_checked : box27686_4_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram406_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram408_run (by decide +kernel)

def box27686_4_gram406 : Tree 12 := .split 2 0x84717031 1 10 (86612758542120) box27686_4_gram407 box27686_4_gram408
private theorem box27686_4_gram406_checked : box27686_4_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram402_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram406_run box27686_4_gram406_left_eq box27686_4_gram406_right_eq box27686_4_gram407_checked box27686_4_gram408_checked

def box27686_4_gram402 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram403 box27686_4_gram406
private theorem box27686_4_gram402_checked : box27686_4_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram402_run box27686_4_gram402_left_eq box27686_4_gram402_right_eq box27686_4_gram403_checked box27686_4_gram406_checked

def box27686_4_gram394 : Tree 12 := .split 1 0x75a1 3 7 (35262457621391) box27686_4_gram395 box27686_4_gram402
private theorem box27686_4_gram394_checked : box27686_4_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram380_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram394_run box27686_4_gram394_left_eq box27686_4_gram394_right_eq box27686_4_gram395_checked box27686_4_gram402_checked

def box27686_4_gram380 : Tree 12 := .split 0 0x0 1 10 (62993015669375) box27686_4_gram381 box27686_4_gram394
theorem box27686_4_gram380_checked : box27686_4_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram379_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram380_run box27686_4_gram380_left_eq box27686_4_gram380_right_eq box27686_4_gram381_checked box27686_4_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
