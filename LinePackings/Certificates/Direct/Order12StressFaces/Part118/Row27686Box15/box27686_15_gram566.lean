module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram566_run : box27686_15_gram565_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram565_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram565_left

private def box27686_15_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram565_left 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram566_left : Option (Grid 12) := box27686_15_gram566_leftRows.map Grid.ofRows
private theorem box27686_15_gram566_left_eq : splitChild? row27686Orientation.signs box27686_15_gram565_left 0 0 1 10 (67952274218334) false = box27686_15_gram566_left := by decide +kernel

private def box27686_15_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram565_left 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram566_right : Option (Grid 12) := box27686_15_gram566_rightRows.map Grid.ofRows
private theorem box27686_15_gram566_right_eq : splitChild? row27686Orientation.signs box27686_15_gram565_left 0 0 1 10 (67952274218334) true = box27686_15_gram566_right := by decide +kernel

private theorem box27686_15_gram567_run : box27686_15_gram566_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram566_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram566_left

private def box27686_15_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram566_left 0 0 3 7 (39420056558376) false).map Grid.toRows)
private def box27686_15_gram567_left : Option (Grid 12) := box27686_15_gram567_leftRows.map Grid.ofRows
private theorem box27686_15_gram567_left_eq : splitChild? row27686Orientation.signs box27686_15_gram566_left 0 0 3 7 (39420056558376) false = box27686_15_gram567_left := by decide +kernel

private def box27686_15_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram566_left 0 0 3 7 (39420056558376) true).map Grid.toRows)
private def box27686_15_gram567_right : Option (Grid 12) := box27686_15_gram567_rightRows.map Grid.ofRows
private theorem box27686_15_gram567_right_eq : splitChild? row27686Orientation.signs box27686_15_gram566_left 0 0 3 7 (39420056558376) true = box27686_15_gram567_right := by decide +kernel

private theorem box27686_15_gram568_run : box27686_15_gram567_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram567_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram567_left

private def box27686_15_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram567_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram568_left : Option (Grid 12) := box27686_15_gram568_leftRows.map Grid.ofRows
private theorem box27686_15_gram568_left_eq : splitChild? row27686Orientation.signs box27686_15_gram567_left 0 0 1 7 (-91084123580941) false = box27686_15_gram568_left := by decide +kernel

private def box27686_15_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram567_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram568_right : Option (Grid 12) := box27686_15_gram568_rightRows.map Grid.ofRows
private theorem box27686_15_gram568_right_eq : splitChild? row27686Orientation.signs box27686_15_gram567_left 0 0 1 7 (-91084123580941) true = box27686_15_gram568_right := by decide +kernel

private def box27686_15_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram568_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_15_gram569_run0 : Option (Grid 12) := box27686_15_gram569_run0Rows.map Grid.ofRows
private theorem box27686_15_gram569_run0_eq : (box27686_15_gram568_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_15_gram569_run0 := by decide +kernel

private theorem box27686_15_gram569_run : box27686_15_gram568_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_15_gram569_run0 :=
  box27686_15_gram569_run0_eq

private def box27686_15_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram569_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram569_left : Option (Grid 12) := box27686_15_gram569_leftRows.map Grid.ofRows
private theorem box27686_15_gram569_left_eq : splitChild? row27686Orientation.signs box27686_15_gram569_run0 0 0 1 10 (44820424855727) false = box27686_15_gram569_left := by decide +kernel

private def box27686_15_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram569_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram569_right : Option (Grid 12) := box27686_15_gram569_rightRows.map Grid.ofRows
private theorem box27686_15_gram569_right_eq : splitChild? row27686Orientation.signs box27686_15_gram569_run0 0 0 1 10 (44820424855727) true = box27686_15_gram569_right := by decide +kernel

private def box27686_15_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram569_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_15_gram570_run0 : Option (Grid 12) := box27686_15_gram570_run0Rows.map Grid.ofRows
private theorem box27686_15_gram570_run0_eq : (box27686_15_gram569_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram570_run0 := by decide +kernel

private theorem box27686_15_gram570_run : box27686_15_gram569_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram570_run0 :=
  box27686_15_gram570_run0_eq

private def box27686_15_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram570_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram570_left : Option (Grid 12) := box27686_15_gram570_leftRows.map Grid.ofRows
private theorem box27686_15_gram570_left_eq : splitChild? row27686Orientation.signs box27686_15_gram570_run0 0 0 3 7 (27468391284405) false = box27686_15_gram570_left := by decide +kernel

private def box27686_15_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram570_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram570_right : Option (Grid 12) := box27686_15_gram570_rightRows.map Grid.ofRows
private theorem box27686_15_gram570_right_eq : splitChild? row27686Orientation.signs box27686_15_gram570_run0 0 0 3 7 (27468391284405) true = box27686_15_gram570_right := by decide +kernel

private def box27686_15_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram570_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram571_run0 : Option (Grid 12) := box27686_15_gram571_run0Rows.map Grid.ofRows
private theorem box27686_15_gram571_run0_eq : (box27686_15_gram570_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_15_gram571_run0 := by decide +kernel

private theorem box27686_15_gram571_run : box27686_15_gram570_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_15_gram571_run0 :=
  box27686_15_gram571_run0_eq

def box27686_15_gram571 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_15_gram571_checked : box27686_15_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram570_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram571_run (by decide +kernel)

private def box27686_15_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram570_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram572_run0 : Option (Grid 12) := box27686_15_gram572_run0Rows.map Grid.ofRows
private theorem box27686_15_gram572_run0_eq : (box27686_15_gram570_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_15_gram572_run0 := by decide +kernel

private theorem box27686_15_gram572_run : box27686_15_gram570_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_15_gram572_run0 :=
  box27686_15_gram572_run0_eq

def box27686_15_gram572 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_15_gram572_checked : box27686_15_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram570_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram572_run (by decide +kernel)

def box27686_15_gram570 : Tree 12 := .split 1 0xa471 3 7 (27468391284405) box27686_15_gram571 box27686_15_gram572
private theorem box27686_15_gram570_checked : box27686_15_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram569_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram570_run box27686_15_gram570_left_eq box27686_15_gram570_right_eq box27686_15_gram571_checked box27686_15_gram572_checked

private def box27686_15_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram569_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_15_gram573_run0 : Option (Grid 12) := box27686_15_gram573_run0Rows.map Grid.ofRows
private theorem box27686_15_gram573_run0_eq : (box27686_15_gram569_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_15_gram573_run0 := by decide +kernel

private theorem box27686_15_gram573_run : box27686_15_gram569_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_15_gram573_run0 :=
  box27686_15_gram573_run0_eq

private def box27686_15_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram573_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram573_left : Option (Grid 12) := box27686_15_gram573_leftRows.map Grid.ofRows
private theorem box27686_15_gram573_left_eq : splitChild? row27686Orientation.signs box27686_15_gram573_run0 0 0 3 7 (27468391284405) false = box27686_15_gram573_left := by decide +kernel

private def box27686_15_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram573_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram573_right : Option (Grid 12) := box27686_15_gram573_rightRows.map Grid.ofRows
private theorem box27686_15_gram573_right_eq : splitChild? row27686Orientation.signs box27686_15_gram573_run0 0 0 3 7 (27468391284405) true = box27686_15_gram573_right := by decide +kernel

private def box27686_15_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram573_left.bind (run row27686Orientation.signs 13 0x874184909840981084a78073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_15_gram574_run0 : Option (Grid 12) := box27686_15_gram574_run0Rows.map Grid.ofRows
private theorem box27686_15_gram574_run0_eq : (box27686_15_gram573_left.bind (run row27686Orientation.signs 13 0x874184909840981084a78073914387a14371437587a3a3717031)) = box27686_15_gram574_run0 := by decide +kernel

private theorem box27686_15_gram574_run : box27686_15_gram573_left.bind (run row27686Orientation.signs 13 0x874184909840981084a78073914387a14371437587a3a3717031) = box27686_15_gram574_run0 :=
  box27686_15_gram574_run0_eq

def box27686_15_gram574 : Tree 12 := .close 13 0x874184909840981084a78073914387a14371437587a3a3717031
private theorem box27686_15_gram574_checked : box27686_15_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram574_run (by decide +kernel)

private def box27686_15_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram573_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram575_run0 : Option (Grid 12) := box27686_15_gram575_run0Rows.map Grid.ofRows
private theorem box27686_15_gram575_run0_eq : (box27686_15_gram573_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_15_gram575_run0 := by decide +kernel

private theorem box27686_15_gram575_run : box27686_15_gram573_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_15_gram575_run0 :=
  box27686_15_gram575_run0_eq

def box27686_15_gram575 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_15_gram575_checked : box27686_15_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram575_run (by decide +kernel)

def box27686_15_gram573 : Tree 12 := .split 3 0x75a154a1a471 3 7 (27468391284405) box27686_15_gram574 box27686_15_gram575
private theorem box27686_15_gram573_checked : box27686_15_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram569_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram573_run box27686_15_gram573_left_eq box27686_15_gram573_right_eq box27686_15_gram574_checked box27686_15_gram575_checked

def box27686_15_gram569 : Tree 12 := .split 1 0x8471 1 10 (44820424855727) box27686_15_gram570 box27686_15_gram573
private theorem box27686_15_gram569_checked : box27686_15_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram569_run box27686_15_gram569_left_eq box27686_15_gram569_right_eq box27686_15_gram570_checked box27686_15_gram573_checked

private def box27686_15_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram568_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_15_gram576_run0 : Option (Grid 12) := box27686_15_gram576_run0Rows.map Grid.ofRows
private theorem box27686_15_gram576_run0_eq : (box27686_15_gram568_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_15_gram576_run0 := by decide +kernel

private theorem box27686_15_gram576_run : box27686_15_gram568_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_15_gram576_run0 :=
  box27686_15_gram576_run0_eq

private def box27686_15_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram576_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram576_left : Option (Grid 12) := box27686_15_gram576_leftRows.map Grid.ofRows
private theorem box27686_15_gram576_left_eq : splitChild? row27686Orientation.signs box27686_15_gram576_run0 0 0 1 10 (44820424855727) false = box27686_15_gram576_left := by decide +kernel

private def box27686_15_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram576_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram576_right : Option (Grid 12) := box27686_15_gram576_rightRows.map Grid.ofRows
private theorem box27686_15_gram576_right_eq : splitChild? row27686Orientation.signs box27686_15_gram576_run0 0 0 1 10 (44820424855727) true = box27686_15_gram576_right := by decide +kernel

private def box27686_15_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram576_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_15_gram577_run0 : Option (Grid 12) := box27686_15_gram577_run0Rows.map Grid.ofRows
private theorem box27686_15_gram577_run0_eq : (box27686_15_gram576_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_15_gram577_run0 := by decide +kernel

private theorem box27686_15_gram577_run : box27686_15_gram576_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_15_gram577_run0 :=
  box27686_15_gram577_run0_eq

def box27686_15_gram577 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_15_gram577_checked : box27686_15_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram577_run (by decide +kernel)

private def box27686_15_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram576_right.bind (run row27686Orientation.signs 9 0x9174978397419180984084a7807387a1a471))).map Grid.toRows)
private def box27686_15_gram578_run0 : Option (Grid 12) := box27686_15_gram578_run0Rows.map Grid.ofRows
private theorem box27686_15_gram578_run0_eq : (box27686_15_gram576_right.bind (run row27686Orientation.signs 9 0x9174978397419180984084a7807387a1a471)) = box27686_15_gram578_run0 := by decide +kernel

private theorem box27686_15_gram578_run : box27686_15_gram576_right.bind (run row27686Orientation.signs 9 0x9174978397419180984084a7807387a1a471) = box27686_15_gram578_run0 :=
  box27686_15_gram578_run0_eq

def box27686_15_gram578 : Tree 12 := .close 9 0x9174978397419180984084a7807387a1a471
private theorem box27686_15_gram578_checked : box27686_15_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram578_run (by decide +kernel)

def box27686_15_gram576 : Tree 12 := .split 2 0x84717031 1 10 (44820424855727) box27686_15_gram577 box27686_15_gram578
private theorem box27686_15_gram576_checked : box27686_15_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram576_run box27686_15_gram576_left_eq box27686_15_gram576_right_eq box27686_15_gram577_checked box27686_15_gram578_checked

def box27686_15_gram568 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram569 box27686_15_gram576
private theorem box27686_15_gram568_checked : box27686_15_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram568_run box27686_15_gram568_left_eq box27686_15_gram568_right_eq box27686_15_gram569_checked box27686_15_gram576_checked

private theorem box27686_15_gram579_run : box27686_15_gram567_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram567_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram567_right

private def box27686_15_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram567_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram579_left : Option (Grid 12) := box27686_15_gram579_leftRows.map Grid.ofRows
private theorem box27686_15_gram579_left_eq : splitChild? row27686Orientation.signs box27686_15_gram567_right 0 0 1 7 (-91084123580941) false = box27686_15_gram579_left := by decide +kernel

private def box27686_15_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram567_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram579_right : Option (Grid 12) := box27686_15_gram579_rightRows.map Grid.ofRows
private theorem box27686_15_gram579_right_eq : splitChild? row27686Orientation.signs box27686_15_gram567_right 0 0 1 7 (-91084123580941) true = box27686_15_gram579_right := by decide +kernel

private def box27686_15_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram579_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_15_gram580_run0 : Option (Grid 12) := box27686_15_gram580_run0Rows.map Grid.ofRows
private theorem box27686_15_gram580_run0_eq : (box27686_15_gram579_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_15_gram580_run0 := by decide +kernel

private theorem box27686_15_gram580_run : box27686_15_gram579_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_15_gram580_run0 :=
  box27686_15_gram580_run0_eq

private def box27686_15_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram580_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram580_left : Option (Grid 12) := box27686_15_gram580_leftRows.map Grid.ofRows
private theorem box27686_15_gram580_left_eq : splitChild? row27686Orientation.signs box27686_15_gram580_run0 0 0 1 10 (44820424855727) false = box27686_15_gram580_left := by decide +kernel

private def box27686_15_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram580_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram580_right : Option (Grid 12) := box27686_15_gram580_rightRows.map Grid.ofRows
private theorem box27686_15_gram580_right_eq : splitChild? row27686Orientation.signs box27686_15_gram580_run0 0 0 1 10 (44820424855727) true = box27686_15_gram580_right := by decide +kernel

private def box27686_15_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram580_left.bind (run row27686Orientation.signs 2 0xa471a341))).map Grid.toRows)
private def box27686_15_gram581_run0 : Option (Grid 12) := box27686_15_gram581_run0Rows.map Grid.ofRows
private theorem box27686_15_gram581_run0_eq : (box27686_15_gram580_left.bind (run row27686Orientation.signs 2 0xa471a341)) = box27686_15_gram581_run0 := by decide +kernel

private theorem box27686_15_gram581_run : box27686_15_gram580_left.bind (run row27686Orientation.signs 2 0xa471a341) = box27686_15_gram581_run0 :=
  box27686_15_gram581_run0_eq

private def box27686_15_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram581_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram581_left : Option (Grid 12) := box27686_15_gram581_leftRows.map Grid.ofRows
private theorem box27686_15_gram581_left_eq : splitChild? row27686Orientation.signs box27686_15_gram581_run0 0 0 3 7 (51371721832347) false = box27686_15_gram581_left := by decide +kernel

private def box27686_15_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram581_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram581_right : Option (Grid 12) := box27686_15_gram581_rightRows.map Grid.ofRows
private theorem box27686_15_gram581_right_eq : splitChild? row27686Orientation.signs box27686_15_gram581_run0 0 0 3 7 (51371721832347) true = box27686_15_gram581_right := by decide +kernel

private def box27686_15_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram581_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram582_run0 : Option (Grid 12) := box27686_15_gram582_run0Rows.map Grid.ofRows
private theorem box27686_15_gram582_run0_eq : (box27686_15_gram581_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_15_gram582_run0 := by decide +kernel

private theorem box27686_15_gram582_run : box27686_15_gram581_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_15_gram582_run0 :=
  box27686_15_gram582_run0_eq

def box27686_15_gram582 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_15_gram582_checked : box27686_15_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram582_run (by decide +kernel)

private def box27686_15_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram581_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram583_run0 : Option (Grid 12) := box27686_15_gram583_run0Rows.map Grid.ofRows
private theorem box27686_15_gram583_run0_eq : (box27686_15_gram581_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031)) = box27686_15_gram583_run0 := by decide +kernel

private theorem box27686_15_gram583_run : box27686_15_gram581_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031) = box27686_15_gram583_run0 :=
  box27686_15_gram583_run0_eq

def box27686_15_gram583 : Tree 12 := .close 8 0x8490984084a7807387a187a3a3717031
private theorem box27686_15_gram583_checked : box27686_15_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram583_run (by decide +kernel)

def box27686_15_gram581 : Tree 12 := .split 2 0xa471a341 3 7 (51371721832347) box27686_15_gram582 box27686_15_gram583
private theorem box27686_15_gram581_checked : box27686_15_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram580_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram581_run box27686_15_gram581_left_eq box27686_15_gram581_right_eq box27686_15_gram582_checked box27686_15_gram583_checked

private def box27686_15_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram580_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_15_gram584_run0 : Option (Grid 12) := box27686_15_gram584_run0Rows.map Grid.ofRows
private theorem box27686_15_gram584_run0_eq : (box27686_15_gram580_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_15_gram584_run0 := by decide +kernel

private theorem box27686_15_gram584_run : box27686_15_gram580_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_15_gram584_run0 :=
  box27686_15_gram584_run0_eq

private def box27686_15_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram584_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram584_left : Option (Grid 12) := box27686_15_gram584_leftRows.map Grid.ofRows
private theorem box27686_15_gram584_left_eq : splitChild? row27686Orientation.signs box27686_15_gram584_run0 0 0 3 7 (51371721832347) false = box27686_15_gram584_left := by decide +kernel

private def box27686_15_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram584_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram584_right : Option (Grid 12) := box27686_15_gram584_rightRows.map Grid.ofRows
private theorem box27686_15_gram584_right_eq : splitChild? row27686Orientation.signs box27686_15_gram584_run0 0 0 3 7 (51371721832347) true = box27686_15_gram584_right := by decide +kernel

private def box27686_15_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram584_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_15_gram585_run0 : Option (Grid 12) := box27686_15_gram585_run0Rows.map Grid.ofRows
private theorem box27686_15_gram585_run0_eq : (box27686_15_gram584_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031)) = box27686_15_gram585_run0 := by decide +kernel

private theorem box27686_15_gram585_run : box27686_15_gram584_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031) = box27686_15_gram585_run0 :=
  box27686_15_gram585_run0_eq

def box27686_15_gram585 : Tree 12 := .close 13 0x84a084909830a083a073807387a1a341403187a3a37143717031
private theorem box27686_15_gram585_checked : box27686_15_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram585_run (by decide +kernel)

private def box27686_15_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram584_right.bind (run row27686Orientation.signs 9 0x8741849098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram586_run0 : Option (Grid 12) := box27686_15_gram586_run0Rows.map Grid.ofRows
private theorem box27686_15_gram586_run0_eq : (box27686_15_gram584_right.bind (run row27686Orientation.signs 9 0x8741849098308173807387a187a3a3717031)) = box27686_15_gram586_run0 := by decide +kernel

private theorem box27686_15_gram586_run : box27686_15_gram584_right.bind (run row27686Orientation.signs 9 0x8741849098308173807387a187a3a3717031) = box27686_15_gram586_run0 :=
  box27686_15_gram586_run0_eq

def box27686_15_gram586 : Tree 12 := .close 9 0x8741849098308173807387a187a3a3717031
private theorem box27686_15_gram586_checked : box27686_15_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram584_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram586_run (by decide +kernel)

def box27686_15_gram584 : Tree 12 := .split 3 0x435154a1a471 3 7 (51371721832347) box27686_15_gram585 box27686_15_gram586
private theorem box27686_15_gram584_checked : box27686_15_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram580_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram584_run box27686_15_gram584_left_eq box27686_15_gram584_right_eq box27686_15_gram585_checked box27686_15_gram586_checked

def box27686_15_gram580 : Tree 12 := .split 3 0xa47184714371 1 10 (44820424855727) box27686_15_gram581 box27686_15_gram584
private theorem box27686_15_gram580_checked : box27686_15_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram580_run box27686_15_gram580_left_eq box27686_15_gram580_right_eq box27686_15_gram581_checked box27686_15_gram584_checked

private def box27686_15_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram579_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_15_gram587_run0 : Option (Grid 12) := box27686_15_gram587_run0Rows.map Grid.ofRows
private theorem box27686_15_gram587_run0_eq : (box27686_15_gram579_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_15_gram587_run0 := by decide +kernel

private theorem box27686_15_gram587_run : box27686_15_gram579_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_15_gram587_run0 :=
  box27686_15_gram587_run0_eq

private def box27686_15_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram587_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram587_left : Option (Grid 12) := box27686_15_gram587_leftRows.map Grid.ofRows
private theorem box27686_15_gram587_left_eq : splitChild? row27686Orientation.signs box27686_15_gram587_run0 0 0 1 10 (44820424855727) false = box27686_15_gram587_left := by decide +kernel

private def box27686_15_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram587_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram587_right : Option (Grid 12) := box27686_15_gram587_rightRows.map Grid.ofRows
private theorem box27686_15_gram587_right_eq : splitChild? row27686Orientation.signs box27686_15_gram587_run0 0 0 1 10 (44820424855727) true = box27686_15_gram587_right := by decide +kernel

private def box27686_15_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram587_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_15_gram588_run0 : Option (Grid 12) := box27686_15_gram588_run0Rows.map Grid.ofRows
private theorem box27686_15_gram588_run0_eq : (box27686_15_gram587_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_15_gram588_run0 := by decide +kernel

private theorem box27686_15_gram588_run : box27686_15_gram587_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_15_gram588_run0 :=
  box27686_15_gram588_run0_eq

def box27686_15_gram588 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_15_gram588_checked : box27686_15_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram587_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram588_run (by decide +kernel)

private def box27686_15_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram587_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_15_gram589_run0 : Option (Grid 12) := box27686_15_gram589_run0Rows.map Grid.ofRows
private theorem box27686_15_gram589_run0_eq : (box27686_15_gram587_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_15_gram589_run0 := by decide +kernel

private theorem box27686_15_gram589_run : box27686_15_gram587_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_15_gram589_run0 :=
  box27686_15_gram589_run0_eq

def box27686_15_gram589 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_15_gram589_checked : box27686_15_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram587_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram589_run (by decide +kernel)

def box27686_15_gram587 : Tree 12 := .split 2 0x84717031 1 10 (44820424855727) box27686_15_gram588 box27686_15_gram589
private theorem box27686_15_gram587_checked : box27686_15_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram587_run box27686_15_gram587_left_eq box27686_15_gram587_right_eq box27686_15_gram588_checked box27686_15_gram589_checked

def box27686_15_gram579 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram580 box27686_15_gram587
private theorem box27686_15_gram579_checked : box27686_15_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram579_run box27686_15_gram579_left_eq box27686_15_gram579_right_eq box27686_15_gram580_checked box27686_15_gram587_checked

def box27686_15_gram567 : Tree 12 := .split 0 0x0 3 7 (39420056558376) box27686_15_gram568 box27686_15_gram579
private theorem box27686_15_gram567_checked : box27686_15_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram567_run box27686_15_gram567_left_eq box27686_15_gram567_right_eq box27686_15_gram568_checked box27686_15_gram579_checked

private theorem box27686_15_gram590_run : box27686_15_gram566_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram566_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram566_right

private def box27686_15_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram566_right 0 0 3 7 (39420056558376) false).map Grid.toRows)
private def box27686_15_gram590_left : Option (Grid 12) := box27686_15_gram590_leftRows.map Grid.ofRows
private theorem box27686_15_gram590_left_eq : splitChild? row27686Orientation.signs box27686_15_gram566_right 0 0 3 7 (39420056558376) false = box27686_15_gram590_left := by decide +kernel

private def box27686_15_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram566_right 0 0 3 7 (39420056558376) true).map Grid.toRows)
private def box27686_15_gram590_right : Option (Grid 12) := box27686_15_gram590_rightRows.map Grid.ofRows
private theorem box27686_15_gram590_right_eq : splitChild? row27686Orientation.signs box27686_15_gram566_right 0 0 3 7 (39420056558376) true = box27686_15_gram590_right := by decide +kernel

private theorem box27686_15_gram591_run : box27686_15_gram590_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram590_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram590_left

private def box27686_15_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram590_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram591_left : Option (Grid 12) := box27686_15_gram591_leftRows.map Grid.ofRows
private theorem box27686_15_gram591_left_eq : splitChild? row27686Orientation.signs box27686_15_gram590_left 0 0 1 7 (-91084123580941) false = box27686_15_gram591_left := by decide +kernel

private def box27686_15_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram590_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram591_right : Option (Grid 12) := box27686_15_gram591_rightRows.map Grid.ofRows
private theorem box27686_15_gram591_right_eq : splitChild? row27686Orientation.signs box27686_15_gram590_left 0 0 1 7 (-91084123580941) true = box27686_15_gram591_right := by decide +kernel

private def box27686_15_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram591_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031))).map Grid.toRows)
private def box27686_15_gram592_run0 : Option (Grid 12) := box27686_15_gram592_run0Rows.map Grid.ofRows
private theorem box27686_15_gram592_run0_eq : (box27686_15_gram591_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031)) = box27686_15_gram592_run0 := by decide +kernel

private theorem box27686_15_gram592_run : box27686_15_gram591_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031) = box27686_15_gram592_run0 :=
  box27686_15_gram592_run0_eq

private def box27686_15_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram592_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram592_left : Option (Grid 12) := box27686_15_gram592_leftRows.map Grid.ofRows
private theorem box27686_15_gram592_left_eq : splitChild? row27686Orientation.signs box27686_15_gram592_run0 0 0 1 10 (91084123580941) false = box27686_15_gram592_left := by decide +kernel

private def box27686_15_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram592_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram592_right : Option (Grid 12) := box27686_15_gram592_rightRows.map Grid.ofRows
private theorem box27686_15_gram592_right_eq : splitChild? row27686Orientation.signs box27686_15_gram592_run0 0 0 1 10 (91084123580941) true = box27686_15_gram592_right := by decide +kernel

private def box27686_15_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram592_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341))).map Grid.toRows)
private def box27686_15_gram593_run0 : Option (Grid 12) := box27686_15_gram593_run0Rows.map Grid.ofRows
private theorem box27686_15_gram593_run0_eq : (box27686_15_gram592_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341)) = box27686_15_gram593_run0 := by decide +kernel

private theorem box27686_15_gram593_run : box27686_15_gram592_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341) = box27686_15_gram593_run0 :=
  box27686_15_gram593_run0_eq

def box27686_15_gram593 : Tree 12 := .close 10 0x81748490984084a7807387a187a3a471a371a341
private theorem box27686_15_gram593_checked : box27686_15_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram592_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram593_run (by decide +kernel)

private def box27686_15_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram592_right.bind (run row27686Orientation.signs 17 0x71a8817487a18741849081909810917497838471984084a7807387a187a3a341a471))).map Grid.toRows)
private def box27686_15_gram594_run0 : Option (Grid 12) := box27686_15_gram594_run0Rows.map Grid.ofRows
private theorem box27686_15_gram594_run0_eq : (box27686_15_gram592_right.bind (run row27686Orientation.signs 17 0x71a8817487a18741849081909810917497838471984084a7807387a187a3a341a471)) = box27686_15_gram594_run0 := by decide +kernel

private theorem box27686_15_gram594_run : box27686_15_gram592_right.bind (run row27686Orientation.signs 17 0x71a8817487a18741849081909810917497838471984084a7807387a187a3a341a471) = box27686_15_gram594_run0 :=
  box27686_15_gram594_run0_eq

def box27686_15_gram594 : Tree 12 := .close 17 0x71a8817487a18741849081909810917497838471984084a7807387a187a3a341a471
private theorem box27686_15_gram594_checked : box27686_15_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram592_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram594_run (by decide +kernel)

def box27686_15_gram592 : Tree 12 := .split 7 0x4031849343714351547175a17031 1 10 (91084123580941) box27686_15_gram593 box27686_15_gram594
private theorem box27686_15_gram592_checked : box27686_15_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram591_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram592_run box27686_15_gram592_left_eq box27686_15_gram592_right_eq box27686_15_gram593_checked box27686_15_gram594_checked

private def box27686_15_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram591_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_15_gram595_run0 : Option (Grid 12) := box27686_15_gram595_run0Rows.map Grid.ofRows
private theorem box27686_15_gram595_run0_eq : (box27686_15_gram591_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_15_gram595_run0 := by decide +kernel

private theorem box27686_15_gram595_run : box27686_15_gram591_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_15_gram595_run0 :=
  box27686_15_gram595_run0_eq

private def box27686_15_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram595_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram595_left : Option (Grid 12) := box27686_15_gram595_leftRows.map Grid.ofRows
private theorem box27686_15_gram595_left_eq : splitChild? row27686Orientation.signs box27686_15_gram595_run0 0 0 1 10 (91084123580941) false = box27686_15_gram595_left := by decide +kernel

private def box27686_15_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram595_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram595_right : Option (Grid 12) := box27686_15_gram595_rightRows.map Grid.ofRows
private theorem box27686_15_gram595_right_eq : splitChild? row27686Orientation.signs box27686_15_gram595_run0 0 0 1 10 (91084123580941) true = box27686_15_gram595_right := by decide +kernel

private def box27686_15_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram595_left.bind (run row27686Orientation.signs 27 0x91749783917397a187a1a981a97181909180981091749783807387a1984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram596_run0 : Option (Grid 12) := box27686_15_gram596_run0Rows.map Grid.ofRows
private theorem box27686_15_gram596_run0_eq : (box27686_15_gram595_left.bind (run row27686Orientation.signs 27 0x91749783917397a187a1a981a97181909180981091749783807387a1984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_15_gram596_run0 := by decide +kernel

private theorem box27686_15_gram596_run : box27686_15_gram595_left.bind (run row27686Orientation.signs 27 0x91749783917397a187a1a981a97181909180981091749783807387a1984084a784938173807387a14371437587a375a154a1a471a371) = box27686_15_gram596_run0 :=
  box27686_15_gram596_run0_eq

def box27686_15_gram596 : Tree 12 := .close 27 0x91749783917397a187a1a981a97181909180981091749783807387a1984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_15_gram596_checked : box27686_15_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram595_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram596_run (by decide +kernel)

private def box27686_15_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram595_right.bind (run row27686Orientation.signs 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram597_run0 : Option (Grid 12) := box27686_15_gram597_run0Rows.map Grid.ofRows
private theorem box27686_15_gram597_run0_eq : (box27686_15_gram595_right.bind (run row27686Orientation.signs 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371)) = box27686_15_gram597_run0 := by decide +kernel

private theorem box27686_15_gram597_run : box27686_15_gram595_right.bind (run row27686Orientation.signs 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371) = box27686_15_gram597_run0 :=
  box27686_15_gram597_run0_eq

private def box27686_15_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram597_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram597_left : Option (Grid 12) := box27686_15_gram597_leftRows.map Grid.ofRows
private theorem box27686_15_gram597_left_eq : splitChild? row27686Orientation.signs box27686_15_gram597_run0 0 0 3 7 (27468391284405) false = box27686_15_gram597_left := by decide +kernel

private def box27686_15_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram597_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram597_right : Option (Grid 12) := box27686_15_gram597_rightRows.map Grid.ofRows
private theorem box27686_15_gram597_right_eq : splitChild? row27686Orientation.signs box27686_15_gram597_run0 0 0 3 7 (27468391284405) true = box27686_15_gram597_right := by decide +kernel

private def box27686_15_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram597_left.bind (run row27686Orientation.signs 32 0xa9719731a980a098719491749783a083908398739173a073807387a18091a981a971a371a341973171949174819397839873917387a197319174819397839873917387a19731981091749783817387a19810917497838173807343717031))).map Grid.toRows)
private def box27686_15_gram598_run0 : Option (Grid 12) := box27686_15_gram598_run0Rows.map Grid.ofRows
private theorem box27686_15_gram598_run0_eq : (box27686_15_gram597_left.bind (run row27686Orientation.signs 32 0xa9719731a980a098719491749783a083908398739173a073807387a18091a981a971a371a341973171949174819397839873917387a197319174819397839873917387a19731981091749783817387a19810917497838173807343717031)) = box27686_15_gram598_run0 := by decide +kernel

private def box27686_15_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram598_run0.bind (run row27686Orientation.signs 15 0xa9719731a980a098719491749783a083908398739173a073807387a18091))).map Grid.toRows)
private def box27686_15_gram598_run32 : Option (Grid 12) := box27686_15_gram598_run32Rows.map Grid.ofRows
private theorem box27686_15_gram598_run32_eq : (box27686_15_gram598_run0.bind (run row27686Orientation.signs 15 0xa9719731a980a098719491749783a083908398739173a073807387a18091)) = box27686_15_gram598_run32 := by decide +kernel

private theorem box27686_15_gram598_run : box27686_15_gram597_left.bind (run row27686Orientation.signs 47 0xa9719731a980a098719491749783a083908398739173a073807387a18091a981a971a371a341973171949174819397839873917387a197319174819397839873917387a19731981091749783817387a19810917497838173807343717031) = box27686_15_gram598_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa9719731a980a098719491749783a083908398739173a073807387a18091a981a971a371a341973171949174819397839873917387a197319174819397839873917387a19731981091749783817387a19810917497838173807343717031 box27686_15_gram598_run0_eq (box27686_15_gram598_run32_eq)

def box27686_15_gram598 : Tree 12 := .close 47 0xa9719731a980a098719491749783a083908398739173a073807387a18091a981a971a371a341973171949174819397839873917387a197319174819397839873917387a19731981091749783817387a19810917497838173807343717031
private theorem box27686_15_gram598_checked : box27686_15_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram598_run (by decide +kernel)

private def box27686_15_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram597_right.bind (run row27686Orientation.signs 25 0xa8718741849081909810719491749783807387a1809190318193987391739731917497834031981091749783807343717031))).map Grid.toRows)
private def box27686_15_gram599_run0 : Option (Grid 12) := box27686_15_gram599_run0Rows.map Grid.ofRows
private theorem box27686_15_gram599_run0_eq : (box27686_15_gram597_right.bind (run row27686Orientation.signs 25 0xa8718741849081909810719491749783807387a1809190318193987391739731917497834031981091749783807343717031)) = box27686_15_gram599_run0 := by decide +kernel

private theorem box27686_15_gram599_run : box27686_15_gram597_right.bind (run row27686Orientation.signs 25 0xa8718741849081909810719491749783807387a1809190318193987391739731917497834031981091749783807343717031) = box27686_15_gram599_run0 :=
  box27686_15_gram599_run0_eq

def box27686_15_gram599 : Tree 12 := .close 25 0xa8718741849081909810719491749783807387a1809190318193987391739731917497834031981091749783807343717031
private theorem box27686_15_gram599_checked : box27686_15_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram597_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram599_run (by decide +kernel)

def box27686_15_gram597 : Tree 12 := .split 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371 3 7 (27468391284405) box27686_15_gram598 box27686_15_gram599
private theorem box27686_15_gram597_checked : box27686_15_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram597_run box27686_15_gram597_left_eq box27686_15_gram597_right_eq box27686_15_gram598_checked box27686_15_gram599_checked

def box27686_15_gram595 : Tree 12 := .split 1 0x7031 1 10 (91084123580941) box27686_15_gram596 box27686_15_gram597
private theorem box27686_15_gram595_checked : box27686_15_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram591_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram595_run box27686_15_gram595_left_eq box27686_15_gram595_right_eq box27686_15_gram596_checked box27686_15_gram597_checked

def box27686_15_gram591 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram592 box27686_15_gram595
private theorem box27686_15_gram591_checked : box27686_15_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram590_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram591_run box27686_15_gram591_left_eq box27686_15_gram591_right_eq box27686_15_gram592_checked box27686_15_gram595_checked

private theorem box27686_15_gram600_run : box27686_15_gram590_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram590_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram590_right

private def box27686_15_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram590_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram600_left : Option (Grid 12) := box27686_15_gram600_leftRows.map Grid.ofRows
private theorem box27686_15_gram600_left_eq : splitChild? row27686Orientation.signs box27686_15_gram590_right 0 0 1 7 (-91084123580941) false = box27686_15_gram600_left := by decide +kernel

private def box27686_15_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram590_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram600_right : Option (Grid 12) := box27686_15_gram600_rightRows.map Grid.ofRows
private theorem box27686_15_gram600_right_eq : splitChild? row27686Orientation.signs box27686_15_gram590_right 0 0 1 7 (-91084123580941) true = box27686_15_gram600_right := by decide +kernel

private def box27686_15_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram600_left.bind (run row27686Orientation.signs 4 0x97419173a4717031))).map Grid.toRows)
private def box27686_15_gram601_run0 : Option (Grid 12) := box27686_15_gram601_run0Rows.map Grid.ofRows
private theorem box27686_15_gram601_run0_eq : (box27686_15_gram600_left.bind (run row27686Orientation.signs 4 0x97419173a4717031)) = box27686_15_gram601_run0 := by decide +kernel

private theorem box27686_15_gram601_run : box27686_15_gram600_left.bind (run row27686Orientation.signs 4 0x97419173a4717031) = box27686_15_gram601_run0 :=
  box27686_15_gram601_run0_eq

private def box27686_15_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram601_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram601_left : Option (Grid 12) := box27686_15_gram601_leftRows.map Grid.ofRows
private theorem box27686_15_gram601_left_eq : splitChild? row27686Orientation.signs box27686_15_gram601_run0 0 0 1 10 (91084123580941) false = box27686_15_gram601_left := by decide +kernel

private def box27686_15_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram601_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram601_right : Option (Grid 12) := box27686_15_gram601_rightRows.map Grid.ofRows
private theorem box27686_15_gram601_right_eq : splitChild? row27686Orientation.signs box27686_15_gram601_run0 0 0 1 10 (91084123580941) true = box27686_15_gram601_right := by decide +kernel

private def box27686_15_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram601_left.bind (run row27686Orientation.signs 17 0x874184a084908493807387a19871974084a787a3a073a34140314371435154a1a471))).map Grid.toRows)
private def box27686_15_gram602_run0 : Option (Grid 12) := box27686_15_gram602_run0Rows.map Grid.ofRows
private theorem box27686_15_gram602_run0_eq : (box27686_15_gram601_left.bind (run row27686Orientation.signs 17 0x874184a084908493807387a19871974084a787a3a073a34140314371435154a1a471)) = box27686_15_gram602_run0 := by decide +kernel

private theorem box27686_15_gram602_run : box27686_15_gram601_left.bind (run row27686Orientation.signs 17 0x874184a084908493807387a19871974084a787a3a073a34140314371435154a1a471) = box27686_15_gram602_run0 :=
  box27686_15_gram602_run0_eq

def box27686_15_gram602 : Tree 12 := .close 17 0x874184a084908493807387a19871974084a787a3a073a34140314371435154a1a471
private theorem box27686_15_gram602_checked : box27686_15_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram602_run (by decide +kernel)

private def box27686_15_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram601_right.bind (run row27686Orientation.signs 27 0xa1848174a4818471a4908490a980984084a78493a983807387a19871974087a3a073a341403143714351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_15_gram603_run0 : Option (Grid 12) := box27686_15_gram603_run0Rows.map Grid.ofRows
private theorem box27686_15_gram603_run0_eq : (box27686_15_gram601_right.bind (run row27686Orientation.signs 27 0xa1848174a4818471a4908490a980984084a78493a983807387a19871974087a3a073a341403143714351a051507375a154a1a471a941)) = box27686_15_gram603_run0 := by decide +kernel

private theorem box27686_15_gram603_run : box27686_15_gram601_right.bind (run row27686Orientation.signs 27 0xa1848174a4818471a4908490a980984084a78493a983807387a19871974087a3a073a341403143714351a051507375a154a1a471a941) = box27686_15_gram603_run0 :=
  box27686_15_gram603_run0_eq

def box27686_15_gram603 : Tree 12 := .close 27 0xa1848174a4818471a4908490a980984084a78493a983807387a19871974087a3a073a341403143714351a051507375a154a1a471a941
private theorem box27686_15_gram603_checked : box27686_15_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram603_run (by decide +kernel)

def box27686_15_gram601 : Tree 12 := .split 4 0x97419173a4717031 1 10 (91084123580941) box27686_15_gram602 box27686_15_gram603
private theorem box27686_15_gram601_checked : box27686_15_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram600_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram601_run box27686_15_gram601_left_eq box27686_15_gram601_right_eq box27686_15_gram602_checked box27686_15_gram603_checked

private def box27686_15_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram600_right.bind (run row27686Orientation.signs 3 0xa47184717031))).map Grid.toRows)
private def box27686_15_gram604_run0 : Option (Grid 12) := box27686_15_gram604_run0Rows.map Grid.ofRows
private theorem box27686_15_gram604_run0_eq : (box27686_15_gram600_right.bind (run row27686Orientation.signs 3 0xa47184717031)) = box27686_15_gram604_run0 := by decide +kernel

private theorem box27686_15_gram604_run : box27686_15_gram600_right.bind (run row27686Orientation.signs 3 0xa47184717031) = box27686_15_gram604_run0 :=
  box27686_15_gram604_run0_eq

private def box27686_15_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram604_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram604_left : Option (Grid 12) := box27686_15_gram604_leftRows.map Grid.ofRows
private theorem box27686_15_gram604_left_eq : splitChild? row27686Orientation.signs box27686_15_gram604_run0 0 0 1 10 (91084123580941) false = box27686_15_gram604_left := by decide +kernel

private def box27686_15_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram604_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram604_right : Option (Grid 12) := box27686_15_gram604_rightRows.map Grid.ofRows
private theorem box27686_15_gram604_right_eq : splitChild? row27686Orientation.signs box27686_15_gram604_run0 0 0 1 10 (91084123580941) true = box27686_15_gram604_right := by decide +kernel

private def box27686_15_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram604_left.bind (run row27686Orientation.signs 17 0xa871874184908190981071949174978384719180984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_15_gram605_run0 : Option (Grid 12) := box27686_15_gram605_run0Rows.map Grid.ofRows
private theorem box27686_15_gram605_run0_eq : (box27686_15_gram604_left.bind (run row27686Orientation.signs 17 0xa871874184908190981071949174978384719180984084a7807387a187a3a471a371)) = box27686_15_gram605_run0 := by decide +kernel

private theorem box27686_15_gram605_run : box27686_15_gram604_left.bind (run row27686Orientation.signs 17 0xa871874184908190981071949174978384719180984084a7807387a187a3a471a371) = box27686_15_gram605_run0 :=
  box27686_15_gram605_run0_eq

def box27686_15_gram605 : Tree 12 := .close 17 0xa871874184908190981071949174978384719180984084a7807387a187a3a471a371
private theorem box27686_15_gram605_checked : box27686_15_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram604_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram605_run (by decide +kernel)

private def box27686_15_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram604_right.bind (run row27686Orientation.signs 7 0xa3414371435175a154a1a471a941))).map Grid.toRows)
private def box27686_15_gram606_run0 : Option (Grid 12) := box27686_15_gram606_run0Rows.map Grid.ofRows
private theorem box27686_15_gram606_run0_eq : (box27686_15_gram604_right.bind (run row27686Orientation.signs 7 0xa3414371435175a154a1a471a941)) = box27686_15_gram606_run0 := by decide +kernel

private theorem box27686_15_gram606_run : box27686_15_gram604_right.bind (run row27686Orientation.signs 7 0xa3414371435175a154a1a471a941) = box27686_15_gram606_run0 :=
  box27686_15_gram606_run0_eq

private def box27686_15_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram606_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram606_left : Option (Grid 12) := box27686_15_gram606_leftRows.map Grid.ofRows
private theorem box27686_15_gram606_left_eq : splitChild? row27686Orientation.signs box27686_15_gram606_run0 0 0 3 7 (51371721832347) false = box27686_15_gram606_left := by decide +kernel

private def box27686_15_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram606_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram606_right : Option (Grid 12) := box27686_15_gram606_rightRows.map Grid.ofRows
private theorem box27686_15_gram606_right_eq : splitChild? row27686Orientation.signs box27686_15_gram606_run0 0 0 3 7 (51371721832347) true = box27686_15_gram606_right := by decide +kernel

private def box27686_15_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram606_left.bind (run row27686Orientation.signs 29 0x981091749783807387a1809191748193978391739840917484939783847184a098408473a073807387a1a051a341403187a35073a37143717031))).map Grid.toRows)
private def box27686_15_gram607_run0 : Option (Grid 12) := box27686_15_gram607_run0Rows.map Grid.ofRows
private theorem box27686_15_gram607_run0_eq : (box27686_15_gram606_left.bind (run row27686Orientation.signs 29 0x981091749783807387a1809191748193978391739840917484939783847184a098408473a073807387a1a051a341403187a35073a37143717031)) = box27686_15_gram607_run0 := by decide +kernel

private theorem box27686_15_gram607_run : box27686_15_gram606_left.bind (run row27686Orientation.signs 29 0x981091749783807387a1809191748193978391739840917484939783847184a098408473a073807387a1a051a341403187a35073a37143717031) = box27686_15_gram607_run0 :=
  box27686_15_gram607_run0_eq

def box27686_15_gram607 : Tree 12 := .close 29 0x981091749783807387a1809191748193978391739840917484939783847184a098408473a073807387a1a051a341403187a35073a37143717031
private theorem box27686_15_gram607_checked : box27686_15_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram607_run (by decide +kernel)

private def box27686_15_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram606_right.bind (run row27686Orientation.signs 26 0x91749783917387a1819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031))).map Grid.toRows)
private def box27686_15_gram608_run0 : Option (Grid 12) := box27686_15_gram608_run0Rows.map Grid.ofRows
private theorem box27686_15_gram608_run0_eq : (box27686_15_gram606_right.bind (run row27686Orientation.signs 26 0x91749783917387a1819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031)) = box27686_15_gram608_run0 := by decide +kernel

private theorem box27686_15_gram608_run : box27686_15_gram606_right.bind (run row27686Orientation.signs 26 0x91749783917387a1819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031) = box27686_15_gram608_run0 :=
  box27686_15_gram608_run0_eq

def box27686_15_gram608 : Tree 12 := .close 26 0x91749783917387a1819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031
private theorem box27686_15_gram608_checked : box27686_15_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram608_run (by decide +kernel)

def box27686_15_gram606 : Tree 12 := .split 7 0xa3414371435175a154a1a471a941 3 7 (51371721832347) box27686_15_gram607 box27686_15_gram608
private theorem box27686_15_gram606_checked : box27686_15_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram604_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram606_run box27686_15_gram606_left_eq box27686_15_gram606_right_eq box27686_15_gram607_checked box27686_15_gram608_checked

def box27686_15_gram604 : Tree 12 := .split 3 0xa47184717031 1 10 (91084123580941) box27686_15_gram605 box27686_15_gram606
private theorem box27686_15_gram604_checked : box27686_15_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram604_run box27686_15_gram604_left_eq box27686_15_gram604_right_eq box27686_15_gram605_checked box27686_15_gram606_checked

def box27686_15_gram600 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram601 box27686_15_gram604
private theorem box27686_15_gram600_checked : box27686_15_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram590_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram600_run box27686_15_gram600_left_eq box27686_15_gram600_right_eq box27686_15_gram601_checked box27686_15_gram604_checked

def box27686_15_gram590 : Tree 12 := .split 0 0x0 3 7 (39420056558376) box27686_15_gram591 box27686_15_gram600
private theorem box27686_15_gram590_checked : box27686_15_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram590_run box27686_15_gram590_left_eq box27686_15_gram590_right_eq box27686_15_gram591_checked box27686_15_gram600_checked

def box27686_15_gram566 : Tree 12 := .split 0 0x0 1 10 (67952274218334) box27686_15_gram567 box27686_15_gram590
theorem box27686_15_gram566_checked : box27686_15_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram565_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram566_run box27686_15_gram566_left_eq box27686_15_gram566_right_eq box27686_15_gram567_checked box27686_15_gram590_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
