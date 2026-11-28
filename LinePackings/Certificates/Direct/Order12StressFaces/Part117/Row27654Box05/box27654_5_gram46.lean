module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box05.Bounds

/-! # Gram checks for row 27654 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_5_gram46_run : box27654_5_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram0_right

private def box27654_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram0_right 0 0 1 7 (-89173437200380) false).map Grid.toRows)
private def box27654_5_gram46_left : Option (Grid 12) := box27654_5_gram46_leftRows.map Grid.ofRows
private theorem box27654_5_gram46_left_eq : splitChild? row27654Orientation.signs box27654_5_gram0_right 0 0 1 7 (-89173437200380) false = box27654_5_gram46_left := by decide +kernel

private def box27654_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram0_right 0 0 1 7 (-89173437200380) true).map Grid.toRows)
private def box27654_5_gram46_right : Option (Grid 12) := box27654_5_gram46_rightRows.map Grid.ofRows
private theorem box27654_5_gram46_right_eq : splitChild? row27654Orientation.signs box27654_5_gram0_right 0 0 1 7 (-89173437200380) true = box27654_5_gram46_right := by decide +kernel

private theorem box27654_5_gram47_run : box27654_5_gram46_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram46_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram46_left

private def box27654_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram46_left 0 0 0 7 (146054902743072) false).map Grid.toRows)
private def box27654_5_gram47_left : Option (Grid 12) := box27654_5_gram47_leftRows.map Grid.ofRows
private theorem box27654_5_gram47_left_eq : splitChild? row27654Orientation.signs box27654_5_gram46_left 0 0 0 7 (146054902743072) false = box27654_5_gram47_left := by decide +kernel

private def box27654_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram46_left 0 0 0 7 (146054902743072) true).map Grid.toRows)
private def box27654_5_gram47_right : Option (Grid 12) := box27654_5_gram47_rightRows.map Grid.ofRows
private theorem box27654_5_gram47_right_eq : splitChild? row27654Orientation.signs box27654_5_gram46_left 0 0 0 7 (146054902743072) true = box27654_5_gram47_right := by decide +kernel

private theorem box27654_5_gram48_run : box27654_5_gram47_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram47_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram47_left

private def box27654_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram47_left 0 0 1 7 (-114606974302386) false).map Grid.toRows)
private def box27654_5_gram48_left : Option (Grid 12) := box27654_5_gram48_leftRows.map Grid.ofRows
private theorem box27654_5_gram48_left_eq : splitChild? row27654Orientation.signs box27654_5_gram47_left 0 0 1 7 (-114606974302386) false = box27654_5_gram48_left := by decide +kernel

private def box27654_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram47_left 0 0 1 7 (-114606974302386) true).map Grid.toRows)
private def box27654_5_gram48_right : Option (Grid 12) := box27654_5_gram48_rightRows.map Grid.ofRows
private theorem box27654_5_gram48_right_eq : splitChild? row27654Orientation.signs box27654_5_gram47_left 0 0 1 7 (-114606974302386) true = box27654_5_gram48_right := by decide +kernel

private def box27654_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram48_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram49_run0 : Option (Grid 12) := box27654_5_gram49_run0Rows.map Grid.ofRows
private theorem box27654_5_gram49_run0_eq : (box27654_5_gram48_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram49_run0 := by decide +kernel

private theorem box27654_5_gram49_run : box27654_5_gram48_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram49_run0 :=
  box27654_5_gram49_run0_eq

def box27654_5_gram49 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram49_checked : box27654_5_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram49_run (by decide +kernel)

private def box27654_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram48_right.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_5_gram50_run0 : Option (Grid 12) := box27654_5_gram50_run0Rows.map Grid.ofRows
private theorem box27654_5_gram50_run0_eq : (box27654_5_gram48_right.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_5_gram50_run0 := by decide +kernel

private theorem box27654_5_gram50_run : box27654_5_gram48_right.bind (run row27654Orientation.signs 2 0x43505071) = box27654_5_gram50_run0 :=
  box27654_5_gram50_run0_eq

private def box27654_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram50_run0 0 0 0 7 (129798708634651) false).map Grid.toRows)
private def box27654_5_gram50_left : Option (Grid 12) := box27654_5_gram50_leftRows.map Grid.ofRows
private theorem box27654_5_gram50_left_eq : splitChild? row27654Orientation.signs box27654_5_gram50_run0 0 0 0 7 (129798708634651) false = box27654_5_gram50_left := by decide +kernel

private def box27654_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram50_run0 0 0 0 7 (129798708634651) true).map Grid.toRows)
private def box27654_5_gram50_right : Option (Grid 12) := box27654_5_gram50_rightRows.map Grid.ofRows
private theorem box27654_5_gram50_right_eq : splitChild? row27654Orientation.signs box27654_5_gram50_run0 0 0 0 7 (129798708634651) true = box27654_5_gram50_right := by decide +kernel

private def box27654_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram50_left.bind (run row27654Orientation.signs 1 0xb287))).map Grid.toRows)
private def box27654_5_gram51_run0 : Option (Grid 12) := box27654_5_gram51_run0Rows.map Grid.ofRows
private theorem box27654_5_gram51_run0_eq : (box27654_5_gram50_left.bind (run row27654Orientation.signs 1 0xb287)) = box27654_5_gram51_run0 := by decide +kernel

private theorem box27654_5_gram51_run : box27654_5_gram50_left.bind (run row27654Orientation.signs 1 0xb287) = box27654_5_gram51_run0 :=
  box27654_5_gram51_run0_eq

private def box27654_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram51_run0 0 0 1 7 (-101890205751383) false).map Grid.toRows)
private def box27654_5_gram51_left : Option (Grid 12) := box27654_5_gram51_leftRows.map Grid.ofRows
private theorem box27654_5_gram51_left_eq : splitChild? row27654Orientation.signs box27654_5_gram51_run0 0 0 1 7 (-101890205751383) false = box27654_5_gram51_left := by decide +kernel

private def box27654_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram51_run0 0 0 1 7 (-101890205751383) true).map Grid.toRows)
private def box27654_5_gram51_right : Option (Grid 12) := box27654_5_gram51_rightRows.map Grid.ofRows
private theorem box27654_5_gram51_right_eq : splitChild? row27654Orientation.signs box27654_5_gram51_run0 0 0 1 7 (-101890205751383) true = box27654_5_gram51_right := by decide +kernel

private def box27654_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram51_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram52_run0 : Option (Grid 12) := box27654_5_gram52_run0Rows.map Grid.ofRows
private theorem box27654_5_gram52_run0_eq : (box27654_5_gram51_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram52_run0 := by decide +kernel

private theorem box27654_5_gram52_run : box27654_5_gram51_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram52_run0 :=
  box27654_5_gram52_run0_eq

def box27654_5_gram52 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram52_checked : box27654_5_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram52_run (by decide +kernel)

private def box27654_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram51_right.bind (run row27654Orientation.signs 15 0x10baa095a052b0719540a295b17592539053b53253413250954054715071))).map Grid.toRows)
private def box27654_5_gram53_run0 : Option (Grid 12) := box27654_5_gram53_run0Rows.map Grid.ofRows
private theorem box27654_5_gram53_run0_eq : (box27654_5_gram51_right.bind (run row27654Orientation.signs 15 0x10baa095a052b0719540a295b17592539053b53253413250954054715071)) = box27654_5_gram53_run0 := by decide +kernel

private theorem box27654_5_gram53_run : box27654_5_gram51_right.bind (run row27654Orientation.signs 15 0x10baa095a052b0719540a295b17592539053b53253413250954054715071) = box27654_5_gram53_run0 :=
  box27654_5_gram53_run0_eq

def box27654_5_gram53 : Tree 12 := .close 15 0x10baa095a052b0719540a295b17592539053b53253413250954054715071
private theorem box27654_5_gram53_checked : box27654_5_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram53_run (by decide +kernel)

def box27654_5_gram51 : Tree 12 := .split 1 0xb287 1 7 (-101890205751383) box27654_5_gram52 box27654_5_gram53
private theorem box27654_5_gram51_checked : box27654_5_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram51_run box27654_5_gram51_left_eq box27654_5_gram51_right_eq box27654_5_gram52_checked box27654_5_gram53_checked

private def box27654_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram50_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram54_run0 : Option (Grid 12) := box27654_5_gram54_run0Rows.map Grid.ofRows
private theorem box27654_5_gram54_run0_eq : (box27654_5_gram50_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram54_run0 := by decide +kernel

private theorem box27654_5_gram54_run : box27654_5_gram50_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram54_run0 :=
  box27654_5_gram54_run0_eq

def box27654_5_gram54 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram54_checked : box27654_5_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram54_run (by decide +kernel)

def box27654_5_gram50 : Tree 12 := .split 2 0x43505071 0 7 (129798708634651) box27654_5_gram51 box27654_5_gram54
private theorem box27654_5_gram50_checked : box27654_5_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram48_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram50_run box27654_5_gram50_left_eq box27654_5_gram50_right_eq box27654_5_gram51_checked box27654_5_gram54_checked

def box27654_5_gram48 : Tree 12 := .split 0 0x0 1 7 (-114606974302386) box27654_5_gram49 box27654_5_gram50
private theorem box27654_5_gram48_checked : box27654_5_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram48_run box27654_5_gram48_left_eq box27654_5_gram48_right_eq box27654_5_gram49_checked box27654_5_gram50_checked

private def box27654_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram47_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram55_run0 : Option (Grid 12) := box27654_5_gram55_run0Rows.map Grid.ofRows
private theorem box27654_5_gram55_run0_eq : (box27654_5_gram47_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram55_run0 := by decide +kernel

private theorem box27654_5_gram55_run : box27654_5_gram47_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram55_run0 :=
  box27654_5_gram55_run0_eq

def box27654_5_gram55 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram55_checked : box27654_5_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram55_run (by decide +kernel)

def box27654_5_gram47 : Tree 12 := .split 0 0x0 0 7 (146054902743072) box27654_5_gram48 box27654_5_gram55
private theorem box27654_5_gram47_checked : box27654_5_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram47_run box27654_5_gram47_left_eq box27654_5_gram47_right_eq box27654_5_gram48_checked box27654_5_gram55_checked

private theorem box27654_5_gram56_run : box27654_5_gram46_right.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram46_right :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram46_right

private def box27654_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram46_right 0 0 0 7 (159773506553170) false).map Grid.toRows)
private def box27654_5_gram56_left : Option (Grid 12) := box27654_5_gram56_leftRows.map Grid.ofRows
private theorem box27654_5_gram56_left_eq : splitChild? row27654Orientation.signs box27654_5_gram46_right 0 0 0 7 (159773506553170) false = box27654_5_gram56_left := by decide +kernel

private def box27654_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram46_right 0 0 0 7 (159773506553170) true).map Grid.toRows)
private def box27654_5_gram56_right : Option (Grid 12) := box27654_5_gram56_rightRows.map Grid.ofRows
private theorem box27654_5_gram56_right_eq : splitChild? row27654Orientation.signs box27654_5_gram46_right 0 0 0 7 (159773506553170) true = box27654_5_gram56_right := by decide +kernel

private theorem box27654_5_gram57_run : box27654_5_gram56_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram56_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram56_left

private def box27654_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram56_left 0 0 1 7 (-54078495719033) false).map Grid.toRows)
private def box27654_5_gram57_left : Option (Grid 12) := box27654_5_gram57_leftRows.map Grid.ofRows
private theorem box27654_5_gram57_left_eq : splitChild? row27654Orientation.signs box27654_5_gram56_left 0 0 1 7 (-54078495719033) false = box27654_5_gram57_left := by decide +kernel

private def box27654_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram56_left 0 0 1 7 (-54078495719033) true).map Grid.toRows)
private def box27654_5_gram57_right : Option (Grid 12) := box27654_5_gram57_rightRows.map Grid.ofRows
private theorem box27654_5_gram57_right_eq : splitChild? row27654Orientation.signs box27654_5_gram56_left 0 0 1 7 (-54078495719033) true = box27654_5_gram57_right := by decide +kernel

private theorem box27654_5_gram58_run : box27654_5_gram57_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram57_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram57_left

private def box27654_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram57_left 0 0 0 7 (136658010539700) false).map Grid.toRows)
private def box27654_5_gram58_left : Option (Grid 12) := box27654_5_gram58_leftRows.map Grid.ofRows
private theorem box27654_5_gram58_left_eq : splitChild? row27654Orientation.signs box27654_5_gram57_left 0 0 0 7 (136658010539700) false = box27654_5_gram58_left := by decide +kernel

private def box27654_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram57_left 0 0 0 7 (136658010539700) true).map Grid.toRows)
private def box27654_5_gram58_right : Option (Grid 12) := box27654_5_gram58_rightRows.map Grid.ofRows
private theorem box27654_5_gram58_right_eq : splitChild? row27654Orientation.signs box27654_5_gram57_left 0 0 0 7 (136658010539700) true = box27654_5_gram58_right := by decide +kernel

private theorem box27654_5_gram59_run : box27654_5_gram58_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram58_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram58_left

private def box27654_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram58_left 0 0 1 7 (-71625966459707) false).map Grid.toRows)
private def box27654_5_gram59_left : Option (Grid 12) := box27654_5_gram59_leftRows.map Grid.ofRows
private theorem box27654_5_gram59_left_eq : splitChild? row27654Orientation.signs box27654_5_gram58_left 0 0 1 7 (-71625966459707) false = box27654_5_gram59_left := by decide +kernel

private def box27654_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram58_left 0 0 1 7 (-71625966459707) true).map Grid.toRows)
private def box27654_5_gram59_right : Option (Grid 12) := box27654_5_gram59_rightRows.map Grid.ofRows
private theorem box27654_5_gram59_right_eq : splitChild? row27654Orientation.signs box27654_5_gram58_left 0 0 1 7 (-71625966459707) true = box27654_5_gram59_right := by decide +kernel

private def box27654_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram59_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_5_gram60_run0 : Option (Grid 12) := box27654_5_gram60_run0Rows.map Grid.ofRows
private theorem box27654_5_gram60_run0_eq : (box27654_5_gram59_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_5_gram60_run0 := by decide +kernel

private theorem box27654_5_gram60_run : box27654_5_gram59_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_5_gram60_run0 :=
  box27654_5_gram60_run0_eq

private def box27654_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram60_run0 0 0 0 7 (125100262532965) false).map Grid.toRows)
private def box27654_5_gram60_left : Option (Grid 12) := box27654_5_gram60_leftRows.map Grid.ofRows
private theorem box27654_5_gram60_left_eq : splitChild? row27654Orientation.signs box27654_5_gram60_run0 0 0 0 7 (125100262532965) false = box27654_5_gram60_left := by decide +kernel

private def box27654_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram60_run0 0 0 0 7 (125100262532965) true).map Grid.toRows)
private def box27654_5_gram60_right : Option (Grid 12) := box27654_5_gram60_rightRows.map Grid.ofRows
private theorem box27654_5_gram60_right_eq : splitChild? row27654Orientation.signs box27654_5_gram60_run0 0 0 0 7 (125100262532965) true = box27654_5_gram60_right := by decide +kernel

private def box27654_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram60_left.bind (run row27654Orientation.signs 3 0xb28787212170))).map Grid.toRows)
private def box27654_5_gram61_run0 : Option (Grid 12) := box27654_5_gram61_run0Rows.map Grid.ofRows
private theorem box27654_5_gram61_run0_eq : (box27654_5_gram60_left.bind (run row27654Orientation.signs 3 0xb28787212170)) = box27654_5_gram61_run0 := by decide +kernel

private theorem box27654_5_gram61_run : box27654_5_gram60_left.bind (run row27654Orientation.signs 3 0xb28787212170) = box27654_5_gram61_run0 :=
  box27654_5_gram61_run0_eq

private def box27654_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram61_run0 0 0 1 7 (-80399701830044) false).map Grid.toRows)
private def box27654_5_gram61_left : Option (Grid 12) := box27654_5_gram61_leftRows.map Grid.ofRows
private theorem box27654_5_gram61_left_eq : splitChild? row27654Orientation.signs box27654_5_gram61_run0 0 0 1 7 (-80399701830044) false = box27654_5_gram61_left := by decide +kernel

private def box27654_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram61_run0 0 0 1 7 (-80399701830044) true).map Grid.toRows)
private def box27654_5_gram61_right : Option (Grid 12) := box27654_5_gram61_rightRows.map Grid.ofRows
private theorem box27654_5_gram61_right_eq : splitChild? row27654Orientation.signs box27654_5_gram61_run0 0 0 1 7 (-80399701830044) true = box27654_5_gram61_right := by decide +kernel

private def box27654_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram61_left.bind (run row27654Orientation.signs 32 0xb983b382b35298b0b270b940b930b310b0a9a095b175b98390539852b352a052b53285328032b281b07132709540a295b17592539053b352b53273415341435032509540b287b3525471507187213270b17021707310))).map Grid.toRows)
private def box27654_5_gram62_run0 : Option (Grid 12) := box27654_5_gram62_run0Rows.map Grid.ofRows
private theorem box27654_5_gram62_run0_eq : (box27654_5_gram61_left.bind (run row27654Orientation.signs 32 0xb983b382b35298b0b270b940b930b310b0a9a095b175b98390539852b352a052b53285328032b281b07132709540a295b17592539053b352b53273415341435032509540b287b3525471507187213270b17021707310)) = box27654_5_gram62_run0 := by decide +kernel

private def box27654_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram62_run0.bind (run row27654Orientation.signs 11 0xb983b382b35298b0b270b940b930b310b0a9a095b175))).map Grid.toRows)
private def box27654_5_gram62_run32 : Option (Grid 12) := box27654_5_gram62_run32Rows.map Grid.ofRows
private theorem box27654_5_gram62_run32_eq : (box27654_5_gram62_run0.bind (run row27654Orientation.signs 11 0xb983b382b35298b0b270b940b930b310b0a9a095b175)) = box27654_5_gram62_run32 := by decide +kernel

private theorem box27654_5_gram62_run : box27654_5_gram61_left.bind (run row27654Orientation.signs 43 0xb983b382b35298b0b270b940b930b310b0a9a095b175b98390539852b352a052b53285328032b281b07132709540a295b17592539053b352b53273415341435032509540b287b3525471507187213270b17021707310) = box27654_5_gram62_run32 :=
  run_from_eq row27654Orientation.signs 32 11 0xb983b382b35298b0b270b940b930b310b0a9a095b175b98390539852b352a052b53285328032b281b07132709540a295b17592539053b352b53273415341435032509540b287b3525471507187213270b17021707310 box27654_5_gram62_run0_eq (box27654_5_gram62_run32_eq)

def box27654_5_gram62 : Tree 12 := .close 43 0xb983b382b35298b0b270b940b930b310b0a9a095b175b98390539852b352a052b53285328032b281b07132709540a295b17592539053b352b53273415341435032509540b287b3525471507187213270b17021707310
private theorem box27654_5_gram62_checked : box27654_5_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram62_run (by decide +kernel)

private def box27654_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram61_right.bind (run row27654Orientation.signs 8 0x95409053734143509540b17454715071))).map Grid.toRows)
private def box27654_5_gram63_run0 : Option (Grid 12) := box27654_5_gram63_run0Rows.map Grid.ofRows
private theorem box27654_5_gram63_run0_eq : (box27654_5_gram61_right.bind (run row27654Orientation.signs 8 0x95409053734143509540b17454715071)) = box27654_5_gram63_run0 := by decide +kernel

private theorem box27654_5_gram63_run : box27654_5_gram61_right.bind (run row27654Orientation.signs 8 0x95409053734143509540b17454715071) = box27654_5_gram63_run0 :=
  box27654_5_gram63_run0_eq

private def box27654_5_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram63_run0 0 0 0 7 (119321388529597) false).map Grid.toRows)
private def box27654_5_gram63_left : Option (Grid 12) := box27654_5_gram63_leftRows.map Grid.ofRows
private theorem box27654_5_gram63_left_eq : splitChild? row27654Orientation.signs box27654_5_gram63_run0 0 0 0 7 (119321388529597) false = box27654_5_gram63_left := by decide +kernel

private def box27654_5_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram63_run0 0 0 0 7 (119321388529597) true).map Grid.toRows)
private def box27654_5_gram63_right : Option (Grid 12) := box27654_5_gram63_rightRows.map Grid.ofRows
private theorem box27654_5_gram63_right_eq : splitChild? row27654Orientation.signs box27654_5_gram63_run0 0 0 0 7 (119321388529597) true = box27654_5_gram63_right := by decide +kernel

private theorem box27654_5_gram64_run : box27654_5_gram63_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram63_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram63_left

private def box27654_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram63_left 0 0 1 7 (-76012834144876) false).map Grid.toRows)
private def box27654_5_gram64_left : Option (Grid 12) := box27654_5_gram64_leftRows.map Grid.ofRows
private theorem box27654_5_gram64_left_eq : splitChild? row27654Orientation.signs box27654_5_gram63_left 0 0 1 7 (-76012834144876) false = box27654_5_gram64_left := by decide +kernel

private def box27654_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram63_left 0 0 1 7 (-76012834144876) true).map Grid.toRows)
private def box27654_5_gram64_right : Option (Grid 12) := box27654_5_gram64_rightRows.map Grid.ofRows
private theorem box27654_5_gram64_right_eq : splitChild? row27654Orientation.signs box27654_5_gram63_left 0 0 1 7 (-76012834144876) true = box27654_5_gram64_right := by decide +kernel

private def box27654_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram64_left.bind (run row27654Orientation.signs 30 0xb094b983b3829852b3528532b9a0b2703270b0a9a095b983925390539852b352a05285327341534143509540a295925390535471b071507132707310))).map Grid.toRows)
private def box27654_5_gram65_run0 : Option (Grid 12) := box27654_5_gram65_run0Rows.map Grid.ofRows
private theorem box27654_5_gram65_run0_eq : (box27654_5_gram64_left.bind (run row27654Orientation.signs 30 0xb094b983b3829852b3528532b9a0b2703270b0a9a095b983925390539852b352a05285327341534143509540a295925390535471b071507132707310)) = box27654_5_gram65_run0 := by decide +kernel

private theorem box27654_5_gram65_run : box27654_5_gram64_left.bind (run row27654Orientation.signs 30 0xb094b983b3829852b3528532b9a0b2703270b0a9a095b983925390539852b352a05285327341534143509540a295925390535471b071507132707310) = box27654_5_gram65_run0 :=
  box27654_5_gram65_run0_eq

def box27654_5_gram65 : Tree 12 := .close 30 0xb094b983b3829852b3528532b9a0b2703270b0a9a095b983925390539852b352a05285327341534143509540a295925390535471b071507132707310
private theorem box27654_5_gram65_checked : box27654_5_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram65_run (by decide +kernel)

private def box27654_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram64_right.bind (run row27654Orientation.signs 24 0xb0848493b0738073b3729852853284324371b271923187214270327021704250215095407310b1745074547140717341))).map Grid.toRows)
private def box27654_5_gram66_run0 : Option (Grid 12) := box27654_5_gram66_run0Rows.map Grid.ofRows
private theorem box27654_5_gram66_run0_eq : (box27654_5_gram64_right.bind (run row27654Orientation.signs 24 0xb0848493b0738073b3729852853284324371b271923187214270327021704250215095407310b1745074547140717341)) = box27654_5_gram66_run0 := by decide +kernel

private theorem box27654_5_gram66_run : box27654_5_gram64_right.bind (run row27654Orientation.signs 24 0xb0848493b0738073b3729852853284324371b271923187214270327021704250215095407310b1745074547140717341) = box27654_5_gram66_run0 :=
  box27654_5_gram66_run0_eq

def box27654_5_gram66 : Tree 12 := .close 24 0xb0848493b0738073b3729852853284324371b271923187214270327021704250215095407310b1745074547140717341
private theorem box27654_5_gram66_checked : box27654_5_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram66_run (by decide +kernel)

def box27654_5_gram64 : Tree 12 := .split 0 0x0 1 7 (-76012834144876) box27654_5_gram65 box27654_5_gram66
private theorem box27654_5_gram64_checked : box27654_5_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram63_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram64_run box27654_5_gram64_left_eq box27654_5_gram64_right_eq box27654_5_gram65_checked box27654_5_gram66_checked

private def box27654_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram63_right.bind (run row27654Orientation.signs 32 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281b571a451a490b2703270b170a150b5409540b0a9a095b983925390539852b352a0529540a495a295925390538532734153414350b5409540b071507132707310))).map Grid.toRows)
private def box27654_5_gram67_run0 : Option (Grid 12) := box27654_5_gram67_run0Rows.map Grid.ofRows
private theorem box27654_5_gram67_run0_eq : (box27654_5_gram63_right.bind (run row27654Orientation.signs 32 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281b571a451a490b2703270b170a150b5409540b0a9a095b983925390539852b352a0529540a495a295925390538532734153414350b5409540b071507132707310)) = box27654_5_gram67_run0 := by decide +kernel

private def box27654_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram67_run0.bind (run row27654Orientation.signs 13 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281))).map Grid.toRows)
private def box27654_5_gram67_run32 : Option (Grid 12) := box27654_5_gram67_run32Rows.map Grid.ofRows
private theorem box27654_5_gram67_run32_eq : (box27654_5_gram67_run0.bind (run row27654Orientation.signs 13 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281)) = box27654_5_gram67_run32 := by decide +kernel

private theorem box27654_5_gram67_run : box27654_5_gram63_right.bind (run row27654Orientation.signs 45 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281b571a451a490b2703270b170a150b5409540b0a9a095b983925390539852b352a0529540a495a295925390538532734153414350b5409540b071507132707310) = box27654_5_gram67_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281b571a451a490b2703270b170a150b5409540b0a9a095b983925390539852b352a0529540a495a295925390538532734153414350b5409540b071507132707310 box27654_5_gram67_run0_eq (box27654_5_gram67_run32_eq)

def box27654_5_gram67 : Tree 12 := .close 45 0x50a950b7a0b4b0a4b094b983b9539053b3829852b3528532b281b571a451a490b2703270b170a150b5409540b0a9a095b983925390539852b352a0529540a495a295925390538532734153414350b5409540b071507132707310
private theorem box27654_5_gram67_checked : box27654_5_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram63_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram67_run (by decide +kernel)

def box27654_5_gram63 : Tree 12 := .split 8 0x95409053734143509540b17454715071 0 7 (119321388529597) box27654_5_gram64 box27654_5_gram67
private theorem box27654_5_gram63_checked : box27654_5_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram63_run box27654_5_gram63_left_eq box27654_5_gram63_right_eq box27654_5_gram64_checked box27654_5_gram67_checked

def box27654_5_gram61 : Tree 12 := .split 3 0xb28787212170 1 7 (-80399701830044) box27654_5_gram62 box27654_5_gram63
private theorem box27654_5_gram61_checked : box27654_5_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram61_run box27654_5_gram61_left_eq box27654_5_gram61_right_eq box27654_5_gram62_checked box27654_5_gram63_checked

private def box27654_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram60_right.bind (run row27654Orientation.signs 8 0x925343503250b5409540b0745071b170))).map Grid.toRows)
private def box27654_5_gram68_run0 : Option (Grid 12) := box27654_5_gram68_run0Rows.map Grid.ofRows
private theorem box27654_5_gram68_run0_eq : (box27654_5_gram60_right.bind (run row27654Orientation.signs 8 0x925343503250b5409540b0745071b170)) = box27654_5_gram68_run0 := by decide +kernel

private theorem box27654_5_gram68_run : box27654_5_gram60_right.bind (run row27654Orientation.signs 8 0x925343503250b5409540b0745071b170) = box27654_5_gram68_run0 :=
  box27654_5_gram68_run0_eq

private def box27654_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram68_run0 0 0 1 7 (-80399701830044) false).map Grid.toRows)
private def box27654_5_gram68_left : Option (Grid 12) := box27654_5_gram68_leftRows.map Grid.ofRows
private theorem box27654_5_gram68_left_eq : splitChild? row27654Orientation.signs box27654_5_gram68_run0 0 0 1 7 (-80399701830044) false = box27654_5_gram68_left := by decide +kernel

private def box27654_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram68_run0 0 0 1 7 (-80399701830044) true).map Grid.toRows)
private def box27654_5_gram68_right : Option (Grid 12) := box27654_5_gram68_rightRows.map Grid.ofRows
private theorem box27654_5_gram68_right_eq : splitChild? row27654Orientation.signs box27654_5_gram68_run0 0 0 1 7 (-80399701830044) true = box27654_5_gram68_right := by decide +kernel

private def box27654_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram68_left.bind (run row27654Orientation.signs 23 0x40b880b7b0a5a095b084849380739053985287328432803253714371527142715071407142318521327021707310))).map Grid.toRows)
private def box27654_5_gram69_run0 : Option (Grid 12) := box27654_5_gram69_run0Rows.map Grid.ofRows
private theorem box27654_5_gram69_run0_eq : (box27654_5_gram68_left.bind (run row27654Orientation.signs 23 0x40b880b7b0a5a095b084849380739053985287328432803253714371527142715071407142318521327021707310)) = box27654_5_gram69_run0 := by decide +kernel

private theorem box27654_5_gram69_run : box27654_5_gram68_left.bind (run row27654Orientation.signs 23 0x40b880b7b0a5a095b084849380739053985287328432803253714371527142715071407142318521327021707310) = box27654_5_gram69_run0 :=
  box27654_5_gram69_run0_eq

def box27654_5_gram69 : Tree 12 := .close 23 0x40b880b7b0a5a095b084849380739053985287328432803253714371527142715071407142318521327021707310
private theorem box27654_5_gram69_checked : box27654_5_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram69_run (by decide +kernel)

private def box27654_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram68_right.bind (run row27654Orientation.signs 26 0xb983b382b352b2703250b940b540b930b310b0a9a095b9839053b0729852b3528532b281b5409540b287b1749053547150712170))).map Grid.toRows)
private def box27654_5_gram70_run0 : Option (Grid 12) := box27654_5_gram70_run0Rows.map Grid.ofRows
private theorem box27654_5_gram70_run0_eq : (box27654_5_gram68_right.bind (run row27654Orientation.signs 26 0xb983b382b352b2703250b940b540b930b310b0a9a095b9839053b0729852b3528532b281b5409540b287b1749053547150712170)) = box27654_5_gram70_run0 := by decide +kernel

private theorem box27654_5_gram70_run : box27654_5_gram68_right.bind (run row27654Orientation.signs 26 0xb983b382b352b2703250b940b540b930b310b0a9a095b9839053b0729852b3528532b281b5409540b287b1749053547150712170) = box27654_5_gram70_run0 :=
  box27654_5_gram70_run0_eq

def box27654_5_gram70 : Tree 12 := .close 26 0xb983b382b352b2703250b940b540b930b310b0a9a095b9839053b0729852b3528532b281b5409540b287b1749053547150712170
private theorem box27654_5_gram70_checked : box27654_5_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram70_run (by decide +kernel)

def box27654_5_gram68 : Tree 12 := .split 8 0x925343503250b5409540b0745071b170 1 7 (-80399701830044) box27654_5_gram69 box27654_5_gram70
private theorem box27654_5_gram68_checked : box27654_5_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram68_run box27654_5_gram68_left_eq box27654_5_gram68_right_eq box27654_5_gram69_checked box27654_5_gram70_checked

def box27654_5_gram60 : Tree 12 := .split 1 0x5471 0 7 (125100262532965) box27654_5_gram61 box27654_5_gram68
private theorem box27654_5_gram60_checked : box27654_5_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram60_run box27654_5_gram60_left_eq box27654_5_gram60_right_eq box27654_5_gram61_checked box27654_5_gram68_checked

private def box27654_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram59_right.bind (run row27654Orientation.signs 3 0xb17454717351))).map Grid.toRows)
private def box27654_5_gram71_run0 : Option (Grid 12) := box27654_5_gram71_run0Rows.map Grid.ofRows
private theorem box27654_5_gram71_run0_eq : (box27654_5_gram59_right.bind (run row27654Orientation.signs 3 0xb17454717351)) = box27654_5_gram71_run0 := by decide +kernel

private theorem box27654_5_gram71_run : box27654_5_gram59_right.bind (run row27654Orientation.signs 3 0xb17454717351) = box27654_5_gram71_run0 :=
  box27654_5_gram71_run0_eq

private def box27654_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram71_run0 0 0 0 7 (125100262532965) false).map Grid.toRows)
private def box27654_5_gram71_left : Option (Grid 12) := box27654_5_gram71_leftRows.map Grid.ofRows
private theorem box27654_5_gram71_left_eq : splitChild? row27654Orientation.signs box27654_5_gram71_run0 0 0 0 7 (125100262532965) false = box27654_5_gram71_left := by decide +kernel

private def box27654_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram71_run0 0 0 0 7 (125100262532965) true).map Grid.toRows)
private def box27654_5_gram71_right : Option (Grid 12) := box27654_5_gram71_rightRows.map Grid.ofRows
private theorem box27654_5_gram71_right_eq : splitChild? row27654Orientation.signs box27654_5_gram71_run0 0 0 0 7 (125100262532965) true = box27654_5_gram71_right := by decide +kernel

private theorem box27654_5_gram72_run : box27654_5_gram71_left.bind (run row27654Orientation.signs 0 0x0) = box27654_5_gram71_left :=
  run_from_zero row27654Orientation.signs 0 box27654_5_gram71_left

private def box27654_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram71_left 0 0 1 7 (-62852231089370) false).map Grid.toRows)
private def box27654_5_gram72_left : Option (Grid 12) := box27654_5_gram72_leftRows.map Grid.ofRows
private theorem box27654_5_gram72_left_eq : splitChild? row27654Orientation.signs box27654_5_gram71_left 0 0 1 7 (-62852231089370) false = box27654_5_gram72_left := by decide +kernel

private def box27654_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram71_left 0 0 1 7 (-62852231089370) true).map Grid.toRows)
private def box27654_5_gram72_right : Option (Grid 12) := box27654_5_gram72_rightRows.map Grid.ofRows
private theorem box27654_5_gram72_right_eq : splitChild? row27654Orientation.signs box27654_5_gram71_left 0 0 1 7 (-62852231089370) true = box27654_5_gram72_right := by decide +kernel

private def box27654_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram72_left.bind (run row27654Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27654_5_gram73_run0 : Option (Grid 12) := box27654_5_gram73_run0Rows.map Grid.ofRows
private theorem box27654_5_gram73_run0_eq : (box27654_5_gram72_left.bind (run row27654Orientation.signs 3 0x435054715071)) = box27654_5_gram73_run0 := by decide +kernel

private theorem box27654_5_gram73_run : box27654_5_gram72_left.bind (run row27654Orientation.signs 3 0x435054715071) = box27654_5_gram73_run0 :=
  box27654_5_gram73_run0_eq

private def box27654_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram73_run0 0 0 0 7 (119321388529597) false).map Grid.toRows)
private def box27654_5_gram73_left : Option (Grid 12) := box27654_5_gram73_leftRows.map Grid.ofRows
private theorem box27654_5_gram73_left_eq : splitChild? row27654Orientation.signs box27654_5_gram73_run0 0 0 0 7 (119321388529597) false = box27654_5_gram73_left := by decide +kernel

private def box27654_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram73_run0 0 0 0 7 (119321388529597) true).map Grid.toRows)
private def box27654_5_gram73_right : Option (Grid 12) := box27654_5_gram73_rightRows.map Grid.ofRows
private theorem box27654_5_gram73_right_eq : splitChild? row27654Orientation.signs box27654_5_gram73_run0 0 0 0 7 (119321388529597) true = box27654_5_gram73_right := by decide +kernel

private def box27654_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram73_left.bind (run row27654Orientation.signs 14 0x80b4b0748493b0739832843280324371407192703270974097307310))).map Grid.toRows)
private def box27654_5_gram74_run0 : Option (Grid 12) := box27654_5_gram74_run0Rows.map Grid.ofRows
private theorem box27654_5_gram74_run0_eq : (box27654_5_gram73_left.bind (run row27654Orientation.signs 14 0x80b4b0748493b0739832843280324371407192703270974097307310)) = box27654_5_gram74_run0 := by decide +kernel

private theorem box27654_5_gram74_run : box27654_5_gram73_left.bind (run row27654Orientation.signs 14 0x80b4b0748493b0739832843280324371407192703270974097307310) = box27654_5_gram74_run0 :=
  box27654_5_gram74_run0_eq

def box27654_5_gram74 : Tree 12 := .close 14 0x80b4b0748493b0739832843280324371407192703270974097307310
private theorem box27654_5_gram74_checked : box27654_5_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram74_run (by decide +kernel)

private def box27654_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram73_right.bind (run row27654Orientation.signs 18 0xa0529540a295b983925390539852b3529540925390539540905332509540b28750713270))).map Grid.toRows)
private def box27654_5_gram75_run0 : Option (Grid 12) := box27654_5_gram75_run0Rows.map Grid.ofRows
private theorem box27654_5_gram75_run0_eq : (box27654_5_gram73_right.bind (run row27654Orientation.signs 18 0xa0529540a295b983925390539852b3529540925390539540905332509540b28750713270)) = box27654_5_gram75_run0 := by decide +kernel

private theorem box27654_5_gram75_run : box27654_5_gram73_right.bind (run row27654Orientation.signs 18 0xa0529540a295b983925390539852b3529540925390539540905332509540b28750713270) = box27654_5_gram75_run0 :=
  box27654_5_gram75_run0_eq

private def box27654_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram75_run0 0 0 1 7 (-67239098774539) false).map Grid.toRows)
private def box27654_5_gram75_left : Option (Grid 12) := box27654_5_gram75_leftRows.map Grid.ofRows
private theorem box27654_5_gram75_left_eq : splitChild? row27654Orientation.signs box27654_5_gram75_run0 0 0 1 7 (-67239098774539) false = box27654_5_gram75_left := by decide +kernel

private def box27654_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram75_run0 0 0 1 7 (-67239098774539) true).map Grid.toRows)
private def box27654_5_gram75_right : Option (Grid 12) := box27654_5_gram75_rightRows.map Grid.ofRows
private theorem box27654_5_gram75_right_eq : splitChild? row27654Orientation.signs box27654_5_gram75_run0 0 0 1 7 (-67239098774539) true = box27654_5_gram75_right := by decide +kernel

private def box27654_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram75_left.bind (run row27654Orientation.signs 24 0x31707350531050a950b7a0b4b0a49053b072b281a4517341b1704350a150b5409540b0a5a09590535471b07150712170))).map Grid.toRows)
private def box27654_5_gram76_run0 : Option (Grid 12) := box27654_5_gram76_run0Rows.map Grid.ofRows
private theorem box27654_5_gram76_run0_eq : (box27654_5_gram75_left.bind (run row27654Orientation.signs 24 0x31707350531050a950b7a0b4b0a49053b072b281a4517341b1704350a150b5409540b0a5a09590535471b07150712170)) = box27654_5_gram76_run0 := by decide +kernel

private theorem box27654_5_gram76_run : box27654_5_gram75_left.bind (run row27654Orientation.signs 24 0x31707350531050a950b7a0b4b0a49053b072b281a4517341b1704350a150b5409540b0a5a09590535471b07150712170) = box27654_5_gram76_run0 :=
  box27654_5_gram76_run0_eq

def box27654_5_gram76 : Tree 12 := .close 24 0x31707350531050a950b7a0b4b0a49053b072b281a4517341b1704350a150b5409540b0a5a09590535471b07150712170
private theorem box27654_5_gram76_checked : box27654_5_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram76_run (by decide +kernel)

private def box27654_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram75_right.bind (run row27654Orientation.signs 14 0xb821b270b17021702150b0a9a095b174b07450749053547150714071))).map Grid.toRows)
private def box27654_5_gram77_run0 : Option (Grid 12) := box27654_5_gram77_run0Rows.map Grid.ofRows
private theorem box27654_5_gram77_run0_eq : (box27654_5_gram75_right.bind (run row27654Orientation.signs 14 0xb821b270b17021702150b0a9a095b174b07450749053547150714071)) = box27654_5_gram77_run0 := by decide +kernel

private theorem box27654_5_gram77_run : box27654_5_gram75_right.bind (run row27654Orientation.signs 14 0xb821b270b17021702150b0a9a095b174b07450749053547150714071) = box27654_5_gram77_run0 :=
  box27654_5_gram77_run0_eq

def box27654_5_gram77 : Tree 12 := .close 14 0xb821b270b17021702150b0a9a095b174b07450749053547150714071
private theorem box27654_5_gram77_checked : box27654_5_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram77_run (by decide +kernel)

def box27654_5_gram75 : Tree 12 := .split 18 0xa0529540a295b983925390539852b3529540925390539540905332509540b28750713270 1 7 (-67239098774539) box27654_5_gram76 box27654_5_gram77
private theorem box27654_5_gram75_checked : box27654_5_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram75_run box27654_5_gram75_left_eq box27654_5_gram75_right_eq box27654_5_gram76_checked box27654_5_gram77_checked

def box27654_5_gram73 : Tree 12 := .split 3 0x435054715071 0 7 (119321388529597) box27654_5_gram74 box27654_5_gram75
private theorem box27654_5_gram73_checked : box27654_5_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram73_run box27654_5_gram73_left_eq box27654_5_gram73_right_eq box27654_5_gram74_checked box27654_5_gram75_checked

private def box27654_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram72_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_5_gram78_run0 : Option (Grid 12) := box27654_5_gram78_run0Rows.map Grid.ofRows
private theorem box27654_5_gram78_run0_eq : (box27654_5_gram72_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_5_gram78_run0 := by decide +kernel

private theorem box27654_5_gram78_run : box27654_5_gram72_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_5_gram78_run0 :=
  box27654_5_gram78_run0_eq

def box27654_5_gram78 : Tree 12 := .close 1 0x5471
private theorem box27654_5_gram78_checked : box27654_5_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram78_run (by decide +kernel)

def box27654_5_gram72 : Tree 12 := .split 0 0x0 1 7 (-62852231089370) box27654_5_gram73 box27654_5_gram78
private theorem box27654_5_gram72_checked : box27654_5_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram72_run box27654_5_gram72_left_eq box27654_5_gram72_right_eq box27654_5_gram73_checked box27654_5_gram78_checked

private def box27654_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram71_right.bind (run row27654Orientation.signs 6 0x954090539540b07450717320))).map Grid.toRows)
private def box27654_5_gram79_run0 : Option (Grid 12) := box27654_5_gram79_run0Rows.map Grid.ofRows
private theorem box27654_5_gram79_run0_eq : (box27654_5_gram71_right.bind (run row27654Orientation.signs 6 0x954090539540b07450717320)) = box27654_5_gram79_run0 := by decide +kernel

private theorem box27654_5_gram79_run : box27654_5_gram71_right.bind (run row27654Orientation.signs 6 0x954090539540b07450717320) = box27654_5_gram79_run0 :=
  box27654_5_gram79_run0_eq

private def box27654_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram79_run0 0 0 1 7 (-62852231089370) false).map Grid.toRows)
private def box27654_5_gram79_left : Option (Grid 12) := box27654_5_gram79_leftRows.map Grid.ofRows
private theorem box27654_5_gram79_left_eq : splitChild? row27654Orientation.signs box27654_5_gram79_run0 0 0 1 7 (-62852231089370) false = box27654_5_gram79_left := by decide +kernel

private def box27654_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram79_run0 0 0 1 7 (-62852231089370) true).map Grid.toRows)
private def box27654_5_gram79_right : Option (Grid 12) := box27654_5_gram79_rightRows.map Grid.ofRows
private theorem box27654_5_gram79_right_eq : splitChild? row27654Orientation.signs box27654_5_gram79_run0 0 0 1 7 (-62852231089370) true = box27654_5_gram79_right := by decide +kernel

private def box27654_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram79_left.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b98390539852b352a0528532803292503250b5409540b287a295925390535471507187213270b17021707310))).map Grid.toRows)
private def box27654_5_gram80_run0 : Option (Grid 12) := box27654_5_gram80_run0Rows.map Grid.ofRows
private theorem box27654_5_gram80_run0_eq : (box27654_5_gram79_left.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b98390539852b352a0528532803292503250b5409540b287a295925390535471507187213270b17021707310)) = box27654_5_gram80_run0 := by decide +kernel

private theorem box27654_5_gram80_run : box27654_5_gram79_left.bind (run row27654Orientation.signs 32 0xb094b983b38298b0b270b940b930b310b0a9a095b98390539852b352a0528532803292503250b5409540b287a295925390535471507187213270b17021707310) = box27654_5_gram80_run0 :=
  box27654_5_gram80_run0_eq

def box27654_5_gram80 : Tree 12 := .close 32 0xb094b983b38298b0b270b940b930b310b0a9a095b98390539852b352a0528532803292503250b5409540b287a295925390535471507187213270b17021707310
private theorem box27654_5_gram80_checked : box27654_5_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram80_run (by decide +kernel)

private def box27654_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram79_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_5_gram81_run0 : Option (Grid 12) := box27654_5_gram81_run0Rows.map Grid.ofRows
private theorem box27654_5_gram81_run0_eq : (box27654_5_gram79_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_5_gram81_run0 := by decide +kernel

private theorem box27654_5_gram81_run : box27654_5_gram79_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_5_gram81_run0 :=
  box27654_5_gram81_run0_eq

def box27654_5_gram81 : Tree 12 := .close 1 0x5471
private theorem box27654_5_gram81_checked : box27654_5_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram81_run (by decide +kernel)

def box27654_5_gram79 : Tree 12 := .split 6 0x954090539540b07450717320 1 7 (-62852231089370) box27654_5_gram80 box27654_5_gram81
private theorem box27654_5_gram79_checked : box27654_5_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram79_run box27654_5_gram79_left_eq box27654_5_gram79_right_eq box27654_5_gram80_checked box27654_5_gram81_checked

def box27654_5_gram71 : Tree 12 := .split 3 0xb17454717351 0 7 (125100262532965) box27654_5_gram72 box27654_5_gram79
private theorem box27654_5_gram71_checked : box27654_5_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram71_run box27654_5_gram71_left_eq box27654_5_gram71_right_eq box27654_5_gram72_checked box27654_5_gram79_checked

def box27654_5_gram59 : Tree 12 := .split 0 0x0 1 7 (-71625966459707) box27654_5_gram60 box27654_5_gram71
private theorem box27654_5_gram59_checked : box27654_5_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram59_run box27654_5_gram59_left_eq box27654_5_gram59_right_eq box27654_5_gram60_checked box27654_5_gram71_checked

private def box27654_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram58_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_5_gram82_run0 : Option (Grid 12) := box27654_5_gram82_run0Rows.map Grid.ofRows
private theorem box27654_5_gram82_run0_eq : (box27654_5_gram58_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_5_gram82_run0 := by decide +kernel

private theorem box27654_5_gram82_run : box27654_5_gram58_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_5_gram82_run0 :=
  box27654_5_gram82_run0_eq

private def box27654_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram82_run0 0 0 1 7 (-71625966459707) false).map Grid.toRows)
private def box27654_5_gram82_left : Option (Grid 12) := box27654_5_gram82_leftRows.map Grid.ofRows
private theorem box27654_5_gram82_left_eq : splitChild? row27654Orientation.signs box27654_5_gram82_run0 0 0 1 7 (-71625966459707) false = box27654_5_gram82_left := by decide +kernel

private def box27654_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_5_gram82_run0 0 0 1 7 (-71625966459707) true).map Grid.toRows)
private def box27654_5_gram82_right : Option (Grid 12) := box27654_5_gram82_rightRows.map Grid.ofRows
private theorem box27654_5_gram82_right_eq : splitChild? row27654Orientation.signs box27654_5_gram82_run0 0 0 1 7 (-71625966459707) true = box27654_5_gram82_right := by decide +kernel

private def box27654_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram82_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_5_gram83_run0 : Option (Grid 12) := box27654_5_gram83_run0Rows.map Grid.ofRows
private theorem box27654_5_gram83_run0_eq : (box27654_5_gram82_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_5_gram83_run0 := by decide +kernel

private theorem box27654_5_gram83_run : box27654_5_gram82_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_5_gram83_run0 :=
  box27654_5_gram83_run0_eq

def box27654_5_gram83 : Tree 12 := .close 1 0x7210
private theorem box27654_5_gram83_checked : box27654_5_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box27654_5_gram83_run (by decide +kernel)

private def box27654_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram82_right.bind (run row27654Orientation.signs 9 0x10baa095a0529540a2959053954054715071))).map Grid.toRows)
private def box27654_5_gram84_run0 : Option (Grid 12) := box27654_5_gram84_run0Rows.map Grid.ofRows
private theorem box27654_5_gram84_run0_eq : (box27654_5_gram82_right.bind (run row27654Orientation.signs 9 0x10baa095a0529540a2959053954054715071)) = box27654_5_gram84_run0 := by decide +kernel

private theorem box27654_5_gram84_run : box27654_5_gram82_right.bind (run row27654Orientation.signs 9 0x10baa095a0529540a2959053954054715071) = box27654_5_gram84_run0 :=
  box27654_5_gram84_run0_eq

def box27654_5_gram84 : Tree 12 := .close 9 0x10baa095a0529540a2959053954054715071
private theorem box27654_5_gram84_checked : box27654_5_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram84_run (by decide +kernel)

def box27654_5_gram82 : Tree 12 := .split 1 0xb074 1 7 (-71625966459707) box27654_5_gram83 box27654_5_gram84
private theorem box27654_5_gram82_checked : box27654_5_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram82_run box27654_5_gram82_left_eq box27654_5_gram82_right_eq box27654_5_gram83_checked box27654_5_gram84_checked

def box27654_5_gram58 : Tree 12 := .split 0 0x0 0 7 (136658010539700) box27654_5_gram59 box27654_5_gram82
private theorem box27654_5_gram58_checked : box27654_5_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram58_run box27654_5_gram58_left_eq box27654_5_gram58_right_eq box27654_5_gram59_checked box27654_5_gram82_checked

private def box27654_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram57_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_5_gram85_run0 : Option (Grid 12) := box27654_5_gram85_run0Rows.map Grid.ofRows
private theorem box27654_5_gram85_run0_eq : (box27654_5_gram57_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_5_gram85_run0 := by decide +kernel

private theorem box27654_5_gram85_run : box27654_5_gram57_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_5_gram85_run0 :=
  box27654_5_gram85_run0_eq

def box27654_5_gram85 : Tree 12 := .close 1 0x5471
private theorem box27654_5_gram85_checked : box27654_5_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram85_run (by decide +kernel)

def box27654_5_gram57 : Tree 12 := .split 0 0x0 1 7 (-54078495719033) box27654_5_gram58 box27654_5_gram85
private theorem box27654_5_gram57_checked : box27654_5_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box27654_5_gram57_run box27654_5_gram57_left_eq box27654_5_gram57_right_eq box27654_5_gram58_checked box27654_5_gram85_checked

private def box27654_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_5_gram56_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_5_gram86_run0 : Option (Grid 12) := box27654_5_gram86_run0Rows.map Grid.ofRows
private theorem box27654_5_gram86_run0_eq : (box27654_5_gram56_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_5_gram86_run0 := by decide +kernel

private theorem box27654_5_gram86_run : box27654_5_gram56_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_5_gram86_run0 :=
  box27654_5_gram86_run0_eq

def box27654_5_gram86 : Tree 12 := .close 1 0x5470
private theorem box27654_5_gram86_checked : box27654_5_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box27654_5_gram86_run (by decide +kernel)

def box27654_5_gram56 : Tree 12 := .split 0 0x0 0 7 (159773506553170) box27654_5_gram57 box27654_5_gram86
private theorem box27654_5_gram56_checked : box27654_5_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram46_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram56_run box27654_5_gram56_left_eq box27654_5_gram56_right_eq box27654_5_gram57_checked box27654_5_gram86_checked

def box27654_5_gram46 : Tree 12 := .split 0 0x0 1 7 (-89173437200380) box27654_5_gram47 box27654_5_gram56
theorem box27654_5_gram46_checked : box27654_5_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_5_gram46_run box27654_5_gram46_left_eq box27654_5_gram46_right_eq box27654_5_gram47_checked box27654_5_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
