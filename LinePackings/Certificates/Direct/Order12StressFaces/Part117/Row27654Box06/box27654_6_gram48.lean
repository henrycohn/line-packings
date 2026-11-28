module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06.Bounds

/-! # Gram checks for row 27654 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_6_gram48_run : box27654_6_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram0_right

private def box27654_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram0_right 0 0 1 7 (-88757445301765) false).map Grid.toRows)
private def box27654_6_gram48_left : Option (Grid 12) := box27654_6_gram48_leftRows.map Grid.ofRows
private theorem box27654_6_gram48_left_eq : splitChild? row27654Orientation.signs box27654_6_gram0_right 0 0 1 7 (-88757445301765) false = box27654_6_gram48_left := by decide +kernel

private def box27654_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram0_right 0 0 1 7 (-88757445301765) true).map Grid.toRows)
private def box27654_6_gram48_right : Option (Grid 12) := box27654_6_gram48_rightRows.map Grid.ofRows
private theorem box27654_6_gram48_right_eq : splitChild? row27654Orientation.signs box27654_6_gram0_right 0 0 1 7 (-88757445301765) true = box27654_6_gram48_right := by decide +kernel

private theorem box27654_6_gram49_run : box27654_6_gram48_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram48_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram48_left

private def box27654_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram48_left 0 0 0 7 (146769836087919) false).map Grid.toRows)
private def box27654_6_gram49_left : Option (Grid 12) := box27654_6_gram49_leftRows.map Grid.ofRows
private theorem box27654_6_gram49_left_eq : splitChild? row27654Orientation.signs box27654_6_gram48_left 0 0 0 7 (146769836087919) false = box27654_6_gram49_left := by decide +kernel

private def box27654_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram48_left 0 0 0 7 (146769836087919) true).map Grid.toRows)
private def box27654_6_gram49_right : Option (Grid 12) := box27654_6_gram49_rightRows.map Grid.ofRows
private theorem box27654_6_gram49_right_eq : splitChild? row27654Orientation.signs box27654_6_gram48_left 0 0 0 7 (146769836087919) true = box27654_6_gram49_right := by decide +kernel

private theorem box27654_6_gram50_run : box27654_6_gram49_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram49_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram49_left

private def box27654_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram49_left 0 0 1 7 (-113234871090905) false).map Grid.toRows)
private def box27654_6_gram50_left : Option (Grid 12) := box27654_6_gram50_leftRows.map Grid.ofRows
private theorem box27654_6_gram50_left_eq : splitChild? row27654Orientation.signs box27654_6_gram49_left 0 0 1 7 (-113234871090905) false = box27654_6_gram50_left := by decide +kernel

private def box27654_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram49_left 0 0 1 7 (-113234871090905) true).map Grid.toRows)
private def box27654_6_gram50_right : Option (Grid 12) := box27654_6_gram50_rightRows.map Grid.ofRows
private theorem box27654_6_gram50_right_eq : splitChild? row27654Orientation.signs box27654_6_gram49_left 0 0 1 7 (-113234871090905) true = box27654_6_gram50_right := by decide +kernel

private def box27654_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram50_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram51_run0 : Option (Grid 12) := box27654_6_gram51_run0Rows.map Grid.ofRows
private theorem box27654_6_gram51_run0_eq : (box27654_6_gram50_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram51_run0 := by decide +kernel

private theorem box27654_6_gram51_run : box27654_6_gram50_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram51_run0 :=
  box27654_6_gram51_run0_eq

def box27654_6_gram51 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram51_checked : box27654_6_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram51_run (by decide +kernel)

private def box27654_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram50_right.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_6_gram52_run0 : Option (Grid 12) := box27654_6_gram52_run0Rows.map Grid.ofRows
private theorem box27654_6_gram52_run0_eq : (box27654_6_gram50_right.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_6_gram52_run0 := by decide +kernel

private theorem box27654_6_gram52_run : box27654_6_gram50_right.bind (run row27654Orientation.signs 2 0x43505071) = box27654_6_gram52_run0 :=
  box27654_6_gram52_run0_eq

private def box27654_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram52_run0 0 0 0 7 (130664109200556) false).map Grid.toRows)
private def box27654_6_gram52_left : Option (Grid 12) := box27654_6_gram52_leftRows.map Grid.ofRows
private theorem box27654_6_gram52_left_eq : splitChild? row27654Orientation.signs box27654_6_gram52_run0 0 0 0 7 (130664109200556) false = box27654_6_gram52_left := by decide +kernel

private def box27654_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram52_run0 0 0 0 7 (130664109200556) true).map Grid.toRows)
private def box27654_6_gram52_right : Option (Grid 12) := box27654_6_gram52_rightRows.map Grid.ofRows
private theorem box27654_6_gram52_right_eq : splitChild? row27654Orientation.signs box27654_6_gram52_run0 0 0 0 7 (130664109200556) true = box27654_6_gram52_right := by decide +kernel

private def box27654_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram52_left.bind (run row27654Orientation.signs 3 0xb28787212170))).map Grid.toRows)
private def box27654_6_gram53_run0 : Option (Grid 12) := box27654_6_gram53_run0Rows.map Grid.ofRows
private theorem box27654_6_gram53_run0_eq : (box27654_6_gram52_left.bind (run row27654Orientation.signs 3 0xb28787212170)) = box27654_6_gram53_run0 := by decide +kernel

private theorem box27654_6_gram53_run : box27654_6_gram52_left.bind (run row27654Orientation.signs 3 0xb28787212170) = box27654_6_gram53_run0 :=
  box27654_6_gram53_run0_eq

private def box27654_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram53_run0 0 0 1 7 (-100996158196335) false).map Grid.toRows)
private def box27654_6_gram53_left : Option (Grid 12) := box27654_6_gram53_leftRows.map Grid.ofRows
private theorem box27654_6_gram53_left_eq : splitChild? row27654Orientation.signs box27654_6_gram53_run0 0 0 1 7 (-100996158196335) false = box27654_6_gram53_left := by decide +kernel

private def box27654_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram53_run0 0 0 1 7 (-100996158196335) true).map Grid.toRows)
private def box27654_6_gram53_right : Option (Grid 12) := box27654_6_gram53_rightRows.map Grid.ofRows
private theorem box27654_6_gram53_right_eq : splitChild? row27654Orientation.signs box27654_6_gram53_run0 0 0 1 7 (-100996158196335) true = box27654_6_gram53_right := by decide +kernel

private def box27654_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram53_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram54_run0 : Option (Grid 12) := box27654_6_gram54_run0Rows.map Grid.ofRows
private theorem box27654_6_gram54_run0_eq : (box27654_6_gram53_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram54_run0 := by decide +kernel

private theorem box27654_6_gram54_run : box27654_6_gram53_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram54_run0 :=
  box27654_6_gram54_run0_eq

def box27654_6_gram54 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram54_checked : box27654_6_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram54_run (by decide +kernel)

private def box27654_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram53_right.bind (run row27654Orientation.signs 12 0x10baa0959053b07153419540b175b5325471507132707310))).map Grid.toRows)
private def box27654_6_gram55_run0 : Option (Grid 12) := box27654_6_gram55_run0Rows.map Grid.ofRows
private theorem box27654_6_gram55_run0_eq : (box27654_6_gram53_right.bind (run row27654Orientation.signs 12 0x10baa0959053b07153419540b175b5325471507132707310)) = box27654_6_gram55_run0 := by decide +kernel

private theorem box27654_6_gram55_run : box27654_6_gram53_right.bind (run row27654Orientation.signs 12 0x10baa0959053b07153419540b175b5325471507132707310) = box27654_6_gram55_run0 :=
  box27654_6_gram55_run0_eq

def box27654_6_gram55 : Tree 12 := .close 12 0x10baa0959053b07153419540b175b5325471507132707310
private theorem box27654_6_gram55_checked : box27654_6_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram55_run (by decide +kernel)

def box27654_6_gram53 : Tree 12 := .split 3 0xb28787212170 1 7 (-100996158196335) box27654_6_gram54 box27654_6_gram55
private theorem box27654_6_gram53_checked : box27654_6_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram53_run box27654_6_gram53_left_eq box27654_6_gram53_right_eq box27654_6_gram54_checked box27654_6_gram55_checked

private def box27654_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram52_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram56_run0 : Option (Grid 12) := box27654_6_gram56_run0Rows.map Grid.ofRows
private theorem box27654_6_gram56_run0_eq : (box27654_6_gram52_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram56_run0 := by decide +kernel

private theorem box27654_6_gram56_run : box27654_6_gram52_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram56_run0 :=
  box27654_6_gram56_run0_eq

def box27654_6_gram56 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram56_checked : box27654_6_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram56_run (by decide +kernel)

def box27654_6_gram52 : Tree 12 := .split 2 0x43505071 0 7 (130664109200556) box27654_6_gram53 box27654_6_gram56
private theorem box27654_6_gram52_checked : box27654_6_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram52_run box27654_6_gram52_left_eq box27654_6_gram52_right_eq box27654_6_gram53_checked box27654_6_gram56_checked

def box27654_6_gram50 : Tree 12 := .split 0 0x0 1 7 (-113234871090905) box27654_6_gram51 box27654_6_gram52
private theorem box27654_6_gram50_checked : box27654_6_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram50_run box27654_6_gram50_left_eq box27654_6_gram50_right_eq box27654_6_gram51_checked box27654_6_gram52_checked

private def box27654_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram49_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram57_run0 : Option (Grid 12) := box27654_6_gram57_run0Rows.map Grid.ofRows
private theorem box27654_6_gram57_run0_eq : (box27654_6_gram49_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram57_run0 := by decide +kernel

private theorem box27654_6_gram57_run : box27654_6_gram49_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram57_run0 :=
  box27654_6_gram57_run0_eq

def box27654_6_gram57 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram57_checked : box27654_6_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram57_run (by decide +kernel)

def box27654_6_gram49 : Tree 12 := .split 0 0x0 0 7 (146769836087919) box27654_6_gram50 box27654_6_gram57
private theorem box27654_6_gram49_checked : box27654_6_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram49_run box27654_6_gram49_left_eq box27654_6_gram49_right_eq box27654_6_gram50_checked box27654_6_gram57_checked

private theorem box27654_6_gram58_run : box27654_6_gram48_right.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram48_right :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram48_right

private def box27654_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram48_right 0 0 0 7 (160313065870432) false).map Grid.toRows)
private def box27654_6_gram58_left : Option (Grid 12) := box27654_6_gram58_leftRows.map Grid.ofRows
private theorem box27654_6_gram58_left_eq : splitChild? row27654Orientation.signs box27654_6_gram48_right 0 0 0 7 (160313065870432) false = box27654_6_gram58_left := by decide +kernel

private def box27654_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram48_right 0 0 0 7 (160313065870432) true).map Grid.toRows)
private def box27654_6_gram58_right : Option (Grid 12) := box27654_6_gram58_rightRows.map Grid.ofRows
private theorem box27654_6_gram58_right_eq : splitChild? row27654Orientation.signs box27654_6_gram48_right 0 0 0 7 (160313065870432) true = box27654_6_gram58_right := by decide +kernel

private theorem box27654_6_gram59_run : box27654_6_gram58_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram58_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram58_left

private def box27654_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram58_left 0 0 1 7 (-54410776693872) false).map Grid.toRows)
private def box27654_6_gram59_left : Option (Grid 12) := box27654_6_gram59_leftRows.map Grid.ofRows
private theorem box27654_6_gram59_left_eq : splitChild? row27654Orientation.signs box27654_6_gram58_left 0 0 1 7 (-54410776693872) false = box27654_6_gram59_left := by decide +kernel

private def box27654_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram58_left 0 0 1 7 (-54410776693872) true).map Grid.toRows)
private def box27654_6_gram59_right : Option (Grid 12) := box27654_6_gram59_rightRows.map Grid.ofRows
private theorem box27654_6_gram59_right_eq : splitChild? row27654Orientation.signs box27654_6_gram58_left 0 0 1 7 (-54410776693872) true = box27654_6_gram59_right := by decide +kernel

private theorem box27654_6_gram60_run : box27654_6_gram59_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram59_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram59_left

private def box27654_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram59_left 0 0 0 7 (137435724091812) false).map Grid.toRows)
private def box27654_6_gram60_left : Option (Grid 12) := box27654_6_gram60_leftRows.map Grid.ofRows
private theorem box27654_6_gram60_left_eq : splitChild? row27654Orientation.signs box27654_6_gram59_left 0 0 0 7 (137435724091812) false = box27654_6_gram60_left := by decide +kernel

private def box27654_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram59_left 0 0 0 7 (137435724091812) true).map Grid.toRows)
private def box27654_6_gram60_right : Option (Grid 12) := box27654_6_gram60_rightRows.map Grid.ofRows
private theorem box27654_6_gram60_right_eq : splitChild? row27654Orientation.signs box27654_6_gram59_left 0 0 0 7 (137435724091812) true = box27654_6_gram60_right := by decide +kernel

private theorem box27654_6_gram61_run : box27654_6_gram60_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram60_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram60_left

private def box27654_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram60_left 0 0 1 7 (-71584110997819) false).map Grid.toRows)
private def box27654_6_gram61_left : Option (Grid 12) := box27654_6_gram61_leftRows.map Grid.ofRows
private theorem box27654_6_gram61_left_eq : splitChild? row27654Orientation.signs box27654_6_gram60_left 0 0 1 7 (-71584110997819) false = box27654_6_gram61_left := by decide +kernel

private def box27654_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram60_left 0 0 1 7 (-71584110997819) true).map Grid.toRows)
private def box27654_6_gram61_right : Option (Grid 12) := box27654_6_gram61_rightRows.map Grid.ofRows
private theorem box27654_6_gram61_right_eq : splitChild? row27654Orientation.signs box27654_6_gram60_left 0 0 1 7 (-71584110997819) true = box27654_6_gram61_right := by decide +kernel

private def box27654_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram61_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_6_gram62_run0 : Option (Grid 12) := box27654_6_gram62_run0Rows.map Grid.ofRows
private theorem box27654_6_gram62_run0_eq : (box27654_6_gram61_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_6_gram62_run0 := by decide +kernel

private theorem box27654_6_gram62_run : box27654_6_gram61_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_6_gram62_run0 :=
  box27654_6_gram62_run0_eq

private def box27654_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram62_run0 0 0 0 7 (125997053202502) false).map Grid.toRows)
private def box27654_6_gram62_left : Option (Grid 12) := box27654_6_gram62_leftRows.map Grid.ofRows
private theorem box27654_6_gram62_left_eq : splitChild? row27654Orientation.signs box27654_6_gram62_run0 0 0 0 7 (125997053202502) false = box27654_6_gram62_left := by decide +kernel

private def box27654_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram62_run0 0 0 0 7 (125997053202502) true).map Grid.toRows)
private def box27654_6_gram62_right : Option (Grid 12) := box27654_6_gram62_rightRows.map Grid.ofRows
private theorem box27654_6_gram62_right_eq : splitChild? row27654Orientation.signs box27654_6_gram62_run0 0 0 0 7 (125997053202502) true = box27654_6_gram62_right := by decide +kernel

private theorem box27654_6_gram63_run : box27654_6_gram62_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram62_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram62_left

private def box27654_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram62_left 0 0 1 7 (-80170778149792) false).map Grid.toRows)
private def box27654_6_gram63_left : Option (Grid 12) := box27654_6_gram63_leftRows.map Grid.ofRows
private theorem box27654_6_gram63_left_eq : splitChild? row27654Orientation.signs box27654_6_gram62_left 0 0 1 7 (-80170778149792) false = box27654_6_gram63_left := by decide +kernel

private def box27654_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram62_left 0 0 1 7 (-80170778149792) true).map Grid.toRows)
private def box27654_6_gram63_right : Option (Grid 12) := box27654_6_gram63_rightRows.map Grid.ofRows
private theorem box27654_6_gram63_right_eq : splitChild? row27654Orientation.signs box27654_6_gram62_left 0 0 1 7 (-80170778149792) true = box27654_6_gram63_right := by decide +kernel

private def box27654_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram63_left.bind (run row27654Orientation.signs 32 0xb094b983b953b3829852b352b281b571b270b170b5409540b0a9a095b175b983925390539852b352a052b5328532b07132709540a295b17592539053b352b53273415341435032509540b28754715071872121707310))).map Grid.toRows)
private def box27654_6_gram64_run0 : Option (Grid 12) := box27654_6_gram64_run0Rows.map Grid.ofRows
private theorem box27654_6_gram64_run0_eq : (box27654_6_gram63_left.bind (run row27654Orientation.signs 32 0xb094b983b953b3829852b352b281b571b270b170b5409540b0a9a095b175b983925390539852b352a052b5328532b07132709540a295b17592539053b352b53273415341435032509540b28754715071872121707310)) = box27654_6_gram64_run0 := by decide +kernel

private def box27654_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram64_run0.bind (run row27654Orientation.signs 11 0xb094b983b953b3829852b352b281b571b270b170b540))).map Grid.toRows)
private def box27654_6_gram64_run32 : Option (Grid 12) := box27654_6_gram64_run32Rows.map Grid.ofRows
private theorem box27654_6_gram64_run32_eq : (box27654_6_gram64_run0.bind (run row27654Orientation.signs 11 0xb094b983b953b3829852b352b281b571b270b170b540)) = box27654_6_gram64_run32 := by decide +kernel

private theorem box27654_6_gram64_run : box27654_6_gram63_left.bind (run row27654Orientation.signs 43 0xb094b983b953b3829852b352b281b571b270b170b5409540b0a9a095b175b983925390539852b352a052b5328532b07132709540a295b17592539053b352b53273415341435032509540b28754715071872121707310) = box27654_6_gram64_run32 :=
  run_from_eq row27654Orientation.signs 32 11 0xb094b983b953b3829852b352b281b571b270b170b5409540b0a9a095b175b983925390539852b352a052b5328532b07132709540a295b17592539053b352b53273415341435032509540b28754715071872121707310 box27654_6_gram64_run0_eq (box27654_6_gram64_run32_eq)

def box27654_6_gram64 : Tree 12 := .close 43 0xb094b983b953b3829852b352b281b571b270b170b5409540b0a9a095b175b983925390539852b352a052b5328532b07132709540a295b17592539053b352b53273415341435032509540b28754715071872121707310
private theorem box27654_6_gram64_checked : box27654_6_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram64_run (by decide +kernel)

private def box27654_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram63_right.bind (run row27654Orientation.signs 5 0x43509540b17454715071))).map Grid.toRows)
private def box27654_6_gram65_run0 : Option (Grid 12) := box27654_6_gram65_run0Rows.map Grid.ofRows
private theorem box27654_6_gram65_run0_eq : (box27654_6_gram63_right.bind (run row27654Orientation.signs 5 0x43509540b17454715071)) = box27654_6_gram65_run0 := by decide +kernel

private theorem box27654_6_gram65_run : box27654_6_gram63_right.bind (run row27654Orientation.signs 5 0x43509540b17454715071) = box27654_6_gram65_run0 :=
  box27654_6_gram65_run0_eq

private def box27654_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram65_run0 0 0 0 7 (120277717757847) false).map Grid.toRows)
private def box27654_6_gram65_left : Option (Grid 12) := box27654_6_gram65_leftRows.map Grid.ofRows
private theorem box27654_6_gram65_left_eq : splitChild? row27654Orientation.signs box27654_6_gram65_run0 0 0 0 7 (120277717757847) false = box27654_6_gram65_left := by decide +kernel

private def box27654_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram65_run0 0 0 0 7 (120277717757847) true).map Grid.toRows)
private def box27654_6_gram65_right : Option (Grid 12) := box27654_6_gram65_rightRows.map Grid.ofRows
private theorem box27654_6_gram65_right_eq : splitChild? row27654Orientation.signs box27654_6_gram65_run0 0 0 0 7 (120277717757847) true = box27654_6_gram65_right := by decide +kernel

private theorem box27654_6_gram66_run : box27654_6_gram65_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram65_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram65_left

private def box27654_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram65_left 0 0 1 7 (-75877444573806) false).map Grid.toRows)
private def box27654_6_gram66_left : Option (Grid 12) := box27654_6_gram66_leftRows.map Grid.ofRows
private theorem box27654_6_gram66_left_eq : splitChild? row27654Orientation.signs box27654_6_gram65_left 0 0 1 7 (-75877444573806) false = box27654_6_gram66_left := by decide +kernel

private def box27654_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram65_left 0 0 1 7 (-75877444573806) true).map Grid.toRows)
private def box27654_6_gram66_right : Option (Grid 12) := box27654_6_gram66_rightRows.map Grid.ofRows
private theorem box27654_6_gram66_right_eq : splitChild? row27654Orientation.signs box27654_6_gram65_left 0 0 1 7 (-75877444573806) true = box27654_6_gram66_right := by decide +kernel

private def box27654_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram66_left.bind (run row27654Orientation.signs 32 0xb094b9839053b3829852b352b281b571b9a0b2703270b170b5409540b0a9a095b983925390539852b352a052b532853273415341327043509540b287a29590535471b07150717341872121707310))).map Grid.toRows)
private def box27654_6_gram67_run0 : Option (Grid 12) := box27654_6_gram67_run0Rows.map Grid.ofRows
private theorem box27654_6_gram67_run0_eq : (box27654_6_gram66_left.bind (run row27654Orientation.signs 32 0xb094b9839053b3829852b352b281b571b9a0b2703270b170b5409540b0a9a095b983925390539852b352a052b532853273415341327043509540b287a29590535471b07150717341872121707310)) = box27654_6_gram67_run0 := by decide +kernel

private def box27654_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram67_run0.bind (run row27654Orientation.signs 7 0xb094b9839053b3829852b352b281))).map Grid.toRows)
private def box27654_6_gram67_run32 : Option (Grid 12) := box27654_6_gram67_run32Rows.map Grid.ofRows
private theorem box27654_6_gram67_run32_eq : (box27654_6_gram67_run0.bind (run row27654Orientation.signs 7 0xb094b9839053b3829852b352b281)) = box27654_6_gram67_run32 := by decide +kernel

private theorem box27654_6_gram67_run : box27654_6_gram66_left.bind (run row27654Orientation.signs 39 0xb094b9839053b3829852b352b281b571b9a0b2703270b170b5409540b0a9a095b983925390539852b352a052b532853273415341327043509540b287a29590535471b07150717341872121707310) = box27654_6_gram67_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xb094b9839053b3829852b352b281b571b9a0b2703270b170b5409540b0a9a095b983925390539852b352a052b532853273415341327043509540b287a29590535471b07150717341872121707310 box27654_6_gram67_run0_eq (box27654_6_gram67_run32_eq)

def box27654_6_gram67 : Tree 12 := .close 39 0xb094b9839053b3829852b352b281b571b9a0b2703270b170b5409540b0a9a095b983925390539852b352a052b532853273415341327043509540b287a29590535471b07150717341872121707310
private theorem box27654_6_gram67_checked : box27654_6_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram67_run (by decide +kernel)

private def box27654_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram66_right.bind (run row27654Orientation.signs 27 0xa095a0b4b084849390539852a052843280219270327021707350435021509740954053104310b0745074905354715071407197417341))).map Grid.toRows)
private def box27654_6_gram68_run0 : Option (Grid 12) := box27654_6_gram68_run0Rows.map Grid.ofRows
private theorem box27654_6_gram68_run0_eq : (box27654_6_gram66_right.bind (run row27654Orientation.signs 27 0xa095a0b4b084849390539852a052843280219270327021707350435021509740954053104310b0745074905354715071407197417341)) = box27654_6_gram68_run0 := by decide +kernel

private theorem box27654_6_gram68_run : box27654_6_gram66_right.bind (run row27654Orientation.signs 27 0xa095a0b4b084849390539852a052843280219270327021707350435021509740954053104310b0745074905354715071407197417341) = box27654_6_gram68_run0 :=
  box27654_6_gram68_run0_eq

def box27654_6_gram68 : Tree 12 := .close 27 0xa095a0b4b084849390539852a052843280219270327021707350435021509740954053104310b0745074905354715071407197417341
private theorem box27654_6_gram68_checked : box27654_6_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram68_run (by decide +kernel)

def box27654_6_gram66 : Tree 12 := .split 0 0x0 1 7 (-75877444573806) box27654_6_gram67 box27654_6_gram68
private theorem box27654_6_gram66_checked : box27654_6_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram65_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram66_run box27654_6_gram66_left_eq box27654_6_gram66_right_eq box27654_6_gram67_checked box27654_6_gram68_checked

private def box27654_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram65_right.bind (run row27654Orientation.signs 32 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451b9a0a490b270b170a150b5409540b0a9a095b983925390539852a0529540a495a29592539053b3528532534143509540b287b071507187213270217073207310))).map Grid.toRows)
private def box27654_6_gram69_run0 : Option (Grid 12) := box27654_6_gram69_run0Rows.map Grid.ofRows
private theorem box27654_6_gram69_run0_eq : (box27654_6_gram65_right.bind (run row27654Orientation.signs 32 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451b9a0a490b270b170a150b5409540b0a9a095b983925390539852a0529540a495a29592539053b3528532534143509540b287b071507187213270217073207310)) = box27654_6_gram69_run0 := by decide +kernel

private def box27654_6_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram69_run0.bind (run row27654Orientation.signs 21 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451))).map Grid.toRows)
private def box27654_6_gram69_run32 : Option (Grid 12) := box27654_6_gram69_run32Rows.map Grid.ofRows
private theorem box27654_6_gram69_run32_eq : (box27654_6_gram69_run0.bind (run row27654Orientation.signs 21 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451)) = box27654_6_gram69_run32 := by decide +kernel

private theorem box27654_6_gram69_run : box27654_6_gram65_right.bind (run row27654Orientation.signs 53 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451b9a0a490b270b170a150b5409540b0a9a095b983925390539852a0529540a495a29592539053b3528532534143509540b287b071507187213270217073207310) = box27654_6_gram69_run32 :=
  run_from_eq row27654Orientation.signs 32 21 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451b9a0a490b270b170a150b5409540b0a9a095b983925390539852a0529540a495a29592539053b3528532534143509540b287b071507187213270217073207310 box27654_6_gram69_run0_eq (box27654_6_gram69_run32_eq)

def box27654_6_gram69 : Tree 12 := .close 53 0xa451a490a15050a940a950b7a475a175a7b4a0b4b0a4b094b9839053b3829852b352b281b571a751a451b9a0a490b270b170a150b5409540b0a9a095b983925390539852a0529540a495a29592539053b3528532534143509540b287b071507187213270217073207310
private theorem box27654_6_gram69_checked : box27654_6_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram69_run (by decide +kernel)

def box27654_6_gram65 : Tree 12 := .split 5 0x43509540b17454715071 0 7 (120277717757847) box27654_6_gram66 box27654_6_gram69
private theorem box27654_6_gram65_checked : box27654_6_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram65_run box27654_6_gram65_left_eq box27654_6_gram65_right_eq box27654_6_gram66_checked box27654_6_gram69_checked

def box27654_6_gram63 : Tree 12 := .split 0 0x0 1 7 (-80170778149792) box27654_6_gram64 box27654_6_gram65
private theorem box27654_6_gram63_checked : box27654_6_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram62_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram63_run box27654_6_gram63_left_eq box27654_6_gram63_right_eq box27654_6_gram64_checked box27654_6_gram65_checked

private def box27654_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram62_right.bind (run row27654Orientation.signs 10 0x954092539053435032509540b0745071b1707310))).map Grid.toRows)
private def box27654_6_gram70_run0 : Option (Grid 12) := box27654_6_gram70_run0Rows.map Grid.ofRows
private theorem box27654_6_gram70_run0_eq : (box27654_6_gram62_right.bind (run row27654Orientation.signs 10 0x954092539053435032509540b0745071b1707310)) = box27654_6_gram70_run0 := by decide +kernel

private theorem box27654_6_gram70_run : box27654_6_gram62_right.bind (run row27654Orientation.signs 10 0x954092539053435032509540b0745071b1707310) = box27654_6_gram70_run0 :=
  box27654_6_gram70_run0_eq

private def box27654_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram70_run0 0 0 1 7 (-80170778149792) false).map Grid.toRows)
private def box27654_6_gram70_left : Option (Grid 12) := box27654_6_gram70_leftRows.map Grid.ofRows
private theorem box27654_6_gram70_left_eq : splitChild? row27654Orientation.signs box27654_6_gram70_run0 0 0 1 7 (-80170778149792) false = box27654_6_gram70_left := by decide +kernel

private def box27654_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram70_run0 0 0 1 7 (-80170778149792) true).map Grid.toRows)
private def box27654_6_gram70_right : Option (Grid 12) := box27654_6_gram70_rightRows.map Grid.ofRows
private theorem box27654_6_gram70_right_eq : splitChild? row27654Orientation.signs box27654_6_gram70_run0 0 0 1 7 (-80170778149792) true = box27654_6_gram70_right := by decide +kernel

private def box27654_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram70_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram71_run0 : Option (Grid 12) := box27654_6_gram71_run0Rows.map Grid.ofRows
private theorem box27654_6_gram71_run0_eq : (box27654_6_gram70_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram71_run0 := by decide +kernel

private theorem box27654_6_gram71_run : box27654_6_gram70_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram71_run0 :=
  box27654_6_gram71_run0_eq

def box27654_6_gram71 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram71_checked : box27654_6_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram71_run (by decide +kernel)

private def box27654_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram70_right.bind (run row27654Orientation.signs 32 0x958385b282b1b281b571b541854198b084b021b0b270b170b940b930b310b0a9a095b9839053b0729852b352853284328032b281534192503250b5409540b287b174905354714371507187212170))).map Grid.toRows)
private def box27654_6_gram72_run0 : Option (Grid 12) := box27654_6_gram72_run0Rows.map Grid.ofRows
private theorem box27654_6_gram72_run0_eq : (box27654_6_gram70_right.bind (run row27654Orientation.signs 32 0x958385b282b1b281b571b541854198b084b021b0b270b170b940b930b310b0a9a095b9839053b0729852b352853284328032b281534192503250b5409540b287b174905354714371507187212170)) = box27654_6_gram72_run0 := by decide +kernel

private def box27654_6_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram72_run0.bind (run row27654Orientation.signs 7 0x958385b282b1b281b571b5418541))).map Grid.toRows)
private def box27654_6_gram72_run32 : Option (Grid 12) := box27654_6_gram72_run32Rows.map Grid.ofRows
private theorem box27654_6_gram72_run32_eq : (box27654_6_gram72_run0.bind (run row27654Orientation.signs 7 0x958385b282b1b281b571b5418541)) = box27654_6_gram72_run32 := by decide +kernel

private theorem box27654_6_gram72_run : box27654_6_gram70_right.bind (run row27654Orientation.signs 39 0x958385b282b1b281b571b541854198b084b021b0b270b170b940b930b310b0a9a095b9839053b0729852b352853284328032b281534192503250b5409540b287b174905354714371507187212170) = box27654_6_gram72_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0x958385b282b1b281b571b541854198b084b021b0b270b170b940b930b310b0a9a095b9839053b0729852b352853284328032b281534192503250b5409540b287b174905354714371507187212170 box27654_6_gram72_run0_eq (box27654_6_gram72_run32_eq)

def box27654_6_gram72 : Tree 12 := .close 39 0x958385b282b1b281b571b541854198b084b021b0b270b170b940b930b310b0a9a095b9839053b0729852b352853284328032b281534192503250b5409540b287b174905354714371507187212170
private theorem box27654_6_gram72_checked : box27654_6_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram72_run (by decide +kernel)

def box27654_6_gram70 : Tree 12 := .split 10 0x954092539053435032509540b0745071b1707310 1 7 (-80170778149792) box27654_6_gram71 box27654_6_gram72
private theorem box27654_6_gram70_checked : box27654_6_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram62_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram70_run box27654_6_gram70_left_eq box27654_6_gram70_right_eq box27654_6_gram71_checked box27654_6_gram72_checked

def box27654_6_gram62 : Tree 12 := .split 1 0x5471 0 7 (125997053202502) box27654_6_gram63 box27654_6_gram70
private theorem box27654_6_gram62_checked : box27654_6_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram62_run box27654_6_gram62_left_eq box27654_6_gram62_right_eq box27654_6_gram63_checked box27654_6_gram70_checked

private def box27654_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram61_right.bind (run row27654Orientation.signs 2 0xb1745471))).map Grid.toRows)
private def box27654_6_gram73_run0 : Option (Grid 12) := box27654_6_gram73_run0Rows.map Grid.ofRows
private theorem box27654_6_gram73_run0_eq : (box27654_6_gram61_right.bind (run row27654Orientation.signs 2 0xb1745471)) = box27654_6_gram73_run0 := by decide +kernel

private theorem box27654_6_gram73_run : box27654_6_gram61_right.bind (run row27654Orientation.signs 2 0xb1745471) = box27654_6_gram73_run0 :=
  box27654_6_gram73_run0_eq

private def box27654_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram73_run0 0 0 0 7 (125997053202502) false).map Grid.toRows)
private def box27654_6_gram73_left : Option (Grid 12) := box27654_6_gram73_leftRows.map Grid.ofRows
private theorem box27654_6_gram73_left_eq : splitChild? row27654Orientation.signs box27654_6_gram73_run0 0 0 0 7 (125997053202502) false = box27654_6_gram73_left := by decide +kernel

private def box27654_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram73_run0 0 0 0 7 (125997053202502) true).map Grid.toRows)
private def box27654_6_gram73_right : Option (Grid 12) := box27654_6_gram73_rightRows.map Grid.ofRows
private theorem box27654_6_gram73_right_eq : splitChild? row27654Orientation.signs box27654_6_gram73_run0 0 0 0 7 (125997053202502) true = box27654_6_gram73_right := by decide +kernel

private theorem box27654_6_gram74_run : box27654_6_gram73_left.bind (run row27654Orientation.signs 0 0x0) = box27654_6_gram73_left :=
  run_from_zero row27654Orientation.signs 0 box27654_6_gram73_left

private def box27654_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram73_left 0 0 1 7 (-62997443845846) false).map Grid.toRows)
private def box27654_6_gram74_left : Option (Grid 12) := box27654_6_gram74_leftRows.map Grid.ofRows
private theorem box27654_6_gram74_left_eq : splitChild? row27654Orientation.signs box27654_6_gram73_left 0 0 1 7 (-62997443845846) false = box27654_6_gram74_left := by decide +kernel

private def box27654_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram73_left 0 0 1 7 (-62997443845846) true).map Grid.toRows)
private def box27654_6_gram74_right : Option (Grid 12) := box27654_6_gram74_rightRows.map Grid.ofRows
private theorem box27654_6_gram74_right_eq : splitChild? row27654Orientation.signs box27654_6_gram73_left 0 0 1 7 (-62997443845846) true = box27654_6_gram74_right := by decide +kernel

private def box27654_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram74_left.bind (run row27654Orientation.signs 5 0x95409053954054715071))).map Grid.toRows)
private def box27654_6_gram75_run0 : Option (Grid 12) := box27654_6_gram75_run0Rows.map Grid.ofRows
private theorem box27654_6_gram75_run0_eq : (box27654_6_gram74_left.bind (run row27654Orientation.signs 5 0x95409053954054715071)) = box27654_6_gram75_run0 := by decide +kernel

private theorem box27654_6_gram75_run : box27654_6_gram74_left.bind (run row27654Orientation.signs 5 0x95409053954054715071) = box27654_6_gram75_run0 :=
  box27654_6_gram75_run0_eq

private def box27654_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram75_run0 0 0 0 7 (120277717757847) false).map Grid.toRows)
private def box27654_6_gram75_left : Option (Grid 12) := box27654_6_gram75_leftRows.map Grid.ofRows
private theorem box27654_6_gram75_left_eq : splitChild? row27654Orientation.signs box27654_6_gram75_run0 0 0 0 7 (120277717757847) false = box27654_6_gram75_left := by decide +kernel

private def box27654_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram75_run0 0 0 0 7 (120277717757847) true).map Grid.toRows)
private def box27654_6_gram75_right : Option (Grid 12) := box27654_6_gram75_rightRows.map Grid.ofRows
private theorem box27654_6_gram75_right_eq : splitChild? row27654Orientation.signs box27654_6_gram75_run0 0 0 0 7 (120277717757847) true = box27654_6_gram75_right := by decide +kernel

private def box27654_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram75_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053b0729852a0528432b27142715071852180213270217073504350425021509540431050744071))).map Grid.toRows)
private def box27654_6_gram76_run0 : Option (Grid 12) := box27654_6_gram76_run0Rows.map Grid.ofRows
private theorem box27654_6_gram76_run0_eq : (box27654_6_gram75_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053b0729852a0528432b27142715071852180213270217073504350425021509540431050744071)) = box27654_6_gram76_run0 := by decide +kernel

private theorem box27654_6_gram76_run : box27654_6_gram75_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053b0729852a0528432b27142715071852180213270217073504350425021509540431050744071) = box27654_6_gram76_run0 :=
  box27654_6_gram76_run0_eq

def box27654_6_gram76 : Tree 12 := .close 24 0xa095a0b4b08484939053b0729852a0528432b27142715071852180213270217073504350425021509540431050744071
private theorem box27654_6_gram76_checked : box27654_6_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram76_run (by decide +kernel)

private def box27654_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram75_right.bind (run row27654Orientation.signs 32 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175a0b4b983b072b352b281a451b270b170a150b540b0a9a0959852a0529540a295b983925390539852b3529540b287905385328032b07150713270217073207310))).map Grid.toRows)
private def box27654_6_gram77_run0 : Option (Grid 12) := box27654_6_gram77_run0Rows.map Grid.ofRows
private theorem box27654_6_gram77_run0_eq : (box27654_6_gram75_right.bind (run row27654Orientation.signs 32 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175a0b4b983b072b352b281a451b270b170a150b540b0a9a0959852a0529540a295b983925390539852b3529540b287905385328032b07150713270217073207310)) = box27654_6_gram77_run0 := by decide +kernel

private def box27654_6_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram77_run0.bind (run row27654Orientation.signs 13 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175))).map Grid.toRows)
private def box27654_6_gram77_run32 : Option (Grid 12) := box27654_6_gram77_run32Rows.map Grid.ofRows
private theorem box27654_6_gram77_run32_eq : (box27654_6_gram77_run0.bind (run row27654Orientation.signs 13 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175)) = box27654_6_gram77_run32 := by decide +kernel

private theorem box27654_6_gram77_run : box27654_6_gram75_right.bind (run row27654Orientation.signs 45 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175a0b4b983b072b352b281a451b270b170a150b540b0a9a0959852a0529540a295b983925390539852b3529540b287905385328032b07150713270217073207310) = box27654_6_gram77_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175a0b4b983b072b352b281a451b270b170a150b540b0a9a0959852a0529540a295b983925390539852b3529540b287905385328032b07150713270217073207310 box27654_6_gram77_run0_eq (box27654_6_gram77_run32_eq)

def box27654_6_gram77 : Tree 12 := .close 45 0xb094b9839053b38298b0b2703250b940b930b310b0a950a9b175a0b4b983b072b352b281a451b270b170a150b540b0a9a0959852a0529540a295b983925390539852b3529540b287905385328032b07150713270217073207310
private theorem box27654_6_gram77_checked : box27654_6_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram77_run (by decide +kernel)

def box27654_6_gram75 : Tree 12 := .split 5 0x95409053954054715071 0 7 (120277717757847) box27654_6_gram76 box27654_6_gram77
private theorem box27654_6_gram75_checked : box27654_6_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram75_run box27654_6_gram75_left_eq box27654_6_gram75_right_eq box27654_6_gram76_checked box27654_6_gram77_checked

private def box27654_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram74_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_6_gram78_run0 : Option (Grid 12) := box27654_6_gram78_run0Rows.map Grid.ofRows
private theorem box27654_6_gram78_run0_eq : (box27654_6_gram74_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_6_gram78_run0 := by decide +kernel

private theorem box27654_6_gram78_run : box27654_6_gram74_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_6_gram78_run0 :=
  box27654_6_gram78_run0_eq

def box27654_6_gram78 : Tree 12 := .close 1 0x5471
private theorem box27654_6_gram78_checked : box27654_6_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram78_run (by decide +kernel)

def box27654_6_gram74 : Tree 12 := .split 0 0x0 1 7 (-62997443845846) box27654_6_gram75 box27654_6_gram78
private theorem box27654_6_gram74_checked : box27654_6_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram74_run box27654_6_gram74_left_eq box27654_6_gram74_right_eq box27654_6_gram75_checked box27654_6_gram78_checked

private def box27654_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram73_right.bind (run row27654Orientation.signs 11 0xa052a29592539540a495905395405071327073207310))).map Grid.toRows)
private def box27654_6_gram79_run0 : Option (Grid 12) := box27654_6_gram79_run0Rows.map Grid.ofRows
private theorem box27654_6_gram79_run0_eq : (box27654_6_gram73_right.bind (run row27654Orientation.signs 11 0xa052a29592539540a495905395405071327073207310)) = box27654_6_gram79_run0 := by decide +kernel

private theorem box27654_6_gram79_run : box27654_6_gram73_right.bind (run row27654Orientation.signs 11 0xa052a29592539540a495905395405071327073207310) = box27654_6_gram79_run0 :=
  box27654_6_gram79_run0_eq

private def box27654_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram79_run0 0 0 1 7 (-62997443845846) false).map Grid.toRows)
private def box27654_6_gram79_left : Option (Grid 12) := box27654_6_gram79_leftRows.map Grid.ofRows
private theorem box27654_6_gram79_left_eq : splitChild? row27654Orientation.signs box27654_6_gram79_run0 0 0 1 7 (-62997443845846) false = box27654_6_gram79_left := by decide +kernel

private def box27654_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram79_run0 0 0 1 7 (-62997443845846) true).map Grid.toRows)
private def box27654_6_gram79_right : Option (Grid 12) := box27654_6_gram79_rightRows.map Grid.ofRows
private theorem box27654_6_gram79_right_eq : splitChild? row27654Orientation.signs box27654_6_gram79_run0 0 0 1 7 (-62997443845846) true = box27654_6_gram79_right := by decide +kernel

private def box27654_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram79_left.bind (run row27654Orientation.signs 20 0xa451a490a15050a9a175a7b4a0b49053b072b281a451a490b170a1509540b0a9a095905350712170))).map Grid.toRows)
private def box27654_6_gram80_run0 : Option (Grid 12) := box27654_6_gram80_run0Rows.map Grid.ofRows
private theorem box27654_6_gram80_run0_eq : (box27654_6_gram79_left.bind (run row27654Orientation.signs 20 0xa451a490a15050a9a175a7b4a0b49053b072b281a451a490b170a1509540b0a9a095905350712170)) = box27654_6_gram80_run0 := by decide +kernel

private theorem box27654_6_gram80_run : box27654_6_gram79_left.bind (run row27654Orientation.signs 20 0xa451a490a15050a9a175a7b4a0b49053b072b281a451a490b170a1509540b0a9a095905350712170) = box27654_6_gram80_run0 :=
  box27654_6_gram80_run0_eq

def box27654_6_gram80 : Tree 12 := .close 20 0xa451a490a15050a9a175a7b4a0b49053b072b281a451a490b170a1509540b0a9a095905350712170
private theorem box27654_6_gram80_checked : box27654_6_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram80_run (by decide +kernel)

private def box27654_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram79_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_6_gram81_run0 : Option (Grid 12) := box27654_6_gram81_run0Rows.map Grid.ofRows
private theorem box27654_6_gram81_run0_eq : (box27654_6_gram79_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_6_gram81_run0 := by decide +kernel

private theorem box27654_6_gram81_run : box27654_6_gram79_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_6_gram81_run0 :=
  box27654_6_gram81_run0_eq

def box27654_6_gram81 : Tree 12 := .close 1 0x5471
private theorem box27654_6_gram81_checked : box27654_6_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram81_run (by decide +kernel)

def box27654_6_gram79 : Tree 12 := .split 11 0xa052a29592539540a495905395405071327073207310 1 7 (-62997443845846) box27654_6_gram80 box27654_6_gram81
private theorem box27654_6_gram79_checked : box27654_6_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram79_run box27654_6_gram79_left_eq box27654_6_gram79_right_eq box27654_6_gram80_checked box27654_6_gram81_checked

def box27654_6_gram73 : Tree 12 := .split 2 0xb1745471 0 7 (125997053202502) box27654_6_gram74 box27654_6_gram79
private theorem box27654_6_gram73_checked : box27654_6_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram73_run box27654_6_gram73_left_eq box27654_6_gram73_right_eq box27654_6_gram74_checked box27654_6_gram79_checked

def box27654_6_gram61 : Tree 12 := .split 0 0x0 1 7 (-71584110997819) box27654_6_gram62 box27654_6_gram73
private theorem box27654_6_gram61_checked : box27654_6_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram61_run box27654_6_gram61_left_eq box27654_6_gram61_right_eq box27654_6_gram62_checked box27654_6_gram73_checked

private def box27654_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram60_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_6_gram82_run0 : Option (Grid 12) := box27654_6_gram82_run0Rows.map Grid.ofRows
private theorem box27654_6_gram82_run0_eq : (box27654_6_gram60_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_6_gram82_run0 := by decide +kernel

private theorem box27654_6_gram82_run : box27654_6_gram60_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_6_gram82_run0 :=
  box27654_6_gram82_run0_eq

private def box27654_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram82_run0 0 0 1 7 (-71584110997819) false).map Grid.toRows)
private def box27654_6_gram82_left : Option (Grid 12) := box27654_6_gram82_leftRows.map Grid.ofRows
private theorem box27654_6_gram82_left_eq : splitChild? row27654Orientation.signs box27654_6_gram82_run0 0 0 1 7 (-71584110997819) false = box27654_6_gram82_left := by decide +kernel

private def box27654_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_6_gram82_run0 0 0 1 7 (-71584110997819) true).map Grid.toRows)
private def box27654_6_gram82_right : Option (Grid 12) := box27654_6_gram82_rightRows.map Grid.ofRows
private theorem box27654_6_gram82_right_eq : splitChild? row27654Orientation.signs box27654_6_gram82_run0 0 0 1 7 (-71584110997819) true = box27654_6_gram82_right := by decide +kernel

private def box27654_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram82_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_6_gram83_run0 : Option (Grid 12) := box27654_6_gram83_run0Rows.map Grid.ofRows
private theorem box27654_6_gram83_run0_eq : (box27654_6_gram82_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_6_gram83_run0 := by decide +kernel

private theorem box27654_6_gram83_run : box27654_6_gram82_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_6_gram83_run0 :=
  box27654_6_gram83_run0_eq

def box27654_6_gram83 : Tree 12 := .close 1 0x7210
private theorem box27654_6_gram83_checked : box27654_6_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box27654_6_gram83_run (by decide +kernel)

private def box27654_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram82_right.bind (run row27654Orientation.signs 8 0x10baa0959053a052a295954054715071))).map Grid.toRows)
private def box27654_6_gram84_run0 : Option (Grid 12) := box27654_6_gram84_run0Rows.map Grid.ofRows
private theorem box27654_6_gram84_run0_eq : (box27654_6_gram82_right.bind (run row27654Orientation.signs 8 0x10baa0959053a052a295954054715071)) = box27654_6_gram84_run0 := by decide +kernel

private theorem box27654_6_gram84_run : box27654_6_gram82_right.bind (run row27654Orientation.signs 8 0x10baa0959053a052a295954054715071) = box27654_6_gram84_run0 :=
  box27654_6_gram84_run0_eq

def box27654_6_gram84 : Tree 12 := .close 8 0x10baa0959053a052a295954054715071
private theorem box27654_6_gram84_checked : box27654_6_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram84_run (by decide +kernel)

def box27654_6_gram82 : Tree 12 := .split 1 0xb074 1 7 (-71584110997819) box27654_6_gram83 box27654_6_gram84
private theorem box27654_6_gram82_checked : box27654_6_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram82_run box27654_6_gram82_left_eq box27654_6_gram82_right_eq box27654_6_gram83_checked box27654_6_gram84_checked

def box27654_6_gram60 : Tree 12 := .split 0 0x0 0 7 (137435724091812) box27654_6_gram61 box27654_6_gram82
private theorem box27654_6_gram60_checked : box27654_6_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram60_run box27654_6_gram60_left_eq box27654_6_gram60_right_eq box27654_6_gram61_checked box27654_6_gram82_checked

private def box27654_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram59_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_6_gram85_run0 : Option (Grid 12) := box27654_6_gram85_run0Rows.map Grid.ofRows
private theorem box27654_6_gram85_run0_eq : (box27654_6_gram59_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_6_gram85_run0 := by decide +kernel

private theorem box27654_6_gram85_run : box27654_6_gram59_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_6_gram85_run0 :=
  box27654_6_gram85_run0_eq

def box27654_6_gram85 : Tree 12 := .close 1 0x5471
private theorem box27654_6_gram85_checked : box27654_6_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram85_run (by decide +kernel)

def box27654_6_gram59 : Tree 12 := .split 0 0x0 1 7 (-54410776693872) box27654_6_gram60 box27654_6_gram85
private theorem box27654_6_gram59_checked : box27654_6_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box27654_6_gram59_run box27654_6_gram59_left_eq box27654_6_gram59_right_eq box27654_6_gram60_checked box27654_6_gram85_checked

private def box27654_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_6_gram58_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_6_gram86_run0 : Option (Grid 12) := box27654_6_gram86_run0Rows.map Grid.ofRows
private theorem box27654_6_gram86_run0_eq : (box27654_6_gram58_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_6_gram86_run0 := by decide +kernel

private theorem box27654_6_gram86_run : box27654_6_gram58_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_6_gram86_run0 :=
  box27654_6_gram86_run0_eq

def box27654_6_gram86 : Tree 12 := .close 1 0x5470
private theorem box27654_6_gram86_checked : box27654_6_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box27654_6_gram86_run (by decide +kernel)

def box27654_6_gram58 : Tree 12 := .split 0 0x0 0 7 (160313065870432) box27654_6_gram59 box27654_6_gram86
private theorem box27654_6_gram58_checked : box27654_6_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram58_run box27654_6_gram58_left_eq box27654_6_gram58_right_eq box27654_6_gram59_checked box27654_6_gram86_checked

def box27654_6_gram48 : Tree 12 := .split 0 0x0 1 7 (-88757445301765) box27654_6_gram49 box27654_6_gram58
theorem box27654_6_gram48_checked : box27654_6_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_6_gram48_run box27654_6_gram48_left_eq box27654_6_gram48_right_eq box27654_6_gram49_checked box27654_6_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
