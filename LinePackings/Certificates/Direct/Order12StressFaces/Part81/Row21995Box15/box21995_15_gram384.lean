module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram340_right.bind (run row21995Orientation.signs 2 0xb39898b1))).map Grid.toRows)
private def box21995_15_gram384_run0 : Option (Grid 12) := box21995_15_gram384_run0Rows.map Grid.ofRows
private theorem box21995_15_gram384_run0_eq : (box21995_15_gram340_right.bind (run row21995Orientation.signs 2 0xb39898b1)) = box21995_15_gram384_run0 := by decide +kernel

private theorem box21995_15_gram384_run : box21995_15_gram340_right.bind (run row21995Orientation.signs 2 0xb39898b1) = box21995_15_gram384_run0 :=
  box21995_15_gram384_run0_eq

private def box21995_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram384_run0 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box21995_15_gram384_left : Option (Grid 12) := box21995_15_gram384_leftRows.map Grid.ofRows
private theorem box21995_15_gram384_left_eq : splitChild? row21995Orientation.signs box21995_15_gram384_run0 0 0 0 5 (177467398948010) false = box21995_15_gram384_left := by decide +kernel

private def box21995_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram384_run0 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box21995_15_gram384_right : Option (Grid 12) := box21995_15_gram384_rightRows.map Grid.ofRows
private theorem box21995_15_gram384_right_eq : splitChild? row21995Orientation.signs box21995_15_gram384_run0 0 0 0 5 (177467398948010) true = box21995_15_gram384_right := by decide +kernel

private def box21995_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram384_left.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box21995_15_gram385_run0 : Option (Grid 12) := box21995_15_gram385_run0Rows.map Grid.ofRows
private theorem box21995_15_gram385_run0_eq : (box21995_15_gram384_left.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310)) = box21995_15_gram385_run0 := by decide +kernel

private theorem box21995_15_gram385_run : box21995_15_gram384_left.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310) = box21995_15_gram385_run0 :=
  box21995_15_gram385_run0_eq

def box21995_15_gram385 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box21995_15_gram385_checked : box21995_15_gram385.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram384_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram385_run (by decide +kernel)

private theorem box21995_15_gram386_run : box21995_15_gram384_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram384_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram384_right

private def box21995_15_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram384_right 0 0 1 11 (147394555198935) false).map Grid.toRows)
private def box21995_15_gram386_left : Option (Grid 12) := box21995_15_gram386_leftRows.map Grid.ofRows
private theorem box21995_15_gram386_left_eq : splitChild? row21995Orientation.signs box21995_15_gram384_right 0 0 1 11 (147394555198935) false = box21995_15_gram386_left := by decide +kernel

private def box21995_15_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram384_right 0 0 1 11 (147394555198935) true).map Grid.toRows)
private def box21995_15_gram386_right : Option (Grid 12) := box21995_15_gram386_rightRows.map Grid.ofRows
private theorem box21995_15_gram386_right_eq : splitChild? row21995Orientation.signs box21995_15_gram384_right 0 0 1 11 (147394555198935) true = box21995_15_gram386_right := by decide +kernel

private def box21995_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram386_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051))).map Grid.toRows)
private def box21995_15_gram387_run0 : Option (Grid 12) := box21995_15_gram387_run0Rows.map Grid.ofRows
private theorem box21995_15_gram387_run0_eq : (box21995_15_gram386_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051)) = box21995_15_gram387_run0 := by decide +kernel

private theorem box21995_15_gram387_run : box21995_15_gram386_left.bind (run row21995Orientation.signs 7 0xb031b39898b18130809390b1b051) = box21995_15_gram387_run0 :=
  box21995_15_gram387_run0_eq

def box21995_15_gram387 : Tree 12 := .close 7 0xb031b39898b18130809390b1b051
private theorem box21995_15_gram387_checked : box21995_15_gram387.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram386_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram387_run (by decide +kernel)

private def box21995_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram386_right.bind (run row21995Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21995_15_gram388_run0 : Option (Grid 12) := box21995_15_gram388_run0Rows.map Grid.ofRows
private theorem box21995_15_gram388_run0_eq : (box21995_15_gram386_right.bind (run row21995Orientation.signs 1 0xb031)) = box21995_15_gram388_run0 := by decide +kernel

private theorem box21995_15_gram388_run : box21995_15_gram386_right.bind (run row21995Orientation.signs 1 0xb031) = box21995_15_gram388_run0 :=
  box21995_15_gram388_run0_eq

def box21995_15_gram388 : Tree 12 := .close 1 0xb031
private theorem box21995_15_gram388_checked : box21995_15_gram388.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram386_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram388_run (by decide +kernel)

def box21995_15_gram386 : Tree 12 := .split 0 0x0 1 11 (147394555198935) box21995_15_gram387 box21995_15_gram388
private theorem box21995_15_gram386_checked : box21995_15_gram386.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram384_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram386_run box21995_15_gram386_left_eq box21995_15_gram386_right_eq box21995_15_gram387_checked box21995_15_gram388_checked

def box21995_15_gram384 : Tree 12 := .split 2 0xb39898b1 0 5 (177467398948010) box21995_15_gram385 box21995_15_gram386
theorem box21995_15_gram384_checked : box21995_15_gram384.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram340_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram384_run box21995_15_gram384_left_eq box21995_15_gram384_right_eq box21995_15_gram385_checked box21995_15_gram386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
