module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

/-! # Gram checks for row 29512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_12_gram56_run : box29512_12_gram55_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram55_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram55_left

private def box29512_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram55_left 0 0 4 8 (-94839057151027) false).map Grid.toRows)
private def box29512_12_gram56_left : Option (Grid 12) := box29512_12_gram56_leftRows.map Grid.ofRows
private theorem box29512_12_gram56_left_eq : splitChild? row29512Orientation.signs box29512_12_gram55_left 0 0 4 8 (-94839057151027) false = box29512_12_gram56_left := by decide +kernel

private def box29512_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram55_left 0 0 4 8 (-94839057151027) true).map Grid.toRows)
private def box29512_12_gram56_right : Option (Grid 12) := box29512_12_gram56_rightRows.map Grid.ofRows
private theorem box29512_12_gram56_right_eq : splitChild? row29512Orientation.signs box29512_12_gram55_left 0 0 4 8 (-94839057151027) true = box29512_12_gram56_right := by decide +kernel

private theorem box29512_12_gram57_run : box29512_12_gram56_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram56_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram56_left

private def box29512_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram56_left 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box29512_12_gram57_left : Option (Grid 12) := box29512_12_gram57_leftRows.map Grid.ofRows
private theorem box29512_12_gram57_left_eq : splitChild? row29512Orientation.signs box29512_12_gram56_left 0 0 0 8 (141863825270063) false = box29512_12_gram57_left := by decide +kernel

private def box29512_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram56_left 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box29512_12_gram57_right : Option (Grid 12) := box29512_12_gram57_rightRows.map Grid.ofRows
private theorem box29512_12_gram57_right_eq : splitChild? row29512Orientation.signs box29512_12_gram56_left 0 0 0 8 (141863825270063) true = box29512_12_gram57_right := by decide +kernel

private def box29512_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram57_left.bind (run row29512Orientation.signs 12 0xa084a074a7808740a0989083874287214280834081408130))).map Grid.toRows)
private def box29512_12_gram58_run0 : Option (Grid 12) := box29512_12_gram58_run0Rows.map Grid.ofRows
private theorem box29512_12_gram58_run0_eq : (box29512_12_gram57_left.bind (run row29512Orientation.signs 12 0xa084a074a7808740a0989083874287214280834081408130)) = box29512_12_gram58_run0 := by decide +kernel

private theorem box29512_12_gram58_run : box29512_12_gram57_left.bind (run row29512Orientation.signs 12 0xa084a074a7808740a0989083874287214280834081408130) = box29512_12_gram58_run0 :=
  box29512_12_gram58_run0_eq

def box29512_12_gram58 : Tree 12 := .close 12 0xa084a074a7808740a0989083874287214280834081408130
private theorem box29512_12_gram58_checked : box29512_12_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram58_run (by decide +kernel)

private def box29512_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram57_right.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_12_gram59_run0 : Option (Grid 12) := box29512_12_gram59_run0Rows.map Grid.ofRows
private theorem box29512_12_gram59_run0_eq : (box29512_12_gram57_right.bind (run row29512Orientation.signs 1 0x8130)) = box29512_12_gram59_run0 := by decide +kernel

private theorem box29512_12_gram59_run : box29512_12_gram57_right.bind (run row29512Orientation.signs 1 0x8130) = box29512_12_gram59_run0 :=
  box29512_12_gram59_run0_eq

private def box29512_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram59_run0 0 0 4 8 (-106214206428788) false).map Grid.toRows)
private def box29512_12_gram59_left : Option (Grid 12) := box29512_12_gram59_leftRows.map Grid.ofRows
private theorem box29512_12_gram59_left_eq : splitChild? row29512Orientation.signs box29512_12_gram59_run0 0 0 4 8 (-106214206428788) false = box29512_12_gram59_left := by decide +kernel

private def box29512_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram59_run0 0 0 4 8 (-106214206428788) true).map Grid.toRows)
private def box29512_12_gram59_right : Option (Grid 12) := box29512_12_gram59_rightRows.map Grid.ofRows
private theorem box29512_12_gram59_right_eq : splitChild? row29512Orientation.signs box29512_12_gram59_run0 0 0 4 8 (-106214206428788) true = box29512_12_gram59_right := by decide +kernel

private def box29512_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram59_left.bind (run row29512Orientation.signs 28 0xa1656184a6726472768161a581a4a2847184a28342803280a740a3408340a1408140a13080a4a084a0828740a28487318721428083408140))).map Grid.toRows)
private def box29512_12_gram60_run0 : Option (Grid 12) := box29512_12_gram60_run0Rows.map Grid.ofRows
private theorem box29512_12_gram60_run0_eq : (box29512_12_gram59_left.bind (run row29512Orientation.signs 28 0xa1656184a6726472768161a581a4a2847184a28342803280a740a3408340a1408140a13080a4a084a0828740a28487318721428083408140)) = box29512_12_gram60_run0 := by decide +kernel

private theorem box29512_12_gram60_run : box29512_12_gram59_left.bind (run row29512Orientation.signs 28 0xa1656184a6726472768161a581a4a2847184a28342803280a740a3408340a1408140a13080a4a084a0828740a28487318721428083408140) = box29512_12_gram60_run0 :=
  box29512_12_gram60_run0_eq

def box29512_12_gram60 : Tree 12 := .close 28 0xa1656184a6726472768161a581a4a2847184a28342803280a740a3408340a1408140a13080a4a084a0828740a28487318721428083408140
private theorem box29512_12_gram60_checked : box29512_12_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram60_run (by decide +kernel)

private def box29512_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram59_right.bind (run row29512Orientation.signs 32 0x8062867161a581a476847184a65353a16381a65164806380a3408340a1408140a1306187608780a47184a08464727680874064206320a098908387428721428083408140))).map Grid.toRows)
private def box29512_12_gram61_run0 : Option (Grid 12) := box29512_12_gram61_run0Rows.map Grid.ofRows
private theorem box29512_12_gram61_run0_eq : (box29512_12_gram59_right.bind (run row29512Orientation.signs 32 0x8062867161a581a476847184a65353a16381a65164806380a3408340a1408140a1306187608780a47184a08464727680874064206320a098908387428721428083408140)) = box29512_12_gram61_run0 := by decide +kernel

private def box29512_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram61_run0.bind (run row29512Orientation.signs 2 0x80628671))).map Grid.toRows)
private def box29512_12_gram61_run32 : Option (Grid 12) := box29512_12_gram61_run32Rows.map Grid.ofRows
private theorem box29512_12_gram61_run32_eq : (box29512_12_gram61_run0.bind (run row29512Orientation.signs 2 0x80628671)) = box29512_12_gram61_run32 := by decide +kernel

private theorem box29512_12_gram61_run : box29512_12_gram59_right.bind (run row29512Orientation.signs 34 0x8062867161a581a476847184a65353a16381a65164806380a3408340a1408140a1306187608780a47184a08464727680874064206320a098908387428721428083408140) = box29512_12_gram61_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x8062867161a581a476847184a65353a16381a65164806380a3408340a1408140a1306187608780a47184a08464727680874064206320a098908387428721428083408140 box29512_12_gram61_run0_eq (box29512_12_gram61_run32_eq)

def box29512_12_gram61 : Tree 12 := .close 34 0x8062867161a581a476847184a65353a16381a65164806380a3408340a1408140a1306187608780a47184a08464727680874064206320a098908387428721428083408140
private theorem box29512_12_gram61_checked : box29512_12_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram61_run (by decide +kernel)

def box29512_12_gram59 : Tree 12 := .split 1 0x8130 4 8 (-106214206428788) box29512_12_gram60 box29512_12_gram61
private theorem box29512_12_gram59_checked : box29512_12_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram59_run box29512_12_gram59_left_eq box29512_12_gram59_right_eq box29512_12_gram60_checked box29512_12_gram61_checked

def box29512_12_gram57 : Tree 12 := .split 0 0x0 0 8 (141863825270063) box29512_12_gram58 box29512_12_gram59
private theorem box29512_12_gram57_checked : box29512_12_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram57_run box29512_12_gram57_left_eq box29512_12_gram57_right_eq box29512_12_gram58_checked box29512_12_gram59_checked

private theorem box29512_12_gram62_run : box29512_12_gram56_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram56_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram56_right

private def box29512_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram56_right 0 0 0 8 (141863825270063) false).map Grid.toRows)
private def box29512_12_gram62_left : Option (Grid 12) := box29512_12_gram62_leftRows.map Grid.ofRows
private theorem box29512_12_gram62_left_eq : splitChild? row29512Orientation.signs box29512_12_gram56_right 0 0 0 8 (141863825270063) false = box29512_12_gram62_left := by decide +kernel

private def box29512_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram56_right 0 0 0 8 (141863825270063) true).map Grid.toRows)
private def box29512_12_gram62_right : Option (Grid 12) := box29512_12_gram62_rightRows.map Grid.ofRows
private theorem box29512_12_gram62_right_eq : splitChild? row29512Orientation.signs box29512_12_gram56_right 0 0 0 8 (141863825270063) true = box29512_12_gram62_right := by decide +kernel

private def box29512_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram62_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_12_gram63_run0 : Option (Grid 12) := box29512_12_gram63_run0Rows.map Grid.ofRows
private theorem box29512_12_gram63_run0_eq : (box29512_12_gram62_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_12_gram63_run0 := by decide +kernel

private theorem box29512_12_gram63_run : box29512_12_gram62_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_12_gram63_run0 :=
  box29512_12_gram63_run0_eq

def box29512_12_gram63 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_12_gram63_checked : box29512_12_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram63_run (by decide +kernel)

private def box29512_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram62_right.bind (run row29512Orientation.signs 32 0x806286718761872187a06187718661a581a47681a651a041a740a140618761a5a16581a4a651a041a18761876087a7847184a0847682a0828740a284a253873187214280834081408130))).map Grid.toRows)
private def box29512_12_gram64_run0 : Option (Grid 12) := box29512_12_gram64_run0Rows.map Grid.ofRows
private theorem box29512_12_gram64_run0_eq : (box29512_12_gram62_right.bind (run row29512Orientation.signs 32 0x806286718761872187a06187718661a581a47681a651a041a740a140618761a5a16581a4a651a041a18761876087a7847184a0847682a0828740a284a253873187214280834081408130)) = box29512_12_gram64_run0 := by decide +kernel

private def box29512_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram64_run0.bind (run row29512Orientation.signs 5 0x806286718761872187a0))).map Grid.toRows)
private def box29512_12_gram64_run32 : Option (Grid 12) := box29512_12_gram64_run32Rows.map Grid.ofRows
private theorem box29512_12_gram64_run32_eq : (box29512_12_gram64_run0.bind (run row29512Orientation.signs 5 0x806286718761872187a0)) = box29512_12_gram64_run32 := by decide +kernel

private theorem box29512_12_gram64_run : box29512_12_gram62_right.bind (run row29512Orientation.signs 37 0x806286718761872187a06187718661a581a47681a651a041a740a140618761a5a16581a4a651a041a18761876087a7847184a0847682a0828740a284a253873187214280834081408130) = box29512_12_gram64_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x806286718761872187a06187718661a581a47681a651a041a740a140618761a5a16581a4a651a041a18761876087a7847184a0847682a0828740a284a253873187214280834081408130 box29512_12_gram64_run0_eq (box29512_12_gram64_run32_eq)

def box29512_12_gram64 : Tree 12 := .close 37 0x806286718761872187a06187718661a581a47681a651a041a740a140618761a5a16581a4a651a041a18761876087a7847184a0847682a0828740a284a253873187214280834081408130
private theorem box29512_12_gram64_checked : box29512_12_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram64_run (by decide +kernel)

def box29512_12_gram62 : Tree 12 := .split 0 0x0 0 8 (141863825270063) box29512_12_gram63 box29512_12_gram64
private theorem box29512_12_gram62_checked : box29512_12_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram62_run box29512_12_gram62_left_eq box29512_12_gram62_right_eq box29512_12_gram63_checked box29512_12_gram64_checked

def box29512_12_gram56 : Tree 12 := .split 0 0x0 4 8 (-94839057151027) box29512_12_gram57 box29512_12_gram62
theorem box29512_12_gram56_checked : box29512_12_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram56_run box29512_12_gram56_left_eq box29512_12_gram56_right_eq box29512_12_gram57_checked box29512_12_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
