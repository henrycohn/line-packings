module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

/-! # Gram checks for row 29512 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram43_right.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_9_gram51_run0 : Option (Grid 12) := box29512_9_gram51_run0Rows.map Grid.ofRows
private theorem box29512_9_gram51_run0_eq : (box29512_9_gram43_right.bind (run row29512Orientation.signs 1 0x8340)) = box29512_9_gram51_run0 := by decide +kernel

private theorem box29512_9_gram51_run : box29512_9_gram43_right.bind (run row29512Orientation.signs 1 0x8340) = box29512_9_gram51_run0 :=
  box29512_9_gram51_run0_eq

private def box29512_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram51_run0 0 0 4 8 (-92379220116637) false).map Grid.toRows)
private def box29512_9_gram51_left : Option (Grid 12) := box29512_9_gram51_leftRows.map Grid.ofRows
private theorem box29512_9_gram51_left_eq : splitChild? row29512Orientation.signs box29512_9_gram51_run0 0 0 4 8 (-92379220116637) false = box29512_9_gram51_left := by decide +kernel

private def box29512_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram51_run0 0 0 4 8 (-92379220116637) true).map Grid.toRows)
private def box29512_9_gram51_right : Option (Grid 12) := box29512_9_gram51_rightRows.map Grid.ofRows
private theorem box29512_9_gram51_right_eq : splitChild? row29512Orientation.signs box29512_9_gram51_run0 0 0 4 8 (-92379220116637) true = box29512_9_gram51_right := by decide +kernel

private theorem box29512_9_gram52_run : box29512_9_gram51_left.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram51_left :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram51_left

private def box29512_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram51_left 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box29512_9_gram52_left : Option (Grid 12) := box29512_9_gram52_leftRows.map Grid.ofRows
private theorem box29512_9_gram52_left_eq : splitChild? row29512Orientation.signs box29512_9_gram51_left 0 0 0 8 (184993823925872) false = box29512_9_gram52_left := by decide +kernel

private def box29512_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram51_left 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box29512_9_gram52_right : Option (Grid 12) := box29512_9_gram52_rightRows.map Grid.ofRows
private theorem box29512_9_gram52_right_eq : splitChild? row29512Orientation.signs box29512_9_gram51_left 0 0 0 8 (184993823925872) true = box29512_9_gram52_right := by decide +kernel

private def box29512_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram52_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_9_gram53_run0 : Option (Grid 12) := box29512_9_gram53_run0Rows.map Grid.ofRows
private theorem box29512_9_gram53_run0_eq : (box29512_9_gram52_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_9_gram53_run0 := by decide +kernel

private theorem box29512_9_gram53_run : box29512_9_gram52_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_9_gram53_run0 :=
  box29512_9_gram53_run0_eq

private def box29512_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram53_run0 0 0 4 8 (-103889522325758) false).map Grid.toRows)
private def box29512_9_gram53_left : Option (Grid 12) := box29512_9_gram53_leftRows.map Grid.ofRows
private theorem box29512_9_gram53_left_eq : splitChild? row29512Orientation.signs box29512_9_gram53_run0 0 0 4 8 (-103889522325758) false = box29512_9_gram53_left := by decide +kernel

private def box29512_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram53_run0 0 0 4 8 (-103889522325758) true).map Grid.toRows)
private def box29512_9_gram53_right : Option (Grid 12) := box29512_9_gram53_rightRows.map Grid.ofRows
private theorem box29512_9_gram53_right_eq : splitChild? row29512Orientation.signs box29512_9_gram53_run0 0 0 4 8 (-103889522325758) true = box29512_9_gram53_right := by decide +kernel

private def box29512_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram53_left.bind (run row29512Orientation.signs 6 0xa2832130a284428032808340))).map Grid.toRows)
private def box29512_9_gram54_run0 : Option (Grid 12) := box29512_9_gram54_run0Rows.map Grid.ofRows
private theorem box29512_9_gram54_run0_eq : (box29512_9_gram53_left.bind (run row29512Orientation.signs 6 0xa2832130a284428032808340)) = box29512_9_gram54_run0 := by decide +kernel

private theorem box29512_9_gram54_run : box29512_9_gram53_left.bind (run row29512Orientation.signs 6 0xa2832130a284428032808340) = box29512_9_gram54_run0 :=
  box29512_9_gram54_run0_eq

private def box29512_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram54_run0 0 0 0 8 (173749614784888) false).map Grid.toRows)
private def box29512_9_gram54_left : Option (Grid 12) := box29512_9_gram54_leftRows.map Grid.ofRows
private theorem box29512_9_gram54_left_eq : splitChild? row29512Orientation.signs box29512_9_gram54_run0 0 0 0 8 (173749614784888) false = box29512_9_gram54_left := by decide +kernel

private def box29512_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram54_run0 0 0 0 8 (173749614784888) true).map Grid.toRows)
private def box29512_9_gram54_right : Option (Grid 12) := box29512_9_gram54_rightRows.map Grid.ofRows
private theorem box29512_9_gram54_right_eq : splitChild? row29512Orientation.signs box29512_9_gram54_run0 0 0 0 8 (173749614784888) true = box29512_9_gram54_right := by decide +kernel

private def box29512_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram54_left.bind (run row29512Orientation.signs 14 0xa165a6846184647276816481642061a5a685a184a132428032808140))).map Grid.toRows)
private def box29512_9_gram55_run0 : Option (Grid 12) := box29512_9_gram55_run0Rows.map Grid.ofRows
private theorem box29512_9_gram55_run0_eq : (box29512_9_gram54_left.bind (run row29512Orientation.signs 14 0xa165a6846184647276816481642061a5a685a184a132428032808140)) = box29512_9_gram55_run0 := by decide +kernel

private theorem box29512_9_gram55_run : box29512_9_gram54_left.bind (run row29512Orientation.signs 14 0xa165a6846184647276816481642061a5a685a184a132428032808140) = box29512_9_gram55_run0 :=
  box29512_9_gram55_run0_eq

def box29512_9_gram55 : Tree 12 := .close 14 0xa165a6846184647276816481642061a5a685a184a132428032808140
private theorem box29512_9_gram55_checked : box29512_9_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram55_run (by decide +kernel)

private def box29512_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram54_right.bind (run row29512Orientation.signs 32 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a65161a5a68476816481a65161a5a65161a5a651a740a340a1406184a084647276816481a041874061a5a685a184618464826472a132768187314280328083408140))).map Grid.toRows)
private def box29512_9_gram56_run0 : Option (Grid 12) := box29512_9_gram56_run0Rows.map Grid.ofRows
private theorem box29512_9_gram56_run0_eq : (box29512_9_gram54_right.bind (run row29512Orientation.signs 32 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a65161a5a68476816481a65161a5a65161a5a651a740a340a1406184a084647276816481a041874061a5a685a184618464826472a132768187314280328083408140)) = box29512_9_gram56_run0 := by decide +kernel

private def box29512_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram56_run0.bind (run row29512Orientation.signs 15 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a651))).map Grid.toRows)
private def box29512_9_gram56_run32 : Option (Grid 12) := box29512_9_gram56_run32Rows.map Grid.ofRows
private theorem box29512_9_gram56_run32_eq : (box29512_9_gram56_run0.bind (run row29512Orientation.signs 15 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a651)) = box29512_9_gram56_run32 := by decide +kernel

private theorem box29512_9_gram56_run : box29512_9_gram54_right.bind (run row29512Orientation.signs 47 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a65161a5a68476816481a65161a5a65161a5a651a740a340a1406184a084647276816481a041874061a5a685a184618464826472a132768187314280328083408140) = box29512_9_gram56_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a65161a5a68476816481a65161a5a65161a5a651a740a340a1406184a084647276816481a041874061a5a685a184618464826472a132768187314280328083408140 box29512_9_gram56_run0_eq (box29512_9_gram56_run32_eq)

def box29512_9_gram56 : Tree 12 := .close 47 0x817661a5a165a6848632768164816381a65163a761a5a68464816381a65161a5a68476816481a65161a5a65161a5a651a740a340a1406184a084647276816481a041874061a5a685a184618464826472a132768187314280328083408140
private theorem box29512_9_gram56_checked : box29512_9_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram56_run (by decide +kernel)

def box29512_9_gram54 : Tree 12 := .split 6 0xa2832130a284428032808340 0 8 (173749614784888) box29512_9_gram55 box29512_9_gram56
private theorem box29512_9_gram54_checked : box29512_9_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram54_run box29512_9_gram54_left_eq box29512_9_gram54_right_eq box29512_9_gram55_checked box29512_9_gram56_checked

private def box29512_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram53_right.bind (run row29512Orientation.signs 32 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a497817681a651a041a14061a5a165a651a041a140618781a4768161a5a165a651a041a1406187768161a581a4a184a084a187a087a685a78471848740874242808140))).map Grid.toRows)
private def box29512_9_gram57_run0 : Option (Grid 12) := box29512_9_gram57_run0Rows.map Grid.ofRows
private theorem box29512_9_gram57_run0_eq : (box29512_9_gram53_right.bind (run row29512Orientation.signs 32 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a497817681a651a041a14061a5a165a651a041a140618781a4768161a5a165a651a041a1406187768161a581a4a184a084a187a087a685a78471848740874242808140)) = box29512_9_gram57_run0 := by decide +kernel

private def box29512_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram57_run0.bind (run row29512Orientation.signs 22 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a49781))).map Grid.toRows)
private def box29512_9_gram57_run32 : Option (Grid 12) := box29512_9_gram57_run32Rows.map Grid.ofRows
private theorem box29512_9_gram57_run32_eq : (box29512_9_gram57_run0.bind (run row29512Orientation.signs 22 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a49781)) = box29512_9_gram57_run32 := by decide +kernel

private theorem box29512_9_gram57_run : box29512_9_gram53_right.bind (run row29512Orientation.signs 54 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a497817681a651a041a14061a5a165a651a041a140618781a4768161a5a165a651a041a1406187768161a581a4a184a084a187a087a685a78471848740874242808140) = box29512_9_gram57_run32 :=
  run_from_eq row29512Orientation.signs 32 22 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a497817681a651a041a14061a5a165a651a041a140618781a4768161a5a165a651a041a1406187768161a581a4a184a084a187a087a685a78471848740874242808140 box29512_9_gram57_run0_eq (box29512_9_gram57_run32_eq)

private def box29512_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram57_run32 0 0 0 8 (173749614784888) false).map Grid.toRows)
private def box29512_9_gram57_left : Option (Grid 12) := box29512_9_gram57_leftRows.map Grid.ofRows
private theorem box29512_9_gram57_left_eq : splitChild? row29512Orientation.signs box29512_9_gram57_run32 0 0 0 8 (173749614784888) false = box29512_9_gram57_left := by decide +kernel

private def box29512_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram57_run32 0 0 0 8 (173749614784888) true).map Grid.toRows)
private def box29512_9_gram57_right : Option (Grid 12) := box29512_9_gram57_rightRows.map Grid.ofRows
private theorem box29512_9_gram57_right_eq : splitChild? row29512Orientation.signs box29512_9_gram57_run32 0 0 0 8 (173749614784888) true = box29512_9_gram57_right := by decide +kernel

private def box29512_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram57_left.bind (run row29512Orientation.signs 9 0x87618741718661a5a1847184872187408140))).map Grid.toRows)
private def box29512_9_gram58_run0 : Option (Grid 12) := box29512_9_gram58_run0Rows.map Grid.ofRows
private theorem box29512_9_gram58_run0_eq : (box29512_9_gram57_left.bind (run row29512Orientation.signs 9 0x87618741718661a5a1847184872187408140)) = box29512_9_gram58_run0 := by decide +kernel

private theorem box29512_9_gram58_run : box29512_9_gram57_left.bind (run row29512Orientation.signs 9 0x87618741718661a5a1847184872187408140) = box29512_9_gram58_run0 :=
  box29512_9_gram58_run0_eq

def box29512_9_gram58 : Tree 12 := .close 9 0x87618741718661a5a1847184872187408140
private theorem box29512_9_gram58_checked : box29512_9_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram58_run (by decide +kernel)

private def box29512_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram57_right.bind (run row29512Orientation.signs 32 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a165978196817681a651a041a14096b7618797b6718661a5a165978196817681a651a04196b7618797b6718661a5a165768471846472978196816481a6514280a1408140))).map Grid.toRows)
private def box29512_9_gram59_run0 : Option (Grid 12) := box29512_9_gram59_run0Rows.map Grid.ofRows
private theorem box29512_9_gram59_run0_eq : (box29512_9_gram57_right.bind (run row29512Orientation.signs 32 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a165978196817681a651a041a14096b7618797b6718661a5a165978196817681a651a04196b7618797b6718661a5a165768471846472978196816481a6514280a1408140)) = box29512_9_gram59_run0 := by decide +kernel

private def box29512_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram59_run0.bind (run row29512Orientation.signs 19 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a1659781))).map Grid.toRows)
private def box29512_9_gram59_run32 : Option (Grid 12) := box29512_9_gram59_run32Rows.map Grid.ofRows
private theorem box29512_9_gram59_run32_eq : (box29512_9_gram59_run0.bind (run row29512Orientation.signs 19 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a1659781)) = box29512_9_gram59_run32 := by decide +kernel

private theorem box29512_9_gram59_run : box29512_9_gram57_right.bind (run row29512Orientation.signs 51 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a165978196817681a651a041a14096b7618797b6718661a5a165978196817681a651a04196b7618797b6718661a5a165768471846472978196816481a6514280a1408140) = box29512_9_gram59_run32 :=
  run_from_eq row29512Orientation.signs 32 19 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a165978196817681a651a041a14096b7618797b6718661a5a165978196817681a651a04196b7618797b6718661a5a165768471846472978196816481a6514280a1408140 box29512_9_gram59_run0_eq (box29512_9_gram59_run32_eq)

def box29512_9_gram59 : Tree 12 := .close 51 0x867176b996b797b661a5768471848791978196816481a651a14096b797b6718661a5a165978196817681a651a041a14096b7618797b6718661a5a165978196817681a651a04196b7618797b6718661a5a165768471846472978196816481a6514280a1408140
private theorem box29512_9_gram59_checked : box29512_9_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram59_run (by decide +kernel)

def box29512_9_gram57 : Tree 12 := .split 54 0x96b7648797b6718661a5a651a04196b7618797b661a5a165978196817681a651a14096b7618761a581a497817681a651a041a14061a5a165a651a041a140618781a4768161a5a165a651a041a1406187768161a581a4a184a084a187a087a685a78471848740874242808140 0 8 (173749614784888) box29512_9_gram58 box29512_9_gram59
private theorem box29512_9_gram57_checked : box29512_9_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram57_run box29512_9_gram57_left_eq box29512_9_gram57_right_eq box29512_9_gram58_checked box29512_9_gram59_checked

def box29512_9_gram53 : Tree 12 := .split 1 0x8130 4 8 (-103889522325758) box29512_9_gram54 box29512_9_gram57
private theorem box29512_9_gram53_checked : box29512_9_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram53_run box29512_9_gram53_left_eq box29512_9_gram53_right_eq box29512_9_gram54_checked box29512_9_gram57_checked

private def box29512_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram52_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_9_gram60_run0 : Option (Grid 12) := box29512_9_gram60_run0Rows.map Grid.ofRows
private theorem box29512_9_gram60_run0_eq : (box29512_9_gram52_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_9_gram60_run0 := by decide +kernel

private theorem box29512_9_gram60_run : box29512_9_gram52_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_9_gram60_run0 :=
  box29512_9_gram60_run0_eq

private def box29512_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram60_run0 0 0 4 8 (-103889522325758) false).map Grid.toRows)
private def box29512_9_gram60_left : Option (Grid 12) := box29512_9_gram60_leftRows.map Grid.ofRows
private theorem box29512_9_gram60_left_eq : splitChild? row29512Orientation.signs box29512_9_gram60_run0 0 0 4 8 (-103889522325758) false = box29512_9_gram60_left := by decide +kernel

private def box29512_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram60_run0 0 0 4 8 (-103889522325758) true).map Grid.toRows)
private def box29512_9_gram60_right : Option (Grid 12) := box29512_9_gram60_rightRows.map Grid.ofRows
private theorem box29512_9_gram60_right_eq : splitChild? row29512Orientation.signs box29512_9_gram60_run0 0 0 4 8 (-103889522325758) true = box29512_9_gram60_right := by decide +kernel

private def box29512_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram60_left.bind (run row29512Orientation.signs 2 0x81308340))).map Grid.toRows)
private def box29512_9_gram61_run0 : Option (Grid 12) := box29512_9_gram61_run0Rows.map Grid.ofRows
private theorem box29512_9_gram61_run0_eq : (box29512_9_gram60_left.bind (run row29512Orientation.signs 2 0x81308340)) = box29512_9_gram61_run0 := by decide +kernel

private theorem box29512_9_gram61_run : box29512_9_gram60_left.bind (run row29512Orientation.signs 2 0x81308340) = box29512_9_gram61_run0 :=
  box29512_9_gram61_run0_eq

private def box29512_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram61_run0 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box29512_9_gram61_left : Option (Grid 12) := box29512_9_gram61_leftRows.map Grid.ofRows
private theorem box29512_9_gram61_left_eq : splitChild? row29512Orientation.signs box29512_9_gram61_run0 0 0 0 8 (196238033066856) false = box29512_9_gram61_left := by decide +kernel

private def box29512_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram61_run0 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box29512_9_gram61_right : Option (Grid 12) := box29512_9_gram61_rightRows.map Grid.ofRows
private theorem box29512_9_gram61_right_eq : splitChild? row29512Orientation.signs box29512_9_gram61_run0 0 0 0 8 (196238033066856) true = box29512_9_gram61_right := by decide +kernel

private def box29512_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram61_left.bind (run row29512Orientation.signs 19 0xa65161a561846481a65161846472768161a5a685a184a13287402130a2848742428032808140))).map Grid.toRows)
private def box29512_9_gram62_run0 : Option (Grid 12) := box29512_9_gram62_run0Rows.map Grid.ofRows
private theorem box29512_9_gram62_run0_eq : (box29512_9_gram61_left.bind (run row29512Orientation.signs 19 0xa65161a561846481a65161846472768161a5a685a184a13287402130a2848742428032808140)) = box29512_9_gram62_run0 := by decide +kernel

private theorem box29512_9_gram62_run : box29512_9_gram61_left.bind (run row29512Orientation.signs 19 0xa65161a561846481a65161846472768161a5a685a184a13287402130a2848742428032808140) = box29512_9_gram62_run0 :=
  box29512_9_gram62_run0_eq

private def box29512_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram62_run0 0 0 4 8 (-109644673430318) false).map Grid.toRows)
private def box29512_9_gram62_left : Option (Grid 12) := box29512_9_gram62_leftRows.map Grid.ofRows
private theorem box29512_9_gram62_left_eq : splitChild? row29512Orientation.signs box29512_9_gram62_run0 0 0 4 8 (-109644673430318) false = box29512_9_gram62_left := by decide +kernel

private def box29512_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram62_run0 0 0 4 8 (-109644673430318) true).map Grid.toRows)
private def box29512_9_gram62_right : Option (Grid 12) := box29512_9_gram62_rightRows.map Grid.ofRows
private theorem box29512_9_gram62_right_eq : splitChild? row29512Orientation.signs box29512_9_gram62_run0 0 0 4 8 (-109644673430318) true = box29512_9_gram62_right := by decide +kernel

private def box29512_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram62_left.bind (run row29512Orientation.signs 12 0xa165a68461846481867161a5a684a1846472648142808140))).map Grid.toRows)
private def box29512_9_gram63_run0 : Option (Grid 12) := box29512_9_gram63_run0Rows.map Grid.ofRows
private theorem box29512_9_gram63_run0_eq : (box29512_9_gram62_left.bind (run row29512Orientation.signs 12 0xa165a68461846481867161a5a684a1846472648142808140)) = box29512_9_gram63_run0 := by decide +kernel

private theorem box29512_9_gram63_run : box29512_9_gram62_left.bind (run row29512Orientation.signs 12 0xa165a68461846481867161a5a684a1846472648142808140) = box29512_9_gram63_run0 :=
  box29512_9_gram63_run0_eq

def box29512_9_gram63 : Tree 12 := .close 12 0xa165a68461846481867161a5a684a1846472648142808140
private theorem box29512_9_gram63_checked : box29512_9_gram63.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram62_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram63_run (by decide +kernel)

private def box29512_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram62_right.bind (run row29512Orientation.signs 20 0x817661a5a165a6847684718464818761a65161a5a165a6847684a184618464726481428087408140))).map Grid.toRows)
private def box29512_9_gram64_run0 : Option (Grid 12) := box29512_9_gram64_run0Rows.map Grid.ofRows
private theorem box29512_9_gram64_run0_eq : (box29512_9_gram62_right.bind (run row29512Orientation.signs 20 0x817661a5a165a6847684718464818761a65161a5a165a6847684a184618464726481428087408140)) = box29512_9_gram64_run0 := by decide +kernel

private theorem box29512_9_gram64_run : box29512_9_gram62_right.bind (run row29512Orientation.signs 20 0x817661a5a165a6847684718464818761a65161a5a165a6847684a184618464726481428087408140) = box29512_9_gram64_run0 :=
  box29512_9_gram64_run0_eq

def box29512_9_gram64 : Tree 12 := .close 20 0x817661a5a165a6847684718464818761a65161a5a165a6847684a184618464726481428087408140
private theorem box29512_9_gram64_checked : box29512_9_gram64.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram64_run (by decide +kernel)

def box29512_9_gram62 : Tree 12 := .split 19 0xa65161a561846481a65161846472768161a5a685a184a13287402130a2848742428032808140 4 8 (-109644673430318) box29512_9_gram63 box29512_9_gram64
private theorem box29512_9_gram62_checked : box29512_9_gram62.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram62_run box29512_9_gram62_left_eq box29512_9_gram62_right_eq box29512_9_gram63_checked box29512_9_gram64_checked

private def box29512_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram61_right.bind (run row29512Orientation.signs 12 0x61a587a4a740a041a184a1322130a2844280328081408320))).map Grid.toRows)
private def box29512_9_gram65_run0 : Option (Grid 12) := box29512_9_gram65_run0Rows.map Grid.ofRows
private theorem box29512_9_gram65_run0_eq : (box29512_9_gram61_right.bind (run row29512Orientation.signs 12 0x61a587a4a740a041a184a1322130a2844280328081408320)) = box29512_9_gram65_run0 := by decide +kernel

private theorem box29512_9_gram65_run : box29512_9_gram61_right.bind (run row29512Orientation.signs 12 0x61a587a4a740a041a184a1322130a2844280328081408320) = box29512_9_gram65_run0 :=
  box29512_9_gram65_run0_eq

private def box29512_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram65_run0 0 0 4 8 (-109644673430318) false).map Grid.toRows)
private def box29512_9_gram65_left : Option (Grid 12) := box29512_9_gram65_leftRows.map Grid.ofRows
private theorem box29512_9_gram65_left_eq : splitChild? row29512Orientation.signs box29512_9_gram65_run0 0 0 4 8 (-109644673430318) false = box29512_9_gram65_left := by decide +kernel

private def box29512_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram65_run0 0 0 4 8 (-109644673430318) true).map Grid.toRows)
private def box29512_9_gram65_right : Option (Grid 12) := box29512_9_gram65_rightRows.map Grid.ofRows
private theorem box29512_9_gram65_right_eq : splitChild? row29512Orientation.signs box29512_9_gram65_run0 0 0 4 8 (-109644673430318) true = box29512_9_gram65_right := by decide +kernel

private def box29512_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram65_left.bind (run row29512Orientation.signs 32 0x817661a5a165a68476848672768164818761a65187217621714021303210648761a5a68470828672617276816481a6518721714021303210648770828672617276816481872171402130321061a5a685a184218370828721874083408140))).map Grid.toRows)
private def box29512_9_gram66_run0 : Option (Grid 12) := box29512_9_gram66_run0Rows.map Grid.ofRows
private theorem box29512_9_gram66_run0_eq : (box29512_9_gram65_left.bind (run row29512Orientation.signs 32 0x817661a5a165a68476848672768164818761a65187217621714021303210648761a5a68470828672617276816481a6518721714021303210648770828672617276816481872171402130321061a5a685a184218370828721874083408140)) = box29512_9_gram66_run0 := by decide +kernel

private def box29512_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram66_run0.bind (run row29512Orientation.signs 15 0x817661a5a165a68476848672768164818761a65187217621714021303210))).map Grid.toRows)
private def box29512_9_gram66_run32 : Option (Grid 12) := box29512_9_gram66_run32Rows.map Grid.ofRows
private theorem box29512_9_gram66_run32_eq : (box29512_9_gram66_run0.bind (run row29512Orientation.signs 15 0x817661a5a165a68476848672768164818761a65187217621714021303210)) = box29512_9_gram66_run32 := by decide +kernel

private theorem box29512_9_gram66_run : box29512_9_gram65_left.bind (run row29512Orientation.signs 47 0x817661a5a165a68476848672768164818761a65187217621714021303210648761a5a68470828672617276816481a6518721714021303210648770828672617276816481872171402130321061a5a685a184218370828721874083408140) = box29512_9_gram66_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x817661a5a165a68476848672768164818761a65187217621714021303210648761a5a68470828672617276816481a6518721714021303210648770828672617276816481872171402130321061a5a685a184218370828721874083408140 box29512_9_gram66_run0_eq (box29512_9_gram66_run32_eq)

def box29512_9_gram66 : Tree 12 := .close 47 0x817661a5a165a68476848672768164818761a65187217621714021303210648761a5a68470828672617276816481a6518721714021303210648770828672617276816481872171402130321061a5a685a184218370828721874083408140
private theorem box29512_9_gram66_checked : box29512_9_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram66_run (by decide +kernel)

private def box29512_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram65_right.bind (run row29512Orientation.signs 13 0x76846481874061a5a685a1846184708264727681428087408140))).map Grid.toRows)
private def box29512_9_gram67_run0 : Option (Grid 12) := box29512_9_gram67_run0Rows.map Grid.ofRows
private theorem box29512_9_gram67_run0_eq : (box29512_9_gram65_right.bind (run row29512Orientation.signs 13 0x76846481874061a5a685a1846184708264727681428087408140)) = box29512_9_gram67_run0 := by decide +kernel

private theorem box29512_9_gram67_run : box29512_9_gram65_right.bind (run row29512Orientation.signs 13 0x76846481874061a5a685a1846184708264727681428087408140) = box29512_9_gram67_run0 :=
  box29512_9_gram67_run0_eq

private def box29512_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram67_run0 0 0 0 8 (201860137637348) false).map Grid.toRows)
private def box29512_9_gram67_left : Option (Grid 12) := box29512_9_gram67_leftRows.map Grid.ofRows
private theorem box29512_9_gram67_left_eq : splitChild? row29512Orientation.signs box29512_9_gram67_run0 0 0 0 8 (201860137637348) false = box29512_9_gram67_left := by decide +kernel

private def box29512_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram67_run0 0 0 0 8 (201860137637348) true).map Grid.toRows)
private def box29512_9_gram67_right : Option (Grid 12) := box29512_9_gram67_rightRows.map Grid.ofRows
private theorem box29512_9_gram67_right_eq : splitChild? row29512Orientation.signs box29512_9_gram67_run0 0 0 0 8 (201860137637348) true = box29512_9_gram67_right := by decide +kernel

private def box29512_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram67_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_9_gram68_run0 : Option (Grid 12) := box29512_9_gram68_run0Rows.map Grid.ofRows
private theorem box29512_9_gram68_run0_eq : (box29512_9_gram67_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_9_gram68_run0 := by decide +kernel

private theorem box29512_9_gram68_run : box29512_9_gram67_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_9_gram68_run0 :=
  box29512_9_gram68_run0_eq

def box29512_9_gram68 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_9_gram68_checked : box29512_9_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram67_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram68_run (by decide +kernel)

private def box29512_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram67_right.bind (run row29512Orientation.signs 10 0xa165a684a1846184867264726481428087408140))).map Grid.toRows)
private def box29512_9_gram69_run0 : Option (Grid 12) := box29512_9_gram69_run0Rows.map Grid.ofRows
private theorem box29512_9_gram69_run0_eq : (box29512_9_gram67_right.bind (run row29512Orientation.signs 10 0xa165a684a1846184867264726481428087408140)) = box29512_9_gram69_run0 := by decide +kernel

private theorem box29512_9_gram69_run : box29512_9_gram67_right.bind (run row29512Orientation.signs 10 0xa165a684a1846184867264726481428087408140) = box29512_9_gram69_run0 :=
  box29512_9_gram69_run0_eq

def box29512_9_gram69 : Tree 12 := .close 10 0xa165a684a1846184867264726481428087408140
private theorem box29512_9_gram69_checked : box29512_9_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram69_run (by decide +kernel)

def box29512_9_gram67 : Tree 12 := .split 13 0x76846481874061a5a685a1846184708264727681428087408140 0 8 (201860137637348) box29512_9_gram68 box29512_9_gram69
private theorem box29512_9_gram67_checked : box29512_9_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram67_run box29512_9_gram67_left_eq box29512_9_gram67_right_eq box29512_9_gram68_checked box29512_9_gram69_checked

def box29512_9_gram65 : Tree 12 := .split 12 0x61a587a4a740a041a184a1322130a2844280328081408320 4 8 (-109644673430318) box29512_9_gram66 box29512_9_gram67
private theorem box29512_9_gram65_checked : box29512_9_gram65.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram61_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram65_run box29512_9_gram65_left_eq box29512_9_gram65_right_eq box29512_9_gram66_checked box29512_9_gram67_checked

def box29512_9_gram61 : Tree 12 := .split 2 0x81308340 0 8 (196238033066856) box29512_9_gram62 box29512_9_gram65
private theorem box29512_9_gram61_checked : box29512_9_gram61.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram60_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram61_run box29512_9_gram61_left_eq box29512_9_gram61_right_eq box29512_9_gram62_checked box29512_9_gram65_checked

private theorem box29512_9_gram70_run : box29512_9_gram60_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram60_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram60_right

private def box29512_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram60_right 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box29512_9_gram70_left : Option (Grid 12) := box29512_9_gram70_leftRows.map Grid.ofRows
private theorem box29512_9_gram70_left_eq : splitChild? row29512Orientation.signs box29512_9_gram60_right 0 0 0 8 (196238033066856) false = box29512_9_gram70_left := by decide +kernel

private def box29512_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram60_right 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box29512_9_gram70_right : Option (Grid 12) := box29512_9_gram70_rightRows.map Grid.ofRows
private theorem box29512_9_gram70_right_eq : splitChild? row29512Orientation.signs box29512_9_gram60_right 0 0 0 8 (196238033066856) true = box29512_9_gram70_right := by decide +kernel

private def box29512_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram70_left.bind (run row29512Orientation.signs 16 0xa65161a5a651618761a5a685a184a174647276818740a7848742428081408130))).map Grid.toRows)
private def box29512_9_gram71_run0 : Option (Grid 12) := box29512_9_gram71_run0Rows.map Grid.ofRows
private theorem box29512_9_gram71_run0_eq : (box29512_9_gram70_left.bind (run row29512Orientation.signs 16 0xa65161a5a651618761a5a685a184a174647276818740a7848742428081408130)) = box29512_9_gram71_run0 := by decide +kernel

private theorem box29512_9_gram71_run : box29512_9_gram70_left.bind (run row29512Orientation.signs 16 0xa65161a5a651618761a5a685a184a174647276818740a7848742428081408130) = box29512_9_gram71_run0 :=
  box29512_9_gram71_run0_eq

private def box29512_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram71_run0 0 0 4 8 (-98134371221198) false).map Grid.toRows)
private def box29512_9_gram71_left : Option (Grid 12) := box29512_9_gram71_leftRows.map Grid.ofRows
private theorem box29512_9_gram71_left_eq : splitChild? row29512Orientation.signs box29512_9_gram71_run0 0 0 4 8 (-98134371221198) false = box29512_9_gram71_left := by decide +kernel

private def box29512_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram71_run0 0 0 4 8 (-98134371221198) true).map Grid.toRows)
private def box29512_9_gram71_right : Option (Grid 12) := box29512_9_gram71_rightRows.map Grid.ofRows
private theorem box29512_9_gram71_right_eq : splitChild? row29512Orientation.signs box29512_9_gram71_run0 0 0 4 8 (-98134371221198) true = box29512_9_gram71_right := by decide +kernel

private def box29512_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram71_left.bind (run row29512Orientation.signs 25 0x817661a5a165a6847684718464818761a651718661a5a165a6847684648161a5a651a1847184618464726481428087408140))).map Grid.toRows)
private def box29512_9_gram72_run0 : Option (Grid 12) := box29512_9_gram72_run0Rows.map Grid.ofRows
private theorem box29512_9_gram72_run0_eq : (box29512_9_gram71_left.bind (run row29512Orientation.signs 25 0x817661a5a165a6847684718464818761a651718661a5a165a6847684648161a5a651a1847184618464726481428087408140)) = box29512_9_gram72_run0 := by decide +kernel

private theorem box29512_9_gram72_run : box29512_9_gram71_left.bind (run row29512Orientation.signs 25 0x817661a5a165a6847684718464818761a651718661a5a165a6847684648161a5a651a1847184618464726481428087408140) = box29512_9_gram72_run0 :=
  box29512_9_gram72_run0_eq

def box29512_9_gram72 : Tree 12 := .close 25 0x817661a5a165a6847684718464818761a651718661a5a165a6847684648161a5a651a1847184618464726481428087408140
private theorem box29512_9_gram72_checked : box29512_9_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram72_run (by decide +kernel)

private def box29512_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram71_right.bind (run row29512Orientation.signs 32 0x706470826082647264818671876176b996b797b661a57684978196816481a65196b797b661a57684a184718461846084918364729781968164814280874083408140))).map Grid.toRows)
private def box29512_9_gram73_run0 : Option (Grid 12) := box29512_9_gram73_run0Rows.map Grid.ofRows
private theorem box29512_9_gram73_run0_eq : (box29512_9_gram71_right.bind (run row29512Orientation.signs 32 0x706470826082647264818671876176b996b797b661a57684978196816481a65196b797b661a57684a184718461846084918364729781968164814280874083408140)) = box29512_9_gram73_run0 := by decide +kernel

private def box29512_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram73_run0.bind (run row29512Orientation.signs 1 0x7064))).map Grid.toRows)
private def box29512_9_gram73_run32 : Option (Grid 12) := box29512_9_gram73_run32Rows.map Grid.ofRows
private theorem box29512_9_gram73_run32_eq : (box29512_9_gram73_run0.bind (run row29512Orientation.signs 1 0x7064)) = box29512_9_gram73_run32 := by decide +kernel

private theorem box29512_9_gram73_run : box29512_9_gram71_right.bind (run row29512Orientation.signs 33 0x706470826082647264818671876176b996b797b661a57684978196816481a65196b797b661a57684a184718461846084918364729781968164814280874083408140) = box29512_9_gram73_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x706470826082647264818671876176b996b797b661a57684978196816481a65196b797b661a57684a184718461846084918364729781968164814280874083408140 box29512_9_gram73_run0_eq (box29512_9_gram73_run32_eq)

def box29512_9_gram73 : Tree 12 := .close 33 0x706470826082647264818671876176b996b797b661a57684978196816481a65196b797b661a57684a184718461846084918364729781968164814280874083408140
private theorem box29512_9_gram73_checked : box29512_9_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram73_run (by decide +kernel)

def box29512_9_gram71 : Tree 12 := .split 16 0xa65161a5a651618761a5a685a184a174647276818740a7848742428081408130 4 8 (-98134371221198) box29512_9_gram72 box29512_9_gram73
private theorem box29512_9_gram71_checked : box29512_9_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram71_run box29512_9_gram71_left_eq box29512_9_gram71_right_eq box29512_9_gram72_checked box29512_9_gram73_checked

private def box29512_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram70_right.bind (run row29512Orientation.signs 13 0x6432638161a5a184a13221306320a28442803280834081408130))).map Grid.toRows)
private def box29512_9_gram74_run0 : Option (Grid 12) := box29512_9_gram74_run0Rows.map Grid.ofRows
private theorem box29512_9_gram74_run0_eq : (box29512_9_gram70_right.bind (run row29512Orientation.signs 13 0x6432638161a5a184a13221306320a28442803280834081408130)) = box29512_9_gram74_run0 := by decide +kernel

private theorem box29512_9_gram74_run : box29512_9_gram70_right.bind (run row29512Orientation.signs 13 0x6432638161a5a184a13221306320a28442803280834081408130) = box29512_9_gram74_run0 :=
  box29512_9_gram74_run0_eq

private def box29512_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram74_run0 0 0 4 8 (-98134371221198) false).map Grid.toRows)
private def box29512_9_gram74_left : Option (Grid 12) := box29512_9_gram74_leftRows.map Grid.ofRows
private theorem box29512_9_gram74_left_eq : splitChild? row29512Orientation.signs box29512_9_gram74_run0 0 0 4 8 (-98134371221198) false = box29512_9_gram74_left := by decide +kernel

private def box29512_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram74_run0 0 0 4 8 (-98134371221198) true).map Grid.toRows)
private def box29512_9_gram74_right : Option (Grid 12) := box29512_9_gram74_rightRows.map Grid.ofRows
private theorem box29512_9_gram74_right_eq : splitChild? row29512Orientation.signs box29512_9_gram74_run0 0 0 4 8 (-98134371221198) true = box29512_9_gram74_right := by decide +kernel

private def box29512_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram74_left.bind (run row29512Orientation.signs 12 0x61a576846481a65161a5a651a18461846472768187408140))).map Grid.toRows)
private def box29512_9_gram75_run0 : Option (Grid 12) := box29512_9_gram75_run0Rows.map Grid.ofRows
private theorem box29512_9_gram75_run0_eq : (box29512_9_gram74_left.bind (run row29512Orientation.signs 12 0x61a576846481a65161a5a651a18461846472768187408140)) = box29512_9_gram75_run0 := by decide +kernel

private theorem box29512_9_gram75_run : box29512_9_gram74_left.bind (run row29512Orientation.signs 12 0x61a576846481a65161a5a651a18461846472768187408140) = box29512_9_gram75_run0 :=
  box29512_9_gram75_run0_eq

private def box29512_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram75_run0 0 0 0 8 (201860137637348) false).map Grid.toRows)
private def box29512_9_gram75_left : Option (Grid 12) := box29512_9_gram75_leftRows.map Grid.ofRows
private theorem box29512_9_gram75_left_eq : splitChild? row29512Orientation.signs box29512_9_gram75_run0 0 0 0 8 (201860137637348) false = box29512_9_gram75_left := by decide +kernel

private def box29512_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram75_run0 0 0 0 8 (201860137637348) true).map Grid.toRows)
private def box29512_9_gram75_right : Option (Grid 12) := box29512_9_gram75_rightRows.map Grid.ofRows
private theorem box29512_9_gram75_right_eq : splitChild? row29512Orientation.signs box29512_9_gram75_run0 0 0 0 8 (201860137637348) true = box29512_9_gram75_right := by decide +kernel

private def box29512_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram75_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_9_gram76_run0 : Option (Grid 12) := box29512_9_gram76_run0Rows.map Grid.ofRows
private theorem box29512_9_gram76_run0_eq : (box29512_9_gram75_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_9_gram76_run0 := by decide +kernel

private theorem box29512_9_gram76_run : box29512_9_gram75_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_9_gram76_run0 :=
  box29512_9_gram76_run0_eq

def box29512_9_gram76 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_9_gram76_checked : box29512_9_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram76_run (by decide +kernel)

private def box29512_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_9_gram77_run0 : Option (Grid 12) := box29512_9_gram77_run0Rows.map Grid.ofRows
private theorem box29512_9_gram77_run0_eq : (box29512_9_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_9_gram77_run0 := by decide +kernel

private theorem box29512_9_gram77_run : box29512_9_gram75_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_9_gram77_run0 :=
  box29512_9_gram77_run0_eq

def box29512_9_gram77 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_9_gram77_checked : box29512_9_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram77_run (by decide +kernel)

def box29512_9_gram75 : Tree 12 := .split 12 0x61a576846481a65161a5a651a18461846472768187408140 0 8 (201860137637348) box29512_9_gram76 box29512_9_gram77
private theorem box29512_9_gram75_checked : box29512_9_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram74_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram75_run box29512_9_gram75_left_eq box29512_9_gram75_right_eq box29512_9_gram76_checked box29512_9_gram77_checked

private def box29512_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram74_right.bind (run row29512Orientation.signs 11 0x61a576846481a65161a5a65161846472768142808740))).map Grid.toRows)
private def box29512_9_gram78_run0 : Option (Grid 12) := box29512_9_gram78_run0Rows.map Grid.ofRows
private theorem box29512_9_gram78_run0_eq : (box29512_9_gram74_right.bind (run row29512Orientation.signs 11 0x61a576846481a65161a5a65161846472768142808740)) = box29512_9_gram78_run0 := by decide +kernel

private theorem box29512_9_gram78_run : box29512_9_gram74_right.bind (run row29512Orientation.signs 11 0x61a576846481a65161a5a65161846472768142808740) = box29512_9_gram78_run0 :=
  box29512_9_gram78_run0_eq

private def box29512_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram78_run0 0 0 0 8 (201860137637348) false).map Grid.toRows)
private def box29512_9_gram78_left : Option (Grid 12) := box29512_9_gram78_leftRows.map Grid.ofRows
private theorem box29512_9_gram78_left_eq : splitChild? row29512Orientation.signs box29512_9_gram78_run0 0 0 0 8 (201860137637348) false = box29512_9_gram78_left := by decide +kernel

private def box29512_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram78_run0 0 0 0 8 (201860137637348) true).map Grid.toRows)
private def box29512_9_gram78_right : Option (Grid 12) := box29512_9_gram78_rightRows.map Grid.ofRows
private theorem box29512_9_gram78_right_eq : splitChild? row29512Orientation.signs box29512_9_gram78_run0 0 0 0 8 (201860137637348) true = box29512_9_gram78_right := by decide +kernel

private def box29512_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram78_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140))).map Grid.toRows)
private def box29512_9_gram79_run0 : Option (Grid 12) := box29512_9_gram79_run0Rows.map Grid.ofRows
private theorem box29512_9_gram79_run0_eq : (box29512_9_gram78_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140)) = box29512_9_gram79_run0 := by decide +kernel

private theorem box29512_9_gram79_run : box29512_9_gram78_left.bind (run row29512Orientation.signs 7 0xa165a684a1846184647242808140) = box29512_9_gram79_run0 :=
  box29512_9_gram79_run0_eq

def box29512_9_gram79 : Tree 12 := .close 7 0xa165a684a1846184647242808140
private theorem box29512_9_gram79_checked : box29512_9_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram79_run (by decide +kernel)

private def box29512_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram78_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_9_gram80_run0 : Option (Grid 12) := box29512_9_gram80_run0Rows.map Grid.ofRows
private theorem box29512_9_gram80_run0_eq : (box29512_9_gram78_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_9_gram80_run0 := by decide +kernel

private theorem box29512_9_gram80_run : box29512_9_gram78_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_9_gram80_run0 :=
  box29512_9_gram80_run0_eq

def box29512_9_gram80 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_9_gram80_checked : box29512_9_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram80_run (by decide +kernel)

def box29512_9_gram78 : Tree 12 := .split 11 0x61a576846481a65161a5a65161846472768142808740 0 8 (201860137637348) box29512_9_gram79 box29512_9_gram80
private theorem box29512_9_gram78_checked : box29512_9_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram74_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram78_run box29512_9_gram78_left_eq box29512_9_gram78_right_eq box29512_9_gram79_checked box29512_9_gram80_checked

def box29512_9_gram74 : Tree 12 := .split 13 0x6432638161a5a184a13221306320a28442803280834081408130 4 8 (-98134371221198) box29512_9_gram75 box29512_9_gram78
private theorem box29512_9_gram74_checked : box29512_9_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram74_run box29512_9_gram74_left_eq box29512_9_gram74_right_eq box29512_9_gram75_checked box29512_9_gram78_checked

def box29512_9_gram70 : Tree 12 := .split 0 0x0 0 8 (196238033066856) box29512_9_gram71 box29512_9_gram74
private theorem box29512_9_gram70_checked : box29512_9_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram70_run box29512_9_gram70_left_eq box29512_9_gram70_right_eq box29512_9_gram71_checked box29512_9_gram74_checked

def box29512_9_gram60 : Tree 12 := .split 1 0x8320 4 8 (-103889522325758) box29512_9_gram61 box29512_9_gram70
private theorem box29512_9_gram60_checked : box29512_9_gram60.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram60_run box29512_9_gram60_left_eq box29512_9_gram60_right_eq box29512_9_gram61_checked box29512_9_gram70_checked

def box29512_9_gram52 : Tree 12 := .split 0 0x0 0 8 (184993823925872) box29512_9_gram53 box29512_9_gram60
private theorem box29512_9_gram52_checked : box29512_9_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram52_run box29512_9_gram52_left_eq box29512_9_gram52_right_eq box29512_9_gram53_checked box29512_9_gram60_checked

private theorem box29512_9_gram81_run : box29512_9_gram51_right.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram51_right :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram51_right

private def box29512_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram51_right 0 0 0 8 (184993823925872) false).map Grid.toRows)
private def box29512_9_gram81_left : Option (Grid 12) := box29512_9_gram81_leftRows.map Grid.ofRows
private theorem box29512_9_gram81_left_eq : splitChild? row29512Orientation.signs box29512_9_gram51_right 0 0 0 8 (184993823925872) false = box29512_9_gram81_left := by decide +kernel

private def box29512_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram51_right 0 0 0 8 (184993823925872) true).map Grid.toRows)
private def box29512_9_gram81_right : Option (Grid 12) := box29512_9_gram81_rightRows.map Grid.ofRows
private theorem box29512_9_gram81_right_eq : splitChild? row29512Orientation.signs box29512_9_gram51_right 0 0 0 8 (184993823925872) true = box29512_9_gram81_right := by decide +kernel

private def box29512_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram81_left.bind (run row29512Orientation.signs 3 0x874242808130))).map Grid.toRows)
private def box29512_9_gram82_run0 : Option (Grid 12) := box29512_9_gram82_run0Rows.map Grid.ofRows
private theorem box29512_9_gram82_run0_eq : (box29512_9_gram81_left.bind (run row29512Orientation.signs 3 0x874242808130)) = box29512_9_gram82_run0 := by decide +kernel

private theorem box29512_9_gram82_run : box29512_9_gram81_left.bind (run row29512Orientation.signs 3 0x874242808130) = box29512_9_gram82_run0 :=
  box29512_9_gram82_run0_eq

private def box29512_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram82_run0 0 0 4 8 (-80868917907517) false).map Grid.toRows)
private def box29512_9_gram82_left : Option (Grid 12) := box29512_9_gram82_leftRows.map Grid.ofRows
private theorem box29512_9_gram82_left_eq : splitChild? row29512Orientation.signs box29512_9_gram82_run0 0 0 4 8 (-80868917907517) false = box29512_9_gram82_left := by decide +kernel

private def box29512_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram82_run0 0 0 4 8 (-80868917907517) true).map Grid.toRows)
private def box29512_9_gram82_right : Option (Grid 12) := box29512_9_gram82_rightRows.map Grid.ofRows
private theorem box29512_9_gram82_right_eq : splitChild? row29512Orientation.signs box29512_9_gram82_run0 0 0 4 8 (-80868917907517) true = box29512_9_gram82_right := by decide +kernel

private def box29512_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram82_left.bind (run row29512Orientation.signs 32 0x3198918797b67186817661a5837487649781968176816481a65187417341a140814096b764876187718661a581a480a47681a651a041a14061a5a165a184a084a65397816381a04163806320a18761876087a685a784718476823280874083408140))).map Grid.toRows)
private def box29512_9_gram83_run0 : Option (Grid 12) := box29512_9_gram83_run0Rows.map Grid.ofRows
private theorem box29512_9_gram83_run0_eq : (box29512_9_gram82_left.bind (run row29512Orientation.signs 32 0x3198918797b67186817661a5837487649781968176816481a65187417341a140814096b764876187718661a581a480a47681a651a041a14061a5a165a184a084a65397816381a04163806320a18761876087a685a784718476823280874083408140)) = box29512_9_gram83_run0 := by decide +kernel

private def box29512_9_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram83_run0.bind (run row29512Orientation.signs 17 0x3198918797b67186817661a5837487649781968176816481a65187417341a1408140))).map Grid.toRows)
private def box29512_9_gram83_run32 : Option (Grid 12) := box29512_9_gram83_run32Rows.map Grid.ofRows
private theorem box29512_9_gram83_run32_eq : (box29512_9_gram83_run0.bind (run row29512Orientation.signs 17 0x3198918797b67186817661a5837487649781968176816481a65187417341a1408140)) = box29512_9_gram83_run32 := by decide +kernel

private theorem box29512_9_gram83_run : box29512_9_gram82_left.bind (run row29512Orientation.signs 49 0x3198918797b67186817661a5837487649781968176816481a65187417341a140814096b764876187718661a581a480a47681a651a041a14061a5a165a184a084a65397816381a04163806320a18761876087a685a784718476823280874083408140) = box29512_9_gram83_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x3198918797b67186817661a5837487649781968176816481a65187417341a140814096b764876187718661a581a480a47681a651a041a14061a5a165a184a084a65397816381a04163806320a18761876087a685a784718476823280874083408140 box29512_9_gram83_run0_eq (box29512_9_gram83_run32_eq)

def box29512_9_gram83 : Tree 12 := .close 49 0x3198918797b67186817661a5837487649781968176816481a65187417341a140814096b764876187718661a581a480a47681a651a041a14061a5a165a184a084a65397816381a04163806320a18761876087a685a784718476823280874083408140
private theorem box29512_9_gram83_checked : box29512_9_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram83_run (by decide +kernel)

private def box29512_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram82_right.bind (run row29512Orientation.signs 15 0x817661a581a47681a65161a5a165a184a1876187a685a784718487408140))).map Grid.toRows)
private def box29512_9_gram84_run0 : Option (Grid 12) := box29512_9_gram84_run0Rows.map Grid.ofRows
private theorem box29512_9_gram84_run0_eq : (box29512_9_gram82_right.bind (run row29512Orientation.signs 15 0x817661a581a47681a65161a5a165a184a1876187a685a784718487408140)) = box29512_9_gram84_run0 := by decide +kernel

private theorem box29512_9_gram84_run : box29512_9_gram82_right.bind (run row29512Orientation.signs 15 0x817661a581a47681a65161a5a165a184a1876187a685a784718487408140) = box29512_9_gram84_run0 :=
  box29512_9_gram84_run0_eq

def box29512_9_gram84 : Tree 12 := .close 15 0x817661a581a47681a65161a5a165a184a1876187a685a784718487408140
private theorem box29512_9_gram84_checked : box29512_9_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram84_run (by decide +kernel)

def box29512_9_gram82 : Tree 12 := .split 3 0x874242808130 4 8 (-80868917907517) box29512_9_gram83 box29512_9_gram84
private theorem box29512_9_gram82_checked : box29512_9_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram82_run box29512_9_gram82_left_eq box29512_9_gram82_right_eq box29512_9_gram83_checked box29512_9_gram84_checked

private def box29512_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram81_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_9_gram85_run0 : Option (Grid 12) := box29512_9_gram85_run0Rows.map Grid.ofRows
private theorem box29512_9_gram85_run0_eq : (box29512_9_gram81_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_9_gram85_run0 := by decide +kernel

private theorem box29512_9_gram85_run : box29512_9_gram81_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_9_gram85_run0 :=
  box29512_9_gram85_run0_eq

private def box29512_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram85_run0 0 0 4 8 (-80868917907517) false).map Grid.toRows)
private def box29512_9_gram85_left : Option (Grid 12) := box29512_9_gram85_leftRows.map Grid.ofRows
private theorem box29512_9_gram85_left_eq : splitChild? row29512Orientation.signs box29512_9_gram85_run0 0 0 4 8 (-80868917907517) false = box29512_9_gram85_left := by decide +kernel

private def box29512_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram85_run0 0 0 4 8 (-80868917907517) true).map Grid.toRows)
private def box29512_9_gram85_right : Option (Grid 12) := box29512_9_gram85_rightRows.map Grid.ofRows
private theorem box29512_9_gram85_right_eq : splitChild? row29512Orientation.signs box29512_9_gram85_run0 0 0 4 8 (-80868917907517) true = box29512_9_gram85_right := by decide +kernel

private theorem box29512_9_gram86_run : box29512_9_gram85_left.bind (run row29512Orientation.signs 0 0x0) = box29512_9_gram85_left :=
  run_from_zero row29512Orientation.signs 0 box29512_9_gram85_left

private def box29512_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram85_left 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box29512_9_gram86_left : Option (Grid 12) := box29512_9_gram86_leftRows.map Grid.ofRows
private theorem box29512_9_gram86_left_eq : splitChild? row29512Orientation.signs box29512_9_gram85_left 0 0 0 8 (196238033066856) false = box29512_9_gram86_left := by decide +kernel

private def box29512_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram85_left 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box29512_9_gram86_right : Option (Grid 12) := box29512_9_gram86_rightRows.map Grid.ofRows
private theorem box29512_9_gram86_right_eq : splitChild? row29512Orientation.signs box29512_9_gram85_left 0 0 0 8 (196238033066856) true = box29512_9_gram86_right := by decide +kernel

private def box29512_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram86_left.bind (run row29512Orientation.signs 32 0x876464818671876176b996b797b661a5768496816481a65196b76487618797b661a5978196817681a651618761a5a685a18471848740a187a7848742853242803280834081408130))).map Grid.toRows)
private def box29512_9_gram87_run0 : Option (Grid 12) := box29512_9_gram87_run0Rows.map Grid.ofRows
private theorem box29512_9_gram87_run0_eq : (box29512_9_gram86_left.bind (run row29512Orientation.signs 32 0x876464818671876176b996b797b661a5768496816481a65196b76487618797b661a5978196817681a651618761a5a685a18471848740a187a7848742853242803280834081408130)) = box29512_9_gram87_run0 := by decide +kernel

private def box29512_9_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram87_run0.bind (run row29512Orientation.signs 4 0x8764648186718761))).map Grid.toRows)
private def box29512_9_gram87_run32 : Option (Grid 12) := box29512_9_gram87_run32Rows.map Grid.ofRows
private theorem box29512_9_gram87_run32_eq : (box29512_9_gram87_run0.bind (run row29512Orientation.signs 4 0x8764648186718761)) = box29512_9_gram87_run32 := by decide +kernel

private theorem box29512_9_gram87_run : box29512_9_gram86_left.bind (run row29512Orientation.signs 36 0x876464818671876176b996b797b661a5768496816481a65196b76487618797b661a5978196817681a651618761a5a685a18471848740a187a7848742853242803280834081408130) = box29512_9_gram87_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x876464818671876176b996b797b661a5768496816481a65196b76487618797b661a5978196817681a651618761a5a685a18471848740a187a7848742853242803280834081408130 box29512_9_gram87_run0_eq (box29512_9_gram87_run32_eq)

def box29512_9_gram87 : Tree 12 := .close 36 0x876464818671876176b996b797b661a5768496816481a65196b76487618797b661a5978196817681a651618761a5a685a18471848740a187a7848742853242803280834081408130
private theorem box29512_9_gram87_checked : box29512_9_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram87_run (by decide +kernel)

private def box29512_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram86_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b67684618496b7648797b676849681648161a5a1406187a685a184a084a174a0746472978176818740a7848742428081408130))).map Grid.toRows)
private def box29512_9_gram88_run0 : Option (Grid 12) := box29512_9_gram88_run0Rows.map Grid.ofRows
private theorem box29512_9_gram88_run0_eq : (box29512_9_gram86_right.bind (run row29512Orientation.signs 32 0x96b797b696b797b696b797b696b797b696b797b67684618496b7648797b676849681648161a5a1406187a685a184a084a174a0746472978176818740a7848742428081408130)) = box29512_9_gram88_run0 := by decide +kernel

private def box29512_9_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram88_run0.bind (run row29512Orientation.signs 3 0x96b797b696b7))).map Grid.toRows)
private def box29512_9_gram88_run32 : Option (Grid 12) := box29512_9_gram88_run32Rows.map Grid.ofRows
private theorem box29512_9_gram88_run32_eq : (box29512_9_gram88_run0.bind (run row29512Orientation.signs 3 0x96b797b696b7)) = box29512_9_gram88_run32 := by decide +kernel

private theorem box29512_9_gram88_run : box29512_9_gram86_right.bind (run row29512Orientation.signs 35 0x96b797b696b797b696b797b696b797b696b797b67684618496b7648797b676849681648161a5a1406187a685a184a084a174a0746472978176818740a7848742428081408130) = box29512_9_gram88_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x96b797b696b797b696b797b696b797b696b797b67684618496b7648797b676849681648161a5a1406187a685a184a084a174a0746472978176818740a7848742428081408130 box29512_9_gram88_run0_eq (box29512_9_gram88_run32_eq)

private def box29512_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram88_run32 0 0 4 8 (-86624069012077) false).map Grid.toRows)
private def box29512_9_gram88_left : Option (Grid 12) := box29512_9_gram88_leftRows.map Grid.ofRows
private theorem box29512_9_gram88_left_eq : splitChild? row29512Orientation.signs box29512_9_gram88_run32 0 0 4 8 (-86624069012077) false = box29512_9_gram88_left := by decide +kernel

private def box29512_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram88_run32 0 0 4 8 (-86624069012077) true).map Grid.toRows)
private def box29512_9_gram88_right : Option (Grid 12) := box29512_9_gram88_rightRows.map Grid.ofRows
private theorem box29512_9_gram88_right_eq : splitChild? row29512Orientation.signs box29512_9_gram88_run32 0 0 4 8 (-86624069012077) true = box29512_9_gram88_right := by decide +kernel

private def box29512_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram88_left.bind (run row29512Orientation.signs 32 0x976176b996b797b6768471848791978176b996b7648797b6768471848791968196b797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a1847184618497819681648187408140))).map Grid.toRows)
private def box29512_9_gram89_run0 : Option (Grid 12) := box29512_9_gram89_run0Rows.map Grid.ofRows
private theorem box29512_9_gram89_run0_eq : (box29512_9_gram88_left.bind (run row29512Orientation.signs 32 0x976176b996b797b6768471848791978176b996b7648797b6768471848791968196b797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a1847184618497819681648187408140)) = box29512_9_gram89_run0 := by decide +kernel

private def box29512_9_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram89_run0.bind (run row29512Orientation.signs 13 0x976176b996b797b6768471848791978176b996b7648797b67684))).map Grid.toRows)
private def box29512_9_gram89_run32 : Option (Grid 12) := box29512_9_gram89_run32Rows.map Grid.ofRows
private theorem box29512_9_gram89_run32_eq : (box29512_9_gram89_run0.bind (run row29512Orientation.signs 13 0x976176b996b797b6768471848791978176b996b7648797b67684)) = box29512_9_gram89_run32 := by decide +kernel

private theorem box29512_9_gram89_run : box29512_9_gram88_left.bind (run row29512Orientation.signs 45 0x976176b996b797b6768471848791978176b996b7648797b6768471848791968196b797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a1847184618497819681648187408140) = box29512_9_gram89_run32 :=
  run_from_eq row29512Orientation.signs 32 13 0x976176b996b797b6768471848791978176b996b7648797b6768471848791968196b797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a1847184618497819681648187408140 box29512_9_gram89_run0_eq (box29512_9_gram89_run32_eq)

def box29512_9_gram89 : Tree 12 := .close 45 0x976176b996b797b6768471848791978176b996b7648797b6768471848791968196b797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a1847184618497819681648187408140
private theorem box29512_9_gram89_checked : box29512_9_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram89_run (by decide +kernel)

private def box29512_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram88_right.bind (run row29512Orientation.signs 26 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140))).map Grid.toRows)
private def box29512_9_gram90_run0 : Option (Grid 12) := box29512_9_gram90_run0Rows.map Grid.ofRows
private theorem box29512_9_gram90_run0_eq : (box29512_9_gram88_right.bind (run row29512Orientation.signs 26 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140)) = box29512_9_gram90_run0 := by decide +kernel

private theorem box29512_9_gram90_run : box29512_9_gram88_right.bind (run row29512Orientation.signs 26 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140) = box29512_9_gram90_run0 :=
  box29512_9_gram90_run0_eq

def box29512_9_gram90 : Tree 12 := .close 26 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a184718461849183978196816481874083408140
private theorem box29512_9_gram90_checked : box29512_9_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram90_run (by decide +kernel)

def box29512_9_gram88 : Tree 12 := .split 35 0x96b797b696b797b696b797b696b797b696b797b67684618496b7648797b676849681648161a5a1406187a685a184a084a174a0746472978176818740a7848742428081408130 4 8 (-86624069012077) box29512_9_gram89 box29512_9_gram90
private theorem box29512_9_gram88_checked : box29512_9_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram88_run box29512_9_gram88_left_eq box29512_9_gram88_right_eq box29512_9_gram89_checked box29512_9_gram90_checked

def box29512_9_gram86 : Tree 12 := .split 0 0x0 0 8 (196238033066856) box29512_9_gram87 box29512_9_gram88
private theorem box29512_9_gram86_checked : box29512_9_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box29512_9_gram86_run box29512_9_gram86_left_eq box29512_9_gram86_right_eq box29512_9_gram87_checked box29512_9_gram88_checked

private def box29512_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram85_right.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_9_gram91_run0 : Option (Grid 12) := box29512_9_gram91_run0Rows.map Grid.ofRows
private theorem box29512_9_gram91_run0_eq : (box29512_9_gram85_right.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_9_gram91_run0 := by decide +kernel

private theorem box29512_9_gram91_run : box29512_9_gram85_right.bind (run row29512Orientation.signs 2 0x87424280) = box29512_9_gram91_run0 :=
  box29512_9_gram91_run0_eq

private def box29512_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram91_run0 0 0 0 8 (196238033066856) false).map Grid.toRows)
private def box29512_9_gram91_left : Option (Grid 12) := box29512_9_gram91_leftRows.map Grid.ofRows
private theorem box29512_9_gram91_left_eq : splitChild? row29512Orientation.signs box29512_9_gram91_run0 0 0 0 8 (196238033066856) false = box29512_9_gram91_left := by decide +kernel

private def box29512_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_9_gram91_run0 0 0 0 8 (196238033066856) true).map Grid.toRows)
private def box29512_9_gram91_right : Option (Grid 12) := box29512_9_gram91_rightRows.map Grid.ofRows
private theorem box29512_9_gram91_right_eq : splitChild? row29512Orientation.signs box29512_9_gram91_run0 0 0 0 8 (196238033066856) true = box29512_9_gram91_right := by decide +kernel

private def box29512_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram91_left.bind (run row29512Orientation.signs 16 0x76b996b797b69681768161a5a184a1876187a685a78471849781874081408130))).map Grid.toRows)
private def box29512_9_gram92_run0 : Option (Grid 12) := box29512_9_gram92_run0Rows.map Grid.ofRows
private theorem box29512_9_gram92_run0_eq : (box29512_9_gram91_left.bind (run row29512Orientation.signs 16 0x76b996b797b69681768161a5a184a1876187a685a78471849781874081408130)) = box29512_9_gram92_run0 := by decide +kernel

private theorem box29512_9_gram92_run : box29512_9_gram91_left.bind (run row29512Orientation.signs 16 0x76b996b797b69681768161a5a184a1876187a685a78471849781874081408130) = box29512_9_gram92_run0 :=
  box29512_9_gram92_run0_eq

def box29512_9_gram92 : Tree 12 := .close 16 0x76b996b797b69681768161a5a184a1876187a685a78471849781874081408130
private theorem box29512_9_gram92_checked : box29512_9_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram92_run (by decide +kernel)

private def box29512_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram91_right.bind (run row29512Orientation.signs 32 0x8764647264818671876176b996b797b67684968196b7648797b6768461849781968164816487618761a5a1847184a17476818740a685a78464728742428081408130))).map Grid.toRows)
private def box29512_9_gram93_run0 : Option (Grid 12) := box29512_9_gram93_run0Rows.map Grid.ofRows
private theorem box29512_9_gram93_run0_eq : (box29512_9_gram91_right.bind (run row29512Orientation.signs 32 0x8764647264818671876176b996b797b67684968196b7648797b6768461849781968164816487618761a5a1847184a17476818740a685a78464728742428081408130)) = box29512_9_gram93_run0 := by decide +kernel

private def box29512_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram93_run0.bind (run row29512Orientation.signs 1 0x8764))).map Grid.toRows)
private def box29512_9_gram93_run32 : Option (Grid 12) := box29512_9_gram93_run32Rows.map Grid.ofRows
private theorem box29512_9_gram93_run32_eq : (box29512_9_gram93_run0.bind (run row29512Orientation.signs 1 0x8764)) = box29512_9_gram93_run32 := by decide +kernel

private theorem box29512_9_gram93_run : box29512_9_gram91_right.bind (run row29512Orientation.signs 33 0x8764647264818671876176b996b797b67684968196b7648797b6768461849781968164816487618761a5a1847184a17476818740a685a78464728742428081408130) = box29512_9_gram93_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x8764647264818671876176b996b797b67684968196b7648797b6768461849781968164816487618761a5a1847184a17476818740a685a78464728742428081408130 box29512_9_gram93_run0_eq (box29512_9_gram93_run32_eq)

def box29512_9_gram93 : Tree 12 := .close 33 0x8764647264818671876176b996b797b67684968196b7648797b6768461849781968164816487618761a5a1847184a17476818740a685a78464728742428081408130
private theorem box29512_9_gram93_checked : box29512_9_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram91_right = true :=
  Tree.checkToFrom_close_eq box29512_9_gram93_run (by decide +kernel)

def box29512_9_gram91 : Tree 12 := .split 2 0x87424280 0 8 (196238033066856) box29512_9_gram92 box29512_9_gram93
private theorem box29512_9_gram91_checked : box29512_9_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram85_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram91_run box29512_9_gram91_left_eq box29512_9_gram91_right_eq box29512_9_gram92_checked box29512_9_gram93_checked

def box29512_9_gram85 : Tree 12 := .split 1 0x8320 4 8 (-80868917907517) box29512_9_gram86 box29512_9_gram91
private theorem box29512_9_gram85_checked : box29512_9_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram85_run box29512_9_gram85_left_eq box29512_9_gram85_right_eq box29512_9_gram86_checked box29512_9_gram91_checked

def box29512_9_gram81 : Tree 12 := .split 0 0x0 0 8 (184993823925872) box29512_9_gram82 box29512_9_gram85
private theorem box29512_9_gram81_checked : box29512_9_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram81_run box29512_9_gram81_left_eq box29512_9_gram81_right_eq box29512_9_gram82_checked box29512_9_gram85_checked

def box29512_9_gram51 : Tree 12 := .split 1 0x8340 4 8 (-92379220116637) box29512_9_gram52 box29512_9_gram81
theorem box29512_9_gram51_checked : box29512_9_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box29512_9_gram51_run box29512_9_gram51_left_eq box29512_9_gram51_right_eq box29512_9_gram52_checked box29512_9_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
