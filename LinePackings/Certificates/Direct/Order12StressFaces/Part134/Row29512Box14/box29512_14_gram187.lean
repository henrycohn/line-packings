module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram186_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_14_gram187_run0 : Option (Grid 12) := box29512_14_gram187_run0Rows.map Grid.ofRows
private theorem box29512_14_gram187_run0_eq : (box29512_14_gram186_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_14_gram187_run0 := by decide +kernel

private theorem box29512_14_gram187_run : box29512_14_gram186_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_14_gram187_run0 :=
  box29512_14_gram187_run0_eq

private def box29512_14_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram187_run0 0 0 4 8 (-51347244694185) false).map Grid.toRows)
private def box29512_14_gram187_left : Option (Grid 12) := box29512_14_gram187_leftRows.map Grid.ofRows
private theorem box29512_14_gram187_left_eq : splitChild? row29512Orientation.signs box29512_14_gram187_run0 0 0 4 8 (-51347244694185) false = box29512_14_gram187_left := by decide +kernel

private def box29512_14_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram187_run0 0 0 4 8 (-51347244694185) true).map Grid.toRows)
private def box29512_14_gram187_right : Option (Grid 12) := box29512_14_gram187_rightRows.map Grid.ofRows
private theorem box29512_14_gram187_right_eq : splitChild? row29512Orientation.signs box29512_14_gram187_run0 0 0 4 8 (-51347244694185) true = box29512_14_gram187_right := by decide +kernel

private theorem box29512_14_gram188_run : box29512_14_gram187_left.bind (run row29512Orientation.signs 0 0x0) = box29512_14_gram187_left :=
  run_from_zero row29512Orientation.signs 0 box29512_14_gram187_left

private def box29512_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram187_left 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box29512_14_gram188_left : Option (Grid 12) := box29512_14_gram188_leftRows.map Grid.ofRows
private theorem box29512_14_gram188_left_eq : splitChild? row29512Orientation.signs box29512_14_gram187_left 0 0 0 8 (143099958150569) false = box29512_14_gram188_left := by decide +kernel

private def box29512_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram187_left 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box29512_14_gram188_right : Option (Grid 12) := box29512_14_gram188_rightRows.map Grid.ofRows
private theorem box29512_14_gram188_right_eq : splitChild? row29512Orientation.signs box29512_14_gram187_left 0 0 0 8 (143099958150569) true = box29512_14_gram188_right := by decide +kernel

private def box29512_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram188_left.bind (run row29512Orientation.signs 5 0x87408720708487424280))).map Grid.toRows)
private def box29512_14_gram189_run0 : Option (Grid 12) := box29512_14_gram189_run0Rows.map Grid.ofRows
private theorem box29512_14_gram189_run0_eq : (box29512_14_gram188_left.bind (run row29512Orientation.signs 5 0x87408720708487424280)) = box29512_14_gram189_run0 := by decide +kernel

private theorem box29512_14_gram189_run : box29512_14_gram188_left.bind (run row29512Orientation.signs 5 0x87408720708487424280) = box29512_14_gram189_run0 :=
  box29512_14_gram189_run0_eq

def box29512_14_gram189 : Tree 12 := .close 5 0x87408720708487424280
private theorem box29512_14_gram189_checked : box29512_14_gram189.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram188_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram189_run (by decide +kernel)

private def box29512_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram188_right.bind (run row29512Orientation.signs 32 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a14081406187a08761a5a165a784a74086407140813087206487a18761876087a784a6847184a08483747682a0827082807287218740a28421846482874242808140))).map Grid.toRows)
private def box29512_14_gram190_run0 : Option (Grid 12) := box29512_14_gram190_run0Rows.map Grid.ofRows
private theorem box29512_14_gram190_run0_eq : (box29512_14_gram188_right.bind (run row29512Orientation.signs 32 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a14081406187a08761a5a165a784a74086407140813087206487a18761876087a784a6847184a08483747682a0827082807287218740a28421846482874242808140)) = box29512_14_gram190_run0 := by decide +kernel

private def box29512_14_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram190_run0.bind (run row29512Orientation.signs 15 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a140))).map Grid.toRows)
private def box29512_14_gram190_run32 : Option (Grid 12) := box29512_14_gram190_run32Rows.map Grid.ofRows
private theorem box29512_14_gram190_run32_eq : (box29512_14_gram190_run0.bind (run row29512Orientation.signs 15 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a140)) = box29512_14_gram190_run32 := by decide +kernel

private theorem box29512_14_gram190_run : box29512_14_gram188_right.bind (run row29512Orientation.signs 47 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a14081406187a08761a5a165a784a74086407140813087206487a18761876087a784a6847184a08483747682a0827082807287218740a28421846482874242808140) = box29512_14_gram190_run32 :=
  run_from_eq row29512Orientation.signs 32 15 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a14081406187a08761a5a165a784a74086407140813087206487a18761876087a784a6847184a08483747682a0827082807287218740a28421846482874242808140 box29512_14_gram190_run0_eq (box29512_14_gram190_run32_eq)

def box29512_14_gram190 : Tree 12 := .close 47 0x876187a086a0a68081a7618761a5a16581a460727681a651a041a740a14081406187a08761a5a165a784a74086407140813087206487a18761876087a784a6847184a08483747682a0827082807287218740a28421846482874242808140
private theorem box29512_14_gram190_checked : box29512_14_gram190.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram188_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram190_run (by decide +kernel)

def box29512_14_gram188 : Tree 12 := .split 0 0x0 0 8 (143099958150569) box29512_14_gram189 box29512_14_gram190
private theorem box29512_14_gram188_checked : box29512_14_gram188.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram187_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram188_run box29512_14_gram188_left_eq box29512_14_gram188_right_eq box29512_14_gram189_checked box29512_14_gram190_checked

private def box29512_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram187_right.bind (run row29512Orientation.signs 15 0x87628740864064a884a68064874242816480864064a86084648242808140))).map Grid.toRows)
private def box29512_14_gram191_run0 : Option (Grid 12) := box29512_14_gram191_run0Rows.map Grid.ofRows
private theorem box29512_14_gram191_run0_eq : (box29512_14_gram187_right.bind (run row29512Orientation.signs 15 0x87628740864064a884a68064874242816480864064a86084648242808140)) = box29512_14_gram191_run0 := by decide +kernel

private theorem box29512_14_gram191_run : box29512_14_gram187_right.bind (run row29512Orientation.signs 15 0x87628740864064a884a68064874242816480864064a86084648242808140) = box29512_14_gram191_run0 :=
  box29512_14_gram191_run0_eq

def box29512_14_gram191 : Tree 12 := .close 15 0x87628740864064a884a68064874242816480864064a86084648242808140
private theorem box29512_14_gram191_checked : box29512_14_gram191.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram187_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram191_run (by decide +kernel)

def box29512_14_gram187 : Tree 12 := .split 1 0x8130 4 8 (-51347244694185) box29512_14_gram188 box29512_14_gram191
theorem box29512_14_gram187_checked : box29512_14_gram187.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram186_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram187_run box29512_14_gram187_left_eq box29512_14_gram187_right_eq box29512_14_gram188_checked box29512_14_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
