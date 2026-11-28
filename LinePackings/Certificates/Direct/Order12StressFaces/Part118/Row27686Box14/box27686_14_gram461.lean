module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram460_left.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_14_gram461_run0 : Option (Grid 12) := box27686_14_gram461_run0Rows.map Grid.ofRows
private theorem box27686_14_gram461_run0_eq : (box27686_14_gram460_left.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_14_gram461_run0 := by decide +kernel

private theorem box27686_14_gram461_run : box27686_14_gram460_left.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_14_gram461_run0 :=
  box27686_14_gram461_run0_eq

private def box27686_14_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram461_run0 0 0 3 7 (62969043803326) false).map Grid.toRows)
private def box27686_14_gram461_left : Option (Grid 12) := box27686_14_gram461_leftRows.map Grid.ofRows
private theorem box27686_14_gram461_left_eq : splitChild? row27686Orientation.signs box27686_14_gram461_run0 0 0 3 7 (62969043803326) false = box27686_14_gram461_left := by decide +kernel

private def box27686_14_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram461_run0 0 0 3 7 (62969043803326) true).map Grid.toRows)
private def box27686_14_gram461_right : Option (Grid 12) := box27686_14_gram461_rightRows.map Grid.ofRows
private theorem box27686_14_gram461_right_eq : splitChild? row27686Orientation.signs box27686_14_gram461_run0 0 0 3 7 (62969043803326) true = box27686_14_gram461_right := by decide +kernel

private def box27686_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram461_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_14_gram462_run0 : Option (Grid 12) := box27686_14_gram462_run0Rows.map Grid.ofRows
private theorem box27686_14_gram462_run0_eq : (box27686_14_gram461_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_14_gram462_run0 := by decide +kernel

private theorem box27686_14_gram462_run : box27686_14_gram461_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_14_gram462_run0 :=
  box27686_14_gram462_run0_eq

private def box27686_14_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram462_run0 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram462_left : Option (Grid 12) := box27686_14_gram462_leftRows.map Grid.ofRows
private theorem box27686_14_gram462_left_eq : splitChild? row27686Orientation.signs box27686_14_gram462_run0 0 0 1 10 (67499614214712) false = box27686_14_gram462_left := by decide +kernel

private def box27686_14_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram462_run0 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram462_right : Option (Grid 12) := box27686_14_gram462_rightRows.map Grid.ofRows
private theorem box27686_14_gram462_right_eq : splitChild? row27686Orientation.signs box27686_14_gram462_run0 0 0 1 10 (67499614214712) true = box27686_14_gram462_right := by decide +kernel

private theorem box27686_14_gram463_run : box27686_14_gram462_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram462_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram462_left

private def box27686_14_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram462_left 0 0 1 7 (-153822790157273) false).map Grid.toRows)
private def box27686_14_gram463_left : Option (Grid 12) := box27686_14_gram463_leftRows.map Grid.ofRows
private theorem box27686_14_gram463_left_eq : splitChild? row27686Orientation.signs box27686_14_gram462_left 0 0 1 7 (-153822790157273) false = box27686_14_gram463_left := by decide +kernel

private def box27686_14_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram462_left 0 0 1 7 (-153822790157273) true).map Grid.toRows)
private def box27686_14_gram463_right : Option (Grid 12) := box27686_14_gram463_rightRows.map Grid.ofRows
private theorem box27686_14_gram463_right_eq : splitChild? row27686Orientation.signs box27686_14_gram462_left 0 0 1 7 (-153822790157273) true = box27686_14_gram463_right := by decide +kernel

private def box27686_14_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram463_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_14_gram464_run0 : Option (Grid 12) := box27686_14_gram464_run0Rows.map Grid.ofRows
private theorem box27686_14_gram464_run0_eq : (box27686_14_gram463_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_14_gram464_run0 := by decide +kernel

private theorem box27686_14_gram464_run : box27686_14_gram463_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_14_gram464_run0 :=
  box27686_14_gram464_run0_eq

def box27686_14_gram464 : Tree 12 := .close 2 0x31203271
private theorem box27686_14_gram464_checked : box27686_14_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram464_run (by decide +kernel)

private def box27686_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram463_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_14_gram465_run0 : Option (Grid 12) := box27686_14_gram465_run0Rows.map Grid.ofRows
private theorem box27686_14_gram465_run0_eq : (box27686_14_gram463_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_14_gram465_run0 := by decide +kernel

private theorem box27686_14_gram465_run : box27686_14_gram463_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_14_gram465_run0 :=
  box27686_14_gram465_run0_eq

private def box27686_14_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram465_run0 0 0 3 7 (39037442363796) false).map Grid.toRows)
private def box27686_14_gram465_left : Option (Grid 12) := box27686_14_gram465_leftRows.map Grid.ofRows
private theorem box27686_14_gram465_left_eq : splitChild? row27686Orientation.signs box27686_14_gram465_run0 0 0 3 7 (39037442363796) false = box27686_14_gram465_left := by decide +kernel

private def box27686_14_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram465_run0 0 0 3 7 (39037442363796) true).map Grid.toRows)
private def box27686_14_gram465_right : Option (Grid 12) := box27686_14_gram465_rightRows.map Grid.ofRows
private theorem box27686_14_gram465_right_eq : splitChild? row27686Orientation.signs box27686_14_gram465_run0 0 0 3 7 (39037442363796) true = box27686_14_gram465_right := by decide +kernel

private theorem box27686_14_gram466_run : box27686_14_gram465_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram465_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram465_left

private def box27686_14_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram465_left 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram466_left : Option (Grid 12) := box27686_14_gram466_leftRows.map Grid.ofRows
private theorem box27686_14_gram466_left_eq : splitChild? row27686Orientation.signs box27686_14_gram465_left 0 0 1 10 (44323107843746) false = box27686_14_gram466_left := by decide +kernel

private def box27686_14_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram465_left 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram466_right : Option (Grid 12) := box27686_14_gram466_rightRows.map Grid.ofRows
private theorem box27686_14_gram466_right_eq : splitChild? row27686Orientation.signs box27686_14_gram465_left 0 0 1 10 (44323107843746) true = box27686_14_gram466_right := by decide +kernel

private def box27686_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram466_left.bind (run row27686Orientation.signs 7 0x632032105273217385a175a154a1))).map Grid.toRows)
private def box27686_14_gram467_run0 : Option (Grid 12) := box27686_14_gram467_run0Rows.map Grid.ofRows
private theorem box27686_14_gram467_run0_eq : (box27686_14_gram466_left.bind (run row27686Orientation.signs 7 0x632032105273217385a175a154a1)) = box27686_14_gram467_run0 := by decide +kernel

private theorem box27686_14_gram467_run : box27686_14_gram466_left.bind (run row27686Orientation.signs 7 0x632032105273217385a175a154a1) = box27686_14_gram467_run0 :=
  box27686_14_gram467_run0_eq

private def box27686_14_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram467_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram467_left : Option (Grid 12) := box27686_14_gram467_leftRows.map Grid.ofRows
private theorem box27686_14_gram467_left_eq : splitChild? row27686Orientation.signs box27686_14_gram467_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram467_left := by decide +kernel

private def box27686_14_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram467_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram467_right : Option (Grid 12) := box27686_14_gram467_rightRows.map Grid.ofRows
private theorem box27686_14_gram467_right_eq : splitChild? row27686Orientation.signs box27686_14_gram467_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram467_right := by decide +kernel

private def box27686_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram467_left.bind (run row27686Orientation.signs 32 0x8194918484939863635286a184a1a651321052a784a561a5a67596736173756376534371a271a251852163704370974082302130321052a7637591749173217376536072765275a1a4715471a27132717031))).map Grid.toRows)
private def box27686_14_gram468_run0 : Option (Grid 12) := box27686_14_gram468_run0Rows.map Grid.ofRows
private theorem box27686_14_gram468_run0_eq : (box27686_14_gram467_left.bind (run row27686Orientation.signs 32 0x8194918484939863635286a184a1a651321052a784a561a5a67596736173756376534371a271a251852163704370974082302130321052a7637591749173217376536072765275a1a4715471a27132717031)) = box27686_14_gram468_run0 := by decide +kernel

private def box27686_14_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram468_run0.bind (run row27686Orientation.signs 9 0x8194918484939863635286a184a1a6513210))).map Grid.toRows)
private def box27686_14_gram468_run32 : Option (Grid 12) := box27686_14_gram468_run32Rows.map Grid.ofRows
private theorem box27686_14_gram468_run32_eq : (box27686_14_gram468_run0.bind (run row27686Orientation.signs 9 0x8194918484939863635286a184a1a6513210)) = box27686_14_gram468_run32 := by decide +kernel

private theorem box27686_14_gram468_run : box27686_14_gram467_left.bind (run row27686Orientation.signs 41 0x8194918484939863635286a184a1a651321052a784a561a5a67596736173756376534371a271a251852163704370974082302130321052a7637591749173217376536072765275a1a4715471a27132717031) = box27686_14_gram468_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8194918484939863635286a184a1a651321052a784a561a5a67596736173756376534371a271a251852163704370974082302130321052a7637591749173217376536072765275a1a4715471a27132717031 box27686_14_gram468_run0_eq (box27686_14_gram468_run32_eq)

def box27686_14_gram468 : Tree 12 := .close 41 0x8194918484939863635286a184a1a651321052a784a561a5a67596736173756376534371a271a251852163704370974082302130321052a7637591749173217376536072765275a1a4715471a27132717031
private theorem box27686_14_gram468_checked : box27686_14_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram468_run (by decide +kernel)

private def box27686_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram467_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031))).map Grid.toRows)
private def box27686_14_gram469_run0 : Option (Grid 12) := box27686_14_gram469_run0Rows.map Grid.ofRows
private theorem box27686_14_gram469_run0_eq : (box27686_14_gram467_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031)) = box27686_14_gram469_run0 := by decide +kernel

private theorem box27686_14_gram469_run : box27686_14_gram467_right.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341403143714370a4717031) = box27686_14_gram469_run0 :=
  box27686_14_gram469_run0_eq

def box27686_14_gram469 : Tree 12 := .close 11 0x987387a19871974087a3a341403143714370a4717031
private theorem box27686_14_gram469_checked : box27686_14_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram469_run (by decide +kernel)

def box27686_14_gram467 : Tree 12 := .split 7 0x632032105273217385a175a154a1 1 7 (-133837708556959) box27686_14_gram468 box27686_14_gram469
private theorem box27686_14_gram467_checked : box27686_14_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram466_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram467_run box27686_14_gram467_left_eq box27686_14_gram467_right_eq box27686_14_gram468_checked box27686_14_gram469_checked

private theorem box27686_14_gram470_run : box27686_14_gram466_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram466_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram466_right

private def box27686_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram466_right 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram470_left : Option (Grid 12) := box27686_14_gram470_leftRows.map Grid.ofRows
private theorem box27686_14_gram470_left_eq : splitChild? row27686Orientation.signs box27686_14_gram466_right 0 0 1 7 (-133837708556959) false = box27686_14_gram470_left := by decide +kernel

private def box27686_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram466_right 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram470_right : Option (Grid 12) := box27686_14_gram470_rightRows.map Grid.ofRows
private theorem box27686_14_gram470_right_eq : splitChild? row27686Orientation.signs box27686_14_gram466_right 0 0 1 7 (-133837708556959) true = box27686_14_gram470_right := by decide +kernel

private def box27686_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram470_left.bind (run row27686Orientation.signs 17 0xa194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031))).map Grid.toRows)
private def box27686_14_gram471_run0 : Option (Grid 12) := box27686_14_gram471_run0Rows.map Grid.ofRows
private theorem box27686_14_gram471_run0_eq : (box27686_14_gram470_left.bind (run row27686Orientation.signs 17 0xa194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031)) = box27686_14_gram471_run0 := by decide +kernel

private theorem box27686_14_gram471_run : box27686_14_gram470_left.bind (run row27686Orientation.signs 17 0xa194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031) = box27686_14_gram471_run0 :=
  box27686_14_gram471_run0_eq

def box27686_14_gram471 : Tree 12 := .close 17 0xa194a9839871a3419870974087a380a3a0734371a941a341437091749173a4717031
private theorem box27686_14_gram471_checked : box27686_14_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram470_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram471_run (by decide +kernel)

private def box27686_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram470_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031))).map Grid.toRows)
private def box27686_14_gram472_run0 : Option (Grid 12) := box27686_14_gram472_run0Rows.map Grid.ofRows
private theorem box27686_14_gram472_run0_eq : (box27686_14_gram470_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031)) = box27686_14_gram472_run0 := by decide +kernel

private theorem box27686_14_gram472_run : box27686_14_gram470_right.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031) = box27686_14_gram472_run0 :=
  box27686_14_gram472_run0_eq

def box27686_14_gram472 : Tree 12 := .close 14 0x987387a19870974087a380a3a341a04140314371435154a1a4717031
private theorem box27686_14_gram472_checked : box27686_14_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram470_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram472_run (by decide +kernel)

def box27686_14_gram470 : Tree 12 := .split 0 0x0 1 7 (-133837708556959) box27686_14_gram471 box27686_14_gram472
private theorem box27686_14_gram470_checked : box27686_14_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram466_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram470_run box27686_14_gram470_left_eq box27686_14_gram470_right_eq box27686_14_gram471_checked box27686_14_gram472_checked

def box27686_14_gram466 : Tree 12 := .split 0 0x0 1 10 (44323107843746) box27686_14_gram467 box27686_14_gram470
private theorem box27686_14_gram466_checked : box27686_14_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram465_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram466_run box27686_14_gram466_left_eq box27686_14_gram466_right_eq box27686_14_gram467_checked box27686_14_gram470_checked

private def box27686_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram465_right.bind (run row27686Orientation.signs 16 0x9231213032108273213032102130321021303210923021303210917321733271))).map Grid.toRows)
private def box27686_14_gram473_run0 : Option (Grid 12) := box27686_14_gram473_run0Rows.map Grid.ofRows
private theorem box27686_14_gram473_run0_eq : (box27686_14_gram465_right.bind (run row27686Orientation.signs 16 0x9231213032108273213032102130321021303210923021303210917321733271)) = box27686_14_gram473_run0 := by decide +kernel

private theorem box27686_14_gram473_run : box27686_14_gram465_right.bind (run row27686Orientation.signs 16 0x9231213032108273213032102130321021303210923021303210917321733271) = box27686_14_gram473_run0 :=
  box27686_14_gram473_run0_eq

private def box27686_14_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram473_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram473_left : Option (Grid 12) := box27686_14_gram473_leftRows.map Grid.ofRows
private theorem box27686_14_gram473_left_eq : splitChild? row27686Orientation.signs box27686_14_gram473_run0 0 0 1 10 (44323107843746) false = box27686_14_gram473_left := by decide +kernel

private def box27686_14_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram473_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram473_right : Option (Grid 12) := box27686_14_gram473_rightRows.map Grid.ofRows
private theorem box27686_14_gram473_right_eq : splitChild? row27686Orientation.signs box27686_14_gram473_run0 0 0 1 10 (44323107843746) true = box27686_14_gram473_right := by decide +kernel

private def box27686_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram473_left.bind (run row27686Orientation.signs 1 0xa251))).map Grid.toRows)
private def box27686_14_gram474_run0 : Option (Grid 12) := box27686_14_gram474_run0Rows.map Grid.ofRows
private theorem box27686_14_gram474_run0_eq : (box27686_14_gram473_left.bind (run row27686Orientation.signs 1 0xa251)) = box27686_14_gram474_run0 := by decide +kernel

private theorem box27686_14_gram474_run : box27686_14_gram473_left.bind (run row27686Orientation.signs 1 0xa251) = box27686_14_gram474_run0 :=
  box27686_14_gram474_run0_eq

private def box27686_14_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram474_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram474_left : Option (Grid 12) := box27686_14_gram474_leftRows.map Grid.ofRows
private theorem box27686_14_gram474_left_eq : splitChild? row27686Orientation.signs box27686_14_gram474_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram474_left := by decide +kernel

private def box27686_14_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram474_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram474_right : Option (Grid 12) := box27686_14_gram474_rightRows.map Grid.ofRows
private theorem box27686_14_gram474_right_eq : splitChild? row27686Orientation.signs box27686_14_gram474_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram474_right := by decide +kernel

private def box27686_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram474_left.bind (run row27686Orientation.signs 8 0x9174978391739832873282a1a2713271))).map Grid.toRows)
private def box27686_14_gram475_run0 : Option (Grid 12) := box27686_14_gram475_run0Rows.map Grid.ofRows
private theorem box27686_14_gram475_run0_eq : (box27686_14_gram474_left.bind (run row27686Orientation.signs 8 0x9174978391739832873282a1a2713271)) = box27686_14_gram475_run0 := by decide +kernel

private theorem box27686_14_gram475_run : box27686_14_gram474_left.bind (run row27686Orientation.signs 8 0x9174978391739832873282a1a2713271) = box27686_14_gram475_run0 :=
  box27686_14_gram475_run0_eq

def box27686_14_gram475 : Tree 12 := .close 8 0x9174978391739832873282a1a2713271
private theorem box27686_14_gram475_checked : box27686_14_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram475_run (by decide +kernel)

private def box27686_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram474_right.bind (run row27686Orientation.signs 4 0xa32175a1a471a271))).map Grid.toRows)
private def box27686_14_gram476_run0 : Option (Grid 12) := box27686_14_gram476_run0Rows.map Grid.ofRows
private theorem box27686_14_gram476_run0_eq : (box27686_14_gram474_right.bind (run row27686Orientation.signs 4 0xa32175a1a471a271)) = box27686_14_gram476_run0 := by decide +kernel

private theorem box27686_14_gram476_run : box27686_14_gram474_right.bind (run row27686Orientation.signs 4 0xa32175a1a471a271) = box27686_14_gram476_run0 :=
  box27686_14_gram476_run0_eq

private def box27686_14_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram476_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram476_left : Option (Grid 12) := box27686_14_gram476_leftRows.map Grid.ofRows
private theorem box27686_14_gram476_left_eq : splitChild? row27686Orientation.signs box27686_14_gram476_run0 0 0 3 7 (51003243083561) false = box27686_14_gram476_left := by decide +kernel

private def box27686_14_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram476_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram476_right : Option (Grid 12) := box27686_14_gram476_rightRows.map Grid.ofRows
private theorem box27686_14_gram476_right_eq : splitChild? row27686Orientation.signs box27686_14_gram476_run0 0 0 3 7 (51003243083561) true = box27686_14_gram476_right := by decide +kernel

private def box27686_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram476_left.bind (run row27686Orientation.signs 19 0xa84184a08490984084a58493807385a29832873282a1547143714370a0838273a073a3717031))).map Grid.toRows)
private def box27686_14_gram477_run0 : Option (Grid 12) := box27686_14_gram477_run0Rows.map Grid.ofRows
private theorem box27686_14_gram477_run0_eq : (box27686_14_gram476_left.bind (run row27686Orientation.signs 19 0xa84184a08490984084a58493807385a29832873282a1547143714370a0838273a073a3717031)) = box27686_14_gram477_run0 := by decide +kernel

private theorem box27686_14_gram477_run : box27686_14_gram476_left.bind (run row27686Orientation.signs 19 0xa84184a08490984084a58493807385a29832873282a1547143714370a0838273a073a3717031) = box27686_14_gram477_run0 :=
  box27686_14_gram477_run0_eq

def box27686_14_gram477 : Tree 12 := .close 19 0xa84184a08490984084a58493807385a29832873282a1547143714370a0838273a073a3717031
private theorem box27686_14_gram477_checked : box27686_14_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram477_run (by decide +kernel)

private def box27686_14_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram476_right.bind (run row27686Orientation.signs 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031))).map Grid.toRows)
private def box27686_14_gram478_run0 : Option (Grid 12) := box27686_14_gram478_run0Rows.map Grid.ofRows
private theorem box27686_14_gram478_run0_eq : (box27686_14_gram476_right.bind (run row27686Orientation.signs 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031)) = box27686_14_gram478_run0 := by decide +kernel

private theorem box27686_14_gram478_run : box27686_14_gram476_right.bind (run row27686Orientation.signs 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031) = box27686_14_gram478_run0 :=
  box27686_14_gram478_run0_eq

def box27686_14_gram478 : Tree 12 := .close 15 0x987387a2983282a1a281a25192319740213082a782739173327187317031
private theorem box27686_14_gram478_checked : box27686_14_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram478_run (by decide +kernel)

def box27686_14_gram476 : Tree 12 := .split 4 0xa32175a1a471a271 3 7 (51003243083561) box27686_14_gram477 box27686_14_gram478
private theorem box27686_14_gram476_checked : box27686_14_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram476_run box27686_14_gram476_left_eq box27686_14_gram476_right_eq box27686_14_gram477_checked box27686_14_gram478_checked

def box27686_14_gram474 : Tree 12 := .split 1 0xa251 1 7 (-133837708556959) box27686_14_gram475 box27686_14_gram476
private theorem box27686_14_gram474_checked : box27686_14_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram473_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram474_run box27686_14_gram474_left_eq box27686_14_gram474_right_eq box27686_14_gram475_checked box27686_14_gram476_checked

private theorem box27686_14_gram479_run : box27686_14_gram473_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram473_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram473_right

private def box27686_14_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram473_right 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram479_left : Option (Grid 12) := box27686_14_gram479_leftRows.map Grid.ofRows
private theorem box27686_14_gram479_left_eq : splitChild? row27686Orientation.signs box27686_14_gram473_right 0 0 1 7 (-133837708556959) false = box27686_14_gram479_left := by decide +kernel

private def box27686_14_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram473_right 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram479_right : Option (Grid 12) := box27686_14_gram479_rightRows.map Grid.ofRows
private theorem box27686_14_gram479_right_eq : splitChild? row27686Orientation.signs box27686_14_gram473_right 0 0 1 7 (-133837708556959) true = box27686_14_gram479_right := by decide +kernel

private def box27686_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram479_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_14_gram480_run0 : Option (Grid 12) := box27686_14_gram480_run0Rows.map Grid.ofRows
private theorem box27686_14_gram480_run0_eq : (box27686_14_gram479_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_14_gram480_run0 := by decide +kernel

private theorem box27686_14_gram480_run : box27686_14_gram479_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_14_gram480_run0 :=
  box27686_14_gram480_run0_eq

def box27686_14_gram480 : Tree 12 := .close 2 0x31203271
private theorem box27686_14_gram480_checked : box27686_14_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram480_run (by decide +kernel)

private def box27686_14_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram479_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271))).map Grid.toRows)
private def box27686_14_gram481_run0 : Option (Grid 12) := box27686_14_gram481_run0Rows.map Grid.ofRows
private theorem box27686_14_gram481_run0_eq : (box27686_14_gram479_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271)) = box27686_14_gram481_run0 := by decide +kernel

private theorem box27686_14_gram481_run : box27686_14_gram479_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271) = box27686_14_gram481_run0 :=
  box27686_14_gram481_run0_eq

private def box27686_14_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram481_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram481_left : Option (Grid 12) := box27686_14_gram481_leftRows.map Grid.ofRows
private theorem box27686_14_gram481_left_eq : splitChild? row27686Orientation.signs box27686_14_gram481_run0 0 0 3 7 (51003243083561) false = box27686_14_gram481_left := by decide +kernel

private def box27686_14_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram481_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram481_right : Option (Grid 12) := box27686_14_gram481_rightRows.map Grid.ofRows
private theorem box27686_14_gram481_right_eq : splitChild? row27686Orientation.signs box27686_14_gram481_run0 0 0 3 7 (51003243083561) true = box27686_14_gram481_right := by decide +kernel

private def box27686_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram481_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_14_gram482_run0 : Option (Grid 12) := box27686_14_gram482_run0Rows.map Grid.ofRows
private theorem box27686_14_gram482_run0_eq : (box27686_14_gram481_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_14_gram482_run0 := by decide +kernel

private theorem box27686_14_gram482_run : box27686_14_gram481_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_14_gram482_run0 :=
  box27686_14_gram482_run0_eq

def box27686_14_gram482 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_14_gram482_checked : box27686_14_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram482_run (by decide +kernel)

private def box27686_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram481_right.bind (run row27686Orientation.signs 19 0x913090a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031))).map Grid.toRows)
private def box27686_14_gram483_run0 : Option (Grid 12) := box27686_14_gram483_run0Rows.map Grid.ofRows
private theorem box27686_14_gram483_run0_eq : (box27686_14_gram481_right.bind (run row27686Orientation.signs 19 0x913090a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031)) = box27686_14_gram483_run0 := by decide +kernel

private theorem box27686_14_gram483_run : box27686_14_gram481_right.bind (run row27686Orientation.signs 19 0x913090a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031) = box27686_14_gram483_run0 :=
  box27686_14_gram483_run0_eq

def box27686_14_gram483 : Tree 12 := .close 19 0x913090a8a983a083a07380739832873282a1a271a9419231a3212130a2738273917332717031
private theorem box27686_14_gram483_checked : box27686_14_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram481_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram483_run (by decide +kernel)

def box27686_14_gram481 : Tree 12 := .split 5 0xa341435154a1a471a271 3 7 (51003243083561) box27686_14_gram482 box27686_14_gram483
private theorem box27686_14_gram481_checked : box27686_14_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram479_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram481_run box27686_14_gram481_left_eq box27686_14_gram481_right_eq box27686_14_gram482_checked box27686_14_gram483_checked

def box27686_14_gram479 : Tree 12 := .split 0 0x0 1 7 (-133837708556959) box27686_14_gram480 box27686_14_gram481
private theorem box27686_14_gram479_checked : box27686_14_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram473_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram479_run box27686_14_gram479_left_eq box27686_14_gram479_right_eq box27686_14_gram480_checked box27686_14_gram481_checked

def box27686_14_gram473 : Tree 12 := .split 16 0x9231213032108273213032102130321021303210923021303210917321733271 1 10 (44323107843746) box27686_14_gram474 box27686_14_gram479
private theorem box27686_14_gram473_checked : box27686_14_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram465_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram473_run box27686_14_gram473_left_eq box27686_14_gram473_right_eq box27686_14_gram474_checked box27686_14_gram479_checked

def box27686_14_gram465 : Tree 12 := .split 1 0x9741 3 7 (39037442363796) box27686_14_gram466 box27686_14_gram473
private theorem box27686_14_gram465_checked : box27686_14_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram465_run box27686_14_gram465_left_eq box27686_14_gram465_right_eq box27686_14_gram466_checked box27686_14_gram473_checked

def box27686_14_gram463 : Tree 12 := .split 0 0x0 1 7 (-153822790157273) box27686_14_gram464 box27686_14_gram465
private theorem box27686_14_gram463_checked : box27686_14_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram463_run box27686_14_gram463_left_eq box27686_14_gram463_right_eq box27686_14_gram464_checked box27686_14_gram465_checked

private theorem box27686_14_gram484_run : box27686_14_gram462_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram462_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram462_right

private def box27686_14_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram462_right 0 0 1 7 (-153822790157273) false).map Grid.toRows)
private def box27686_14_gram484_left : Option (Grid 12) := box27686_14_gram484_leftRows.map Grid.ofRows
private theorem box27686_14_gram484_left_eq : splitChild? row27686Orientation.signs box27686_14_gram462_right 0 0 1 7 (-153822790157273) false = box27686_14_gram484_left := by decide +kernel

private def box27686_14_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram462_right 0 0 1 7 (-153822790157273) true).map Grid.toRows)
private def box27686_14_gram484_right : Option (Grid 12) := box27686_14_gram484_rightRows.map Grid.ofRows
private theorem box27686_14_gram484_right_eq : splitChild? row27686Orientation.signs box27686_14_gram462_right 0 0 1 7 (-153822790157273) true = box27686_14_gram484_right := by decide +kernel

private def box27686_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram484_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_14_gram485_run0 : Option (Grid 12) := box27686_14_gram485_run0Rows.map Grid.ofRows
private theorem box27686_14_gram485_run0_eq : (box27686_14_gram484_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_14_gram485_run0 := by decide +kernel

private theorem box27686_14_gram485_run : box27686_14_gram484_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_14_gram485_run0 :=
  box27686_14_gram485_run0_eq

def box27686_14_gram485 : Tree 12 := .close 2 0x31203271
private theorem box27686_14_gram485_checked : box27686_14_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram485_run (by decide +kernel)

private def box27686_14_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram484_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_14_gram486_run0 : Option (Grid 12) := box27686_14_gram486_run0Rows.map Grid.ofRows
private theorem box27686_14_gram486_run0_eq : (box27686_14_gram484_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_14_gram486_run0 := by decide +kernel

private theorem box27686_14_gram486_run : box27686_14_gram484_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_14_gram486_run0 :=
  box27686_14_gram486_run0_eq

private def box27686_14_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram486_run0 0 0 3 7 (39037442363796) false).map Grid.toRows)
private def box27686_14_gram486_left : Option (Grid 12) := box27686_14_gram486_leftRows.map Grid.ofRows
private theorem box27686_14_gram486_left_eq : splitChild? row27686Orientation.signs box27686_14_gram486_run0 0 0 3 7 (39037442363796) false = box27686_14_gram486_left := by decide +kernel

private def box27686_14_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram486_run0 0 0 3 7 (39037442363796) true).map Grid.toRows)
private def box27686_14_gram486_right : Option (Grid 12) := box27686_14_gram486_rightRows.map Grid.ofRows
private theorem box27686_14_gram486_right_eq : splitChild? row27686Orientation.signs box27686_14_gram486_run0 0 0 3 7 (39037442363796) true = box27686_14_gram486_right := by decide +kernel

private theorem box27686_14_gram487_run : box27686_14_gram486_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram486_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram486_left

private def box27686_14_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram486_left 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram487_left : Option (Grid 12) := box27686_14_gram487_leftRows.map Grid.ofRows
private theorem box27686_14_gram487_left_eq : splitChild? row27686Orientation.signs box27686_14_gram486_left 0 0 1 10 (90676120585678) false = box27686_14_gram487_left := by decide +kernel

private def box27686_14_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram486_left 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram487_right : Option (Grid 12) := box27686_14_gram487_rightRows.map Grid.ofRows
private theorem box27686_14_gram487_right_eq : splitChild? row27686Orientation.signs box27686_14_gram486_left 0 0 1 10 (90676120585678) true = box27686_14_gram487_right := by decide +kernel

private def box27686_14_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram487_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_14_gram488_run0 : Option (Grid 12) := box27686_14_gram488_run0Rows.map Grid.ofRows
private theorem box27686_14_gram488_run0_eq : (box27686_14_gram487_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_14_gram488_run0 := by decide +kernel

private theorem box27686_14_gram488_run : box27686_14_gram487_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_14_gram488_run0 :=
  box27686_14_gram488_run0_eq

private def box27686_14_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram488_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram488_left : Option (Grid 12) := box27686_14_gram488_leftRows.map Grid.ofRows
private theorem box27686_14_gram488_left_eq : splitChild? row27686Orientation.signs box27686_14_gram488_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram488_left := by decide +kernel

private def box27686_14_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram488_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram488_right : Option (Grid 12) := box27686_14_gram488_rightRows.map Grid.ofRows
private theorem box27686_14_gram488_right_eq : splitChild? row27686Orientation.signs box27686_14_gram488_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram488_right := by decide +kernel

private def box27686_14_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram488_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_14_gram489_run0 : Option (Grid 12) := box27686_14_gram489_run0Rows.map Grid.ofRows
private theorem box27686_14_gram489_run0_eq : (box27686_14_gram488_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_14_gram489_run0 := by decide +kernel

private theorem box27686_14_gram489_run : box27686_14_gram488_left.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_14_gram489_run0 :=
  box27686_14_gram489_run0_eq

def box27686_14_gram489 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_14_gram489_checked : box27686_14_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram488_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram489_run (by decide +kernel)

private def box27686_14_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram488_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_14_gram490_run0 : Option (Grid 12) := box27686_14_gram490_run0Rows.map Grid.ofRows
private theorem box27686_14_gram490_run0_eq : (box27686_14_gram488_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_14_gram490_run0 := by decide +kernel

private theorem box27686_14_gram490_run : box27686_14_gram488_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_14_gram490_run0 :=
  box27686_14_gram490_run0_eq

def box27686_14_gram490 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_14_gram490_checked : box27686_14_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram488_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram490_run (by decide +kernel)

def box27686_14_gram488 : Tree 12 := .split 2 0x435154a1 1 7 (-133837708556959) box27686_14_gram489 box27686_14_gram490
private theorem box27686_14_gram488_checked : box27686_14_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram487_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram488_run box27686_14_gram488_left_eq box27686_14_gram488_right_eq box27686_14_gram489_checked box27686_14_gram490_checked

private def box27686_14_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram487_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_14_gram491_run0 : Option (Grid 12) := box27686_14_gram491_run0Rows.map Grid.ofRows
private theorem box27686_14_gram491_run0_eq : (box27686_14_gram487_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_14_gram491_run0 := by decide +kernel

private theorem box27686_14_gram491_run : box27686_14_gram487_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_14_gram491_run0 :=
  box27686_14_gram491_run0_eq

private def box27686_14_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram491_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram491_left : Option (Grid 12) := box27686_14_gram491_leftRows.map Grid.ofRows
private theorem box27686_14_gram491_left_eq : splitChild? row27686Orientation.signs box27686_14_gram491_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram491_left := by decide +kernel

private def box27686_14_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram491_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram491_right : Option (Grid 12) := box27686_14_gram491_rightRows.map Grid.ofRows
private theorem box27686_14_gram491_right_eq : splitChild? row27686Orientation.signs box27686_14_gram491_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram491_right := by decide +kernel

private def box27686_14_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram491_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490987080a987a3a98390738073a3419870a940974087a3a073907380734351a3414031974087a354714351a051a3414031507375a154a1a47143717031))).map Grid.toRows)
private def box27686_14_gram492_run0 : Option (Grid 12) := box27686_14_gram492_run0Rows.map Grid.ofRows
private theorem box27686_14_gram492_run0_eq : (box27686_14_gram491_left.bind (run row27686Orientation.signs 32 0xa094a983a073a341a490987080a987a3a98390738073a3419870a940974087a3a073907380734351a3414031974087a354714351a051a3414031507375a154a1a47143717031)) = box27686_14_gram492_run0 := by decide +kernel

private def box27686_14_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram492_run0.bind (run row27686Orientation.signs 3 0xa094a983a073))).map Grid.toRows)
private def box27686_14_gram492_run32 : Option (Grid 12) := box27686_14_gram492_run32Rows.map Grid.ofRows
private theorem box27686_14_gram492_run32_eq : (box27686_14_gram492_run0.bind (run row27686Orientation.signs 3 0xa094a983a073)) = box27686_14_gram492_run32 := by decide +kernel

private theorem box27686_14_gram492_run : box27686_14_gram491_left.bind (run row27686Orientation.signs 35 0xa094a983a073a341a490987080a987a3a98390738073a3419870a940974087a3a073907380734351a3414031974087a354714351a051a3414031507375a154a1a47143717031) = box27686_14_gram492_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa094a983a073a341a490987080a987a3a98390738073a3419870a940974087a3a073907380734351a3414031974087a354714351a051a3414031507375a154a1a47143717031 box27686_14_gram492_run0_eq (box27686_14_gram492_run32_eq)

def box27686_14_gram492 : Tree 12 := .close 35 0xa094a983a073a341a490987080a987a3a98390738073a3419870a940974087a3a073907380734351a3414031974087a354714351a051a3414031507375a154a1a47143717031
private theorem box27686_14_gram492_checked : box27686_14_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram492_run (by decide +kernel)

private def box27686_14_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram491_right.bind (run row27686Orientation.signs 16 0x81748493987387a19870974087a380a3a073a051a34150414031a47143717031))).map Grid.toRows)
private def box27686_14_gram493_run0 : Option (Grid 12) := box27686_14_gram493_run0Rows.map Grid.ofRows
private theorem box27686_14_gram493_run0_eq : (box27686_14_gram491_right.bind (run row27686Orientation.signs 16 0x81748493987387a19870974087a380a3a073a051a34150414031a47143717031)) = box27686_14_gram493_run0 := by decide +kernel

private theorem box27686_14_gram493_run : box27686_14_gram491_right.bind (run row27686Orientation.signs 16 0x81748493987387a19870974087a380a3a073a051a34150414031a47143717031) = box27686_14_gram493_run0 :=
  box27686_14_gram493_run0_eq

def box27686_14_gram493 : Tree 12 := .close 16 0x81748493987387a19870974087a380a3a073a051a34150414031a47143717031
private theorem box27686_14_gram493_checked : box27686_14_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram493_run (by decide +kernel)

def box27686_14_gram491 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133837708556959) box27686_14_gram492 box27686_14_gram493
private theorem box27686_14_gram491_checked : box27686_14_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram491_run box27686_14_gram491_left_eq box27686_14_gram491_right_eq box27686_14_gram492_checked box27686_14_gram493_checked

def box27686_14_gram487 : Tree 12 := .split 0 0x0 1 10 (90676120585678) box27686_14_gram488 box27686_14_gram491
private theorem box27686_14_gram487_checked : box27686_14_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram486_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram487_run box27686_14_gram487_left_eq box27686_14_gram487_right_eq box27686_14_gram488_checked box27686_14_gram491_checked

private def box27686_14_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram486_right.bind (run row27686Orientation.signs 4 0x3210213032717031))).map Grid.toRows)
private def box27686_14_gram494_run0 : Option (Grid 12) := box27686_14_gram494_run0Rows.map Grid.ofRows
private theorem box27686_14_gram494_run0_eq : (box27686_14_gram486_right.bind (run row27686Orientation.signs 4 0x3210213032717031)) = box27686_14_gram494_run0 := by decide +kernel

private theorem box27686_14_gram494_run : box27686_14_gram486_right.bind (run row27686Orientation.signs 4 0x3210213032717031) = box27686_14_gram494_run0 :=
  box27686_14_gram494_run0_eq

private def box27686_14_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram494_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram494_left : Option (Grid 12) := box27686_14_gram494_leftRows.map Grid.ofRows
private theorem box27686_14_gram494_left_eq : splitChild? row27686Orientation.signs box27686_14_gram494_run0 0 0 1 10 (90676120585678) false = box27686_14_gram494_left := by decide +kernel

private def box27686_14_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram494_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram494_right : Option (Grid 12) := box27686_14_gram494_rightRows.map Grid.ofRows
private theorem box27686_14_gram494_right_eq : splitChild? row27686Orientation.signs box27686_14_gram494_run0 0 0 1 10 (90676120585678) true = box27686_14_gram494_right := by decide +kernel

private def box27686_14_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram494_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_14_gram495_run0 : Option (Grid 12) := box27686_14_gram495_run0Rows.map Grid.ofRows
private theorem box27686_14_gram495_run0_eq : (box27686_14_gram494_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_14_gram495_run0 := by decide +kernel

private theorem box27686_14_gram495_run : box27686_14_gram494_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_14_gram495_run0 :=
  box27686_14_gram495_run0_eq

private def box27686_14_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram495_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram495_left : Option (Grid 12) := box27686_14_gram495_leftRows.map Grid.ofRows
private theorem box27686_14_gram495_left_eq : splitChild? row27686Orientation.signs box27686_14_gram495_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram495_left := by decide +kernel

private def box27686_14_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram495_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram495_right : Option (Grid 12) := box27686_14_gram495_rightRows.map Grid.ofRows
private theorem box27686_14_gram495_right_eq : splitChild? row27686Orientation.signs box27686_14_gram495_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram495_right := by decide +kernel

private def box27686_14_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram495_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_14_gram496_run0 : Option (Grid 12) := box27686_14_gram496_run0Rows.map Grid.ofRows
private theorem box27686_14_gram496_run0_eq : (box27686_14_gram495_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_14_gram496_run0 := by decide +kernel

private theorem box27686_14_gram496_run : box27686_14_gram495_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_14_gram496_run0 :=
  box27686_14_gram496_run0_eq

def box27686_14_gram496 : Tree 12 := .close 2 0x31203271
private theorem box27686_14_gram496_checked : box27686_14_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram495_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram496_run (by decide +kernel)

private def box27686_14_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram495_right.bind (run row27686Orientation.signs 7 0xa051a3414031507375a1a4714371))).map Grid.toRows)
private def box27686_14_gram497_run0 : Option (Grid 12) := box27686_14_gram497_run0Rows.map Grid.ofRows
private theorem box27686_14_gram497_run0_eq : (box27686_14_gram495_right.bind (run row27686Orientation.signs 7 0xa051a3414031507375a1a4714371)) = box27686_14_gram497_run0 := by decide +kernel

private theorem box27686_14_gram497_run : box27686_14_gram495_right.bind (run row27686Orientation.signs 7 0xa051a3414031507375a1a4714371) = box27686_14_gram497_run0 :=
  box27686_14_gram497_run0_eq

private def box27686_14_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram497_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram497_left : Option (Grid 12) := box27686_14_gram497_leftRows.map Grid.ofRows
private theorem box27686_14_gram497_left_eq : splitChild? row27686Orientation.signs box27686_14_gram497_run0 0 0 3 7 (51003243083561) false = box27686_14_gram497_left := by decide +kernel

private def box27686_14_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram497_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram497_right : Option (Grid 12) := box27686_14_gram497_rightRows.map Grid.ofRows
private theorem box27686_14_gram497_right_eq : splitChild? row27686Orientation.signs box27686_14_gram497_run0 0 0 3 7 (51003243083561) true = box27686_14_gram497_right := by decide +kernel

private def box27686_14_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram497_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031))).map Grid.toRows)
private def box27686_14_gram498_run0 : Option (Grid 12) := box27686_14_gram498_run0Rows.map Grid.ofRows
private theorem box27686_14_gram498_run0_eq : (box27686_14_gram497_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031)) = box27686_14_gram498_run0 := by decide +kernel

private theorem box27686_14_gram498_run : box27686_14_gram497_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031) = box27686_14_gram498_run0 :=
  box27686_14_gram498_run0_eq

def box27686_14_gram498 : Tree 12 := .close 9 0x987387a19870974087a380a3a073a3717031
private theorem box27686_14_gram498_checked : box27686_14_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram497_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram498_run (by decide +kernel)

private def box27686_14_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram497_right.bind (run row27686Orientation.signs 13 0xa094a9839871a32187a097402130a2739173a073807332717031))).map Grid.toRows)
private def box27686_14_gram499_run0 : Option (Grid 12) := box27686_14_gram499_run0Rows.map Grid.ofRows
private theorem box27686_14_gram499_run0_eq : (box27686_14_gram497_right.bind (run row27686Orientation.signs 13 0xa094a9839871a32187a097402130a2739173a073807332717031)) = box27686_14_gram499_run0 := by decide +kernel

private theorem box27686_14_gram499_run : box27686_14_gram497_right.bind (run row27686Orientation.signs 13 0xa094a9839871a32187a097402130a2739173a073807332717031) = box27686_14_gram499_run0 :=
  box27686_14_gram499_run0_eq

def box27686_14_gram499 : Tree 12 := .close 13 0xa094a9839871a32187a097402130a2739173a073807332717031
private theorem box27686_14_gram499_checked : box27686_14_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram497_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram499_run (by decide +kernel)

def box27686_14_gram497 : Tree 12 := .split 7 0xa051a3414031507375a1a4714371 3 7 (51003243083561) box27686_14_gram498 box27686_14_gram499
private theorem box27686_14_gram497_checked : box27686_14_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram495_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram497_run box27686_14_gram497_left_eq box27686_14_gram497_right_eq box27686_14_gram498_checked box27686_14_gram499_checked

def box27686_14_gram495 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-133837708556959) box27686_14_gram496 box27686_14_gram497
private theorem box27686_14_gram495_checked : box27686_14_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram494_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram495_run box27686_14_gram495_left_eq box27686_14_gram495_right_eq box27686_14_gram496_checked box27686_14_gram497_checked

private def box27686_14_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram494_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_14_gram500_run0 : Option (Grid 12) := box27686_14_gram500_run0Rows.map Grid.ofRows
private theorem box27686_14_gram500_run0_eq : (box27686_14_gram494_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_14_gram500_run0 := by decide +kernel

private theorem box27686_14_gram500_run : box27686_14_gram494_right.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_14_gram500_run0 :=
  box27686_14_gram500_run0_eq

private def box27686_14_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram500_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram500_left : Option (Grid 12) := box27686_14_gram500_leftRows.map Grid.ofRows
private theorem box27686_14_gram500_left_eq : splitChild? row27686Orientation.signs box27686_14_gram500_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram500_left := by decide +kernel

private def box27686_14_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram500_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram500_right : Option (Grid 12) := box27686_14_gram500_rightRows.map Grid.ofRows
private theorem box27686_14_gram500_right_eq : splitChild? row27686Orientation.signs box27686_14_gram500_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram500_right := by decide +kernel

private def box27686_14_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram500_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_14_gram501_run0 : Option (Grid 12) := box27686_14_gram501_run0Rows.map Grid.ofRows
private theorem box27686_14_gram501_run0_eq : (box27686_14_gram500_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_14_gram501_run0 := by decide +kernel

private theorem box27686_14_gram501_run : box27686_14_gram500_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_14_gram501_run0 :=
  box27686_14_gram501_run0_eq

def box27686_14_gram501 : Tree 12 := .close 2 0x31203271
private theorem box27686_14_gram501_checked : box27686_14_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram501_run (by decide +kernel)

private def box27686_14_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram500_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371))).map Grid.toRows)
private def box27686_14_gram502_run0 : Option (Grid 12) := box27686_14_gram502_run0Rows.map Grid.ofRows
private theorem box27686_14_gram502_run0_eq : (box27686_14_gram500_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371)) = box27686_14_gram502_run0 := by decide +kernel

private theorem box27686_14_gram502_run : box27686_14_gram500_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371) = box27686_14_gram502_run0 :=
  box27686_14_gram502_run0_eq

private def box27686_14_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram502_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram502_left : Option (Grid 12) := box27686_14_gram502_leftRows.map Grid.ofRows
private theorem box27686_14_gram502_left_eq : splitChild? row27686Orientation.signs box27686_14_gram502_run0 0 0 3 7 (51003243083561) false = box27686_14_gram502_left := by decide +kernel

private def box27686_14_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram502_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram502_right : Option (Grid 12) := box27686_14_gram502_rightRows.map Grid.ofRows
private theorem box27686_14_gram502_right_eq : splitChild? row27686Orientation.signs box27686_14_gram502_run0 0 0 3 7 (51003243083561) true = box27686_14_gram502_right := by decide +kernel

private def box27686_14_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram502_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3419870974087a38073a37143717031))).map Grid.toRows)
private def box27686_14_gram503_run0 : Option (Grid 12) := box27686_14_gram503_run0Rows.map Grid.ofRows
private theorem box27686_14_gram503_run0_eq : (box27686_14_gram502_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3419870974087a38073a37143717031)) = box27686_14_gram503_run0 := by decide +kernel

private theorem box27686_14_gram503_run : box27686_14_gram502_left.bind (run row27686Orientation.signs 11 0xa094a983a073a3419870974087a38073a37143717031) = box27686_14_gram503_run0 :=
  box27686_14_gram503_run0_eq

def box27686_14_gram503 : Tree 12 := .close 11 0xa094a983a073a3419870974087a38073a37143717031
private theorem box27686_14_gram503_checked : box27686_14_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram502_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram503_run (by decide +kernel)

private def box27686_14_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram502_right.bind (run row27686Orientation.signs 15 0xa983984184a09870a370a940974084a787a384939173a073807387317031))).map Grid.toRows)
private def box27686_14_gram504_run0 : Option (Grid 12) := box27686_14_gram504_run0Rows.map Grid.ofRows
private theorem box27686_14_gram504_run0_eq : (box27686_14_gram502_right.bind (run row27686Orientation.signs 15 0xa983984184a09870a370a940974084a787a384939173a073807387317031)) = box27686_14_gram504_run0 := by decide +kernel

private theorem box27686_14_gram504_run : box27686_14_gram502_right.bind (run row27686Orientation.signs 15 0xa983984184a09870a370a940974084a787a384939173a073807387317031) = box27686_14_gram504_run0 :=
  box27686_14_gram504_run0_eq

def box27686_14_gram504 : Tree 12 := .close 15 0xa983984184a09870a370a940974084a787a384939173a073807387317031
private theorem box27686_14_gram504_checked : box27686_14_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram502_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram504_run (by decide +kernel)

def box27686_14_gram502 : Tree 12 := .split 7 0x87a3a3414031435154a1a4714371 3 7 (51003243083561) box27686_14_gram503 box27686_14_gram504
private theorem box27686_14_gram502_checked : box27686_14_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram500_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram502_run box27686_14_gram502_left_eq box27686_14_gram502_right_eq box27686_14_gram503_checked box27686_14_gram504_checked

def box27686_14_gram500 : Tree 12 := .split 4 0xa051507375a1a941 1 7 (-133837708556959) box27686_14_gram501 box27686_14_gram502
private theorem box27686_14_gram500_checked : box27686_14_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram500_run box27686_14_gram500_left_eq box27686_14_gram500_right_eq box27686_14_gram501_checked box27686_14_gram502_checked

def box27686_14_gram494 : Tree 12 := .split 4 0x3210213032717031 1 10 (90676120585678) box27686_14_gram495 box27686_14_gram500
private theorem box27686_14_gram494_checked : box27686_14_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram494_run box27686_14_gram494_left_eq box27686_14_gram494_right_eq box27686_14_gram495_checked box27686_14_gram500_checked

def box27686_14_gram486 : Tree 12 := .split 2 0xa4719741 3 7 (39037442363796) box27686_14_gram487 box27686_14_gram494
private theorem box27686_14_gram486_checked : box27686_14_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram484_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram486_run box27686_14_gram486_left_eq box27686_14_gram486_right_eq box27686_14_gram487_checked box27686_14_gram494_checked

def box27686_14_gram484 : Tree 12 := .split 0 0x0 1 7 (-153822790157273) box27686_14_gram485 box27686_14_gram486
private theorem box27686_14_gram484_checked : box27686_14_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram462_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram484_run box27686_14_gram484_left_eq box27686_14_gram484_right_eq box27686_14_gram485_checked box27686_14_gram486_checked

def box27686_14_gram462 : Tree 12 := .split 1 0x9173 1 10 (67499614214712) box27686_14_gram463 box27686_14_gram484
private theorem box27686_14_gram462_checked : box27686_14_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram461_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram462_run box27686_14_gram462_left_eq box27686_14_gram462_right_eq box27686_14_gram463_checked box27686_14_gram484_checked

private def box27686_14_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram461_right.bind (run row27686Orientation.signs 32 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073807391434372713270324371a27142719741873198217321213042103210a974827391737132a471974192317321213032107130213032109173217332717031))).map Grid.toRows)
private def box27686_14_gram505_run0 : Option (Grid 12) := box27686_14_gram505_run0Rows.map Grid.ofRows
private theorem box27686_14_gram505_run0_eq : (box27686_14_gram461_right.bind (run row27686Orientation.signs 32 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073807391434372713270324371a27142719741873198217321213042103210a974827391737132a471974192317321213032107130213032109173217332717031)) = box27686_14_gram505_run0 := by decide +kernel

private def box27686_14_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram505_run0.bind (run row27686Orientation.signs 18 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073))).map Grid.toRows)
private def box27686_14_gram505_run32 : Option (Grid 12) := box27686_14_gram505_run32Rows.map Grid.ofRows
private theorem box27686_14_gram505_run32_eq : (box27686_14_gram505_run0.bind (run row27686Orientation.signs 18 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073)) = box27686_14_gram505_run32 := by decide +kernel

private theorem box27686_14_gram505_run : box27686_14_gram461_right.bind (run row27686Orientation.signs 50 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073807391434372713270324371a27142719741873198217321213042103210a974827391737132a471974192317321213032107130213032109173217332717031) = box27686_14_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073807391434372713270324371a27142719741873198217321213042103210a974827391737132a471974192317321213032107130213032109173217332717031 box27686_14_gram505_run0_eq (box27686_14_gram505_run32_eq)

def box27686_14_gram505 : Tree 12 := .close 50 0xa983a9739873a382a372a281a971a271974198702130321082a781a78793827391739073807391434372713270324371a27142719741873198217321213042103210a974827391737132a471974192317321213032107130213032109173217332717031
private theorem box27686_14_gram505_checked : box27686_14_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram461_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram505_run (by decide +kernel)

def box27686_14_gram461 : Tree 12 := .split 2 0x321021a7 3 7 (62969043803326) box27686_14_gram462 box27686_14_gram505
theorem box27686_14_gram461_checked : box27686_14_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram461_run box27686_14_gram461_left_eq box27686_14_gram461_right_eq box27686_14_gram462_checked box27686_14_gram505_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
