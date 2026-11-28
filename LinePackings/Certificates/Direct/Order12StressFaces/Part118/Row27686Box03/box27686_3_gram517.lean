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
private def box27686_3_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram516_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_3_gram517_run0 : Option (Grid 12) := box27686_3_gram517_run0Rows.map Grid.ofRows
private theorem box27686_3_gram517_run0_eq : (box27686_3_gram516_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_3_gram517_run0 := by decide +kernel

private theorem box27686_3_gram517_run : box27686_3_gram516_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_3_gram517_run0 :=
  box27686_3_gram517_run0_eq

private def box27686_3_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram517_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram517_left : Option (Grid 12) := box27686_3_gram517_leftRows.map Grid.ofRows
private theorem box27686_3_gram517_left_eq : splitChild? row27686Orientation.signs box27686_3_gram517_run0 0 0 1 10 (86208089128671) false = box27686_3_gram517_left := by decide +kernel

private def box27686_3_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram517_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram517_right : Option (Grid 12) := box27686_3_gram517_rightRows.map Grid.ofRows
private theorem box27686_3_gram517_right_eq : splitChild? row27686Orientation.signs box27686_3_gram517_run0 0 0 1 10 (86208089128671) true = box27686_3_gram517_right := by decide +kernel

private def box27686_3_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram517_left.bind (run row27686Orientation.signs 16 0xa8718741849098407184817484a1a48140818490983084a78173807387a1a471))).map Grid.toRows)
private def box27686_3_gram518_run0 : Option (Grid 12) := box27686_3_gram518_run0Rows.map Grid.ofRows
private theorem box27686_3_gram518_run0_eq : (box27686_3_gram517_left.bind (run row27686Orientation.signs 16 0xa8718741849098407184817484a1a48140818490983084a78173807387a1a471)) = box27686_3_gram518_run0 := by decide +kernel

private theorem box27686_3_gram518_run : box27686_3_gram517_left.bind (run row27686Orientation.signs 16 0xa8718741849098407184817484a1a48140818490983084a78173807387a1a471) = box27686_3_gram518_run0 :=
  box27686_3_gram518_run0_eq

def box27686_3_gram518 : Tree 12 := .close 16 0xa8718741849098407184817484a1a48140818490983084a78173807387a1a471
private theorem box27686_3_gram518_checked : box27686_3_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram518_run (by decide +kernel)

private def box27686_3_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram517_right.bind (run row27686Orientation.signs 17 0x917497839180984084a084a5a08185715471a051849098308073507387a175a1a471))).map Grid.toRows)
private def box27686_3_gram519_run0 : Option (Grid 12) := box27686_3_gram519_run0Rows.map Grid.ofRows
private theorem box27686_3_gram519_run0_eq : (box27686_3_gram517_right.bind (run row27686Orientation.signs 17 0x917497839180984084a084a5a08185715471a051849098308073507387a175a1a471)) = box27686_3_gram519_run0 := by decide +kernel

private theorem box27686_3_gram519_run : box27686_3_gram517_right.bind (run row27686Orientation.signs 17 0x917497839180984084a084a5a08185715471a051849098308073507387a175a1a471) = box27686_3_gram519_run0 :=
  box27686_3_gram519_run0_eq

private def box27686_3_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram519_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram519_left : Option (Grid 12) := box27686_3_gram519_leftRows.map Grid.ofRows
private theorem box27686_3_gram519_left_eq : splitChild? row27686Orientation.signs box27686_3_gram519_run0 0 0 3 7 (95474591658269) false = box27686_3_gram519_left := by decide +kernel

private def box27686_3_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram519_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram519_right : Option (Grid 12) := box27686_3_gram519_rightRows.map Grid.ofRows
private theorem box27686_3_gram519_right_eq : splitChild? row27686Orientation.signs box27686_3_gram519_run0 0 0 3 7 (95474591658269) true = box27686_3_gram519_right := by decide +kernel

private def box27686_3_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram519_left.bind (run row27686Orientation.signs 20 0x9871973171949174978391839173817387a198719731873191748193978391739871973191749783))).map Grid.toRows)
private def box27686_3_gram520_run0 : Option (Grid 12) := box27686_3_gram520_run0Rows.map Grid.ofRows
private theorem box27686_3_gram520_run0_eq : (box27686_3_gram519_left.bind (run row27686Orientation.signs 20 0x9871973171949174978391839173817387a198719731873191748193978391739871973191749783)) = box27686_3_gram520_run0 := by decide +kernel

private theorem box27686_3_gram520_run : box27686_3_gram519_left.bind (run row27686Orientation.signs 20 0x9871973171949174978391839173817387a198719731873191748193978391739871973191749783) = box27686_3_gram520_run0 :=
  box27686_3_gram520_run0_eq

def box27686_3_gram520 : Tree 12 := .close 20 0x9871973171949174978391839173817387a198719731873191748193978391739871973191749783
private theorem box27686_3_gram520_checked : box27686_3_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram520_run (by decide +kernel)

private def box27686_3_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram519_right.bind (run row27686Orientation.signs 24 0x8174817387a18490984081939173807387a140818471873184a09174819397839173a07380739871a371973187317031))).map Grid.toRows)
private def box27686_3_gram521_run0 : Option (Grid 12) := box27686_3_gram521_run0Rows.map Grid.ofRows
private theorem box27686_3_gram521_run0_eq : (box27686_3_gram519_right.bind (run row27686Orientation.signs 24 0x8174817387a18490984081939173807387a140818471873184a09174819397839173a07380739871a371973187317031)) = box27686_3_gram521_run0 := by decide +kernel

private theorem box27686_3_gram521_run : box27686_3_gram519_right.bind (run row27686Orientation.signs 24 0x8174817387a18490984081939173807387a140818471873184a09174819397839173a07380739871a371973187317031) = box27686_3_gram521_run0 :=
  box27686_3_gram521_run0_eq

def box27686_3_gram521 : Tree 12 := .close 24 0x8174817387a18490984081939173807387a140818471873184a09174819397839173a07380739871a371973187317031
private theorem box27686_3_gram521_checked : box27686_3_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram521_run (by decide +kernel)

def box27686_3_gram519 : Tree 12 := .split 17 0x917497839180984084a084a5a08185715471a051849098308073507387a175a1a471 3 7 (95474591658269) box27686_3_gram520 box27686_3_gram521
private theorem box27686_3_gram519_checked : box27686_3_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram519_run box27686_3_gram519_left_eq box27686_3_gram519_right_eq box27686_3_gram520_checked box27686_3_gram521_checked

def box27686_3_gram517 : Tree 12 := .split 2 0x84717031 1 10 (86208089128671) box27686_3_gram518 box27686_3_gram519
theorem box27686_3_gram517_checked : box27686_3_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram516_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram517_run box27686_3_gram517_left_eq box27686_3_gram517_right_eq box27686_3_gram518_checked box27686_3_gram519_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
