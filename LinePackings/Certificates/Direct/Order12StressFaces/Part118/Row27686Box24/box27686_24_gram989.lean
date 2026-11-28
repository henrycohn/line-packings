module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram988_left.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_24_gram989_run0 : Option (Grid 12) := box27686_24_gram989_run0Rows.map Grid.ofRows
private theorem box27686_24_gram989_run0_eq : (box27686_24_gram988_left.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_24_gram989_run0 := by decide +kernel

private theorem box27686_24_gram989_run : box27686_24_gram988_left.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_24_gram989_run0 :=
  box27686_24_gram989_run0_eq

private def box27686_24_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram989_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram989_left : Option (Grid 12) := box27686_24_gram989_leftRows.map Grid.ofRows
private theorem box27686_24_gram989_left_eq : splitChild? row27686Orientation.signs box27686_24_gram989_run0 0 0 1 10 (49315370295797) false = box27686_24_gram989_left := by decide +kernel

private def box27686_24_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram989_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram989_right : Option (Grid 12) := box27686_24_gram989_rightRows.map Grid.ofRows
private theorem box27686_24_gram989_right_eq : splitChild? row27686Orientation.signs box27686_24_gram989_run0 0 0 1 10 (49315370295797) true = box27686_24_gram989_right := by decide +kernel

private def box27686_24_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram989_left.bind (run row27686Orientation.signs 18 0x87a1879197317194917481939783917387a18190981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_24_gram990_run0 : Option (Grid 12) := box27686_24_gram990_run0Rows.map Grid.ofRows
private theorem box27686_24_gram990_run0_eq : (box27686_24_gram989_left.bind (run row27686Orientation.signs 18 0x87a1879197317194917481939783917387a18190981091749783984084a7807387a1a471)) = box27686_24_gram990_run0 := by decide +kernel

private theorem box27686_24_gram990_run : box27686_24_gram989_left.bind (run row27686Orientation.signs 18 0x87a1879197317194917481939783917387a18190981091749783984084a7807387a1a471) = box27686_24_gram990_run0 :=
  box27686_24_gram990_run0_eq

def box27686_24_gram990 : Tree 12 := .close 18 0x87a1879197317194917481939783917387a18190981091749783984084a7807387a1a471
private theorem box27686_24_gram990_checked : box27686_24_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram990_run (by decide +kernel)

private def box27686_24_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram989_right.bind (run row27686Orientation.signs 32 0x87a187418490984071848174807387a1809140818471903170318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_24_gram991_run0 : Option (Grid 12) := box27686_24_gram991_run0Rows.map Grid.ofRows
private theorem box27686_24_gram991_run0_eq : (box27686_24_gram989_right.bind (run row27686Orientation.signs 32 0x87a187418490984071848174807387a1809140818471903170318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471)) = box27686_24_gram991_run0 := by decide +kernel

private def box27686_24_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram991_run0.bind (run row27686Orientation.signs 14 0x87a187418490984071848174807387a1809140818471903170318490))).map Grid.toRows)
private def box27686_24_gram991_run32 : Option (Grid 12) := box27686_24_gram991_run32Rows.map Grid.ofRows
private theorem box27686_24_gram991_run32_eq : (box27686_24_gram991_run0.bind (run row27686Orientation.signs 14 0x87a187418490984071848174807387a1809140818471903170318490)) = box27686_24_gram991_run32 := by decide +kernel

private theorem box27686_24_gram991_run : box27686_24_gram989_right.bind (run row27686Orientation.signs 46 0x87a187418490984071848174807387a1809140818471903170318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471) = box27686_24_gram991_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x87a187418490984071848174807387a1809140818471903170318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471 box27686_24_gram991_run0_eq (box27686_24_gram991_run32_eq)

def box27686_24_gram991 : Tree 12 := .close 46 0x87a187418490984071848174807387a1809140818471903170318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471
private theorem box27686_24_gram991_checked : box27686_24_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram991_run (by decide +kernel)

def box27686_24_gram989 : Tree 12 := .split 3 0x847143717031 1 10 (49315370295797) box27686_24_gram990 box27686_24_gram991
theorem box27686_24_gram989_checked : box27686_24_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram989_run box27686_24_gram989_left_eq box27686_24_gram989_right_eq box27686_24_gram990_checked box27686_24_gram991_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
