module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1050_left.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_25_gram1051_run0 : Option (Grid 12) := box27686_25_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1051_run0_eq : (box27686_25_gram1050_left.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_25_gram1051_run0 := by decide +kernel

private theorem box27686_25_gram1051_run : box27686_25_gram1050_left.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_25_gram1051_run0 :=
  box27686_25_gram1051_run0_eq

private def box27686_25_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1051_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram1051_left : Option (Grid 12) := box27686_25_gram1051_leftRows.map Grid.ofRows
private theorem box27686_25_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1051_run0 0 0 1 10 (49816930048273) false = box27686_25_gram1051_left := by decide +kernel

private def box27686_25_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1051_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram1051_right : Option (Grid 12) := box27686_25_gram1051_rightRows.map Grid.ofRows
private theorem box27686_25_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1051_run0 0 0 1 10 (49816930048273) true = box27686_25_gram1051_right := by decide +kernel

private def box27686_25_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1051_left.bind (run row27686Orientation.signs 21 0x817487a1849081939173807387a1809140819031849081909180981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_25_gram1052_run0 : Option (Grid 12) := box27686_25_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1052_run0_eq : (box27686_25_gram1051_left.bind (run row27686Orientation.signs 21 0x817487a1849081939173807387a1809140819031849081909180981091749783984084a7807387a1a471)) = box27686_25_gram1052_run0 := by decide +kernel

private theorem box27686_25_gram1052_run : box27686_25_gram1051_left.bind (run row27686Orientation.signs 21 0x817487a1849081939173807387a1809140819031849081909180981091749783984084a7807387a1a471) = box27686_25_gram1052_run0 :=
  box27686_25_gram1052_run0_eq

def box27686_25_gram1052 : Tree 12 := .close 21 0x817487a1849081939173807387a1809140819031849081909180981091749783984084a7807387a1a471
private theorem box27686_25_gram1052_checked : box27686_25_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1051_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1052_run (by decide +kernel)

private def box27686_25_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1051_right.bind (run row27686Orientation.signs 32 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_25_gram1053_run0 : Option (Grid 12) := box27686_25_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1053_run0_eq : (box27686_25_gram1051_right.bind (run row27686Orientation.signs 32 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471)) = box27686_25_gram1053_run0 := by decide +kernel

private def box27686_25_gram1053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1053_run0.bind (run row27686Orientation.signs 24 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490))).map Grid.toRows)
private def box27686_25_gram1053_run32 : Option (Grid 12) := box27686_25_gram1053_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1053_run32_eq : (box27686_25_gram1053_run0.bind (run row27686Orientation.signs 24 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490)) = box27686_25_gram1053_run32 := by decide +kernel

private theorem box27686_25_gram1053_run : box27686_25_gram1051_right.bind (run row27686Orientation.signs 56 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471) = box27686_25_gram1053_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471 box27686_25_gram1053_run0_eq (box27686_25_gram1053_run32_eq)

def box27686_25_gram1053 : Tree 12 := .close 56 0x71949784917387a197819871847197318490984071849174819397839173807387a18091408198718471973190318490981071949174819397839173807387a180919871973190314031917481939783917387a1439198109174819397839173981091749783984084a7807387a1a471
private theorem box27686_25_gram1053_checked : box27686_25_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1053_run (by decide +kernel)

def box27686_25_gram1051 : Tree 12 := .split 3 0x847143717031 1 10 (49816930048273) box27686_25_gram1052 box27686_25_gram1053
theorem box27686_25_gram1051_checked : box27686_25_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1050_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1051_run box27686_25_gram1051_left_eq box27686_25_gram1051_right_eq box27686_25_gram1052_checked box27686_25_gram1053_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
