module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram128_right.bind (run row27658Orientation.signs 19 0xb184b1939140b3849174974090538672763253414031435032509540b0838071507140717310))).map Grid.toRows)
private def box27658_6_gram160_run0 : Option (Grid 12) := box27658_6_gram160_run0Rows.map Grid.ofRows
private theorem box27658_6_gram160_run0_eq : (box27658_6_gram128_right.bind (run row27658Orientation.signs 19 0xb184b1939140b3849174974090538672763253414031435032509540b0838071507140717310)) = box27658_6_gram160_run0 := by decide +kernel

private theorem box27658_6_gram160_run : box27658_6_gram128_right.bind (run row27658Orientation.signs 19 0xb184b1939140b3849174974090538672763253414031435032509540b0838071507140717310) = box27658_6_gram160_run0 :=
  box27658_6_gram160_run0_eq

private def box27658_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram160_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27658_6_gram160_left : Option (Grid 12) := box27658_6_gram160_leftRows.map Grid.ofRows
private theorem box27658_6_gram160_left_eq : splitChild? row27658Orientation.signs box27658_6_gram160_run0 0 0 1 7 (-78285928836312) false = box27658_6_gram160_left := by decide +kernel

private def box27658_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram160_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27658_6_gram160_right : Option (Grid 12) := box27658_6_gram160_rightRows.map Grid.ofRows
private theorem box27658_6_gram160_right_eq : splitChild? row27658Orientation.signs box27658_6_gram160_run0 0 0 1 7 (-78285928836312) true = box27658_6_gram160_right := by decide +kernel

private def box27658_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram160_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_6_gram161_run0 : Option (Grid 12) := box27658_6_gram161_run0Rows.map Grid.ofRows
private theorem box27658_6_gram161_run0_eq : (box27658_6_gram160_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_6_gram161_run0 := by decide +kernel

private theorem box27658_6_gram161_run : box27658_6_gram160_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_6_gram161_run0 :=
  box27658_6_gram161_run0_eq

def box27658_6_gram161 : Tree 12 := .close 1 0x7210
private theorem box27658_6_gram161_checked : box27658_6_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram160_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram161_run (by decide +kernel)

private def box27658_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram160_right.bind (run row27658Orientation.signs 32 0x86b1b6818671b176b6a56175617376326532325065ba86b9b796b6a5b69552736532b59032509740954065bab695b084657352739053763253414031b590325098409540b0845471437150714071))).map Grid.toRows)
private def box27658_6_gram162_run0 : Option (Grid 12) := box27658_6_gram162_run0Rows.map Grid.ofRows
private theorem box27658_6_gram162_run0_eq : (box27658_6_gram160_right.bind (run row27658Orientation.signs 32 0x86b1b6818671b176b6a56175617376326532325065ba86b9b796b6a5b69552736532b59032509740954065bab695b084657352739053763253414031b590325098409540b0845471437150714071)) = box27658_6_gram162_run0 := by decide +kernel

private def box27658_6_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram162_run0.bind (run row27658Orientation.signs 7 0x86b1b6818671b176b6a561756173))).map Grid.toRows)
private def box27658_6_gram162_run32 : Option (Grid 12) := box27658_6_gram162_run32Rows.map Grid.ofRows
private theorem box27658_6_gram162_run32_eq : (box27658_6_gram162_run0.bind (run row27658Orientation.signs 7 0x86b1b6818671b176b6a561756173)) = box27658_6_gram162_run32 := by decide +kernel

private theorem box27658_6_gram162_run : box27658_6_gram160_right.bind (run row27658Orientation.signs 39 0x86b1b6818671b176b6a56175617376326532325065ba86b9b796b6a5b69552736532b59032509740954065bab695b084657352739053763253414031b590325098409540b0845471437150714071) = box27658_6_gram162_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x86b1b6818671b176b6a56175617376326532325065ba86b9b796b6a5b69552736532b59032509740954065bab695b084657352739053763253414031b590325098409540b0845471437150714071 box27658_6_gram162_run0_eq (box27658_6_gram162_run32_eq)

def box27658_6_gram162 : Tree 12 := .close 39 0x86b1b6818671b176b6a56175617376326532325065ba86b9b796b6a5b69552736532b59032509740954065bab695b084657352739053763253414031b590325098409540b0845471437150714071
private theorem box27658_6_gram162_checked : box27658_6_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram160_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram162_run (by decide +kernel)

def box27658_6_gram160 : Tree 12 := .split 19 0xb184b1939140b3849174974090538672763253414031435032509540b0838071507140717310 1 7 (-78285928836312) box27658_6_gram161 box27658_6_gram162
theorem box27658_6_gram160_checked : box27658_6_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram128_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram160_run box27658_6_gram160_left_eq box27658_6_gram160_right_eq box27658_6_gram161_checked box27658_6_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
