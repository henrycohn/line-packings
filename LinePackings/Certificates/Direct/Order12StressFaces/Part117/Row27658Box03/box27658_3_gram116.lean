module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram94_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27658_3_gram116_run0 : Option (Grid 12) := box27658_3_gram116_run0Rows.map Grid.ofRows
private theorem box27658_3_gram116_run0_eq : (box27658_3_gram94_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_3_gram116_run0 := by decide +kernel

private theorem box27658_3_gram116_run : box27658_3_gram94_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_3_gram116_run0 :=
  box27658_3_gram116_run0_eq

private def box27658_3_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram116_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27658_3_gram116_left : Option (Grid 12) := box27658_3_gram116_leftRows.map Grid.ofRows
private theorem box27658_3_gram116_left_eq : splitChild? row27658Orientation.signs box27658_3_gram116_run0 0 0 0 7 (158156286363844) false = box27658_3_gram116_left := by decide +kernel

private def box27658_3_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram116_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27658_3_gram116_right : Option (Grid 12) := box27658_3_gram116_rightRows.map Grid.ofRows
private theorem box27658_3_gram116_right_eq : splitChild? row27658Orientation.signs box27658_3_gram116_run0 0 0 0 7 (158156286363844) true = box27658_3_gram116_right := by decide +kernel

private theorem box27658_3_gram117_run : box27658_3_gram116_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram116_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram116_left

private def box27658_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram116_left 0 0 1 7 (-49400784615288) false).map Grid.toRows)
private def box27658_3_gram117_left : Option (Grid 12) := box27658_3_gram117_leftRows.map Grid.ofRows
private theorem box27658_3_gram117_left_eq : splitChild? row27658Orientation.signs box27658_3_gram116_left 0 0 1 7 (-49400784615288) false = box27658_3_gram117_left := by decide +kernel

private def box27658_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram116_left 0 0 1 7 (-49400784615288) true).map Grid.toRows)
private def box27658_3_gram117_right : Option (Grid 12) := box27658_3_gram117_rightRows.map Grid.ofRows
private theorem box27658_3_gram117_right_eq : splitChild? row27658Orientation.signs box27658_3_gram116_left 0 0 1 7 (-49400784615288) true = box27658_3_gram117_right := by decide +kernel

private theorem box27658_3_gram118_run : box27658_3_gram117_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram117_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram117_left

private def box27658_3_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram117_left 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box27658_3_gram118_left : Option (Grid 12) := box27658_3_gram118_leftRows.map Grid.ofRows
private theorem box27658_3_gram118_left_eq : splitChild? row27658Orientation.signs box27658_3_gram117_left 0 0 0 7 (134601616162643) false = box27658_3_gram118_left := by decide +kernel

private def box27658_3_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram117_left 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box27658_3_gram118_right : Option (Grid 12) := box27658_3_gram118_rightRows.map Grid.ofRows
private theorem box27658_3_gram118_right_eq : splitChild? row27658Orientation.signs box27658_3_gram117_left 0 0 0 7 (134601616162643) true = box27658_3_gram118_right := by decide +kernel

private theorem box27658_3_gram119_run : box27658_3_gram118_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram118_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram118_left

private def box27658_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram118_left 0 0 1 7 (-63297964655206) false).map Grid.toRows)
private def box27658_3_gram119_left : Option (Grid 12) := box27658_3_gram119_leftRows.map Grid.ofRows
private theorem box27658_3_gram119_left_eq : splitChild? row27658Orientation.signs box27658_3_gram118_left 0 0 1 7 (-63297964655206) false = box27658_3_gram119_left := by decide +kernel

private def box27658_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram118_left 0 0 1 7 (-63297964655206) true).map Grid.toRows)
private def box27658_3_gram119_right : Option (Grid 12) := box27658_3_gram119_rightRows.map Grid.ofRows
private theorem box27658_3_gram119_right_eq : splitChild? row27658Orientation.signs box27658_3_gram118_left 0 0 1 7 (-63297964655206) true = box27658_3_gram119_right := by decide +kernel

private def box27658_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram119_left.bind (run row27658Orientation.signs 2 0xb3848071))).map Grid.toRows)
private def box27658_3_gram120_run0 : Option (Grid 12) := box27658_3_gram120_run0Rows.map Grid.ofRows
private theorem box27658_3_gram120_run0_eq : (box27658_3_gram119_left.bind (run row27658Orientation.signs 2 0xb3848071)) = box27658_3_gram120_run0 := by decide +kernel

private theorem box27658_3_gram120_run : box27658_3_gram119_left.bind (run row27658Orientation.signs 2 0xb3848071) = box27658_3_gram120_run0 :=
  box27658_3_gram120_run0_eq

private def box27658_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram120_run0 0 0 0 7 (122824281062043) false).map Grid.toRows)
private def box27658_3_gram120_left : Option (Grid 12) := box27658_3_gram120_leftRows.map Grid.ofRows
private theorem box27658_3_gram120_left_eq : splitChild? row27658Orientation.signs box27658_3_gram120_run0 0 0 0 7 (122824281062043) false = box27658_3_gram120_left := by decide +kernel

private def box27658_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram120_run0 0 0 0 7 (122824281062043) true).map Grid.toRows)
private def box27658_3_gram120_right : Option (Grid 12) := box27658_3_gram120_rightRows.map Grid.ofRows
private theorem box27658_3_gram120_right_eq : splitChild? row27658Orientation.signs box27658_3_gram120_run0 0 0 0 7 (122824281062043) true = box27658_3_gram120_right := by decide +kernel

private def box27658_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram120_left.bind (run row27658Orientation.signs 7 0x2130b08380737653973132707310))).map Grid.toRows)
private def box27658_3_gram121_run0 : Option (Grid 12) := box27658_3_gram121_run0Rows.map Grid.ofRows
private theorem box27658_3_gram121_run0_eq : (box27658_3_gram120_left.bind (run row27658Orientation.signs 7 0x2130b08380737653973132707310)) = box27658_3_gram121_run0 := by decide +kernel

private theorem box27658_3_gram121_run : box27658_3_gram120_left.bind (run row27658Orientation.signs 7 0x2130b08380737653973132707310) = box27658_3_gram121_run0 :=
  box27658_3_gram121_run0_eq

private def box27658_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram121_run0 0 0 1 7 (-70246554675165) false).map Grid.toRows)
private def box27658_3_gram121_left : Option (Grid 12) := box27658_3_gram121_leftRows.map Grid.ofRows
private theorem box27658_3_gram121_left_eq : splitChild? row27658Orientation.signs box27658_3_gram121_run0 0 0 1 7 (-70246554675165) false = box27658_3_gram121_left := by decide +kernel

private def box27658_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram121_run0 0 0 1 7 (-70246554675165) true).map Grid.toRows)
private def box27658_3_gram121_right : Option (Grid 12) := box27658_3_gram121_rightRows.map Grid.ofRows
private theorem box27658_3_gram121_right_eq : splitChild? row27658Orientation.signs box27658_3_gram121_run0 0 0 1 7 (-70246554675165) true = box27658_3_gram121_right := by decide +kernel

private def box27658_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram121_left.bind (run row27658Orientation.signs 24 0xb2818271b29092702170b38421744270b1709740b540b084507440714031435080734253847154714371807150717310))).map Grid.toRows)
private def box27658_3_gram122_run0 : Option (Grid 12) := box27658_3_gram122_run0Rows.map Grid.ofRows
private theorem box27658_3_gram122_run0_eq : (box27658_3_gram121_left.bind (run row27658Orientation.signs 24 0xb2818271b29092702170b38421744270b1709740b540b084507440714031435080734253847154714371807150717310)) = box27658_3_gram122_run0 := by decide +kernel

private theorem box27658_3_gram122_run : box27658_3_gram121_left.bind (run row27658Orientation.signs 24 0xb2818271b29092702170b38421744270b1709740b540b084507440714031435080734253847154714371807150717310) = box27658_3_gram122_run0 :=
  box27658_3_gram122_run0_eq

private def box27658_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram122_run0 0 0 0 7 (116935613511743) false).map Grid.toRows)
private def box27658_3_gram122_left : Option (Grid 12) := box27658_3_gram122_leftRows.map Grid.ofRows
private theorem box27658_3_gram122_left_eq : splitChild? row27658Orientation.signs box27658_3_gram122_run0 0 0 0 7 (116935613511743) false = box27658_3_gram122_left := by decide +kernel

private def box27658_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram122_run0 0 0 0 7 (116935613511743) true).map Grid.toRows)
private def box27658_3_gram122_right : Option (Grid 12) := box27658_3_gram122_rightRows.map Grid.ofRows
private theorem box27658_3_gram122_right_eq : splitChild? row27658Orientation.signs box27658_3_gram122_run0 0 0 0 7 (116935613511743) true = box27658_3_gram122_right := by decide +kernel

private def box27658_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram122_left.bind (run row27658Orientation.signs 32 0xb296b6a5b2849253653284718271b6215321b170b540954065bab296b284b084b6738073763281326132827152714271407192319270427032702170b7407310))).map Grid.toRows)
private def box27658_3_gram123_run0 : Option (Grid 12) := box27658_3_gram123_run0Rows.map Grid.ofRows
private theorem box27658_3_gram123_run0_eq : (box27658_3_gram122_left.bind (run row27658Orientation.signs 32 0xb296b6a5b2849253653284718271b6215321b170b540954065bab296b284b084b6738073763281326132827152714271407192319270427032702170b7407310)) = box27658_3_gram123_run0 := by decide +kernel

private theorem box27658_3_gram123_run : box27658_3_gram122_left.bind (run row27658Orientation.signs 32 0xb296b6a5b2849253653284718271b6215321b170b540954065bab296b284b084b6738073763281326132827152714271407192319270427032702170b7407310) = box27658_3_gram123_run0 :=
  box27658_3_gram123_run0_eq

def box27658_3_gram123 : Tree 12 := .close 32 0xb296b6a5b2849253653284718271b6215321b170b540954065bab296b284b084b6738073763281326132827152714271407192319270427032702170b7407310
private theorem box27658_3_gram123_checked : box27658_3_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram122_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram123_run (by decide +kernel)

private def box27658_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram122_right.bind (run row27658Orientation.signs 31 0x21b8b296b176b6a5b184b67392536152653284715341b170b740b540954065bab0845074b6738073763281324371527180715071407132702170b7407310))).map Grid.toRows)
private def box27658_3_gram124_run0 : Option (Grid 12) := box27658_3_gram124_run0Rows.map Grid.ofRows
private theorem box27658_3_gram124_run0_eq : (box27658_3_gram122_right.bind (run row27658Orientation.signs 31 0x21b8b296b176b6a5b184b67392536152653284715341b170b740b540954065bab0845074b6738073763281324371527180715071407132702170b7407310)) = box27658_3_gram124_run0 := by decide +kernel

private theorem box27658_3_gram124_run : box27658_3_gram122_right.bind (run row27658Orientation.signs 31 0x21b8b296b176b6a5b184b67392536152653284715341b170b740b540954065bab0845074b6738073763281324371527180715071407132702170b7407310) = box27658_3_gram124_run0 :=
  box27658_3_gram124_run0_eq

def box27658_3_gram124 : Tree 12 := .close 31 0x21b8b296b176b6a5b184b67392536152653284715341b170b740b540954065bab0845074b6738073763281324371527180715071407132702170b7407310
private theorem box27658_3_gram124_checked : box27658_3_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram122_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram124_run (by decide +kernel)

def box27658_3_gram122 : Tree 12 := .split 24 0xb2818271b29092702170b38421744270b1709740b540b084507440714031435080734253847154714371807150717310 0 7 (116935613511743) box27658_3_gram123 box27658_3_gram124
private theorem box27658_3_gram122_checked : box27658_3_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram121_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram122_run box27658_3_gram122_left_eq box27658_3_gram122_right_eq box27658_3_gram123_checked box27658_3_gram124_checked

private def box27658_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram121_right.bind (run row27658Orientation.signs 32 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284b1849174b673925390536132b2818571b2909270b170b7409740b5409540b0848073615276326532813254718271527142715071407142515321327021707310))).map Grid.toRows)
private def box27658_3_gram125_run0 : Option (Grid 12) := box27658_3_gram125_run0Rows.map Grid.ofRows
private theorem box27658_3_gram125_run0_eq : (box27658_3_gram121_right.bind (run row27658Orientation.signs 32 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284b1849174b673925390536132b2818571b2909270b170b7409740b5409540b0848073615276326532813254718271527142715071407142515321327021707310)) = box27658_3_gram125_run0 := by decide +kernel

private def box27658_3_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram125_run0.bind (run row27658Orientation.signs 16 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284))).map Grid.toRows)
private def box27658_3_gram125_run32 : Option (Grid 12) := box27658_3_gram125_run32Rows.map Grid.ofRows
private theorem box27658_3_gram125_run32_eq : (box27658_3_gram125_run0.bind (run row27658Orientation.signs 16 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284)) = box27658_3_gram125_run32 := by decide +kernel

private theorem box27658_3_gram125_run : box27658_3_gram121_right.bind (run row27658Orientation.signs 48 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284b1849174b673925390536132b2818571b2909270b170b7409740b5409540b0848073615276326532813254718271527142715071407142515321327021707310) = box27658_3_gram125_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284b1849174b673925390536132b2818571b2909270b170b7409740b5409540b0848073615276326532813254718271527142715071407142515321327021707310 box27658_3_gram125_run0_eq (box27658_3_gram125_run32_eq)

def box27658_3_gram125 : Tree 12 := .close 48 0x816261528132827165ba86b9b587b5a6b796b6219840974065ba6197b296b284b1849174b673925390536132b2818571b2909270b170b7409740b5409540b0848073615276326532813254718271527142715071407142515321327021707310
private theorem box27658_3_gram125_checked : box27658_3_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram125_run (by decide +kernel)

def box27658_3_gram121 : Tree 12 := .split 7 0x2130b08380737653973132707310 1 7 (-70246554675165) box27658_3_gram122 box27658_3_gram125
private theorem box27658_3_gram121_checked : box27658_3_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram120_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram121_run box27658_3_gram121_left_eq box27658_3_gram121_right_eq box27658_3_gram122_checked box27658_3_gram125_checked

private def box27658_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram120_right.bind (run row27658Orientation.signs 4 0xb384435080715071))).map Grid.toRows)
private def box27658_3_gram126_run0 : Option (Grid 12) := box27658_3_gram126_run0Rows.map Grid.ofRows
private theorem box27658_3_gram126_run0_eq : (box27658_3_gram120_right.bind (run row27658Orientation.signs 4 0xb384435080715071)) = box27658_3_gram126_run0 := by decide +kernel

private theorem box27658_3_gram126_run : box27658_3_gram120_right.bind (run row27658Orientation.signs 4 0xb384435080715071) = box27658_3_gram126_run0 :=
  box27658_3_gram126_run0_eq

private def box27658_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram126_run0 0 0 1 7 (-70246554675165) false).map Grid.toRows)
private def box27658_3_gram126_left : Option (Grid 12) := box27658_3_gram126_leftRows.map Grid.ofRows
private theorem box27658_3_gram126_left_eq : splitChild? row27658Orientation.signs box27658_3_gram126_run0 0 0 1 7 (-70246554675165) false = box27658_3_gram126_left := by decide +kernel

private def box27658_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram126_run0 0 0 1 7 (-70246554675165) true).map Grid.toRows)
private def box27658_3_gram126_right : Option (Grid 12) := box27658_3_gram126_rightRows.map Grid.ofRows
private theorem box27658_3_gram126_right_eq : splitChild? row27658Orientation.signs box27658_3_gram126_run0 0 0 1 7 (-70246554675165) true = box27658_3_gram126_right := by decide +kernel

private def box27658_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram126_left.bind (run row27658Orientation.signs 20 0xb184b19395409140917497409053954053414031b384b08386727632847154714371507132707310))).map Grid.toRows)
private def box27658_3_gram127_run0 : Option (Grid 12) := box27658_3_gram127_run0Rows.map Grid.ofRows
private theorem box27658_3_gram127_run0_eq : (box27658_3_gram126_left.bind (run row27658Orientation.signs 20 0xb184b19395409140917497409053954053414031b384b08386727632847154714371507132707310)) = box27658_3_gram127_run0 := by decide +kernel

private theorem box27658_3_gram127_run : box27658_3_gram126_left.bind (run row27658Orientation.signs 20 0xb184b19395409140917497409053954053414031b384b08386727632847154714371507132707310) = box27658_3_gram127_run0 :=
  box27658_3_gram127_run0_eq

private def box27658_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram127_run0 0 0 0 7 (128712948612343) false).map Grid.toRows)
private def box27658_3_gram127_left : Option (Grid 12) := box27658_3_gram127_leftRows.map Grid.ofRows
private theorem box27658_3_gram127_left_eq : splitChild? row27658Orientation.signs box27658_3_gram127_run0 0 0 0 7 (128712948612343) false = box27658_3_gram127_left := by decide +kernel

private def box27658_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram127_run0 0 0 0 7 (128712948612343) true).map Grid.toRows)
private def box27658_3_gram127_right : Option (Grid 12) := box27658_3_gram127_rightRows.map Grid.ofRows
private theorem box27658_3_gram127_right_eq : splitChild? row27658Orientation.signs box27658_3_gram127_run0 0 0 0 7 (128712948612343) true = box27658_3_gram127_right := by decide +kernel

private def box27658_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram127_left.bind (run row27658Orientation.signs 5 0x53414031617343717310))).map Grid.toRows)
private def box27658_3_gram128_run0 : Option (Grid 12) := box27658_3_gram128_run0Rows.map Grid.ofRows
private theorem box27658_3_gram128_run0_eq : (box27658_3_gram127_left.bind (run row27658Orientation.signs 5 0x53414031617343717310)) = box27658_3_gram128_run0 := by decide +kernel

private theorem box27658_3_gram128_run : box27658_3_gram127_left.bind (run row27658Orientation.signs 5 0x53414031617343717310) = box27658_3_gram128_run0 :=
  box27658_3_gram128_run0_eq

private def box27658_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram128_run0 0 0 1 7 (-73720849685145) false).map Grid.toRows)
private def box27658_3_gram128_left : Option (Grid 12) := box27658_3_gram128_leftRows.map Grid.ofRows
private theorem box27658_3_gram128_left_eq : splitChild? row27658Orientation.signs box27658_3_gram128_run0 0 0 1 7 (-73720849685145) false = box27658_3_gram128_left := by decide +kernel

private def box27658_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram128_run0 0 0 1 7 (-73720849685145) true).map Grid.toRows)
private def box27658_3_gram128_right : Option (Grid 12) := box27658_3_gram128_rightRows.map Grid.ofRows
private theorem box27658_3_gram128_right_eq : splitChild? row27658Orientation.signs box27658_3_gram128_run0 0 0 1 7 (-73720849685145) true = box27658_3_gram128_right := by decide +kernel

private def box27658_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram128_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a5867561756532b590954065ba86b9b6a5b084b593b6735273985390536532b7818671534140319840b7409540b384b184b0846173905376326132857184715471437180715071327021707310))).map Grid.toRows)
private def box27658_3_gram129_run0 : Option (Grid 12) := box27658_3_gram129_run0Rows.map Grid.ofRows
private theorem box27658_3_gram129_run0_eq : (box27658_3_gram128_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a5867561756532b590954065ba86b9b6a5b084b593b6735273985390536532b7818671534140319840b7409540b384b184b0846173905376326132857184715471437180715071327021707310)) = box27658_3_gram129_run0 := by decide +kernel

private def box27658_3_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram129_run0.bind (run row27658Orientation.signs 10 0x81b6b186b176b6a5867561756532b590954065ba))).map Grid.toRows)
private def box27658_3_gram129_run32 : Option (Grid 12) := box27658_3_gram129_run32Rows.map Grid.ofRows
private theorem box27658_3_gram129_run32_eq : (box27658_3_gram129_run0.bind (run row27658Orientation.signs 10 0x81b6b186b176b6a5867561756532b590954065ba)) = box27658_3_gram129_run32 := by decide +kernel

private theorem box27658_3_gram129_run : box27658_3_gram128_left.bind (run row27658Orientation.signs 42 0x81b6b186b176b6a5867561756532b590954065ba86b9b6a5b084b593b6735273985390536532b7818671534140319840b7409540b384b184b0846173905376326132857184715471437180715071327021707310) = box27658_3_gram129_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x81b6b186b176b6a5867561756532b590954065ba86b9b6a5b084b593b6735273985390536532b7818671534140319840b7409540b384b184b0846173905376326132857184715471437180715071327021707310 box27658_3_gram129_run0_eq (box27658_3_gram129_run32_eq)

def box27658_3_gram129 : Tree 12 := .close 42 0x81b6b186b176b6a5867561756532b590954065ba86b9b6a5b084b593b6735273985390536532b7818671534140319840b7409540b384b184b0846173905376326132857184715471437180715071327021707310
private theorem box27658_3_gram129_checked : box27658_3_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram128_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram129_run (by decide +kernel)

private def box27658_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram128_right.bind (run row27658Orientation.signs 25 0x21b8b296b176b6a59253653281326132b6718271527153412170b740b540b084617321738073763254714371407132707310))).map Grid.toRows)
private def box27658_3_gram130_run0 : Option (Grid 12) := box27658_3_gram130_run0Rows.map Grid.ofRows
private theorem box27658_3_gram130_run0_eq : (box27658_3_gram128_right.bind (run row27658Orientation.signs 25 0x21b8b296b176b6a59253653281326132b6718271527153412170b740b540b084617321738073763254714371407132707310)) = box27658_3_gram130_run0 := by decide +kernel

private theorem box27658_3_gram130_run : box27658_3_gram128_right.bind (run row27658Orientation.signs 25 0x21b8b296b176b6a59253653281326132b6718271527153412170b740b540b084617321738073763254714371407132707310) = box27658_3_gram130_run0 :=
  box27658_3_gram130_run0_eq

def box27658_3_gram130 : Tree 12 := .close 25 0x21b8b296b176b6a59253653281326132b6718271527153412170b740b540b084617321738073763254714371407132707310
private theorem box27658_3_gram130_checked : box27658_3_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram128_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram130_run (by decide +kernel)

def box27658_3_gram128 : Tree 12 := .split 5 0x53414031617343717310 1 7 (-73720849685145) box27658_3_gram129 box27658_3_gram130
private theorem box27658_3_gram128_checked : box27658_3_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram127_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram128_run box27658_3_gram128_left_eq box27658_3_gram128_right_eq box27658_3_gram129_checked box27658_3_gram130_checked

private def box27658_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram127_right.bind (run row27658Orientation.signs 32 0x8176617586b4b68363528671647165ba86b961b9b376b6a5b6736532b781b5909840b7409540914065bab695b0845273905353414031b5909540b384b084617390537632653243718071507132707310))).map Grid.toRows)
private def box27658_3_gram131_run0 : Option (Grid 12) := box27658_3_gram131_run0Rows.map Grid.ofRows
private theorem box27658_3_gram131_run0_eq : (box27658_3_gram127_right.bind (run row27658Orientation.signs 32 0x8176617586b4b68363528671647165ba86b961b9b376b6a5b6736532b781b5909840b7409540914065bab695b0845273905353414031b5909540b384b084617390537632653243718071507132707310)) = box27658_3_gram131_run0 := by decide +kernel

private def box27658_3_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram131_run0.bind (run row27658Orientation.signs 8 0x8176617586b4b68363528671647165ba))).map Grid.toRows)
private def box27658_3_gram131_run32 : Option (Grid 12) := box27658_3_gram131_run32Rows.map Grid.ofRows
private theorem box27658_3_gram131_run32_eq : (box27658_3_gram131_run0.bind (run row27658Orientation.signs 8 0x8176617586b4b68363528671647165ba)) = box27658_3_gram131_run32 := by decide +kernel

private theorem box27658_3_gram131_run : box27658_3_gram127_right.bind (run row27658Orientation.signs 40 0x8176617586b4b68363528671647165ba86b961b9b376b6a5b6736532b781b5909840b7409540914065bab695b0845273905353414031b5909540b384b084617390537632653243718071507132707310) = box27658_3_gram131_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x8176617586b4b68363528671647165ba86b961b9b376b6a5b6736532b781b5909840b7409540914065bab695b0845273905353414031b5909540b384b084617390537632653243718071507132707310 box27658_3_gram131_run0_eq (box27658_3_gram131_run32_eq)

def box27658_3_gram131 : Tree 12 := .close 40 0x8176617586b4b68363528671647165ba86b961b9b376b6a5b6736532b781b5909840b7409540914065bab695b0845273905353414031b5909540b384b084617390537632653243718071507132707310
private theorem box27658_3_gram131_checked : box27658_3_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram127_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram131_run (by decide +kernel)

def box27658_3_gram127 : Tree 12 := .split 20 0xb184b19395409140917497409053954053414031b384b08386727632847154714371507132707310 0 7 (128712948612343) box27658_3_gram128 box27658_3_gram131
private theorem box27658_3_gram127_checked : box27658_3_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram127_run box27658_3_gram127_left_eq box27658_3_gram127_right_eq box27658_3_gram128_checked box27658_3_gram131_checked

private def box27658_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram126_right.bind (run row27658Orientation.signs 14 0x9540975390535341403143509540b083534140314350547143715071))).map Grid.toRows)
private def box27658_3_gram132_run0 : Option (Grid 12) := box27658_3_gram132_run0Rows.map Grid.ofRows
private theorem box27658_3_gram132_run0_eq : (box27658_3_gram126_right.bind (run row27658Orientation.signs 14 0x9540975390535341403143509540b083534140314350547143715071)) = box27658_3_gram132_run0 := by decide +kernel

private theorem box27658_3_gram132_run : box27658_3_gram126_right.bind (run row27658Orientation.signs 14 0x9540975390535341403143509540b083534140314350547143715071) = box27658_3_gram132_run0 :=
  box27658_3_gram132_run0_eq

private def box27658_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram132_run0 0 0 0 7 (128712948612343) false).map Grid.toRows)
private def box27658_3_gram132_left : Option (Grid 12) := box27658_3_gram132_leftRows.map Grid.ofRows
private theorem box27658_3_gram132_left_eq : splitChild? row27658Orientation.signs box27658_3_gram132_run0 0 0 0 7 (128712948612343) false = box27658_3_gram132_left := by decide +kernel

private def box27658_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram132_run0 0 0 0 7 (128712948612343) true).map Grid.toRows)
private def box27658_3_gram132_right : Option (Grid 12) := box27658_3_gram132_rightRows.map Grid.ofRows
private theorem box27658_3_gram132_right_eq : splitChild? row27658Orientation.signs box27658_3_gram132_run0 0 0 0 7 (128712948612343) true = box27658_3_gram132_right := by decide +kernel

private def box27658_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram132_left.bind (run row27658Orientation.signs 32 0x653265ba32b8b387b796b296b376b6a5b673925365328271527153412170b7409740b54095408130b384b08450746573217380737632437140714031437032707310))).map Grid.toRows)
private def box27658_3_gram133_run0 : Option (Grid 12) := box27658_3_gram133_run0Rows.map Grid.ofRows
private theorem box27658_3_gram133_run0_eq : (box27658_3_gram132_left.bind (run row27658Orientation.signs 32 0x653265ba32b8b387b796b296b376b6a5b673925365328271527153412170b7409740b54095408130b384b08450746573217380737632437140714031437032707310)) = box27658_3_gram133_run0 := by decide +kernel

private def box27658_3_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram133_run0.bind (run row27658Orientation.signs 1 0x6532))).map Grid.toRows)
private def box27658_3_gram133_run32 : Option (Grid 12) := box27658_3_gram133_run32Rows.map Grid.ofRows
private theorem box27658_3_gram133_run32_eq : (box27658_3_gram133_run0.bind (run row27658Orientation.signs 1 0x6532)) = box27658_3_gram133_run32 := by decide +kernel

private theorem box27658_3_gram133_run : box27658_3_gram132_left.bind (run row27658Orientation.signs 33 0x653265ba32b8b387b796b296b376b6a5b673925365328271527153412170b7409740b54095408130b384b08450746573217380737632437140714031437032707310) = box27658_3_gram133_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x653265ba32b8b387b796b296b376b6a5b673925365328271527153412170b7409740b54095408130b384b08450746573217380737632437140714031437032707310 box27658_3_gram133_run0_eq (box27658_3_gram133_run32_eq)

def box27658_3_gram133 : Tree 12 := .close 33 0x653265ba32b8b387b796b296b376b6a5b673925365328271527153412170b7409740b54095408130b384b08450746573217380737632437140714031437032707310
private theorem box27658_3_gram133_checked : box27658_3_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram132_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram133_run (by decide +kernel)

private def box27658_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram132_right.bind (run row27658Orientation.signs 22 0xb184b193b740b54095409140b084917490535341403197409540b38490538672763243718071507132707310))).map Grid.toRows)
private def box27658_3_gram134_run0 : Option (Grid 12) := box27658_3_gram134_run0Rows.map Grid.ofRows
private theorem box27658_3_gram134_run0_eq : (box27658_3_gram132_right.bind (run row27658Orientation.signs 22 0xb184b193b740b54095409140b084917490535341403197409540b38490538672763243718071507132707310)) = box27658_3_gram134_run0 := by decide +kernel

private theorem box27658_3_gram134_run : box27658_3_gram132_right.bind (run row27658Orientation.signs 22 0xb184b193b740b54095409140b084917490535341403197409540b38490538672763243718071507132707310) = box27658_3_gram134_run0 :=
  box27658_3_gram134_run0_eq

private def box27658_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram134_run0 0 0 1 7 (-66772259665186) false).map Grid.toRows)
private def box27658_3_gram134_left : Option (Grid 12) := box27658_3_gram134_leftRows.map Grid.ofRows
private theorem box27658_3_gram134_left_eq : splitChild? row27658Orientation.signs box27658_3_gram134_run0 0 0 1 7 (-66772259665186) false = box27658_3_gram134_left := by decide +kernel

private def box27658_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram134_run0 0 0 1 7 (-66772259665186) true).map Grid.toRows)
private def box27658_3_gram134_right : Option (Grid 12) := box27658_3_gram134_rightRows.map Grid.ofRows
private theorem box27658_3_gram134_right_eq : splitChild? row27658Orientation.signs box27658_3_gram134_run0 0 0 1 7 (-66772259665186) true = box27658_3_gram134_right := by decide +kernel

private def box27658_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram134_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593867165ba86b961b9b5a6b376b6a59174b59098409740954065bab084b67390536532b78153414031b5909540b384b184b0846173905376328471547143718071507132707310))).map Grid.toRows)
private def box27658_3_gram135_run0 : Option (Grid 12) := box27658_3_gram135_run0Rows.map Grid.ofRows
private theorem box27658_3_gram135_run0_eq : (box27658_3_gram134_left.bind (run row27658Orientation.signs 32 0x81b6b186b176b6a56175b593867165ba86b961b9b5a6b376b6a59174b59098409740954065bab084b67390536532b78153414031b5909540b384b184b0846173905376328471547143718071507132707310)) = box27658_3_gram135_run0 := by decide +kernel

private def box27658_3_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram135_run0.bind (run row27658Orientation.signs 9 0x81b6b186b176b6a56175b593867165ba86b9))).map Grid.toRows)
private def box27658_3_gram135_run32 : Option (Grid 12) := box27658_3_gram135_run32Rows.map Grid.ofRows
private theorem box27658_3_gram135_run32_eq : (box27658_3_gram135_run0.bind (run row27658Orientation.signs 9 0x81b6b186b176b6a56175b593867165ba86b9)) = box27658_3_gram135_run32 := by decide +kernel

private theorem box27658_3_gram135_run : box27658_3_gram134_left.bind (run row27658Orientation.signs 41 0x81b6b186b176b6a56175b593867165ba86b961b9b5a6b376b6a59174b59098409740954065bab084b67390536532b78153414031b5909540b384b184b0846173905376328471547143718071507132707310) = box27658_3_gram135_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x81b6b186b176b6a56175b593867165ba86b961b9b5a6b376b6a59174b59098409740954065bab084b67390536532b78153414031b5909540b384b184b0846173905376328471547143718071507132707310 box27658_3_gram135_run0_eq (box27658_3_gram135_run32_eq)

def box27658_3_gram135 : Tree 12 := .close 41 0x81b6b186b176b6a56175b593867165ba86b961b9b5a6b376b6a59174b59098409740954065bab084b67390536532b78153414031b5909540b384b184b0846173905376328471547143718071507132707310
private theorem box27658_3_gram135_checked : box27658_3_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram134_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram135_run (by decide +kernel)

private def box27658_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram134_right.bind (run row27658Orientation.signs 24 0xb2a5a265b28452636532b281527142714231b59082702170213065bab084b283b673827380737632b781537132707310))).map Grid.toRows)
private def box27658_3_gram136_run0 : Option (Grid 12) := box27658_3_gram136_run0Rows.map Grid.ofRows
private theorem box27658_3_gram136_run0_eq : (box27658_3_gram134_right.bind (run row27658Orientation.signs 24 0xb2a5a265b28452636532b281527142714231b59082702170213065bab084b283b673827380737632b781537132707310)) = box27658_3_gram136_run0 := by decide +kernel

private theorem box27658_3_gram136_run : box27658_3_gram134_right.bind (run row27658Orientation.signs 24 0xb2a5a265b28452636532b281527142714231b59082702170213065bab084b283b673827380737632b781537132707310) = box27658_3_gram136_run0 :=
  box27658_3_gram136_run0_eq

def box27658_3_gram136 : Tree 12 := .close 24 0xb2a5a265b28452636532b281527142714231b59082702170213065bab084b283b673827380737632b781537132707310
private theorem box27658_3_gram136_checked : box27658_3_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram134_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram136_run (by decide +kernel)

def box27658_3_gram134 : Tree 12 := .split 22 0xb184b193b740b54095409140b084917490535341403197409540b38490538672763243718071507132707310 1 7 (-66772259665186) box27658_3_gram135 box27658_3_gram136
private theorem box27658_3_gram134_checked : box27658_3_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram132_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram134_run box27658_3_gram134_left_eq box27658_3_gram134_right_eq box27658_3_gram135_checked box27658_3_gram136_checked

def box27658_3_gram132 : Tree 12 := .split 14 0x9540975390535341403143509540b083534140314350547143715071 0 7 (128712948612343) box27658_3_gram133 box27658_3_gram134
private theorem box27658_3_gram132_checked : box27658_3_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram126_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram132_run box27658_3_gram132_left_eq box27658_3_gram132_right_eq box27658_3_gram133_checked box27658_3_gram134_checked

def box27658_3_gram126 : Tree 12 := .split 4 0xb384435080715071 1 7 (-70246554675165) box27658_3_gram127 box27658_3_gram132
private theorem box27658_3_gram126_checked : box27658_3_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram120_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram126_run box27658_3_gram126_left_eq box27658_3_gram126_right_eq box27658_3_gram127_checked box27658_3_gram132_checked

def box27658_3_gram120 : Tree 12 := .split 2 0xb3848071 0 7 (122824281062043) box27658_3_gram121 box27658_3_gram126
private theorem box27658_3_gram120_checked : box27658_3_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram119_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram120_run box27658_3_gram120_left_eq box27658_3_gram120_right_eq box27658_3_gram121_checked box27658_3_gram126_checked

private def box27658_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram119_right.bind (run row27658Orientation.signs 11 0x54717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27658_3_gram137_run0 : Option (Grid 12) := box27658_3_gram137_run0Rows.map Grid.ofRows
private theorem box27658_3_gram137_run0_eq : (box27658_3_gram119_right.bind (run row27658Orientation.signs 11 0x54717154547171545471715454717154547171545471)) = box27658_3_gram137_run0 := by decide +kernel

private theorem box27658_3_gram137_run : box27658_3_gram119_right.bind (run row27658Orientation.signs 11 0x54717154547171545471715454717154547171545471) = box27658_3_gram137_run0 :=
  box27658_3_gram137_run0_eq

def box27658_3_gram137 : Tree 12 := .close 11 0x54717154547171545471715454717154547171545471
private theorem box27658_3_gram137_checked : box27658_3_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram137_run (by decide +kernel)

def box27658_3_gram119 : Tree 12 := .split 0 0x0 1 7 (-63297964655206) box27658_3_gram120 box27658_3_gram137
private theorem box27658_3_gram119_checked : box27658_3_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram118_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram119_run box27658_3_gram119_left_eq box27658_3_gram119_right_eq box27658_3_gram120_checked box27658_3_gram137_checked

private def box27658_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram118_right.bind (run row27658Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27658_3_gram138_run0 : Option (Grid 12) := box27658_3_gram138_run0Rows.map Grid.ofRows
private theorem box27658_3_gram138_run0_eq : (box27658_3_gram118_right.bind (run row27658Orientation.signs 3 0xb38443505071)) = box27658_3_gram138_run0 := by decide +kernel

private theorem box27658_3_gram138_run : box27658_3_gram118_right.bind (run row27658Orientation.signs 3 0xb38443505071) = box27658_3_gram138_run0 :=
  box27658_3_gram138_run0_eq

private def box27658_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram138_run0 0 0 1 7 (-63297964655206) false).map Grid.toRows)
private def box27658_3_gram138_left : Option (Grid 12) := box27658_3_gram138_leftRows.map Grid.ofRows
private theorem box27658_3_gram138_left_eq : splitChild? row27658Orientation.signs box27658_3_gram138_run0 0 0 1 7 (-63297964655206) false = box27658_3_gram138_left := by decide +kernel

private def box27658_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram138_run0 0 0 1 7 (-63297964655206) true).map Grid.toRows)
private def box27658_3_gram138_right : Option (Grid 12) := box27658_3_gram138_rightRows.map Grid.ofRows
private theorem box27658_3_gram138_right_eq : splitChild? row27658Orientation.signs box27658_3_gram138_run0 0 0 1 7 (-63297964655206) true = box27658_3_gram138_right := by decide +kernel

private def box27658_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram138_left.bind (run row27658Orientation.signs 24 0xb184b193917497409140b38490535341403143509540867276325341403182704350b083547143718071507132707310))).map Grid.toRows)
private def box27658_3_gram139_run0 : Option (Grid 12) := box27658_3_gram139_run0Rows.map Grid.ofRows
private theorem box27658_3_gram139_run0_eq : (box27658_3_gram138_left.bind (run row27658Orientation.signs 24 0xb184b193917497409140b38490535341403143509540867276325341403182704350b083547143718071507132707310)) = box27658_3_gram139_run0 := by decide +kernel

private theorem box27658_3_gram139_run : box27658_3_gram138_left.bind (run row27658Orientation.signs 24 0xb184b193917497409140b38490535341403143509540867276325341403182704350b083547143718071507132707310) = box27658_3_gram139_run0 :=
  box27658_3_gram139_run0_eq

private def box27658_3_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram139_run0 0 0 0 7 (146378951263243) false).map Grid.toRows)
private def box27658_3_gram139_left : Option (Grid 12) := box27658_3_gram139_leftRows.map Grid.ofRows
private theorem box27658_3_gram139_left_eq : splitChild? row27658Orientation.signs box27658_3_gram139_run0 0 0 0 7 (146378951263243) false = box27658_3_gram139_left := by decide +kernel

private def box27658_3_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram139_run0 0 0 0 7 (146378951263243) true).map Grid.toRows)
private def box27658_3_gram139_right : Option (Grid 12) := box27658_3_gram139_rightRows.map Grid.ofRows
private theorem box27658_3_gram139_right_eq : splitChild? row27658Orientation.signs box27658_3_gram139_run0 0 0 0 7 (146378951263243) true = box27658_3_gram139_right := by decide +kernel

private def box27658_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram139_left.bind (run row27658Orientation.signs 7 0xb7409540b0846173763232707310))).map Grid.toRows)
private def box27658_3_gram140_run0 : Option (Grid 12) := box27658_3_gram140_run0Rows.map Grid.ofRows
private theorem box27658_3_gram140_run0_eq : (box27658_3_gram139_left.bind (run row27658Orientation.signs 7 0xb7409540b0846173763232707310)) = box27658_3_gram140_run0 := by decide +kernel

private theorem box27658_3_gram140_run : box27658_3_gram139_left.bind (run row27658Orientation.signs 7 0xb7409540b0846173763232707310) = box27658_3_gram140_run0 :=
  box27658_3_gram140_run0_eq

private def box27658_3_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram140_run0 0 0 1 7 (-70246554675165) false).map Grid.toRows)
private def box27658_3_gram140_left : Option (Grid 12) := box27658_3_gram140_leftRows.map Grid.ofRows
private theorem box27658_3_gram140_left_eq : splitChild? row27658Orientation.signs box27658_3_gram140_run0 0 0 1 7 (-70246554675165) false = box27658_3_gram140_left := by decide +kernel

private def box27658_3_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram140_run0 0 0 1 7 (-70246554675165) true).map Grid.toRows)
private def box27658_3_gram140_right : Option (Grid 12) := box27658_3_gram140_rightRows.map Grid.ofRows
private theorem box27658_3_gram140_right_eq : splitChild? row27658Orientation.signs box27658_3_gram140_run0 0 0 1 7 (-70246554675165) true = box27658_3_gram140_right := by decide +kernel

private def box27658_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram140_left.bind (run row27658Orientation.signs 31 0xb5a6b6a5b684b673863276326532b781867164715341b590b49082703250b7409540b0848673527361739053763254715371437180715071407132707310))).map Grid.toRows)
private def box27658_3_gram141_run0 : Option (Grid 12) := box27658_3_gram141_run0Rows.map Grid.ofRows
private theorem box27658_3_gram141_run0_eq : (box27658_3_gram140_left.bind (run row27658Orientation.signs 31 0xb5a6b6a5b684b673863276326532b781867164715341b590b49082703250b7409540b0848673527361739053763254715371437180715071407132707310)) = box27658_3_gram141_run0 := by decide +kernel

private theorem box27658_3_gram141_run : box27658_3_gram140_left.bind (run row27658Orientation.signs 31 0xb5a6b6a5b684b673863276326532b781867164715341b590b49082703250b7409540b0848673527361739053763254715371437180715071407132707310) = box27658_3_gram141_run0 :=
  box27658_3_gram141_run0_eq

def box27658_3_gram141 : Tree 12 := .close 31 0xb5a6b6a5b684b673863276326532b781867164715341b590b49082703250b7409540b0848673527361739053763254715371437180715071407132707310
private theorem box27658_3_gram141_checked : box27658_3_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram140_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram141_run (by decide +kernel)

private def box27658_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram140_right.bind (run row27658Orientation.signs 32 0x965395625362635265bab5a6b593b6839253867186b961b9b376b6a591746532b5903250984097409540914065bab084b673905353414031b5909540b3849053b781547143715071))).map Grid.toRows)
private def box27658_3_gram142_run0 : Option (Grid 12) := box27658_3_gram142_run0Rows.map Grid.ofRows
private theorem box27658_3_gram142_run0_eq : (box27658_3_gram140_right.bind (run row27658Orientation.signs 32 0x965395625362635265bab5a6b593b6839253867186b961b9b376b6a591746532b5903250984097409540914065bab084b673905353414031b5909540b3849053b781547143715071)) = box27658_3_gram142_run0 := by decide +kernel

private def box27658_3_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram142_run0.bind (run row27658Orientation.signs 4 0x9653956253626352))).map Grid.toRows)
private def box27658_3_gram142_run32 : Option (Grid 12) := box27658_3_gram142_run32Rows.map Grid.ofRows
private theorem box27658_3_gram142_run32_eq : (box27658_3_gram142_run0.bind (run row27658Orientation.signs 4 0x9653956253626352)) = box27658_3_gram142_run32 := by decide +kernel

private theorem box27658_3_gram142_run : box27658_3_gram140_right.bind (run row27658Orientation.signs 36 0x965395625362635265bab5a6b593b6839253867186b961b9b376b6a591746532b5903250984097409540914065bab084b673905353414031b5909540b3849053b781547143715071) = box27658_3_gram142_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x965395625362635265bab5a6b593b6839253867186b961b9b376b6a591746532b5903250984097409540914065bab084b673905353414031b5909540b3849053b781547143715071 box27658_3_gram142_run0_eq (box27658_3_gram142_run32_eq)

def box27658_3_gram142 : Tree 12 := .close 36 0x965395625362635265bab5a6b593b6839253867186b961b9b376b6a591746532b5903250984097409540914065bab084b673905353414031b5909540b3849053b781547143715071
private theorem box27658_3_gram142_checked : box27658_3_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram140_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram142_run (by decide +kernel)

def box27658_3_gram140 : Tree 12 := .split 7 0xb7409540b0846173763232707310 1 7 (-70246554675165) box27658_3_gram141 box27658_3_gram142
private theorem box27658_3_gram140_checked : box27658_3_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram139_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram140_run box27658_3_gram140_left_eq box27658_3_gram140_right_eq box27658_3_gram141_checked box27658_3_gram142_checked

private def box27658_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram139_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_3_gram143_run0 : Option (Grid 12) := box27658_3_gram143_run0Rows.map Grid.ofRows
private theorem box27658_3_gram143_run0_eq : (box27658_3_gram139_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_3_gram143_run0 := by decide +kernel

private theorem box27658_3_gram143_run : box27658_3_gram139_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_3_gram143_run0 :=
  box27658_3_gram143_run0_eq

def box27658_3_gram143 : Tree 12 := .close 1 0x7210
private theorem box27658_3_gram143_checked : box27658_3_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram139_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram143_run (by decide +kernel)

def box27658_3_gram139 : Tree 12 := .split 24 0xb184b193917497409140b38490535341403143509540867276325341403182704350b083547143718071507132707310 0 7 (146378951263243) box27658_3_gram140 box27658_3_gram143
private theorem box27658_3_gram139_checked : box27658_3_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram138_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram139_run box27658_3_gram139_left_eq box27658_3_gram139_right_eq box27658_3_gram140_checked box27658_3_gram143_checked

private def box27658_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram138_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b084715461739053867261527632653254714371807150715341403182704350325095407154b08390535471437180715071534140314350954073107154547143715071))).map Grid.toRows)
private def box27658_3_gram144_run0 : Option (Grid 12) := box27658_3_gram144_run0Rows.map Grid.ofRows
private theorem box27658_3_gram144_run0_eq : (box27658_3_gram138_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b084715461739053867261527632653254714371807150715341403182704350325095407154b08390535471437180715071534140314350954073107154547143715071)) = box27658_3_gram144_run0 := by decide +kernel

private def box27658_3_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram144_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b0847154))).map Grid.toRows)
private def box27658_3_gram144_run32 : Option (Grid 12) := box27658_3_gram144_run32Rows.map Grid.ofRows
private theorem box27658_3_gram144_run32_eq : (box27658_3_gram144_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b0847154)) = box27658_3_gram144_run32 := by decide +kernel

private def box27658_3_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram144_run32.bind (run row27658Orientation.signs 11 0xb186b176b6a586a58675617571546153763265326132))).map Grid.toRows)
private def box27658_3_gram144_run64 : Option (Grid 12) := box27658_3_gram144_run64Rows.map Grid.ofRows
private theorem box27658_3_gram144_run64_eq : (box27658_3_gram144_run32.bind (run row27658Orientation.signs 11 0xb186b176b6a586a58675617571546153763265326132)) = box27658_3_gram144_run64 := by decide +kernel

private theorem box27658_3_gram144_run : box27658_3_gram138_right.bind (run row27658Orientation.signs 75 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b084715461739053867261527632653254714371807150715341403182704350325095407154b08390535471437180715071534140314350954073107154547143715071) = box27658_3_gram144_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b084715461739053867261527632653254714371807150715341403182704350325095407154b08390535471437180715071534140314350954073107154547143715071 box27658_3_gram144_run0_eq (run_from_eq row27658Orientation.signs 32 11 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b0847154 box27658_3_gram144_run32_eq (box27658_3_gram144_run64_eq))

def box27658_3_gram144 : Tree 12 := .close 75 0xb186b176b6a586a58675617571546153763265326132b781867154715341b59043503250b74095402130731065bab695b184b084b1939053653285718471507153414031b59043503250915095409140b384b084715461739053867261527632653254714371807150715341403182704350325095407154b08390535471437180715071534140314350954073107154547143715071
private theorem box27658_3_gram144_checked : box27658_3_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram138_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram144_run (by decide +kernel)

def box27658_3_gram138 : Tree 12 := .split 3 0xb38443505071 1 7 (-63297964655206) box27658_3_gram139 box27658_3_gram144
private theorem box27658_3_gram138_checked : box27658_3_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram118_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram138_run box27658_3_gram138_left_eq box27658_3_gram138_right_eq box27658_3_gram139_checked box27658_3_gram144_checked

def box27658_3_gram118 : Tree 12 := .split 0 0x0 0 7 (134601616162643) box27658_3_gram119 box27658_3_gram138
private theorem box27658_3_gram118_checked : box27658_3_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram117_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram118_run box27658_3_gram118_left_eq box27658_3_gram118_right_eq box27658_3_gram119_checked box27658_3_gram138_checked

private def box27658_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram117_right.bind (run row27658Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27658_3_gram145_run0 : Option (Grid 12) := box27658_3_gram145_run0Rows.map Grid.ofRows
private theorem box27658_3_gram145_run0_eq : (box27658_3_gram117_right.bind (run row27658Orientation.signs 1 0x7541)) = box27658_3_gram145_run0 := by decide +kernel

private theorem box27658_3_gram145_run : box27658_3_gram117_right.bind (run row27658Orientation.signs 1 0x7541) = box27658_3_gram145_run0 :=
  box27658_3_gram145_run0_eq

def box27658_3_gram145 : Tree 12 := .close 1 0x7541
private theorem box27658_3_gram145_checked : box27658_3_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram145_run (by decide +kernel)

def box27658_3_gram117 : Tree 12 := .split 0 0x0 1 7 (-49400784615288) box27658_3_gram118 box27658_3_gram145
private theorem box27658_3_gram117_checked : box27658_3_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram116_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram117_run box27658_3_gram117_left_eq box27658_3_gram117_right_eq box27658_3_gram118_checked box27658_3_gram145_checked

private def box27658_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram116_right.bind (run row27658Orientation.signs 3 0x721071545470))).map Grid.toRows)
private def box27658_3_gram146_run0 : Option (Grid 12) := box27658_3_gram146_run0Rows.map Grid.ofRows
private theorem box27658_3_gram146_run0_eq : (box27658_3_gram116_right.bind (run row27658Orientation.signs 3 0x721071545470)) = box27658_3_gram146_run0 := by decide +kernel

private theorem box27658_3_gram146_run : box27658_3_gram116_right.bind (run row27658Orientation.signs 3 0x721071545470) = box27658_3_gram146_run0 :=
  box27658_3_gram146_run0_eq

def box27658_3_gram146 : Tree 12 := .close 3 0x721071545470
private theorem box27658_3_gram146_checked : box27658_3_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram116_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram146_run (by decide +kernel)

def box27658_3_gram116 : Tree 12 := .split 2 0x85415471 0 7 (158156286363844) box27658_3_gram117 box27658_3_gram146
theorem box27658_3_gram116_checked : box27658_3_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram94_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram116_run box27658_3_gram116_left_eq box27658_3_gram116_right_eq box27658_3_gram117_checked box27658_3_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
