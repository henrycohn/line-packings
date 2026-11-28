module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram147_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_20_gram148_run0 : Option (Grid 12) := box27686_20_gram148_run0Rows.map Grid.ofRows
private theorem box27686_20_gram148_run0_eq : (box27686_20_gram147_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_20_gram148_run0 := by decide +kernel

private theorem box27686_20_gram148_run : box27686_20_gram147_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_20_gram148_run0 :=
  box27686_20_gram148_run0_eq

private def box27686_20_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram148_run0 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram148_left : Option (Grid 12) := box27686_20_gram148_leftRows.map Grid.ofRows
private theorem box27686_20_gram148_left_eq : splitChild? row27686Orientation.signs box27686_20_gram148_run0 0 0 1 7 (-138943994674911) false = box27686_20_gram148_left := by decide +kernel

private def box27686_20_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram148_run0 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram148_right : Option (Grid 12) := box27686_20_gram148_rightRows.map Grid.ofRows
private theorem box27686_20_gram148_right_eq : splitChild? row27686Orientation.signs box27686_20_gram148_run0 0 0 1 7 (-138943994674911) true = box27686_20_gram148_right := by decide +kernel

private def box27686_20_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram148_left.bind (run row27686Orientation.signs 5 0x40319740437197417031))).map Grid.toRows)
private def box27686_20_gram149_run0 : Option (Grid 12) := box27686_20_gram149_run0Rows.map Grid.ofRows
private theorem box27686_20_gram149_run0_eq : (box27686_20_gram148_left.bind (run row27686Orientation.signs 5 0x40319740437197417031)) = box27686_20_gram149_run0 := by decide +kernel

private theorem box27686_20_gram149_run : box27686_20_gram148_left.bind (run row27686Orientation.signs 5 0x40319740437197417031) = box27686_20_gram149_run0 :=
  box27686_20_gram149_run0_eq

private def box27686_20_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram149_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram149_left : Option (Grid 12) := box27686_20_gram149_leftRows.map Grid.ofRows
private theorem box27686_20_gram149_left_eq : splitChild? row27686Orientation.signs box27686_20_gram149_run0 0 0 1 10 (138943994674910) false = box27686_20_gram149_left := by decide +kernel

private def box27686_20_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram149_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram149_right : Option (Grid 12) := box27686_20_gram149_rightRows.map Grid.ofRows
private theorem box27686_20_gram149_right_eq : splitChild? row27686Orientation.signs box27686_20_gram149_run0 0 0 1 10 (138943994674910) true = box27686_20_gram149_right := by decide +kernel

private def box27686_20_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram149_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471))).map Grid.toRows)
private def box27686_20_gram150_run0 : Option (Grid 12) := box27686_20_gram150_run0Rows.map Grid.ofRows
private theorem box27686_20_gram150_run0_eq : (box27686_20_gram149_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471)) = box27686_20_gram150_run0 := by decide +kernel

private theorem box27686_20_gram150_run : box27686_20_gram149_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471) = box27686_20_gram150_run0 :=
  box27686_20_gram150_run0_eq

private def box27686_20_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram150_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram150_left : Option (Grid 12) := box27686_20_gram150_leftRows.map Grid.ofRows
private theorem box27686_20_gram150_left_eq : splitChild? row27686Orientation.signs box27686_20_gram150_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram150_left := by decide +kernel

private def box27686_20_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram150_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram150_right : Option (Grid 12) := box27686_20_gram150_rightRows.map Grid.ofRows
private theorem box27686_20_gram150_right_eq : splitChild? row27686Orientation.signs box27686_20_gram150_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram150_right := by decide +kernel

private theorem box27686_20_gram151_run : box27686_20_gram150_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram150_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram150_left

private def box27686_20_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram150_left 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram151_left : Option (Grid 12) := box27686_20_gram151_leftRows.map Grid.ofRows
private theorem box27686_20_gram151_left_eq : splitChild? row27686Orientation.signs box27686_20_gram150_left 0 0 1 7 (-150397822255977) false = box27686_20_gram151_left := by decide +kernel

private def box27686_20_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram150_left 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram151_right : Option (Grid 12) := box27686_20_gram151_rightRows.map Grid.ofRows
private theorem box27686_20_gram151_right_eq : splitChild? row27686Orientation.signs box27686_20_gram150_left 0 0 1 7 (-150397822255977) true = box27686_20_gram151_right := by decide +kernel

private def box27686_20_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram151_left.bind (run row27686Orientation.signs 11 0xa094a9839073a0419870974087a380a3a471a3717031))).map Grid.toRows)
private def box27686_20_gram152_run0 : Option (Grid 12) := box27686_20_gram152_run0Rows.map Grid.ofRows
private theorem box27686_20_gram152_run0_eq : (box27686_20_gram151_left.bind (run row27686Orientation.signs 11 0xa094a9839073a0419870974087a380a3a471a3717031)) = box27686_20_gram152_run0 := by decide +kernel

private theorem box27686_20_gram152_run : box27686_20_gram151_left.bind (run row27686Orientation.signs 11 0xa094a9839073a0419870974087a380a3a471a3717031) = box27686_20_gram152_run0 :=
  box27686_20_gram152_run0_eq

def box27686_20_gram152 : Tree 12 := .close 11 0xa094a9839073a0419870974087a380a3a471a3717031
private theorem box27686_20_gram152_checked : box27686_20_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram151_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram152_run (by decide +kernel)

private def box27686_20_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram151_right.bind (run row27686Orientation.signs 11 0xa097a094a9839870974087a380a39073a471a3717031))).map Grid.toRows)
private def box27686_20_gram153_run0 : Option (Grid 12) := box27686_20_gram153_run0Rows.map Grid.ofRows
private theorem box27686_20_gram153_run0_eq : (box27686_20_gram151_right.bind (run row27686Orientation.signs 11 0xa097a094a9839870974087a380a39073a471a3717031)) = box27686_20_gram153_run0 := by decide +kernel

private theorem box27686_20_gram153_run : box27686_20_gram151_right.bind (run row27686Orientation.signs 11 0xa097a094a9839870974087a380a39073a471a3717031) = box27686_20_gram153_run0 :=
  box27686_20_gram153_run0_eq

def box27686_20_gram153 : Tree 12 := .close 11 0xa097a094a9839870974087a380a39073a471a3717031
private theorem box27686_20_gram153_checked : box27686_20_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram151_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram153_run (by decide +kernel)

def box27686_20_gram151 : Tree 12 := .split 0 0x0 1 7 (-150397822255977) box27686_20_gram152 box27686_20_gram153
private theorem box27686_20_gram151_checked : box27686_20_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram150_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram151_run box27686_20_gram151_left_eq box27686_20_gram151_right_eq box27686_20_gram152_checked box27686_20_gram153_checked

private def box27686_20_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram150_right.bind (run row27686Orientation.signs 2 0x80919173))).map Grid.toRows)
private def box27686_20_gram154_run0 : Option (Grid 12) := box27686_20_gram154_run0Rows.map Grid.ofRows
private theorem box27686_20_gram154_run0_eq : (box27686_20_gram150_right.bind (run row27686Orientation.signs 2 0x80919173)) = box27686_20_gram154_run0 := by decide +kernel

private theorem box27686_20_gram154_run : box27686_20_gram150_right.bind (run row27686Orientation.signs 2 0x80919173) = box27686_20_gram154_run0 :=
  box27686_20_gram154_run0_eq

private def box27686_20_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram154_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram154_left : Option (Grid 12) := box27686_20_gram154_leftRows.map Grid.ofRows
private theorem box27686_20_gram154_left_eq : splitChild? row27686Orientation.signs box27686_20_gram154_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram154_left := by decide +kernel

private def box27686_20_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram154_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram154_right : Option (Grid 12) := box27686_20_gram154_rightRows.map Grid.ofRows
private theorem box27686_20_gram154_right_eq : splitChild? row27686Orientation.signs box27686_20_gram154_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram154_right := by decide +kernel

private def box27686_20_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram154_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983987380739870974087a380a3a0739073a471a37143717031))).map Grid.toRows)
private def box27686_20_gram155_run0 : Option (Grid 12) := box27686_20_gram155_run0Rows.map Grid.ofRows
private theorem box27686_20_gram155_run0_eq : (box27686_20_gram154_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983987380739870974087a380a3a0739073a471a37143717031)) = box27686_20_gram155_run0 := by decide +kernel

private theorem box27686_20_gram155_run : box27686_20_gram154_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983987380739870974087a380a3a0739073a471a37143717031) = box27686_20_gram155_run0 :=
  box27686_20_gram155_run0_eq

def box27686_20_gram155 : Tree 12 := .close 16 0xa094a0848493a983987380739870974087a380a3a0739073a471a37143717031
private theorem box27686_20_gram155_checked : box27686_20_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram155_run (by decide +kernel)

private def box27686_20_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram154_right.bind (run row27686Orientation.signs 11 0xa097a094a9839870974087a380a39073a471a3717031))).map Grid.toRows)
private def box27686_20_gram156_run0 : Option (Grid 12) := box27686_20_gram156_run0Rows.map Grid.ofRows
private theorem box27686_20_gram156_run0_eq : (box27686_20_gram154_right.bind (run row27686Orientation.signs 11 0xa097a094a9839870974087a380a39073a471a3717031)) = box27686_20_gram156_run0 := by decide +kernel

private theorem box27686_20_gram156_run : box27686_20_gram154_right.bind (run row27686Orientation.signs 11 0xa097a094a9839870974087a380a39073a471a3717031) = box27686_20_gram156_run0 :=
  box27686_20_gram156_run0_eq

def box27686_20_gram156 : Tree 12 := .close 11 0xa097a094a9839870974087a380a39073a471a3717031
private theorem box27686_20_gram156_checked : box27686_20_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram156_run (by decide +kernel)

def box27686_20_gram154 : Tree 12 := .split 2 0x80919173 1 7 (-150397822255977) box27686_20_gram155 box27686_20_gram156
private theorem box27686_20_gram154_checked : box27686_20_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram150_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram154_run box27686_20_gram154_left_eq box27686_20_gram154_right_eq box27686_20_gram155_checked box27686_20_gram156_checked

def box27686_20_gram150 : Tree 12 := .split 5 0xa051a041504154a1a471 3 7 (-18052787215374) box27686_20_gram151 box27686_20_gram154
private theorem box27686_20_gram150_checked : box27686_20_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram150_run box27686_20_gram150_left_eq box27686_20_gram150_right_eq box27686_20_gram151_checked box27686_20_gram154_checked

private def box27686_20_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram149_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_20_gram157_run0 : Option (Grid 12) := box27686_20_gram157_run0Rows.map Grid.ofRows
private theorem box27686_20_gram157_run0_eq : (box27686_20_gram149_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_20_gram157_run0 := by decide +kernel

private theorem box27686_20_gram157_run : box27686_20_gram149_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_20_gram157_run0 :=
  box27686_20_gram157_run0_eq

private def box27686_20_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram157_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram157_left : Option (Grid 12) := box27686_20_gram157_leftRows.map Grid.ofRows
private theorem box27686_20_gram157_left_eq : splitChild? row27686Orientation.signs box27686_20_gram157_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram157_left := by decide +kernel

private def box27686_20_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram157_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram157_right : Option (Grid 12) := box27686_20_gram157_rightRows.map Grid.ofRows
private theorem box27686_20_gram157_right_eq : splitChild? row27686Orientation.signs box27686_20_gram157_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram157_right := by decide +kernel

private def box27686_20_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram157_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_20_gram158_run0 : Option (Grid 12) := box27686_20_gram158_run0Rows.map Grid.ofRows
private theorem box27686_20_gram158_run0_eq : (box27686_20_gram157_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_20_gram158_run0 := by decide +kernel

private theorem box27686_20_gram158_run : box27686_20_gram157_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_20_gram158_run0 :=
  box27686_20_gram158_run0_eq

private def box27686_20_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram158_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram158_left : Option (Grid 12) := box27686_20_gram158_leftRows.map Grid.ofRows
private theorem box27686_20_gram158_left_eq : splitChild? row27686Orientation.signs box27686_20_gram158_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram158_left := by decide +kernel

private def box27686_20_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram158_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram158_right : Option (Grid 12) := box27686_20_gram158_rightRows.map Grid.ofRows
private theorem box27686_20_gram158_right_eq : splitChild? row27686Orientation.signs box27686_20_gram158_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram158_right := by decide +kernel

private def box27686_20_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram158_left.bind (run row27686Orientation.signs 25 0xa9b89873ba81a940b19887a3b193a983b398a3878793987391739073a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_20_gram159_run0 : Option (Grid 12) := box27686_20_gram159_run0Rows.map Grid.ofRows
private theorem box27686_20_gram159_run0_eq : (box27686_20_gram158_left.bind (run row27686Orientation.signs 25 0xa9b89873ba81a940b19887a3b193a983b398a3878793987391739073a04140319870974087a390738073a471a37143717031)) = box27686_20_gram159_run0 := by decide +kernel

private theorem box27686_20_gram159_run : box27686_20_gram158_left.bind (run row27686Orientation.signs 25 0xa9b89873ba81a940b19887a3b193a983b398a3878793987391739073a04140319870974087a390738073a471a37143717031) = box27686_20_gram159_run0 :=
  box27686_20_gram159_run0_eq

def box27686_20_gram159 : Tree 12 := .close 25 0xa9b89873ba81a940b19887a3b193a983b398a3878793987391739073a04140319870974087a390738073a471a37143717031
private theorem box27686_20_gram159_checked : box27686_20_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram159_run (by decide +kernel)

private def box27686_20_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram158_right.bind (run row27686Orientation.signs 21 0x40a9a9b8ba81a940b198b193a98391738173b39887939873a0419870974087a390738073a471a3717031))).map Grid.toRows)
private def box27686_20_gram160_run0 : Option (Grid 12) := box27686_20_gram160_run0Rows.map Grid.ofRows
private theorem box27686_20_gram160_run0_eq : (box27686_20_gram158_right.bind (run row27686Orientation.signs 21 0x40a9a9b8ba81a940b198b193a98391738173b39887939873a0419870974087a390738073a471a3717031)) = box27686_20_gram160_run0 := by decide +kernel

private theorem box27686_20_gram160_run : box27686_20_gram158_right.bind (run row27686Orientation.signs 21 0x40a9a9b8ba81a940b198b193a98391738173b39887939873a0419870974087a390738073a471a3717031) = box27686_20_gram160_run0 :=
  box27686_20_gram160_run0_eq

def box27686_20_gram160 : Tree 12 := .close 21 0x40a9a9b8ba81a940b198b193a98391738173b39887939873a0419870974087a390738073a471a3717031
private theorem box27686_20_gram160_checked : box27686_20_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram160_run (by decide +kernel)

def box27686_20_gram158 : Tree 12 := .split 1 0x87a3 1 7 (-150397822255977) box27686_20_gram159 box27686_20_gram160
private theorem box27686_20_gram158_checked : box27686_20_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram158_run box27686_20_gram158_left_eq box27686_20_gram158_right_eq box27686_20_gram159_checked box27686_20_gram160_checked

private def box27686_20_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram157_right.bind (run row27686Orientation.signs 8 0x8073879398708073974087a390737031))).map Grid.toRows)
private def box27686_20_gram161_run0 : Option (Grid 12) := box27686_20_gram161_run0Rows.map Grid.ofRows
private theorem box27686_20_gram161_run0_eq : (box27686_20_gram157_right.bind (run row27686Orientation.signs 8 0x8073879398708073974087a390737031)) = box27686_20_gram161_run0 := by decide +kernel

private theorem box27686_20_gram161_run : box27686_20_gram157_right.bind (run row27686Orientation.signs 8 0x8073879398708073974087a390737031) = box27686_20_gram161_run0 :=
  box27686_20_gram161_run0_eq

private def box27686_20_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram161_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram161_left : Option (Grid 12) := box27686_20_gram161_leftRows.map Grid.ofRows
private theorem box27686_20_gram161_left_eq : splitChild? row27686Orientation.signs box27686_20_gram161_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram161_left := by decide +kernel

private def box27686_20_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram161_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram161_right : Option (Grid 12) := box27686_20_gram161_rightRows.map Grid.ofRows
private theorem box27686_20_gram161_right_eq : splitChild? row27686Orientation.signs box27686_20_gram161_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram161_right := by decide +kernel

private def box27686_20_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram161_left.bind (run row27686Orientation.signs 32 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219740213063203210609787a387939073765375a1a371637153714371327175317031987021706320))).map Grid.toRows)
private def box27686_20_gram162_run0 : Option (Grid 12) := box27686_20_gram162_run0Rows.map Grid.ofRows
private theorem box27686_20_gram162_run0_eq : (box27686_20_gram161_left.bind (run row27686Orientation.signs 32 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219740213063203210609787a387939073765375a1a371637153714371327175317031987021706320)) = box27686_20_gram162_run0 := by decide +kernel

private def box27686_20_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram162_run0.bind (run row27686Orientation.signs 29 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b398))).map Grid.toRows)
private def box27686_20_gram162_run32 : Option (Grid 12) := box27686_20_gram162_run32Rows.map Grid.ofRows
private theorem box27686_20_gram162_run32_eq : (box27686_20_gram162_run0.bind (run row27686Orientation.signs 29 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b398)) = box27686_20_gram162_run32 := by decide +kernel

private theorem box27686_20_gram162_run : box27686_20_gram161_left.bind (run row27686Orientation.signs 61 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219740213063203210609787a387939073765375a1a371637153714371327175317031987021706320) = box27686_20_gram162_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219740213063203210609787a387939073765375a1a371637153714371327175317031987021706320 box27686_20_gram162_run0_eq (box27686_20_gram162_run32_eq)

def box27686_20_gram162 : Tree 12 := .close 61 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219740213063203210609787a387939073765375a1a371637153714371327175317031987021706320
private theorem box27686_20_gram162_checked : box27686_20_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram162_run (by decide +kernel)

private def box27686_20_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram161_right.bind (run row27686Orientation.signs 27 0xa094a074a49040a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031974087a3a983a471a371437170319870))).map Grid.toRows)
private def box27686_20_gram163_run0 : Option (Grid 12) := box27686_20_gram163_run0Rows.map Grid.ofRows
private theorem box27686_20_gram163_run0_eq : (box27686_20_gram161_right.bind (run row27686Orientation.signs 27 0xa094a074a49040a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031974087a3a983a471a371437170319870)) = box27686_20_gram163_run0 := by decide +kernel

private theorem box27686_20_gram163_run : box27686_20_gram161_right.bind (run row27686Orientation.signs 27 0xa094a074a49040a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031974087a3a983a471a371437170319870) = box27686_20_gram163_run0 :=
  box27686_20_gram163_run0_eq

def box27686_20_gram163 : Tree 12 := .close 27 0xa094a074a49040a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031974087a3a983a471a371437170319870
private theorem box27686_20_gram163_checked : box27686_20_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram163_run (by decide +kernel)

def box27686_20_gram161 : Tree 12 := .split 8 0x8073879398708073974087a390737031 1 7 (-150397822255977) box27686_20_gram162 box27686_20_gram163
private theorem box27686_20_gram161_checked : box27686_20_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram157_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram161_run box27686_20_gram161_left_eq box27686_20_gram161_right_eq box27686_20_gram162_checked box27686_20_gram163_checked

def box27686_20_gram157 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (-18052787215374) box27686_20_gram158 box27686_20_gram161
private theorem box27686_20_gram157_checked : box27686_20_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram157_run box27686_20_gram157_left_eq box27686_20_gram157_right_eq box27686_20_gram158_checked box27686_20_gram161_checked

def box27686_20_gram149 : Tree 12 := .split 5 0x40319740437197417031 1 10 (138943994674910) box27686_20_gram150 box27686_20_gram157
private theorem box27686_20_gram149_checked : box27686_20_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram149_run box27686_20_gram149_left_eq box27686_20_gram149_right_eq box27686_20_gram150_checked box27686_20_gram157_checked

private def box27686_20_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram148_right.bind (run row27686Orientation.signs 3 0x403143719741))).map Grid.toRows)
private def box27686_20_gram164_run0 : Option (Grid 12) := box27686_20_gram164_run0Rows.map Grid.ofRows
private theorem box27686_20_gram164_run0_eq : (box27686_20_gram148_right.bind (run row27686Orientation.signs 3 0x403143719741)) = box27686_20_gram164_run0 := by decide +kernel

private theorem box27686_20_gram164_run : box27686_20_gram148_right.bind (run row27686Orientation.signs 3 0x403143719741) = box27686_20_gram164_run0 :=
  box27686_20_gram164_run0_eq

private def box27686_20_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram164_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram164_left : Option (Grid 12) := box27686_20_gram164_leftRows.map Grid.ofRows
private theorem box27686_20_gram164_left_eq : splitChild? row27686Orientation.signs box27686_20_gram164_run0 0 0 1 10 (138943994674910) false = box27686_20_gram164_left := by decide +kernel

private def box27686_20_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram164_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram164_right : Option (Grid 12) := box27686_20_gram164_rightRows.map Grid.ofRows
private theorem box27686_20_gram164_right_eq : splitChild? row27686Orientation.signs box27686_20_gram164_run0 0 0 1 10 (138943994674910) true = box27686_20_gram164_right := by decide +kernel

private theorem box27686_20_gram165_run : box27686_20_gram164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram164_left

private def box27686_20_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram164_left 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram165_left : Option (Grid 12) := box27686_20_gram165_leftRows.map Grid.ofRows
private theorem box27686_20_gram165_left_eq : splitChild? row27686Orientation.signs box27686_20_gram164_left 0 0 3 7 (-18052787215374) false = box27686_20_gram165_left := by decide +kernel

private def box27686_20_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram164_left 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram165_right : Option (Grid 12) := box27686_20_gram165_rightRows.map Grid.ofRows
private theorem box27686_20_gram165_right_eq : splitChild? row27686Orientation.signs box27686_20_gram164_left 0 0 3 7 (-18052787215374) true = box27686_20_gram165_right := by decide +kernel

private def box27686_20_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram165_left.bind (run row27686Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27686_20_gram166_run0 : Option (Grid 12) := box27686_20_gram166_run0Rows.map Grid.ofRows
private theorem box27686_20_gram166_run0_eq : (box27686_20_gram165_left.bind (run row27686Orientation.signs 1 0x9143)) = box27686_20_gram166_run0 := by decide +kernel

private theorem box27686_20_gram166_run : box27686_20_gram165_left.bind (run row27686Orientation.signs 1 0x9143) = box27686_20_gram166_run0 :=
  box27686_20_gram166_run0_eq

private def box27686_20_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram166_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram166_left : Option (Grid 12) := box27686_20_gram166_leftRows.map Grid.ofRows
private theorem box27686_20_gram166_left_eq : splitChild? row27686Orientation.signs box27686_20_gram166_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram166_left := by decide +kernel

private def box27686_20_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram166_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram166_right : Option (Grid 12) := box27686_20_gram166_rightRows.map Grid.ofRows
private theorem box27686_20_gram166_right_eq : splitChild? row27686Orientation.signs box27686_20_gram166_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram166_right := by decide +kernel

private def box27686_20_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram166_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_20_gram167_run0 : Option (Grid 12) := box27686_20_gram167_run0Rows.map Grid.ofRows
private theorem box27686_20_gram167_run0_eq : (box27686_20_gram166_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_20_gram167_run0 := by decide +kernel

private theorem box27686_20_gram167_run : box27686_20_gram166_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_20_gram167_run0 :=
  box27686_20_gram167_run0_eq

def box27686_20_gram167 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_20_gram167_checked : box27686_20_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram167_run (by decide +kernel)

private def box27686_20_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram166_right.bind (run row27686Orientation.signs 9 0x73a887939871974087a39143a37143717031))).map Grid.toRows)
private def box27686_20_gram168_run0 : Option (Grid 12) := box27686_20_gram168_run0Rows.map Grid.ofRows
private theorem box27686_20_gram168_run0_eq : (box27686_20_gram166_right.bind (run row27686Orientation.signs 9 0x73a887939871974087a39143a37143717031)) = box27686_20_gram168_run0 := by decide +kernel

private theorem box27686_20_gram168_run : box27686_20_gram166_right.bind (run row27686Orientation.signs 9 0x73a887939871974087a39143a37143717031) = box27686_20_gram168_run0 :=
  box27686_20_gram168_run0_eq

def box27686_20_gram168 : Tree 12 := .close 9 0x73a887939871974087a39143a37143717031
private theorem box27686_20_gram168_checked : box27686_20_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram168_run (by decide +kernel)

def box27686_20_gram166 : Tree 12 := .split 1 0x9143 1 7 (-127490167093845) box27686_20_gram167 box27686_20_gram168
private theorem box27686_20_gram166_checked : box27686_20_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram165_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram166_run box27686_20_gram166_left_eq box27686_20_gram166_right_eq box27686_20_gram167_checked box27686_20_gram168_checked

private def box27686_20_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram165_right.bind (run row27686Orientation.signs 2 0x97407031))).map Grid.toRows)
private def box27686_20_gram169_run0 : Option (Grid 12) := box27686_20_gram169_run0Rows.map Grid.ofRows
private theorem box27686_20_gram169_run0_eq : (box27686_20_gram165_right.bind (run row27686Orientation.signs 2 0x97407031)) = box27686_20_gram169_run0 := by decide +kernel

private theorem box27686_20_gram169_run : box27686_20_gram165_right.bind (run row27686Orientation.signs 2 0x97407031) = box27686_20_gram169_run0 :=
  box27686_20_gram169_run0_eq

private def box27686_20_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram169_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram169_left : Option (Grid 12) := box27686_20_gram169_leftRows.map Grid.ofRows
private theorem box27686_20_gram169_left_eq : splitChild? row27686Orientation.signs box27686_20_gram169_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram169_left := by decide +kernel

private def box27686_20_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram169_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram169_right : Option (Grid 12) := box27686_20_gram169_rightRows.map Grid.ofRows
private theorem box27686_20_gram169_right_eq : splitChild? row27686Orientation.signs box27686_20_gram169_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram169_right := by decide +kernel

private def box27686_20_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram169_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a39173a3717031))).map Grid.toRows)
private def box27686_20_gram170_run0 : Option (Grid 12) := box27686_20_gram170_run0Rows.map Grid.ofRows
private theorem box27686_20_gram170_run0_eq : (box27686_20_gram169_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a39173a3717031)) = box27686_20_gram170_run0 := by decide +kernel

private theorem box27686_20_gram170_run : box27686_20_gram169_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a39173a3717031) = box27686_20_gram170_run0 :=
  box27686_20_gram170_run0_eq

def box27686_20_gram170 : Tree 12 := .close 8 0x73a887939871974087a39173a3717031
private theorem box27686_20_gram170_checked : box27686_20_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram169_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram170_run (by decide +kernel)

private def box27686_20_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram169_right.bind (run row27686Orientation.signs 12 0x73a8a37173a8879398719740914087a391739073a3717031))).map Grid.toRows)
private def box27686_20_gram171_run0 : Option (Grid 12) := box27686_20_gram171_run0Rows.map Grid.ofRows
private theorem box27686_20_gram171_run0_eq : (box27686_20_gram169_right.bind (run row27686Orientation.signs 12 0x73a8a37173a8879398719740914087a391739073a3717031)) = box27686_20_gram171_run0 := by decide +kernel

private theorem box27686_20_gram171_run : box27686_20_gram169_right.bind (run row27686Orientation.signs 12 0x73a8a37173a8879398719740914087a391739073a3717031) = box27686_20_gram171_run0 :=
  box27686_20_gram171_run0_eq

def box27686_20_gram171 : Tree 12 := .close 12 0x73a8a37173a8879398719740914087a391739073a3717031
private theorem box27686_20_gram171_checked : box27686_20_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram171_run (by decide +kernel)

def box27686_20_gram169 : Tree 12 := .split 2 0x97407031 1 7 (-127490167093845) box27686_20_gram170 box27686_20_gram171
private theorem box27686_20_gram169_checked : box27686_20_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram169_run box27686_20_gram169_left_eq box27686_20_gram169_right_eq box27686_20_gram170_checked box27686_20_gram171_checked

def box27686_20_gram165 : Tree 12 := .split 0 0x0 3 7 (-18052787215374) box27686_20_gram166 box27686_20_gram169
private theorem box27686_20_gram165_checked : box27686_20_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram165_run box27686_20_gram165_left_eq box27686_20_gram165_right_eq box27686_20_gram166_checked box27686_20_gram169_checked

private def box27686_20_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram164_right.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471))).map Grid.toRows)
private def box27686_20_gram172_run0 : Option (Grid 12) := box27686_20_gram172_run0Rows.map Grid.ofRows
private theorem box27686_20_gram172_run0_eq : (box27686_20_gram164_right.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471)) = box27686_20_gram172_run0 := by decide +kernel

private theorem box27686_20_gram172_run : box27686_20_gram164_right.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471) = box27686_20_gram172_run0 :=
  box27686_20_gram172_run0_eq

private def box27686_20_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram172_run0 0 0 3 7 (-18052787215374) false).map Grid.toRows)
private def box27686_20_gram172_left : Option (Grid 12) := box27686_20_gram172_leftRows.map Grid.ofRows
private theorem box27686_20_gram172_left_eq : splitChild? row27686Orientation.signs box27686_20_gram172_run0 0 0 3 7 (-18052787215374) false = box27686_20_gram172_left := by decide +kernel

private def box27686_20_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram172_run0 0 0 3 7 (-18052787215374) true).map Grid.toRows)
private def box27686_20_gram172_right : Option (Grid 12) := box27686_20_gram172_rightRows.map Grid.ofRows
private theorem box27686_20_gram172_right_eq : splitChild? row27686Orientation.signs box27686_20_gram172_run0 0 0 3 7 (-18052787215374) true = box27686_20_gram172_right := by decide +kernel

private def box27686_20_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram172_left.bind (run row27686Orientation.signs 8 0x879384939871974087a3914343717031))).map Grid.toRows)
private def box27686_20_gram173_run0 : Option (Grid 12) := box27686_20_gram173_run0Rows.map Grid.ofRows
private theorem box27686_20_gram173_run0_eq : (box27686_20_gram172_left.bind (run row27686Orientation.signs 8 0x879384939871974087a3914343717031)) = box27686_20_gram173_run0 := by decide +kernel

private theorem box27686_20_gram173_run : box27686_20_gram172_left.bind (run row27686Orientation.signs 8 0x879384939871974087a3914343717031) = box27686_20_gram173_run0 :=
  box27686_20_gram173_run0_eq

private def box27686_20_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram173_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram173_left : Option (Grid 12) := box27686_20_gram173_leftRows.map Grid.ofRows
private theorem box27686_20_gram173_left_eq : splitChild? row27686Orientation.signs box27686_20_gram173_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram173_left := by decide +kernel

private def box27686_20_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram173_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram173_right : Option (Grid 12) := box27686_20_gram173_rightRows.map Grid.ofRows
private theorem box27686_20_gram173_right_eq : splitChild? row27686Orientation.signs box27686_20_gram173_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram173_right := by decide +kernel

private def box27686_20_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram173_left.bind (run row27686Orientation.signs 32 0x71b991b8b7a8b1a5917497a387a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793a9739873a04140319840974087a3807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_20_gram174_run0 : Option (Grid 12) := box27686_20_gram174_run0Rows.map Grid.ofRows
private theorem box27686_20_gram174_run0_eq : (box27686_20_gram173_left.bind (run row27686Orientation.signs 32 0x71b991b8b7a8b1a5917497a387a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793a9739873a04140319840974087a3807375a1a4718471a37143717031)) = box27686_20_gram174_run0 := by decide +kernel

private def box27686_20_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram174_run0.bind (run row27686Orientation.signs 10 0x71b991b8b7a8b1a5917497a387a3b783ba73b573))).map Grid.toRows)
private def box27686_20_gram174_run32 : Option (Grid 12) := box27686_20_gram174_run32Rows.map Grid.ofRows
private theorem box27686_20_gram174_run32_eq : (box27686_20_gram174_run0.bind (run row27686Orientation.signs 10 0x71b991b8b7a8b1a5917497a387a3b783ba73b573)) = box27686_20_gram174_run32 := by decide +kernel

private theorem box27686_20_gram174_run : box27686_20_gram173_left.bind (run row27686Orientation.signs 42 0x71b991b8b7a8b1a5917497a387a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793a9739873a04140319840974087a3807375a1a4718471a37143717031) = box27686_20_gram174_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x71b991b8b7a8b1a5917497a387a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793a9739873a04140319840974087a3807375a1a4718471a37143717031 box27686_20_gram174_run0_eq (box27686_20_gram174_run32_eq)

def box27686_20_gram174 : Tree 12 := .close 42 0x71b991b8b7a8b1a5917497a387a3b783ba73b573a341a490b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b3988793a9739873a04140319840974087a3807375a1a4718471a37143717031
private theorem box27686_20_gram174_checked : box27686_20_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram174_run (by decide +kernel)

private def box27686_20_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram173_right.bind (run row27686Orientation.signs 32 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873527391738173809153719740b39875a380a38793987391735371a04140313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_20_gram175_run0 : Option (Grid 12) := box27686_20_gram175_run0Rows.map Grid.ofRows
private theorem box27686_20_gram175_run0_eq : (box27686_20_gram173_right.bind (run row27686Orientation.signs 32 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873527391738173809153719740b39875a380a38793987391735371a04140313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031)) = box27686_20_gram175_run0 := by decide +kernel

private def box27686_20_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram175_run0.bind (run row27686Orientation.signs 31 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873))).map Grid.toRows)
private def box27686_20_gram175_run32 : Option (Grid 12) := box27686_20_gram175_run32Rows.map Grid.ofRows
private theorem box27686_20_gram175_run32_eq : (box27686_20_gram175_run0.bind (run row27686Orientation.signs 31 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873)) = box27686_20_gram175_run32 := by decide +kernel

private theorem box27686_20_gram175_run : box27686_20_gram173_right.bind (run row27686Orientation.signs 63 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873527391738173809153719740b39875a380a38793987391735371a04140313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031) = box27686_20_gram175_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873527391738173809153719740b39875a380a38793987391735371a04140313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031 box27686_20_gram175_run0_eq (box27686_20_gram175_run32_eq)

def box27686_20_gram175 : Tree 12 := .close 63 0xb793b7535372b352b39752b6b26597a3b783b573b273b781b3a9a9b8b7a8b198b375b794b5738173ba81b7819740b7a8b398b1988793b1939083a9739873527391738173809153719740b39875a380a38793987391735371a04140313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031
private theorem box27686_20_gram175_checked : box27686_20_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram173_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram175_run (by decide +kernel)

def box27686_20_gram173 : Tree 12 := .split 8 0x879384939871974087a3914343717031 1 7 (-127490167093845) box27686_20_gram174 box27686_20_gram175
private theorem box27686_20_gram173_checked : box27686_20_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram173_run box27686_20_gram173_left_eq box27686_20_gram173_right_eq box27686_20_gram174_checked box27686_20_gram175_checked

private def box27686_20_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram172_right.bind (run row27686Orientation.signs 10 0x84a7879398719740917390739740914087a37031))).map Grid.toRows)
private def box27686_20_gram176_run0 : Option (Grid 12) := box27686_20_gram176_run0Rows.map Grid.ofRows
private theorem box27686_20_gram176_run0_eq : (box27686_20_gram172_right.bind (run row27686Orientation.signs 10 0x84a7879398719740917390739740914087a37031)) = box27686_20_gram176_run0 := by decide +kernel

private theorem box27686_20_gram176_run : box27686_20_gram172_right.bind (run row27686Orientation.signs 10 0x84a7879398719740917390739740914087a37031) = box27686_20_gram176_run0 :=
  box27686_20_gram176_run0_eq

private def box27686_20_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram176_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram176_left : Option (Grid 12) := box27686_20_gram176_leftRows.map Grid.ofRows
private theorem box27686_20_gram176_left_eq : splitChild? row27686Orientation.signs box27686_20_gram176_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram176_left := by decide +kernel

private def box27686_20_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram176_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram176_right : Option (Grid 12) := box27686_20_gram176_rightRows.map Grid.ofRows
private theorem box27686_20_gram176_right_eq : splitChild? row27686Orientation.signs box27686_20_gram176_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram176_right := by decide +kernel

private def box27686_20_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram176_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b39752b6b265b783b573b273b3a9a9b8b7a8ba81b781a940b198b193527391738173b3988793987390735371a04132709840974087a38493a9739073807375a1a4718471a3717031))).map Grid.toRows)
private def box27686_20_gram177_run0 : Option (Grid 12) := box27686_20_gram177_run0Rows.map Grid.ofRows
private theorem box27686_20_gram177_run0_eq : (box27686_20_gram176_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b39752b6b265b783b573b273b3a9a9b8b7a8ba81b781a940b198b193527391738173b3988793987390735371a04132709840974087a38493a9739073807375a1a4718471a3717031)) = box27686_20_gram177_run0 := by decide +kernel

private def box27686_20_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram177_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b39752b6b265b783))).map Grid.toRows)
private def box27686_20_gram177_run32 : Option (Grid 12) := box27686_20_gram177_run32Rows.map Grid.ofRows
private theorem box27686_20_gram177_run32_eq : (box27686_20_gram177_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b39752b6b265b783)) = box27686_20_gram177_run32 := by decide +kernel

private theorem box27686_20_gram177_run : box27686_20_gram176_left.bind (run row27686Orientation.signs 40 0xb265b573b273b753b39752b6b265b783b573b273b3a9a9b8b7a8ba81b781a940b198b193527391738173b3988793987390735371a04132709840974087a38493a9739073807375a1a4718471a3717031) = box27686_20_gram177_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b39752b6b265b783b573b273b3a9a9b8b7a8ba81b781a940b198b193527391738173b3988793987390735371a04132709840974087a38493a9739073807375a1a4718471a3717031 box27686_20_gram177_run0_eq (box27686_20_gram177_run32_eq)

def box27686_20_gram177 : Tree 12 := .close 40 0xb265b573b273b753b39752b6b265b783b573b273b3a9a9b8b7a8ba81b781a940b198b193527391738173b3988793987390735371a04132709840974087a38493a9739073807375a1a4718471a3717031
private theorem box27686_20_gram177_checked : box27686_20_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram176_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram177_run (by decide +kernel)

private def box27686_20_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram176_right.bind (run row27686Orientation.signs 32 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b3979740b7a89073ba81b781b198b19381739140b398879398735273917397408793a273217390735371403132709840974087a38493807375a18471a37143717031))).map Grid.toRows)
private def box27686_20_gram178_run0 : Option (Grid 12) := box27686_20_gram178_run0Rows.map Grid.ofRows
private theorem box27686_20_gram178_run0_eq : (box27686_20_gram176_right.bind (run row27686Orientation.signs 32 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b3979740b7a89073ba81b781b198b19381739140b398879398735273917397408793a273217390735371403132709840974087a38493807375a18471a37143717031)) = box27686_20_gram178_run0 := by decide +kernel

private def box27686_20_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram178_run0.bind (run row27686Orientation.signs 32 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b397))).map Grid.toRows)
private def box27686_20_gram178_run32 : Option (Grid 12) := box27686_20_gram178_run32Rows.map Grid.ofRows
private theorem box27686_20_gram178_run32_eq : (box27686_20_gram178_run0.bind (run row27686Orientation.signs 32 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b397)) = box27686_20_gram178_run32 := by decide +kernel

private def box27686_20_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram178_run32.bind (run row27686Orientation.signs 7 0x75323251753153b7b39752b6b265))).map Grid.toRows)
private def box27686_20_gram178_run64 : Option (Grid 12) := box27686_20_gram178_run64Rows.map Grid.ofRows
private theorem box27686_20_gram178_run64_eq : (box27686_20_gram178_run32.bind (run row27686Orientation.signs 7 0x75323251753153b7b39752b6b265)) = box27686_20_gram178_run64 := by decide +kernel

private theorem box27686_20_gram178_run : box27686_20_gram176_right.bind (run row27686Orientation.signs 71 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b3979740b7a89073ba81b781b198b19381739140b398879398735273917397408793a273217390735371403132709840974087a38493807375a18471a37143717031) = box27686_20_gram178_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b3979740b7a89073ba81b781b198b19381739140b398879398735273917397408793a273217390735371403132709840974087a38493807375a18471a37143717031 box27686_20_gram178_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b397 box27686_20_gram178_run32_eq (box27686_20_gram178_run64_eq))

def box27686_20_gram178 : Tree 12 := .close 71 0x75323251753153b7b39752b6b26597a3b793b573b273a9b8b7a8b39752b6b375b793ba73b573b273b732b7a8b397b375b265b573ba32b732b32152b6b1a5b265b573b39752b6b265b783b573b3979740b7a89073ba81b781b198b19381739140b398879398735273917397408793a273217390735371403132709840974087a38493807375a18471a37143717031
private theorem box27686_20_gram178_checked : box27686_20_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram176_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram178_run (by decide +kernel)

def box27686_20_gram176 : Tree 12 := .split 10 0x84a7879398719740917390739740914087a37031 1 7 (-127490167093845) box27686_20_gram177 box27686_20_gram178
private theorem box27686_20_gram176_checked : box27686_20_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram176_run box27686_20_gram176_left_eq box27686_20_gram176_right_eq box27686_20_gram177_checked box27686_20_gram178_checked

def box27686_20_gram172 : Tree 12 := .split 5 0xa051a341504154a1a471 3 7 (-18052787215374) box27686_20_gram173 box27686_20_gram176
private theorem box27686_20_gram172_checked : box27686_20_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram172_run box27686_20_gram172_left_eq box27686_20_gram172_right_eq box27686_20_gram173_checked box27686_20_gram176_checked

def box27686_20_gram164 : Tree 12 := .split 3 0x403143719741 1 10 (138943994674910) box27686_20_gram165 box27686_20_gram172
private theorem box27686_20_gram164_checked : box27686_20_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram164_run box27686_20_gram164_left_eq box27686_20_gram164_right_eq box27686_20_gram165_checked box27686_20_gram172_checked

def box27686_20_gram148 : Tree 12 := .split 2 0x437575a3 1 7 (-138943994674911) box27686_20_gram149 box27686_20_gram164
theorem box27686_20_gram148_checked : box27686_20_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram148_run box27686_20_gram148_left_eq box27686_20_gram148_right_eq box27686_20_gram149_checked box27686_20_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
