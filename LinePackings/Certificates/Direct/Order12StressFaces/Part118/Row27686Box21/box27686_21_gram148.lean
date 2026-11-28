module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram147_left.bind (run row27686Orientation.signs 3 0x4375547175a3))).map Grid.toRows)
private def box27686_21_gram148_run0 : Option (Grid 12) := box27686_21_gram148_run0Rows.map Grid.ofRows
private theorem box27686_21_gram148_run0_eq : (box27686_21_gram147_left.bind (run row27686Orientation.signs 3 0x4375547175a3)) = box27686_21_gram148_run0 := by decide +kernel

private theorem box27686_21_gram148_run : box27686_21_gram147_left.bind (run row27686Orientation.signs 3 0x4375547175a3) = box27686_21_gram148_run0 :=
  box27686_21_gram148_run0_eq

private def box27686_21_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram148_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram148_left : Option (Grid 12) := box27686_21_gram148_leftRows.map Grid.ofRows
private theorem box27686_21_gram148_left_eq : splitChild? row27686Orientation.signs box27686_21_gram148_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram148_left := by decide +kernel

private def box27686_21_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram148_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram148_right : Option (Grid 12) := box27686_21_gram148_rightRows.map Grid.ofRows
private theorem box27686_21_gram148_right_eq : splitChild? row27686Orientation.signs box27686_21_gram148_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram148_right := by decide +kernel

private def box27686_21_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram148_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031))).map Grid.toRows)
private def box27686_21_gram149_run0 : Option (Grid 12) := box27686_21_gram149_run0Rows.map Grid.ofRows
private theorem box27686_21_gram149_run0_eq : (box27686_21_gram148_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031)) = box27686_21_gram149_run0 := by decide +kernel

private theorem box27686_21_gram149_run : box27686_21_gram148_left.bind (run row27686Orientation.signs 7 0x40319740a974a471437197417031) = box27686_21_gram149_run0 :=
  box27686_21_gram149_run0_eq

private def box27686_21_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram149_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram149_left : Option (Grid 12) := box27686_21_gram149_leftRows.map Grid.ofRows
private theorem box27686_21_gram149_left_eq : splitChild? row27686Orientation.signs box27686_21_gram149_run0 0 0 1 10 (139263774643868) false = box27686_21_gram149_left := by decide +kernel

private def box27686_21_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram149_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram149_right : Option (Grid 12) := box27686_21_gram149_rightRows.map Grid.ofRows
private theorem box27686_21_gram149_right_eq : splitChild? row27686Orientation.signs box27686_21_gram149_run0 0 0 1 10 (139263774643868) true = box27686_21_gram149_right := by decide +kernel

private def box27686_21_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram149_left.bind (run row27686Orientation.signs 7 0x80a3a051a041504154a1a471a341))).map Grid.toRows)
private def box27686_21_gram150_run0 : Option (Grid 12) := box27686_21_gram150_run0Rows.map Grid.ofRows
private theorem box27686_21_gram150_run0_eq : (box27686_21_gram149_left.bind (run row27686Orientation.signs 7 0x80a3a051a041504154a1a471a341)) = box27686_21_gram150_run0 := by decide +kernel

private theorem box27686_21_gram150_run : box27686_21_gram149_left.bind (run row27686Orientation.signs 7 0x80a3a051a041504154a1a471a341) = box27686_21_gram150_run0 :=
  box27686_21_gram150_run0_eq

private def box27686_21_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram150_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram150_left : Option (Grid 12) := box27686_21_gram150_leftRows.map Grid.ofRows
private theorem box27686_21_gram150_left_eq : splitChild? row27686Orientation.signs box27686_21_gram150_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram150_left := by decide +kernel

private def box27686_21_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram150_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram150_right : Option (Grid 12) := box27686_21_gram150_rightRows.map Grid.ofRows
private theorem box27686_21_gram150_right_eq : splitChild? row27686Orientation.signs box27686_21_gram150_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram150_right := by decide +kernel

private def box27686_21_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram150_left.bind (run row27686Orientation.signs 12 0x98708091987087a380a391739073a3419740907343717031))).map Grid.toRows)
private def box27686_21_gram151_run0 : Option (Grid 12) := box27686_21_gram151_run0Rows.map Grid.ofRows
private theorem box27686_21_gram151_run0_eq : (box27686_21_gram150_left.bind (run row27686Orientation.signs 12 0x98708091987087a380a391739073a3419740907343717031)) = box27686_21_gram151_run0 := by decide +kernel

private theorem box27686_21_gram151_run : box27686_21_gram150_left.bind (run row27686Orientation.signs 12 0x98708091987087a380a391739073a3419740907343717031) = box27686_21_gram151_run0 :=
  box27686_21_gram151_run0_eq

private def box27686_21_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram151_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram151_left : Option (Grid 12) := box27686_21_gram151_leftRows.map Grid.ofRows
private theorem box27686_21_gram151_left_eq : splitChild? row27686Orientation.signs box27686_21_gram151_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram151_left := by decide +kernel

private def box27686_21_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram151_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram151_right : Option (Grid 12) := box27686_21_gram151_rightRows.map Grid.ofRows
private theorem box27686_21_gram151_right_eq : splitChild? row27686Orientation.signs box27686_21_gram151_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram151_right := by decide +kernel

private def box27686_21_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram151_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98398738073a3414031a4909870a940974087a380a3a9839073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram152_run0 : Option (Grid 12) := box27686_21_gram152_run0Rows.map Grid.ofRows
private theorem box27686_21_gram152_run0_eq : (box27686_21_gram151_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98398738073a3414031a4909870a940974087a380a3a9839073a471a37143717031)) = box27686_21_gram152_run0 := by decide +kernel

private theorem box27686_21_gram152_run : box27686_21_gram151_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98398738073a3414031a4909870a940974087a380a3a9839073a471a37143717031) = box27686_21_gram152_run0 :=
  box27686_21_gram152_run0_eq

def box27686_21_gram152 : Tree 12 := .close 20 0xa094a0848493a98398738073a3414031a4909870a940974087a380a3a9839073a471a37143717031
private theorem box27686_21_gram152_checked : box27686_21_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram151_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram152_run (by decide +kernel)

private def box27686_21_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram151_right.bind (run row27686Orientation.signs 10 0xa09790a4a094a983987087a380a3a471a3717031))).map Grid.toRows)
private def box27686_21_gram153_run0 : Option (Grid 12) := box27686_21_gram153_run0Rows.map Grid.ofRows
private theorem box27686_21_gram153_run0_eq : (box27686_21_gram151_right.bind (run row27686Orientation.signs 10 0xa09790a4a094a983987087a380a3a471a3717031)) = box27686_21_gram153_run0 := by decide +kernel

private theorem box27686_21_gram153_run : box27686_21_gram151_right.bind (run row27686Orientation.signs 10 0xa09790a4a094a983987087a380a3a471a3717031) = box27686_21_gram153_run0 :=
  box27686_21_gram153_run0_eq

def box27686_21_gram153 : Tree 12 := .close 10 0xa09790a4a094a983987087a380a3a471a3717031
private theorem box27686_21_gram153_checked : box27686_21_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram151_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram153_run (by decide +kernel)

def box27686_21_gram151 : Tree 12 := .split 12 0x98708091987087a380a391739073a3419740907343717031 1 7 (-150695091889020) box27686_21_gram152 box27686_21_gram153
private theorem box27686_21_gram151_checked : box27686_21_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram150_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram151_run box27686_21_gram151_left_eq box27686_21_gram151_right_eq box27686_21_gram152_checked box27686_21_gram153_checked

private def box27686_21_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram150_right.bind (run row27686Orientation.signs 7 0x987080919173974087a390737031))).map Grid.toRows)
private def box27686_21_gram154_run0 : Option (Grid 12) := box27686_21_gram154_run0Rows.map Grid.ofRows
private theorem box27686_21_gram154_run0_eq : (box27686_21_gram150_right.bind (run row27686Orientation.signs 7 0x987080919173974087a390737031)) = box27686_21_gram154_run0 := by decide +kernel

private theorem box27686_21_gram154_run : box27686_21_gram150_right.bind (run row27686Orientation.signs 7 0x987080919173974087a390737031) = box27686_21_gram154_run0 :=
  box27686_21_gram154_run0_eq

private def box27686_21_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram154_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram154_left : Option (Grid 12) := box27686_21_gram154_leftRows.map Grid.ofRows
private theorem box27686_21_gram154_left_eq : splitChild? row27686Orientation.signs box27686_21_gram154_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram154_left := by decide +kernel

private def box27686_21_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram154_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram154_right : Option (Grid 12) := box27686_21_gram154_rightRows.map Grid.ofRows
private theorem box27686_21_gram154_right_eq : splitChild? row27686Orientation.signs box27686_21_gram154_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram154_right := by decide +kernel

private def box27686_21_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram154_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98398738073a3414031a4909870974087a380a3a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram155_run0 : Option (Grid 12) := box27686_21_gram155_run0Rows.map Grid.ofRows
private theorem box27686_21_gram155_run0_eq : (box27686_21_gram154_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98398738073a3414031a4909870974087a380a3a983a0739073a471a37143717031)) = box27686_21_gram155_run0 := by decide +kernel

private theorem box27686_21_gram155_run : box27686_21_gram154_left.bind (run row27686Orientation.signs 20 0xa094a0848493a98398738073a3414031a4909870974087a380a3a983a0739073a471a37143717031) = box27686_21_gram155_run0 :=
  box27686_21_gram155_run0_eq

def box27686_21_gram155 : Tree 12 := .close 20 0xa094a0848493a98398738073a3414031a4909870974087a380a3a983a0739073a471a37143717031
private theorem box27686_21_gram155_checked : box27686_21_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram155_run (by decide +kernel)

private def box27686_21_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram154_right.bind (run row27686Orientation.signs 18 0x30a880a7a397a097a387a0948793a983907380739870a940974087a380a3a471a3717031))).map Grid.toRows)
private def box27686_21_gram156_run0 : Option (Grid 12) := box27686_21_gram156_run0Rows.map Grid.ofRows
private theorem box27686_21_gram156_run0_eq : (box27686_21_gram154_right.bind (run row27686Orientation.signs 18 0x30a880a7a397a097a387a0948793a983907380739870a940974087a380a3a471a3717031)) = box27686_21_gram156_run0 := by decide +kernel

private theorem box27686_21_gram156_run : box27686_21_gram154_right.bind (run row27686Orientation.signs 18 0x30a880a7a397a097a387a0948793a983907380739870a940974087a380a3a471a3717031) = box27686_21_gram156_run0 :=
  box27686_21_gram156_run0_eq

def box27686_21_gram156 : Tree 12 := .close 18 0x30a880a7a397a097a387a0948793a983907380739870a940974087a380a3a471a3717031
private theorem box27686_21_gram156_checked : box27686_21_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram156_run (by decide +kernel)

def box27686_21_gram154 : Tree 12 := .split 7 0x987080919173974087a390737031 1 7 (-150695091889020) box27686_21_gram155 box27686_21_gram156
private theorem box27686_21_gram154_checked : box27686_21_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram150_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram154_run box27686_21_gram154_left_eq box27686_21_gram154_right_eq box27686_21_gram155_checked box27686_21_gram156_checked

def box27686_21_gram150 : Tree 12 := .split 7 0x80a3a051a041504154a1a471a341 3 7 (-17591877666999) box27686_21_gram151 box27686_21_gram154
private theorem box27686_21_gram150_checked : box27686_21_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram149_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram150_run box27686_21_gram150_left_eq box27686_21_gram150_right_eq box27686_21_gram151_checked box27686_21_gram154_checked

private def box27686_21_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram149_right.bind (run row27686Orientation.signs 3 0xa051a3415073))).map Grid.toRows)
private def box27686_21_gram157_run0 : Option (Grid 12) := box27686_21_gram157_run0Rows.map Grid.ofRows
private theorem box27686_21_gram157_run0_eq : (box27686_21_gram149_right.bind (run row27686Orientation.signs 3 0xa051a3415073)) = box27686_21_gram157_run0 := by decide +kernel

private theorem box27686_21_gram157_run : box27686_21_gram149_right.bind (run row27686Orientation.signs 3 0xa051a3415073) = box27686_21_gram157_run0 :=
  box27686_21_gram157_run0_eq

private def box27686_21_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram157_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram157_left : Option (Grid 12) := box27686_21_gram157_leftRows.map Grid.ofRows
private theorem box27686_21_gram157_left_eq : splitChild? row27686Orientation.signs box27686_21_gram157_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram157_left := by decide +kernel

private def box27686_21_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram157_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram157_right : Option (Grid 12) := box27686_21_gram157_rightRows.map Grid.ofRows
private theorem box27686_21_gram157_right_eq : splitChild? row27686Orientation.signs box27686_21_gram157_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram157_right := by decide +kernel

private def box27686_21_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram157_left.bind (run row27686Orientation.signs 2 0xa04187a3))).map Grid.toRows)
private def box27686_21_gram158_run0 : Option (Grid 12) := box27686_21_gram158_run0Rows.map Grid.ofRows
private theorem box27686_21_gram158_run0_eq : (box27686_21_gram157_left.bind (run row27686Orientation.signs 2 0xa04187a3)) = box27686_21_gram158_run0 := by decide +kernel

private theorem box27686_21_gram158_run : box27686_21_gram157_left.bind (run row27686Orientation.signs 2 0xa04187a3) = box27686_21_gram158_run0 :=
  box27686_21_gram158_run0_eq

private def box27686_21_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram158_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram158_left : Option (Grid 12) := box27686_21_gram158_leftRows.map Grid.ofRows
private theorem box27686_21_gram158_left_eq : splitChild? row27686Orientation.signs box27686_21_gram158_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram158_left := by decide +kernel

private def box27686_21_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram158_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram158_right : Option (Grid 12) := box27686_21_gram158_rightRows.map Grid.ofRows
private theorem box27686_21_gram158_right_eq : splitChild? row27686Orientation.signs box27686_21_gram158_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram158_right := by decide +kernel

private def box27686_21_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram158_left.bind (run row27686Orientation.signs 29 0xa9b8ba98a9839873ba81a940b198a38787a38793b1939740b398a3878793987391739073a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram159_run0 : Option (Grid 12) := box27686_21_gram159_run0Rows.map Grid.ofRows
private theorem box27686_21_gram159_run0_eq : (box27686_21_gram158_left.bind (run row27686Orientation.signs 29 0xa9b8ba98a9839873ba81a940b198a38787a38793b1939740b398a3878793987391739073a04140319870974087a390738073a471a37143717031)) = box27686_21_gram159_run0 := by decide +kernel

private theorem box27686_21_gram159_run : box27686_21_gram158_left.bind (run row27686Orientation.signs 29 0xa9b8ba98a9839873ba81a940b198a38787a38793b1939740b398a3878793987391739073a04140319870974087a390738073a471a37143717031) = box27686_21_gram159_run0 :=
  box27686_21_gram159_run0_eq

def box27686_21_gram159 : Tree 12 := .close 29 0xa9b8ba98a9839873ba81a940b198a38787a38793b1939740b398a3878793987391739073a04140319870974087a390738073a471a37143717031
private theorem box27686_21_gram159_checked : box27686_21_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram159_run (by decide +kernel)

private def box27686_21_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram158_right.bind (run row27686Orientation.signs 25 0x40a9a9b8ba81a940b198b19398739173817390739740b39887939873a04140319870974087a380a39073a471a37143717031))).map Grid.toRows)
private def box27686_21_gram160_run0 : Option (Grid 12) := box27686_21_gram160_run0Rows.map Grid.ofRows
private theorem box27686_21_gram160_run0_eq : (box27686_21_gram158_right.bind (run row27686Orientation.signs 25 0x40a9a9b8ba81a940b198b19398739173817390739740b39887939873a04140319870974087a380a39073a471a37143717031)) = box27686_21_gram160_run0 := by decide +kernel

private theorem box27686_21_gram160_run : box27686_21_gram158_right.bind (run row27686Orientation.signs 25 0x40a9a9b8ba81a940b198b19398739173817390739740b39887939873a04140319870974087a380a39073a471a37143717031) = box27686_21_gram160_run0 :=
  box27686_21_gram160_run0_eq

def box27686_21_gram160 : Tree 12 := .close 25 0x40a9a9b8ba81a940b198b19398739173817390739740b39887939873a04140319870974087a380a39073a471a37143717031
private theorem box27686_21_gram160_checked : box27686_21_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram160_run (by decide +kernel)

def box27686_21_gram158 : Tree 12 := .split 2 0xa04187a3 1 7 (-150695091889020) box27686_21_gram159 box27686_21_gram160
private theorem box27686_21_gram158_checked : box27686_21_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram158_run box27686_21_gram158_left_eq box27686_21_gram158_right_eq box27686_21_gram159_checked box27686_21_gram160_checked

private def box27686_21_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram157_right.bind (run row27686Orientation.signs 12 0x879398709073807376539740213087a36371327175317031))).map Grid.toRows)
private def box27686_21_gram161_run0 : Option (Grid 12) := box27686_21_gram161_run0Rows.map Grid.ofRows
private theorem box27686_21_gram161_run0_eq : (box27686_21_gram157_right.bind (run row27686Orientation.signs 12 0x879398709073807376539740213087a36371327175317031)) = box27686_21_gram161_run0 := by decide +kernel

private theorem box27686_21_gram161_run : box27686_21_gram157_right.bind (run row27686Orientation.signs 12 0x879398709073807376539740213087a36371327175317031) = box27686_21_gram161_run0 :=
  box27686_21_gram161_run0_eq

private def box27686_21_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram161_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram161_left : Option (Grid 12) := box27686_21_gram161_leftRows.map Grid.ofRows
private theorem box27686_21_gram161_left_eq : splitChild? row27686Orientation.signs box27686_21_gram161_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram161_left := by decide +kernel

private def box27686_21_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram161_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram161_right : Option (Grid 12) := box27686_21_gram161_rightRows.map Grid.ofRows
private theorem box27686_21_gram161_right_eq : splitChild? row27686Orientation.signs box27686_21_gram161_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram161_right := by decide +kernel

private def box27686_21_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram161_left.bind (run row27686Orientation.signs 32 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219870974021306320321087a387932173607275a1a371437132717531703198703210))).map Grid.toRows)
private def box27686_21_gram162_run0 : Option (Grid 12) := box27686_21_gram162_run0Rows.map Grid.ofRows
private theorem box27686_21_gram162_run0_eq : (box27686_21_gram161_left.bind (run row27686Orientation.signs 32 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219870974021306320321087a387932173607275a1a371437132717531703198703210)) = box27686_21_gram162_run0 := by decide +kernel

private def box27686_21_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram162_run0.bind (run row27686Orientation.signs 26 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b57395738573765363219740213063203210))).map Grid.toRows)
private def box27686_21_gram162_run32 : Option (Grid 12) := box27686_21_gram162_run32Rows.map Grid.ofRows
private theorem box27686_21_gram162_run32_eq : (box27686_21_gram162_run0.bind (run row27686Orientation.signs 26 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b57395738573765363219740213063203210)) = box27686_21_gram162_run32 := by decide +kernel

private theorem box27686_21_gram162_run : box27686_21_gram161_left.bind (run row27686Orientation.signs 58 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219870974021306320321087a387932173607275a1a371437132717531703198703210) = box27686_21_gram162_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219870974021306320321087a387932173607275a1a371437132717531703198703210 box27686_21_gram162_run0_eq (box27686_21_gram162_run32_eq)

def box27686_21_gram162 : Tree 12 := .close 58 0x95b6b58686959685958398738573985386b985b995b8b59885a787a3879398739673b5739573857376536321974021306320321095b8b7a8b39885a76097a3878793987396738573907376535371403163219870974021306320321087a387932173607275a1a371437132717531703198703210
private theorem box27686_21_gram162_checked : box27686_21_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram162_run (by decide +kernel)

private def box27686_21_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram161_right.bind (run row27686Orientation.signs 24 0xa097a09440a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031987087a3a471a37143717031))).map Grid.toRows)
private def box27686_21_gram163_run0 : Option (Grid 12) := box27686_21_gram163_run0Rows.map Grid.ofRows
private theorem box27686_21_gram163_run0_eq : (box27686_21_gram161_right.bind (run row27686Orientation.signs 24 0xa097a09440a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031987087a3a471a37143717031)) = box27686_21_gram163_run0 := by decide +kernel

private theorem box27686_21_gram163_run : box27686_21_gram161_right.bind (run row27686Orientation.signs 24 0xa097a09440a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031987087a3a471a37143717031) = box27686_21_gram163_run0 :=
  box27686_21_gram163_run0_eq

def box27686_21_gram163 : Tree 12 := .close 24 0xa097a09440a9a9b8ba81a940b198b19398739173817390739740b39887939873a0414031987087a3a471a37143717031
private theorem box27686_21_gram163_checked : box27686_21_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram163_run (by decide +kernel)

def box27686_21_gram161 : Tree 12 := .split 12 0x879398709073807376539740213087a36371327175317031 1 7 (-150695091889020) box27686_21_gram162 box27686_21_gram163
private theorem box27686_21_gram161_checked : box27686_21_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram157_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram161_run box27686_21_gram161_left_eq box27686_21_gram161_right_eq box27686_21_gram162_checked box27686_21_gram163_checked

def box27686_21_gram157 : Tree 12 := .split 3 0xa051a3415073 3 7 (-17591877666999) box27686_21_gram158 box27686_21_gram161
private theorem box27686_21_gram157_checked : box27686_21_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram157_run box27686_21_gram157_left_eq box27686_21_gram157_right_eq box27686_21_gram158_checked box27686_21_gram161_checked

def box27686_21_gram149 : Tree 12 := .split 7 0x40319740a974a471437197417031 1 10 (139263774643868) box27686_21_gram150 box27686_21_gram157
private theorem box27686_21_gram149_checked : box27686_21_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram149_run box27686_21_gram149_left_eq box27686_21_gram149_right_eq box27686_21_gram150_checked box27686_21_gram157_checked

private def box27686_21_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram148_right.bind (run row27686Orientation.signs 3 0x403143719741))).map Grid.toRows)
private def box27686_21_gram164_run0 : Option (Grid 12) := box27686_21_gram164_run0Rows.map Grid.ofRows
private theorem box27686_21_gram164_run0_eq : (box27686_21_gram148_right.bind (run row27686Orientation.signs 3 0x403143719741)) = box27686_21_gram164_run0 := by decide +kernel

private theorem box27686_21_gram164_run : box27686_21_gram148_right.bind (run row27686Orientation.signs 3 0x403143719741) = box27686_21_gram164_run0 :=
  box27686_21_gram164_run0_eq

private def box27686_21_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram164_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram164_left : Option (Grid 12) := box27686_21_gram164_leftRows.map Grid.ofRows
private theorem box27686_21_gram164_left_eq : splitChild? row27686Orientation.signs box27686_21_gram164_run0 0 0 1 10 (139263774643868) false = box27686_21_gram164_left := by decide +kernel

private def box27686_21_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram164_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram164_right : Option (Grid 12) := box27686_21_gram164_rightRows.map Grid.ofRows
private theorem box27686_21_gram164_right_eq : splitChild? row27686Orientation.signs box27686_21_gram164_run0 0 0 1 10 (139263774643868) true = box27686_21_gram164_right := by decide +kernel

private theorem box27686_21_gram165_run : box27686_21_gram164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram164_left

private def box27686_21_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram164_left 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram165_left : Option (Grid 12) := box27686_21_gram165_leftRows.map Grid.ofRows
private theorem box27686_21_gram165_left_eq : splitChild? row27686Orientation.signs box27686_21_gram164_left 0 0 3 7 (-17591877666999) false = box27686_21_gram165_left := by decide +kernel

private def box27686_21_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram164_left 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram165_right : Option (Grid 12) := box27686_21_gram165_rightRows.map Grid.ofRows
private theorem box27686_21_gram165_right_eq : splitChild? row27686Orientation.signs box27686_21_gram164_left 0 0 3 7 (-17591877666999) true = box27686_21_gram165_right := by decide +kernel

private def box27686_21_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram165_left.bind (run row27686Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27686_21_gram166_run0 : Option (Grid 12) := box27686_21_gram166_run0Rows.map Grid.ofRows
private theorem box27686_21_gram166_run0_eq : (box27686_21_gram165_left.bind (run row27686Orientation.signs 1 0x9143)) = box27686_21_gram166_run0 := by decide +kernel

private theorem box27686_21_gram166_run : box27686_21_gram165_left.bind (run row27686Orientation.signs 1 0x9143) = box27686_21_gram166_run0 :=
  box27686_21_gram166_run0_eq

private def box27686_21_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram166_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram166_left : Option (Grid 12) := box27686_21_gram166_leftRows.map Grid.ofRows
private theorem box27686_21_gram166_left_eq : splitChild? row27686Orientation.signs box27686_21_gram166_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram166_left := by decide +kernel

private def box27686_21_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram166_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram166_right : Option (Grid 12) := box27686_21_gram166_rightRows.map Grid.ofRows
private theorem box27686_21_gram166_right_eq : splitChild? row27686Orientation.signs box27686_21_gram166_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram166_right := by decide +kernel

private def box27686_21_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram166_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_21_gram167_run0 : Option (Grid 12) := box27686_21_gram167_run0Rows.map Grid.ofRows
private theorem box27686_21_gram167_run0_eq : (box27686_21_gram166_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_21_gram167_run0 := by decide +kernel

private theorem box27686_21_gram167_run : box27686_21_gram166_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_21_gram167_run0 :=
  box27686_21_gram167_run0_eq

def box27686_21_gram167 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_21_gram167_checked : box27686_21_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram167_run (by decide +kernel)

private def box27686_21_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram166_right.bind (run row27686Orientation.signs 10 0x73a8879398719740914087a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram168_run0 : Option (Grid 12) := box27686_21_gram168_run0Rows.map Grid.ofRows
private theorem box27686_21_gram168_run0_eq : (box27686_21_gram166_right.bind (run row27686Orientation.signs 10 0x73a8879398719740914087a39143a37143717031)) = box27686_21_gram168_run0 := by decide +kernel

private theorem box27686_21_gram168_run : box27686_21_gram166_right.bind (run row27686Orientation.signs 10 0x73a8879398719740914087a39143a37143717031) = box27686_21_gram168_run0 :=
  box27686_21_gram168_run0_eq

def box27686_21_gram168 : Tree 12 := .close 10 0x73a8879398719740914087a39143a37143717031
private theorem box27686_21_gram168_checked : box27686_21_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram168_run (by decide +kernel)

def box27686_21_gram166 : Tree 12 := .split 1 0x9143 1 7 (-127832457398718) box27686_21_gram167 box27686_21_gram168
private theorem box27686_21_gram166_checked : box27686_21_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram165_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram166_run box27686_21_gram166_left_eq box27686_21_gram166_right_eq box27686_21_gram167_checked box27686_21_gram168_checked

private def box27686_21_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram165_right.bind (run row27686Orientation.signs 6 0x91739740914087a3a3717031))).map Grid.toRows)
private def box27686_21_gram169_run0 : Option (Grid 12) := box27686_21_gram169_run0Rows.map Grid.ofRows
private theorem box27686_21_gram169_run0_eq : (box27686_21_gram165_right.bind (run row27686Orientation.signs 6 0x91739740914087a3a3717031)) = box27686_21_gram169_run0 := by decide +kernel

private theorem box27686_21_gram169_run : box27686_21_gram165_right.bind (run row27686Orientation.signs 6 0x91739740914087a3a3717031) = box27686_21_gram169_run0 :=
  box27686_21_gram169_run0_eq

private def box27686_21_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram169_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram169_left : Option (Grid 12) := box27686_21_gram169_leftRows.map Grid.ofRows
private theorem box27686_21_gram169_left_eq : splitChild? row27686Orientation.signs box27686_21_gram169_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram169_left := by decide +kernel

private def box27686_21_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram169_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram169_right : Option (Grid 12) := box27686_21_gram169_rightRows.map Grid.ofRows
private theorem box27686_21_gram169_right_eq : splitChild? row27686Orientation.signs box27686_21_gram169_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram169_right := by decide +kernel

private def box27686_21_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram169_left.bind (run row27686Orientation.signs 9 0x73a887939871974087a391739073a3717031))).map Grid.toRows)
private def box27686_21_gram170_run0 : Option (Grid 12) := box27686_21_gram170_run0Rows.map Grid.ofRows
private theorem box27686_21_gram170_run0_eq : (box27686_21_gram169_left.bind (run row27686Orientation.signs 9 0x73a887939871974087a391739073a3717031)) = box27686_21_gram170_run0 := by decide +kernel

private theorem box27686_21_gram170_run : box27686_21_gram169_left.bind (run row27686Orientation.signs 9 0x73a887939871974087a391739073a3717031) = box27686_21_gram170_run0 :=
  box27686_21_gram170_run0_eq

def box27686_21_gram170 : Tree 12 := .close 9 0x73a887939871974087a391739073a3717031
private theorem box27686_21_gram170_checked : box27686_21_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram169_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram170_run (by decide +kernel)

private def box27686_21_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram169_right.bind (run row27686Orientation.signs 32 0xa094a08480a38493a983a0839873a0738073a37143717031a490a94073a88793a98398409740907380738471a0414031974084a787a387938493a0739871a471a37143717031))).map Grid.toRows)
private def box27686_21_gram171_run0 : Option (Grid 12) := box27686_21_gram171_run0Rows.map Grid.ofRows
private theorem box27686_21_gram171_run0_eq : (box27686_21_gram169_right.bind (run row27686Orientation.signs 32 0xa094a08480a38493a983a0839873a0738073a37143717031a490a94073a88793a98398409740907380738471a0414031974084a787a387938493a0739871a471a37143717031)) = box27686_21_gram171_run0 := by decide +kernel

private def box27686_21_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram171_run0.bind (run row27686Orientation.signs 3 0xa094a08480a3))).map Grid.toRows)
private def box27686_21_gram171_run32 : Option (Grid 12) := box27686_21_gram171_run32Rows.map Grid.ofRows
private theorem box27686_21_gram171_run32_eq : (box27686_21_gram171_run0.bind (run row27686Orientation.signs 3 0xa094a08480a3)) = box27686_21_gram171_run32 := by decide +kernel

private theorem box27686_21_gram171_run : box27686_21_gram169_right.bind (run row27686Orientation.signs 35 0xa094a08480a38493a983a0839873a0738073a37143717031a490a94073a88793a98398409740907380738471a0414031974084a787a387938493a0739871a471a37143717031) = box27686_21_gram171_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa094a08480a38493a983a0839873a0738073a37143717031a490a94073a88793a98398409740907380738471a0414031974084a787a387938493a0739871a471a37143717031 box27686_21_gram171_run0_eq (box27686_21_gram171_run32_eq)

def box27686_21_gram171 : Tree 12 := .close 35 0xa094a08480a38493a983a0839873a0738073a37143717031a490a94073a88793a98398409740907380738471a0414031974084a787a387938493a0739871a471a37143717031
private theorem box27686_21_gram171_checked : box27686_21_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram171_run (by decide +kernel)

def box27686_21_gram169 : Tree 12 := .split 6 0x91739740914087a3a3717031 1 7 (-127832457398718) box27686_21_gram170 box27686_21_gram171
private theorem box27686_21_gram169_checked : box27686_21_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram169_run box27686_21_gram169_left_eq box27686_21_gram169_right_eq box27686_21_gram170_checked box27686_21_gram171_checked

def box27686_21_gram165 : Tree 12 := .split 0 0x0 3 7 (-17591877666999) box27686_21_gram166 box27686_21_gram169
private theorem box27686_21_gram165_checked : box27686_21_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram165_run box27686_21_gram165_left_eq box27686_21_gram165_right_eq box27686_21_gram166_checked box27686_21_gram169_checked

private def box27686_21_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram164_right.bind (run row27686Orientation.signs 3 0xa051a341a471))).map Grid.toRows)
private def box27686_21_gram172_run0 : Option (Grid 12) := box27686_21_gram172_run0Rows.map Grid.ofRows
private theorem box27686_21_gram172_run0_eq : (box27686_21_gram164_right.bind (run row27686Orientation.signs 3 0xa051a341a471)) = box27686_21_gram172_run0 := by decide +kernel

private theorem box27686_21_gram172_run : box27686_21_gram164_right.bind (run row27686Orientation.signs 3 0xa051a341a471) = box27686_21_gram172_run0 :=
  box27686_21_gram172_run0_eq

private def box27686_21_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram172_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram172_left : Option (Grid 12) := box27686_21_gram172_leftRows.map Grid.ofRows
private theorem box27686_21_gram172_left_eq : splitChild? row27686Orientation.signs box27686_21_gram172_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram172_left := by decide +kernel

private def box27686_21_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram172_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram172_right : Option (Grid 12) := box27686_21_gram172_rightRows.map Grid.ofRows
private theorem box27686_21_gram172_right_eq : splitChild? row27686Orientation.signs box27686_21_gram172_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram172_right := by decide +kernel

private def box27686_21_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram172_left.bind (run row27686Orientation.signs 9 0x8793849398719740914087a3914343717031))).map Grid.toRows)
private def box27686_21_gram173_run0 : Option (Grid 12) := box27686_21_gram173_run0Rows.map Grid.ofRows
private theorem box27686_21_gram173_run0_eq : (box27686_21_gram172_left.bind (run row27686Orientation.signs 9 0x8793849398719740914087a3914343717031)) = box27686_21_gram173_run0 := by decide +kernel

private theorem box27686_21_gram173_run : box27686_21_gram172_left.bind (run row27686Orientation.signs 9 0x8793849398719740914087a3914343717031) = box27686_21_gram173_run0 :=
  box27686_21_gram173_run0_eq

private def box27686_21_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram173_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram173_left : Option (Grid 12) := box27686_21_gram173_leftRows.map Grid.ofRows
private theorem box27686_21_gram173_left_eq : splitChild? row27686Orientation.signs box27686_21_gram173_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram173_left := by decide +kernel

private def box27686_21_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram173_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram173_right : Option (Grid 12) := box27686_21_gram173_rightRows.map Grid.ofRows
private theorem box27686_21_gram173_right_eq : splitChild? row27686Orientation.signs box27686_21_gram173_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram173_right := by decide +kernel

private def box27686_21_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram173_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a380a3b573b3a9a9b8b7a88091ba81b781a940b1988793b1939873917381739740b3988793a97398739073a04140319840974087a3807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_21_gram174_run0 : Option (Grid 12) := box27686_21_gram174_run0Rows.map Grid.ofRows
private theorem box27686_21_gram174_run0_eq : (box27686_21_gram173_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a380a3b573b3a9a9b8b7a88091ba81b781a940b1988793b1939873917381739740b3988793a97398739073a04140319840974087a3807375a1a4718471a37143717031)) = box27686_21_gram174_run0 := by decide +kernel

private def box27686_21_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram174_run0.bind (run row27686Orientation.signs 7 0x803181b991b8b1a5917497a380a3))).map Grid.toRows)
private def box27686_21_gram174_run32 : Option (Grid 12) := box27686_21_gram174_run32Rows.map Grid.ofRows
private theorem box27686_21_gram174_run32_eq : (box27686_21_gram174_run0.bind (run row27686Orientation.signs 7 0x803181b991b8b1a5917497a380a3)) = box27686_21_gram174_run32 := by decide +kernel

private theorem box27686_21_gram174_run : box27686_21_gram173_left.bind (run row27686Orientation.signs 39 0x803181b991b8b1a5917497a380a3b573b3a9a9b8b7a88091ba81b781a940b1988793b1939873917381739740b3988793a97398739073a04140319840974087a3807375a1a4718471a37143717031) = box27686_21_gram174_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x803181b991b8b1a5917497a380a3b573b3a9a9b8b7a88091ba81b781a940b1988793b1939873917381739740b3988793a97398739073a04140319840974087a3807375a1a4718471a37143717031 box27686_21_gram174_run0_eq (box27686_21_gram174_run32_eq)

def box27686_21_gram174 : Tree 12 := .close 39 0x803181b991b8b1a5917497a380a3b573b3a9a9b8b7a88091ba81b781a940b1988793b1939873917381739740b3988793a97398739073a04140319840974087a3807375a1a4718471a37143717031
private theorem box27686_21_gram174_checked : box27686_21_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram174_run (by decide +kernel)

private def box27686_21_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram173_right.bind (run row27686Orientation.signs 32 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a97398735273917381739740b39875a38793987340313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_21_gram175_run0 : Option (Grid 12) := box27686_21_gram175_run0Rows.map Grid.ofRows
private theorem box27686_21_gram175_run0_eq : (box27686_21_gram173_right.bind (run row27686Orientation.signs 32 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a97398735273917381739740b39875a38793987340313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031)) = box27686_21_gram175_run0 := by decide +kernel

private def box27686_21_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram175_run0.bind (run row27686Orientation.signs 13 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81))).map Grid.toRows)
private def box27686_21_gram175_run32 : Option (Grid 12) := box27686_21_gram175_run32Rows.map Grid.ofRows
private theorem box27686_21_gram175_run32_eq : (box27686_21_gram175_run0.bind (run row27686Orientation.signs 13 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81)) = box27686_21_gram175_run32 := by decide +kernel

private theorem box27686_21_gram175_run : box27686_21_gram173_right.bind (run row27686Orientation.signs 45 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a97398735273917381739740b39875a38793987340313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031) = box27686_21_gram175_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a97398735273917381739740b39875a38793987340313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031 box27686_21_gram175_run0_eq (box27686_21_gram175_run32_eq)

def box27686_21_gram175 : Tree 12 := .close 45 0x98b1b1a5b573b732b397b26597a3b783b573b3a9a9b8b7a8ba81b781b1988793b193a97398735273917381739740b39875a38793987340313270a9409840974087a380a38493a973a0739073807375a1a4718471a37143717031
private theorem box27686_21_gram175_checked : box27686_21_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram173_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram175_run (by decide +kernel)

def box27686_21_gram173 : Tree 12 := .split 9 0x8793849398719740914087a3914343717031 1 7 (-127832457398718) box27686_21_gram174 box27686_21_gram175
private theorem box27686_21_gram173_checked : box27686_21_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram173_run box27686_21_gram173_left_eq box27686_21_gram173_right_eq box27686_21_gram174_checked box27686_21_gram175_checked

private def box27686_21_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram172_right.bind (run row27686Orientation.signs 5 0x80919173974087a37031))).map Grid.toRows)
private def box27686_21_gram176_run0 : Option (Grid 12) := box27686_21_gram176_run0Rows.map Grid.ofRows
private theorem box27686_21_gram176_run0_eq : (box27686_21_gram172_right.bind (run row27686Orientation.signs 5 0x80919173974087a37031)) = box27686_21_gram176_run0 := by decide +kernel

private theorem box27686_21_gram176_run : box27686_21_gram172_right.bind (run row27686Orientation.signs 5 0x80919173974087a37031) = box27686_21_gram176_run0 :=
  box27686_21_gram176_run0_eq

private def box27686_21_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram176_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram176_left : Option (Grid 12) := box27686_21_gram176_leftRows.map Grid.ofRows
private theorem box27686_21_gram176_left_eq : splitChild? row27686Orientation.signs box27686_21_gram176_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram176_left := by decide +kernel

private def box27686_21_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram176_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram176_right : Option (Grid 12) := box27686_21_gram176_rightRows.map Grid.ofRows
private theorem box27686_21_gram176_right_eq : splitChild? row27686Orientation.signs box27686_21_gram176_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram176_right := by decide +kernel

private def box27686_21_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram176_left.bind (run row27686Orientation.signs 30 0x52b6b265b273b753b397b573b7a8ba81b781b198b19391738173b39875a3879398735273537198703270974087a387939073807375a19871a3717031))).map Grid.toRows)
private def box27686_21_gram177_run0 : Option (Grid 12) := box27686_21_gram177_run0Rows.map Grid.ofRows
private theorem box27686_21_gram177_run0_eq : (box27686_21_gram176_left.bind (run row27686Orientation.signs 30 0x52b6b265b273b753b397b573b7a8ba81b781b198b19391738173b39875a3879398735273537198703270974087a387939073807375a19871a3717031)) = box27686_21_gram177_run0 := by decide +kernel

private theorem box27686_21_gram177_run : box27686_21_gram176_left.bind (run row27686Orientation.signs 30 0x52b6b265b273b753b397b573b7a8ba81b781b198b19391738173b39875a3879398735273537198703270974087a387939073807375a19871a3717031) = box27686_21_gram177_run0 :=
  box27686_21_gram177_run0_eq

def box27686_21_gram177 : Tree 12 := .close 30 0x52b6b265b273b753b397b573b7a8ba81b781b198b19391738173b39875a3879398735273537198703270974087a387939073807375a19871a3717031
private theorem box27686_21_gram177_checked : box27686_21_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram176_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram177_run (by decide +kernel)

private def box27686_21_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram176_right.bind (run row27686Orientation.signs 22 0xb19397409140b39887939873917390739840974084714031327087a384938073507375a19871a37143717031))).map Grid.toRows)
private def box27686_21_gram178_run0 : Option (Grid 12) := box27686_21_gram178_run0Rows.map Grid.ofRows
private theorem box27686_21_gram178_run0_eq : (box27686_21_gram176_right.bind (run row27686Orientation.signs 22 0xb19397409140b39887939873917390739840974084714031327087a384938073507375a19871a37143717031)) = box27686_21_gram178_run0 := by decide +kernel

private theorem box27686_21_gram178_run : box27686_21_gram176_right.bind (run row27686Orientation.signs 22 0xb19397409140b39887939873917390739840974084714031327087a384938073507375a19871a37143717031) = box27686_21_gram178_run0 :=
  box27686_21_gram178_run0_eq

private def box27686_21_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram178_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram178_left : Option (Grid 12) := box27686_21_gram178_leftRows.map Grid.ofRows
private theorem box27686_21_gram178_left_eq : splitChild? row27686Orientation.signs box27686_21_gram178_run0 0 0 1 10 (150695091889019) false = box27686_21_gram178_left := by decide +kernel

private def box27686_21_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram178_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram178_right : Option (Grid 12) := box27686_21_gram178_rightRows.map Grid.ofRows
private theorem box27686_21_gram178_right_eq : splitChild? row27686Orientation.signs box27686_21_gram178_run0 0 0 1 10 (150695091889019) true = box27686_21_gram178_right := by decide +kernel

private def box27686_21_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram178_left.bind (run row27686Orientation.signs 28 0xb7535372b562b73252b6b265b573b273b3a9a9b8b7a8ba81b781b198b193b39898738173a94087a3a98352735371a341a04175a1a471a051))).map Grid.toRows)
private def box27686_21_gram179_run0 : Option (Grid 12) := box27686_21_gram179_run0Rows.map Grid.ofRows
private theorem box27686_21_gram179_run0_eq : (box27686_21_gram178_left.bind (run row27686Orientation.signs 28 0xb7535372b562b73252b6b265b573b273b3a9a9b8b7a8ba81b781b198b193b39898738173a94087a3a98352735371a341a04175a1a471a051)) = box27686_21_gram179_run0 := by decide +kernel

private theorem box27686_21_gram179_run : box27686_21_gram178_left.bind (run row27686Orientation.signs 28 0xb7535372b562b73252b6b265b573b273b3a9a9b8b7a8ba81b781b198b193b39898738173a94087a3a98352735371a341a04175a1a471a051) = box27686_21_gram179_run0 :=
  box27686_21_gram179_run0_eq

def box27686_21_gram179 : Tree 12 := .close 28 0xb7535372b562b73252b6b265b573b273b3a9a9b8b7a8ba81b781b198b193b39898738173a94087a3a98352735371a341a04175a1a471a051
private theorem box27686_21_gram179_checked : box27686_21_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram178_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram179_run (by decide +kernel)

private def box27686_21_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram178_right.bind (run row27686Orientation.signs 20 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198a983987387a3527375a1a471a371a051a041))).map Grid.toRows)
private def box27686_21_gram180_run0 : Option (Grid 12) := box27686_21_gram180_run0Rows.map Grid.ofRows
private theorem box27686_21_gram180_run0_eq : (box27686_21_gram178_right.bind (run row27686Orientation.signs 20 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198a983987387a3527375a1a471a371a051a041)) = box27686_21_gram180_run0 := by decide +kernel

private theorem box27686_21_gram180_run : box27686_21_gram178_right.bind (run row27686Orientation.signs 20 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198a983987387a3527375a1a471a371a051a041) = box27686_21_gram180_run0 :=
  box27686_21_gram180_run0_eq

def box27686_21_gram180 : Tree 12 := .close 20 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198a983987387a3527375a1a471a371a051a041
private theorem box27686_21_gram180_checked : box27686_21_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram178_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram180_run (by decide +kernel)

def box27686_21_gram178 : Tree 12 := .split 22 0xb19397409140b39887939873917390739840974084714031327087a384938073507375a19871a37143717031 1 10 (150695091889019) box27686_21_gram179 box27686_21_gram180
private theorem box27686_21_gram178_checked : box27686_21_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram176_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram178_run box27686_21_gram178_left_eq box27686_21_gram178_right_eq box27686_21_gram179_checked box27686_21_gram180_checked

def box27686_21_gram176 : Tree 12 := .split 5 0x80919173974087a37031 1 7 (-127832457398718) box27686_21_gram177 box27686_21_gram178
private theorem box27686_21_gram176_checked : box27686_21_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram176_run box27686_21_gram176_left_eq box27686_21_gram176_right_eq box27686_21_gram177_checked box27686_21_gram178_checked

def box27686_21_gram172 : Tree 12 := .split 3 0xa051a341a471 3 7 (-17591877666999) box27686_21_gram173 box27686_21_gram176
private theorem box27686_21_gram172_checked : box27686_21_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram172_run box27686_21_gram172_left_eq box27686_21_gram172_right_eq box27686_21_gram173_checked box27686_21_gram176_checked

def box27686_21_gram164 : Tree 12 := .split 3 0x403143719741 1 10 (139263774643868) box27686_21_gram165 box27686_21_gram172
private theorem box27686_21_gram164_checked : box27686_21_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram164_run box27686_21_gram164_left_eq box27686_21_gram164_right_eq box27686_21_gram165_checked box27686_21_gram172_checked

def box27686_21_gram148 : Tree 12 := .split 3 0x4375547175a3 1 7 (-139263774643869) box27686_21_gram149 box27686_21_gram164
theorem box27686_21_gram148_checked : box27686_21_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram148_run box27686_21_gram148_left_eq box27686_21_gram148_right_eq box27686_21_gram149_checked box27686_21_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
