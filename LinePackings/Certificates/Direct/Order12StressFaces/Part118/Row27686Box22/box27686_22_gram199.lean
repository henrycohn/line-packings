module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram149_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_22_gram199_run0 : Option (Grid 12) := box27686_22_gram199_run0Rows.map Grid.ofRows
private theorem box27686_22_gram199_run0_eq : (box27686_22_gram149_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_22_gram199_run0 := by decide +kernel

private theorem box27686_22_gram199_run : box27686_22_gram149_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_22_gram199_run0 :=
  box27686_22_gram199_run0_eq

private def box27686_22_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram199_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram199_left : Option (Grid 12) := box27686_22_gram199_leftRows.map Grid.ofRows
private theorem box27686_22_gram199_left_eq : splitChild? row27686Orientation.signs box27686_22_gram199_run0 0 0 1 10 (139583736444561) false = box27686_22_gram199_left := by decide +kernel

private def box27686_22_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram199_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram199_right : Option (Grid 12) := box27686_22_gram199_rightRows.map Grid.ofRows
private theorem box27686_22_gram199_right_eq : splitChild? row27686Orientation.signs box27686_22_gram199_run0 0 0 1 10 (139583736444561) true = box27686_22_gram199_right := by decide +kernel

private def box27686_22_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram199_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_22_gram200_run0 : Option (Grid 12) := box27686_22_gram200_run0Rows.map Grid.ofRows
private theorem box27686_22_gram200_run0_eq : (box27686_22_gram199_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_22_gram200_run0 := by decide +kernel

private theorem box27686_22_gram200_run : box27686_22_gram199_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_22_gram200_run0 :=
  box27686_22_gram200_run0_eq

private def box27686_22_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram200_run0 0 0 1 7 (-139549281893457) false).map Grid.toRows)
private def box27686_22_gram200_left : Option (Grid 12) := box27686_22_gram200_leftRows.map Grid.ofRows
private theorem box27686_22_gram200_left_eq : splitChild? row27686Orientation.signs box27686_22_gram200_run0 0 0 1 7 (-139549281893457) false = box27686_22_gram200_left := by decide +kernel

private def box27686_22_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram200_run0 0 0 1 7 (-139549281893457) true).map Grid.toRows)
private def box27686_22_gram200_right : Option (Grid 12) := box27686_22_gram200_rightRows.map Grid.ofRows
private theorem box27686_22_gram200_right_eq : splitChild? row27686Orientation.signs box27686_22_gram200_run0 0 0 1 7 (-139549281893457) true = box27686_22_gram200_right := by decide +kernel

private def box27686_22_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram200_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031))).map Grid.toRows)
private def box27686_22_gram201_run0 : Option (Grid 12) := box27686_22_gram201_run0Rows.map Grid.ofRows
private theorem box27686_22_gram201_run0_eq : (box27686_22_gram200_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031)) = box27686_22_gram201_run0 := by decide +kernel

private theorem box27686_22_gram201_run : box27686_22_gram200_left.bind (run row27686Orientation.signs 6 0x87a3a051a3415073a4717031) = box27686_22_gram201_run0 :=
  box27686_22_gram201_run0_eq

private def box27686_22_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram201_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram201_left : Option (Grid 12) := box27686_22_gram201_leftRows.map Grid.ofRows
private theorem box27686_22_gram201_left_eq : splitChild? row27686Orientation.signs box27686_22_gram201_run0 0 0 3 7 (6571999275863) false = box27686_22_gram201_left := by decide +kernel

private def box27686_22_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram201_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram201_right : Option (Grid 12) := box27686_22_gram201_rightRows.map Grid.ofRows
private theorem box27686_22_gram201_right_eq : splitChild? row27686Orientation.signs box27686_22_gram201_run0 0 0 3 7 (6571999275863) true = box27686_22_gram201_right := by decide +kernel

private def box27686_22_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram201_left.bind (run row27686Orientation.signs 10 0x879398709740907380734031974087a343717031))).map Grid.toRows)
private def box27686_22_gram202_run0 : Option (Grid 12) := box27686_22_gram202_run0Rows.map Grid.ofRows
private theorem box27686_22_gram202_run0_eq : (box27686_22_gram201_left.bind (run row27686Orientation.signs 10 0x879398709740907380734031974087a343717031)) = box27686_22_gram202_run0 := by decide +kernel

private theorem box27686_22_gram202_run : box27686_22_gram201_left.bind (run row27686Orientation.signs 10 0x879398709740907380734031974087a343717031) = box27686_22_gram202_run0 :=
  box27686_22_gram202_run0_eq

private def box27686_22_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram202_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram202_left : Option (Grid 12) := box27686_22_gram202_leftRows.map Grid.ofRows
private theorem box27686_22_gram202_left_eq : splitChild? row27686Orientation.signs box27686_22_gram202_run0 0 0 1 10 (128174959840615) false = box27686_22_gram202_left := by decide +kernel

private def box27686_22_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram202_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram202_right : Option (Grid 12) := box27686_22_gram202_rightRows.map Grid.ofRows
private theorem box27686_22_gram202_right_eq : splitChild? row27686Orientation.signs box27686_22_gram202_run0 0 0 1 10 (128174959840615) true = box27686_22_gram202_right := by decide +kernel

private def box27686_22_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram202_left.bind (run row27686Orientation.signs 15 0xa094a983a073a341a4909870a94087a38793a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_22_gram203_run0 : Option (Grid 12) := box27686_22_gram203_run0Rows.map Grid.ofRows
private theorem box27686_22_gram203_run0_eq : (box27686_22_gram202_left.bind (run row27686Orientation.signs 15 0xa094a983a073a341a4909870a94087a38793a983a073a471a051a3419870)) = box27686_22_gram203_run0 := by decide +kernel

private theorem box27686_22_gram203_run : box27686_22_gram202_left.bind (run row27686Orientation.signs 15 0xa094a983a073a341a4909870a94087a38793a983a073a471a051a3419870) = box27686_22_gram203_run0 :=
  box27686_22_gram203_run0_eq

def box27686_22_gram203 : Tree 12 := .close 15 0xa094a983a073a341a4909870a94087a38793a983a073a471a051a3419870
private theorem box27686_22_gram203_checked : box27686_22_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram203_run (by decide +kernel)

private def box27686_22_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram202_right.bind (run row27686Orientation.signs 8 0x987080a787939870807387a3a051a341))).map Grid.toRows)
private def box27686_22_gram204_run0 : Option (Grid 12) := box27686_22_gram204_run0Rows.map Grid.ofRows
private theorem box27686_22_gram204_run0_eq : (box27686_22_gram202_right.bind (run row27686Orientation.signs 8 0x987080a787939870807387a3a051a341)) = box27686_22_gram204_run0 := by decide +kernel

private theorem box27686_22_gram204_run : box27686_22_gram202_right.bind (run row27686Orientation.signs 8 0x987080a787939870807387a3a051a341) = box27686_22_gram204_run0 :=
  box27686_22_gram204_run0_eq

private def box27686_22_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram204_run0 0 0 1 7 (-150940831221851) false).map Grid.toRows)
private def box27686_22_gram204_left : Option (Grid 12) := box27686_22_gram204_leftRows.map Grid.ofRows
private theorem box27686_22_gram204_left_eq : splitChild? row27686Orientation.signs box27686_22_gram204_run0 0 0 1 7 (-150940831221851) false = box27686_22_gram204_left := by decide +kernel

private def box27686_22_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram204_run0 0 0 1 7 (-150940831221851) true).map Grid.toRows)
private def box27686_22_gram204_right : Option (Grid 12) := box27686_22_gram204_rightRows.map Grid.ofRows
private theorem box27686_22_gram204_right_eq : splitChild? row27686Orientation.signs box27686_22_gram204_run0 0 0 1 7 (-150940831221851) true = box27686_22_gram204_right := by decide +kernel

private def box27686_22_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram204_left.bind (run row27686Orientation.signs 9 0x80a7a094a9839073807340a1a471a3717031))).map Grid.toRows)
private def box27686_22_gram205_run0 : Option (Grid 12) := box27686_22_gram205_run0Rows.map Grid.ofRows
private theorem box27686_22_gram205_run0_eq : (box27686_22_gram204_left.bind (run row27686Orientation.signs 9 0x80a7a094a9839073807340a1a471a3717031)) = box27686_22_gram205_run0 := by decide +kernel

private theorem box27686_22_gram205_run : box27686_22_gram204_left.bind (run row27686Orientation.signs 9 0x80a7a094a9839073807340a1a471a3717031) = box27686_22_gram205_run0 :=
  box27686_22_gram205_run0_eq

def box27686_22_gram205 : Tree 12 := .close 9 0x80a7a094a9839073807340a1a471a3717031
private theorem box27686_22_gram205_checked : box27686_22_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram205_run (by decide +kernel)

private def box27686_22_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram204_right.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371))).map Grid.toRows)
private def box27686_22_gram206_run0 : Option (Grid 12) := box27686_22_gram206_run0Rows.map Grid.ofRows
private theorem box27686_22_gram206_run0_eq : (box27686_22_gram204_right.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371)) = box27686_22_gram206_run0 := by decide +kernel

private theorem box27686_22_gram206_run : box27686_22_gram204_right.bind (run row27686Orientation.signs 5 0xa094a983a073a471a371) = box27686_22_gram206_run0 :=
  box27686_22_gram206_run0_eq

def box27686_22_gram206 : Tree 12 := .close 5 0xa094a983a073a471a371
private theorem box27686_22_gram206_checked : box27686_22_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram206_run (by decide +kernel)

def box27686_22_gram204 : Tree 12 := .split 8 0x987080a787939870807387a3a051a341 1 7 (-150940831221851) box27686_22_gram205 box27686_22_gram206
private theorem box27686_22_gram204_checked : box27686_22_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram202_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram204_run box27686_22_gram204_left_eq box27686_22_gram204_right_eq box27686_22_gram205_checked box27686_22_gram206_checked

def box27686_22_gram202 : Tree 12 := .split 10 0x879398709740907380734031974087a343717031 1 10 (128174959840615) box27686_22_gram203 box27686_22_gram204
private theorem box27686_22_gram202_checked : box27686_22_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram201_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram202_run box27686_22_gram202_left_eq box27686_22_gram202_right_eq box27686_22_gram203_checked box27686_22_gram204_checked

private def box27686_22_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram201_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031))).map Grid.toRows)
private def box27686_22_gram207_run0 : Option (Grid 12) := box27686_22_gram207_run0Rows.map Grid.ofRows
private theorem box27686_22_gram207_run0_eq : (box27686_22_gram201_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031)) = box27686_22_gram207_run0 := by decide +kernel

private theorem box27686_22_gram207_run : box27686_22_gram201_right.bind (run row27686Orientation.signs 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031) = box27686_22_gram207_run0 :=
  box27686_22_gram207_run0_eq

def box27686_22_gram207 : Tree 12 := .close 17 0x73a887939870974087a3879390738073a34140319870a370974087a3807343717031
private theorem box27686_22_gram207_checked : box27686_22_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram207_run (by decide +kernel)

def box27686_22_gram201 : Tree 12 := .split 6 0x87a3a051a3415073a4717031 3 7 (6571999275863) box27686_22_gram202 box27686_22_gram207
private theorem box27686_22_gram201_checked : box27686_22_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram201_run box27686_22_gram201_left_eq box27686_22_gram201_right_eq box27686_22_gram202_checked box27686_22_gram207_checked

private def box27686_22_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram200_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_22_gram208_run0 : Option (Grid 12) := box27686_22_gram208_run0Rows.map Grid.ofRows
private theorem box27686_22_gram208_run0_eq : (box27686_22_gram200_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_22_gram208_run0 := by decide +kernel

private theorem box27686_22_gram208_run : box27686_22_gram200_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_22_gram208_run0 :=
  box27686_22_gram208_run0_eq

private def box27686_22_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram208_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram208_left : Option (Grid 12) := box27686_22_gram208_leftRows.map Grid.ofRows
private theorem box27686_22_gram208_left_eq : splitChild? row27686Orientation.signs box27686_22_gram208_run0 0 0 3 7 (6571999275863) false = box27686_22_gram208_left := by decide +kernel

private def box27686_22_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram208_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram208_right : Option (Grid 12) := box27686_22_gram208_rightRows.map Grid.ofRows
private theorem box27686_22_gram208_right_eq : splitChild? row27686Orientation.signs box27686_22_gram208_run0 0 0 3 7 (6571999275863) true = box27686_22_gram208_right := by decide +kernel

private def box27686_22_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram208_left.bind (run row27686Orientation.signs 9 0x907397409173907397404031507343717031))).map Grid.toRows)
private def box27686_22_gram209_run0 : Option (Grid 12) := box27686_22_gram209_run0Rows.map Grid.ofRows
private theorem box27686_22_gram209_run0_eq : (box27686_22_gram208_left.bind (run row27686Orientation.signs 9 0x907397409173907397404031507343717031)) = box27686_22_gram209_run0 := by decide +kernel

private theorem box27686_22_gram209_run : box27686_22_gram208_left.bind (run row27686Orientation.signs 9 0x907397409173907397404031507343717031) = box27686_22_gram209_run0 :=
  box27686_22_gram209_run0_eq

private def box27686_22_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram209_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram209_left : Option (Grid 12) := box27686_22_gram209_leftRows.map Grid.ofRows
private theorem box27686_22_gram209_left_eq : splitChild? row27686Orientation.signs box27686_22_gram209_run0 0 0 1 10 (128174959840615) false = box27686_22_gram209_left := by decide +kernel

private def box27686_22_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram209_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram209_right : Option (Grid 12) := box27686_22_gram209_rightRows.map Grid.ofRows
private theorem box27686_22_gram209_right_eq : splitChild? row27686Orientation.signs box27686_22_gram209_run0 0 0 1 10 (128174959840615) true = box27686_22_gram209_right := by decide +kernel

private def box27686_22_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram209_left.bind (run row27686Orientation.signs 32 0x70a880a7a0948793a983987390738073a341a490984097a387a3a9838471a341a490984084a787938493a9838073a341a490984084a787938493a983984084a78793849380739870a94087a38073a341a04187a3a471a371a051a341))).map Grid.toRows)
private def box27686_22_gram210_run0 : Option (Grid 12) := box27686_22_gram210_run0Rows.map Grid.ofRows
private theorem box27686_22_gram210_run0_eq : (box27686_22_gram209_left.bind (run row27686Orientation.signs 32 0x70a880a7a0948793a983987390738073a341a490984097a387a3a9838471a341a490984084a787938493a9838073a341a490984084a787938493a983984084a78793849380739870a94087a38073a341a04187a3a471a371a051a341)) = box27686_22_gram210_run0 := by decide +kernel

private def box27686_22_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram210_run0.bind (run row27686Orientation.signs 14 0x70a880a7a0948793a983987390738073a341a490984097a387a3a983))).map Grid.toRows)
private def box27686_22_gram210_run32 : Option (Grid 12) := box27686_22_gram210_run32Rows.map Grid.ofRows
private theorem box27686_22_gram210_run32_eq : (box27686_22_gram210_run0.bind (run row27686Orientation.signs 14 0x70a880a7a0948793a983987390738073a341a490984097a387a3a983)) = box27686_22_gram210_run32 := by decide +kernel

private theorem box27686_22_gram210_run : box27686_22_gram209_left.bind (run row27686Orientation.signs 46 0x70a880a7a0948793a983987390738073a341a490984097a387a3a9838471a341a490984084a787938493a9838073a341a490984084a787938493a983984084a78793849380739870a94087a38073a341a04187a3a471a371a051a341) = box27686_22_gram210_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x70a880a7a0948793a983987390738073a341a490984097a387a3a9838471a341a490984084a787938493a9838073a341a490984084a787938493a983984084a78793849380739870a94087a38073a341a04187a3a471a371a051a341 box27686_22_gram210_run0_eq (box27686_22_gram210_run32_eq)

def box27686_22_gram210 : Tree 12 := .close 46 0x70a880a7a0948793a983987390738073a341a490984097a387a3a9838471a341a490984084a787938493a9838073a341a490984084a787938493a983984084a78793849380739870a94087a38073a341a04187a3a471a371a051a341
private theorem box27686_22_gram210_checked : box27686_22_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram209_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram210_run (by decide +kernel)

private def box27686_22_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram209_right.bind (run row27686Orientation.signs 3 0x87a3a341a471))).map Grid.toRows)
private def box27686_22_gram211_run0 : Option (Grid 12) := box27686_22_gram211_run0Rows.map Grid.ofRows
private theorem box27686_22_gram211_run0_eq : (box27686_22_gram209_right.bind (run row27686Orientation.signs 3 0x87a3a341a471)) = box27686_22_gram211_run0 := by decide +kernel

private theorem box27686_22_gram211_run : box27686_22_gram209_right.bind (run row27686Orientation.signs 3 0x87a3a341a471) = box27686_22_gram211_run0 :=
  box27686_22_gram211_run0_eq

private def box27686_22_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram211_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram211_left : Option (Grid 12) := box27686_22_gram211_leftRows.map Grid.ofRows
private theorem box27686_22_gram211_left_eq : splitChild? row27686Orientation.signs box27686_22_gram211_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram211_left := by decide +kernel

private def box27686_22_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram211_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram211_right : Option (Grid 12) := box27686_22_gram211_rightRows.map Grid.ofRows
private theorem box27686_22_gram211_right_eq : splitChild? row27686Orientation.signs box27686_22_gram211_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram211_right := by decide +kernel

private def box27686_22_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram211_left.bind (run row27686Orientation.signs 10 0xa094a983a3419870a07390738073a47143717031))).map Grid.toRows)
private def box27686_22_gram212_run0 : Option (Grid 12) := box27686_22_gram212_run0Rows.map Grid.ofRows
private theorem box27686_22_gram212_run0_eq : (box27686_22_gram211_left.bind (run row27686Orientation.signs 10 0xa094a983a3419870a07390738073a47143717031)) = box27686_22_gram212_run0 := by decide +kernel

private theorem box27686_22_gram212_run : box27686_22_gram211_left.bind (run row27686Orientation.signs 10 0xa094a983a3419870a07390738073a47143717031) = box27686_22_gram212_run0 :=
  box27686_22_gram212_run0_eq

def box27686_22_gram212 : Tree 12 := .close 10 0xa094a983a3419870a07390738073a47143717031
private theorem box27686_22_gram212_checked : box27686_22_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram212_run (by decide +kernel)

private def box27686_22_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram211_right.bind (run row27686Orientation.signs 16 0xa094a983a341a0414031984084a787a380a387938493a0739871a471a3714371))).map Grid.toRows)
private def box27686_22_gram213_run0 : Option (Grid 12) := box27686_22_gram213_run0Rows.map Grid.ofRows
private theorem box27686_22_gram213_run0_eq : (box27686_22_gram211_right.bind (run row27686Orientation.signs 16 0xa094a983a341a0414031984084a787a380a387938493a0739871a471a3714371)) = box27686_22_gram213_run0 := by decide +kernel

private theorem box27686_22_gram213_run : box27686_22_gram211_right.bind (run row27686Orientation.signs 16 0xa094a983a341a0414031984084a787a380a387938493a0739871a471a3714371) = box27686_22_gram213_run0 :=
  box27686_22_gram213_run0_eq

def box27686_22_gram213 : Tree 12 := .close 16 0xa094a983a341a0414031984084a787a380a387938493a0739871a471a3714371
private theorem box27686_22_gram213_checked : box27686_22_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram213_run (by decide +kernel)

def box27686_22_gram211 : Tree 12 := .split 3 0x87a3a341a471 1 7 (-128157732565063) box27686_22_gram212 box27686_22_gram213
private theorem box27686_22_gram211_checked : box27686_22_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram209_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram211_run box27686_22_gram211_left_eq box27686_22_gram211_right_eq box27686_22_gram212_checked box27686_22_gram213_checked

def box27686_22_gram209 : Tree 12 := .split 9 0x907397409173907397404031507343717031 1 10 (128174959840615) box27686_22_gram210 box27686_22_gram211
private theorem box27686_22_gram209_checked : box27686_22_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram208_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram209_run box27686_22_gram209_left_eq box27686_22_gram209_right_eq box27686_22_gram210_checked box27686_22_gram211_checked

private def box27686_22_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram208_right.bind (run row27686Orientation.signs 11 0x90738073974087a39073a34140319740507343717031))).map Grid.toRows)
private def box27686_22_gram214_run0 : Option (Grid 12) := box27686_22_gram214_run0Rows.map Grid.ofRows
private theorem box27686_22_gram214_run0_eq : (box27686_22_gram208_right.bind (run row27686Orientation.signs 11 0x90738073974087a39073a34140319740507343717031)) = box27686_22_gram214_run0 := by decide +kernel

private theorem box27686_22_gram214_run : box27686_22_gram208_right.bind (run row27686Orientation.signs 11 0x90738073974087a39073a34140319740507343717031) = box27686_22_gram214_run0 :=
  box27686_22_gram214_run0_eq

private def box27686_22_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram214_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram214_left : Option (Grid 12) := box27686_22_gram214_leftRows.map Grid.ofRows
private theorem box27686_22_gram214_left_eq : splitChild? row27686Orientation.signs box27686_22_gram214_run0 0 0 1 10 (128174959840615) false = box27686_22_gram214_left := by decide +kernel

private def box27686_22_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram214_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram214_right : Option (Grid 12) := box27686_22_gram214_rightRows.map Grid.ofRows
private theorem box27686_22_gram214_right_eq : splitChild? row27686Orientation.signs box27686_22_gram214_run0 0 0 1 10 (128174959840615) true = box27686_22_gram214_right := by decide +kernel

private def box27686_22_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram214_left.bind (run row27686Orientation.signs 18 0xa094a9839873a073a341a4909870a94087a3a983a0738073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_22_gram215_run0 : Option (Grid 12) := box27686_22_gram215_run0Rows.map Grid.ofRows
private theorem box27686_22_gram215_run0_eq : (box27686_22_gram214_left.bind (run row27686Orientation.signs 18 0xa094a9839873a073a341a4909870a94087a3a983a0738073a341987087a3a471a051a341)) = box27686_22_gram215_run0 := by decide +kernel

private theorem box27686_22_gram215_run : box27686_22_gram214_left.bind (run row27686Orientation.signs 18 0xa094a9839873a073a341a4909870a94087a3a983a0738073a341987087a3a471a051a341) = box27686_22_gram215_run0 :=
  box27686_22_gram215_run0_eq

def box27686_22_gram215 : Tree 12 := .close 18 0xa094a9839873a073a341a4909870a94087a3a983a0738073a341987087a3a471a051a341
private theorem box27686_22_gram215_checked : box27686_22_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram214_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram215_run (by decide +kernel)

private def box27686_22_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram214_right.bind (run row27686Orientation.signs 32 0x721070a880a770a4a09490a38793a983a0738073a341a490a940974087a3a9839873a073a341a4908793a983a073a34198a0a490984084a78793a983984084a78793849380739870a94087a3a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_22_gram216_run0 : Option (Grid 12) := box27686_22_gram216_run0Rows.map Grid.ofRows
private theorem box27686_22_gram216_run0_eq : (box27686_22_gram214_right.bind (run row27686Orientation.signs 32 0x721070a880a770a4a09490a38793a983a0738073a341a490a940974087a3a9839873a073a341a4908793a983a073a34198a0a490984084a78793a983984084a78793849380739870a94087a3a0738073a34187a3a471a051a341)) = box27686_22_gram216_run0 := by decide +kernel

private def box27686_22_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram216_run0.bind (run row27686Orientation.signs 13 0x721070a880a770a4a09490a38793a983a0738073a341a490a940))).map Grid.toRows)
private def box27686_22_gram216_run32 : Option (Grid 12) := box27686_22_gram216_run32Rows.map Grid.ofRows
private theorem box27686_22_gram216_run32_eq : (box27686_22_gram216_run0.bind (run row27686Orientation.signs 13 0x721070a880a770a4a09490a38793a983a0738073a341a490a940)) = box27686_22_gram216_run32 := by decide +kernel

private theorem box27686_22_gram216_run : box27686_22_gram214_right.bind (run row27686Orientation.signs 45 0x721070a880a770a4a09490a38793a983a0738073a341a490a940974087a3a9839873a073a341a4908793a983a073a34198a0a490984084a78793a983984084a78793849380739870a94087a3a0738073a34187a3a471a051a341) = box27686_22_gram216_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x721070a880a770a4a09490a38793a983a0738073a341a490a940974087a3a9839873a073a341a4908793a983a073a34198a0a490984084a78793a983984084a78793849380739870a94087a3a0738073a34187a3a471a051a341 box27686_22_gram216_run0_eq (box27686_22_gram216_run32_eq)

def box27686_22_gram216 : Tree 12 := .close 45 0x721070a880a770a4a09490a38793a983a0738073a341a490a940974087a3a9839873a073a341a4908793a983a073a34198a0a490984084a78793a983984084a78793849380739870a94087a3a0738073a34187a3a471a051a341
private theorem box27686_22_gram216_checked : box27686_22_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram214_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram216_run (by decide +kernel)

def box27686_22_gram214 : Tree 12 := .split 11 0x90738073974087a39073a34140319740507343717031 1 10 (128174959840615) box27686_22_gram215 box27686_22_gram216
private theorem box27686_22_gram214_checked : box27686_22_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram208_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram214_run box27686_22_gram214_left_eq box27686_22_gram214_right_eq box27686_22_gram215_checked box27686_22_gram216_checked

def box27686_22_gram208 : Tree 12 := .split 2 0xa4719741 3 7 (6571999275863) box27686_22_gram209 box27686_22_gram214
private theorem box27686_22_gram208_checked : box27686_22_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram208_run box27686_22_gram208_left_eq box27686_22_gram208_right_eq box27686_22_gram209_checked box27686_22_gram214_checked

def box27686_22_gram200 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139549281893457) box27686_22_gram201 box27686_22_gram208
private theorem box27686_22_gram200_checked : box27686_22_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram200_run box27686_22_gram200_left_eq box27686_22_gram200_right_eq box27686_22_gram201_checked box27686_22_gram208_checked

private def box27686_22_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram199_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_22_gram217_run0 : Option (Grid 12) := box27686_22_gram217_run0Rows.map Grid.ofRows
private theorem box27686_22_gram217_run0_eq : (box27686_22_gram199_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_22_gram217_run0 := by decide +kernel

private theorem box27686_22_gram217_run : box27686_22_gram199_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_22_gram217_run0 :=
  box27686_22_gram217_run0_eq

private def box27686_22_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram217_run0 0 0 1 7 (-139549281893457) false).map Grid.toRows)
private def box27686_22_gram217_left : Option (Grid 12) := box27686_22_gram217_leftRows.map Grid.ofRows
private theorem box27686_22_gram217_left_eq : splitChild? row27686Orientation.signs box27686_22_gram217_run0 0 0 1 7 (-139549281893457) false = box27686_22_gram217_left := by decide +kernel

private def box27686_22_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram217_run0 0 0 1 7 (-139549281893457) true).map Grid.toRows)
private def box27686_22_gram217_right : Option (Grid 12) := box27686_22_gram217_rightRows.map Grid.ofRows
private theorem box27686_22_gram217_right_eq : splitChild? row27686Orientation.signs box27686_22_gram217_run0 0 0 1 7 (-139549281893457) true = box27686_22_gram217_right := by decide +kernel

private def box27686_22_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram217_left.bind (run row27686Orientation.signs 5 0x87a3a341957475a17531))).map Grid.toRows)
private def box27686_22_gram218_run0 : Option (Grid 12) := box27686_22_gram218_run0Rows.map Grid.ofRows
private theorem box27686_22_gram218_run0_eq : (box27686_22_gram217_left.bind (run row27686Orientation.signs 5 0x87a3a341957475a17531)) = box27686_22_gram218_run0 := by decide +kernel

private theorem box27686_22_gram218_run : box27686_22_gram217_left.bind (run row27686Orientation.signs 5 0x87a3a341957475a17531) = box27686_22_gram218_run0 :=
  box27686_22_gram218_run0_eq

private def box27686_22_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram218_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram218_left : Option (Grid 12) := box27686_22_gram218_leftRows.map Grid.ofRows
private theorem box27686_22_gram218_left_eq : splitChild? row27686Orientation.signs box27686_22_gram218_run0 0 0 3 7 (6571999275863) false = box27686_22_gram218_left := by decide +kernel

private def box27686_22_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram218_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram218_right : Option (Grid 12) := box27686_22_gram218_rightRows.map Grid.ofRows
private theorem box27686_22_gram218_right_eq : splitChild? row27686Orientation.signs box27686_22_gram218_run0 0 0 3 7 (6571999275863) true = box27686_22_gram218_right := by decide +kernel

private def box27686_22_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram218_left.bind (run row27686Orientation.signs 21 0xb783b3988793987391739870974087a3879390738073a35140319870974087a380735073537143717031))).map Grid.toRows)
private def box27686_22_gram219_run0 : Option (Grid 12) := box27686_22_gram219_run0Rows.map Grid.ofRows
private theorem box27686_22_gram219_run0_eq : (box27686_22_gram218_left.bind (run row27686Orientation.signs 21 0xb783b3988793987391739870974087a3879390738073a35140319870974087a380735073537143717031)) = box27686_22_gram219_run0 := by decide +kernel

private theorem box27686_22_gram219_run : box27686_22_gram218_left.bind (run row27686Orientation.signs 21 0xb783b3988793987391739870974087a3879390738073a35140319870974087a380735073537143717031) = box27686_22_gram219_run0 :=
  box27686_22_gram219_run0_eq

private def box27686_22_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram219_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram219_left : Option (Grid 12) := box27686_22_gram219_leftRows.map Grid.ofRows
private theorem box27686_22_gram219_left_eq : splitChild? row27686Orientation.signs box27686_22_gram219_run0 0 0 1 10 (150992513048507) false = box27686_22_gram219_left := by decide +kernel

private def box27686_22_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram219_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram219_right : Option (Grid 12) := box27686_22_gram219_rightRows.map Grid.ofRows
private theorem box27686_22_gram219_right_eq : splitChild? row27686Orientation.signs box27686_22_gram219_run0 0 0 1 10 (150992513048507) true = box27686_22_gram219_right := by decide +kernel

private def box27686_22_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram219_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_22_gram220_run0 : Option (Grid 12) := box27686_22_gram220_run0Rows.map Grid.ofRows
private theorem box27686_22_gram220_run0_eq : (box27686_22_gram219_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_22_gram220_run0 := by decide +kernel

private theorem box27686_22_gram220_run : box27686_22_gram219_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_22_gram220_run0 :=
  box27686_22_gram220_run0_eq

private def box27686_22_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram220_run0 0 0 1 7 (-150940831221851) false).map Grid.toRows)
private def box27686_22_gram220_left : Option (Grid 12) := box27686_22_gram220_leftRows.map Grid.ofRows
private theorem box27686_22_gram220_left_eq : splitChild? row27686Orientation.signs box27686_22_gram220_run0 0 0 1 7 (-150940831221851) false = box27686_22_gram220_left := by decide +kernel

private def box27686_22_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram220_run0 0 0 1 7 (-150940831221851) true).map Grid.toRows)
private def box27686_22_gram220_right : Option (Grid 12) := box27686_22_gram220_rightRows.map Grid.ofRows
private theorem box27686_22_gram220_right_eq : splitChild? row27686Orientation.signs box27686_22_gram220_run0 0 0 1 7 (-150940831221851) true = box27686_22_gram220_right := by decide +kernel

private def box27686_22_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram220_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_22_gram221_run0 : Option (Grid 12) := box27686_22_gram221_run0Rows.map Grid.ofRows
private theorem box27686_22_gram221_run0_eq : (box27686_22_gram220_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_22_gram221_run0 := by decide +kernel

private theorem box27686_22_gram221_run : box27686_22_gram220_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_22_gram221_run0 :=
  box27686_22_gram221_run0_eq

def box27686_22_gram221 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_22_gram221_checked : box27686_22_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram221_run (by decide +kernel)

private def box27686_22_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram220_right.bind (run row27686Orientation.signs 10 0xa983a341a490a940a983a341a0414031a4714371))).map Grid.toRows)
private def box27686_22_gram222_run0 : Option (Grid 12) := box27686_22_gram222_run0Rows.map Grid.ofRows
private theorem box27686_22_gram222_run0_eq : (box27686_22_gram220_right.bind (run row27686Orientation.signs 10 0xa983a341a490a940a983a341a0414031a4714371)) = box27686_22_gram222_run0 := by decide +kernel

private theorem box27686_22_gram222_run : box27686_22_gram220_right.bind (run row27686Orientation.signs 10 0xa983a341a490a940a983a341a0414031a4714371) = box27686_22_gram222_run0 :=
  box27686_22_gram222_run0_eq

def box27686_22_gram222 : Tree 12 := .close 10 0xa983a341a490a940a983a341a0414031a4714371
private theorem box27686_22_gram222_checked : box27686_22_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram220_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram222_run (by decide +kernel)

def box27686_22_gram220 : Tree 12 := .split 1 0xa051 1 7 (-150940831221851) box27686_22_gram221 box27686_22_gram222
private theorem box27686_22_gram220_checked : box27686_22_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram219_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram220_run box27686_22_gram220_left_eq box27686_22_gram220_right_eq box27686_22_gram221_checked box27686_22_gram222_checked

private def box27686_22_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram219_right.bind (run row27686Orientation.signs 32 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a3a07375a154a1a471a451a351a051))).map Grid.toRows)
private def box27686_22_gram223_run0 : Option (Grid 12) := box27686_22_gram223_run0Rows.map Grid.ofRows
private theorem box27686_22_gram223_run0_eq : (box27686_22_gram219_right.bind (run row27686Orientation.signs 32 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a3a07375a154a1a471a451a351a051)) = box27686_22_gram223_run0 := by decide +kernel

private def box27686_22_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram223_run0.bind (run row27686Orientation.signs 19 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a983))).map Grid.toRows)
private def box27686_22_gram223_run32 : Option (Grid 12) := box27686_22_gram223_run32Rows.map Grid.ofRows
private theorem box27686_22_gram223_run32_eq : (box27686_22_gram223_run0.bind (run row27686Orientation.signs 19 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a983)) = box27686_22_gram223_run32 := by decide +kernel

private theorem box27686_22_gram223_run : box27686_22_gram219_right.bind (run row27686Orientation.signs 51 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a3a07375a154a1a471a451a351a051) = box27686_22_gram223_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a3a07375a154a1a471a451a351a051 box27686_22_gram223_run0_eq (box27686_22_gram223_run32_eq)

def box27686_22_gram223 : Tree 12 := .close 51 0xa1949174917397a0a490a940a9b89873ba8140319740b19891a5437587a375a3b1938193a98398739573a0739073a3514031a940974095b8b39885a791a5437587a39873b57395738573a0735371a3414031a940437587a3a07375a154a1a471a451a351a051
private theorem box27686_22_gram223_checked : box27686_22_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram223_run (by decide +kernel)

def box27686_22_gram219 : Tree 12 := .split 21 0xb783b3988793987391739870974087a3879390738073a35140319870974087a380735073537143717031 1 10 (150992513048507) box27686_22_gram220 box27686_22_gram223
private theorem box27686_22_gram219_checked : box27686_22_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram218_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram219_run box27686_22_gram219_left_eq box27686_22_gram219_right_eq box27686_22_gram220_checked box27686_22_gram223_checked

private def box27686_22_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram218_right.bind (run row27686Orientation.signs 11 0x73a8a3758793537175319870974071a5807375317031))).map Grid.toRows)
private def box27686_22_gram224_run0 : Option (Grid 12) := box27686_22_gram224_run0Rows.map Grid.ofRows
private theorem box27686_22_gram224_run0_eq : (box27686_22_gram218_right.bind (run row27686Orientation.signs 11 0x73a8a3758793537175319870974071a5807375317031)) = box27686_22_gram224_run0 := by decide +kernel

private theorem box27686_22_gram224_run : box27686_22_gram218_right.bind (run row27686Orientation.signs 11 0x73a8a3758793537175319870974071a5807375317031) = box27686_22_gram224_run0 :=
  box27686_22_gram224_run0_eq

def box27686_22_gram224 : Tree 12 := .close 11 0x73a8a3758793537175319870974071a5807375317031
private theorem box27686_22_gram224_checked : box27686_22_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram224_run (by decide +kernel)

def box27686_22_gram218 : Tree 12 := .split 5 0x87a3a341957475a17531 3 7 (6571999275863) box27686_22_gram219 box27686_22_gram224
private theorem box27686_22_gram218_checked : box27686_22_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram218_run box27686_22_gram218_left_eq box27686_22_gram218_right_eq box27686_22_gram219_checked box27686_22_gram224_checked

private def box27686_22_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram217_right.bind (run row27686Orientation.signs 3 0x9541a4719741))).map Grid.toRows)
private def box27686_22_gram225_run0 : Option (Grid 12) := box27686_22_gram225_run0Rows.map Grid.ofRows
private theorem box27686_22_gram225_run0_eq : (box27686_22_gram217_right.bind (run row27686Orientation.signs 3 0x9541a4719741)) = box27686_22_gram225_run0 := by decide +kernel

private theorem box27686_22_gram225_run : box27686_22_gram217_right.bind (run row27686Orientation.signs 3 0x9541a4719741) = box27686_22_gram225_run0 :=
  box27686_22_gram225_run0_eq

private def box27686_22_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram225_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram225_left : Option (Grid 12) := box27686_22_gram225_leftRows.map Grid.ofRows
private theorem box27686_22_gram225_left_eq : splitChild? row27686Orientation.signs box27686_22_gram225_run0 0 0 3 7 (6571999275863) false = box27686_22_gram225_left := by decide +kernel

private def box27686_22_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram225_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram225_right : Option (Grid 12) := box27686_22_gram225_rightRows.map Grid.ofRows
private theorem box27686_22_gram225_right_eq : splitChild? row27686Orientation.signs box27686_22_gram225_run0 0 0 3 7 (6571999275863) true = box27686_22_gram225_right := by decide +kernel

private def box27686_22_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram225_left.bind (run row27686Orientation.signs 6 0x907340319740507343717031))).map Grid.toRows)
private def box27686_22_gram226_run0 : Option (Grid 12) := box27686_22_gram226_run0Rows.map Grid.ofRows
private theorem box27686_22_gram226_run0_eq : (box27686_22_gram225_left.bind (run row27686Orientation.signs 6 0x907340319740507343717031)) = box27686_22_gram226_run0 := by decide +kernel

private theorem box27686_22_gram226_run : box27686_22_gram225_left.bind (run row27686Orientation.signs 6 0x907340319740507343717031) = box27686_22_gram226_run0 :=
  box27686_22_gram226_run0_eq

private def box27686_22_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram226_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram226_left : Option (Grid 12) := box27686_22_gram226_leftRows.map Grid.ofRows
private theorem box27686_22_gram226_left_eq : splitChild? row27686Orientation.signs box27686_22_gram226_run0 0 0 1 10 (150992513048507) false = box27686_22_gram226_left := by decide +kernel

private def box27686_22_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram226_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram226_right : Option (Grid 12) := box27686_22_gram226_rightRows.map Grid.ofRows
private theorem box27686_22_gram226_right_eq : splitChild? row27686Orientation.signs box27686_22_gram226_run0 0 0 1 10 (150992513048507) true = box27686_22_gram226_right := by decide +kernel

private def box27686_22_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram226_left.bind (run row27686Orientation.signs 17 0x84a78793984084a78793984084a78793849398a38073a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_22_gram227_run0 : Option (Grid 12) := box27686_22_gram227_run0Rows.map Grid.ofRows
private theorem box27686_22_gram227_run0_eq : (box27686_22_gram226_left.bind (run row27686Orientation.signs 17 0x84a78793984084a78793984084a78793849398a38073a94087a3a341a041a471a051)) = box27686_22_gram227_run0 := by decide +kernel

private theorem box27686_22_gram227_run : box27686_22_gram226_left.bind (run row27686Orientation.signs 17 0x84a78793984084a78793984084a78793849398a38073a94087a3a341a041a471a051) = box27686_22_gram227_run0 :=
  box27686_22_gram227_run0_eq

private def box27686_22_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram227_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram227_left : Option (Grid 12) := box27686_22_gram227_leftRows.map Grid.ofRows
private theorem box27686_22_gram227_left_eq : splitChild? row27686Orientation.signs box27686_22_gram227_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram227_left := by decide +kernel

private def box27686_22_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram227_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram227_right : Option (Grid 12) := box27686_22_gram227_rightRows.map Grid.ofRows
private theorem box27686_22_gram227_right_eq : splitChild? row27686Orientation.signs box27686_22_gram227_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram227_right := by decide +kernel

private def box27686_22_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram227_left.bind (run row27686Orientation.signs 25 0xa09790a4a094a9839873a341a49097408793a9839073a341a04140319840974084a787a3849390738073a471a37143717031))).map Grid.toRows)
private def box27686_22_gram228_run0 : Option (Grid 12) := box27686_22_gram228_run0Rows.map Grid.ofRows
private theorem box27686_22_gram228_run0_eq : (box27686_22_gram227_left.bind (run row27686Orientation.signs 25 0xa09790a4a094a9839873a341a49097408793a9839073a341a04140319840974084a787a3849390738073a471a37143717031)) = box27686_22_gram228_run0 := by decide +kernel

private theorem box27686_22_gram228_run : box27686_22_gram227_left.bind (run row27686Orientation.signs 25 0xa09790a4a094a9839873a341a49097408793a9839073a341a04140319840974084a787a3849390738073a471a37143717031) = box27686_22_gram228_run0 :=
  box27686_22_gram228_run0_eq

def box27686_22_gram228 : Tree 12 := .close 25 0xa09790a4a094a9839873a341a49097408793a9839073a341a04140319840974084a787a3849390738073a471a37143717031
private theorem box27686_22_gram228_checked : box27686_22_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram228_run (by decide +kernel)

private def box27686_22_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram227_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b852b6b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a940974087a3a983527390735371a341a04140313270984097409073807375a1a471847143717031))).map Grid.toRows)
private def box27686_22_gram229_run0 : Option (Grid 12) := box27686_22_gram229_run0Rows.map Grid.ofRows
private theorem box27686_22_gram229_run0_eq : (box27686_22_gram227_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b732b3a9a9b852b6b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a940974087a3a983527390735371a341a04140313270984097409073807375a1a471847143717031)) = box27686_22_gram229_run0 := by decide +kernel

private def box27686_22_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram229_run0.bind (run row27686Orientation.signs 7 0xb265b573b273b753b732b3a9a9b8))).map Grid.toRows)
private def box27686_22_gram229_run32 : Option (Grid 12) := box27686_22_gram229_run32Rows.map Grid.ofRows
private theorem box27686_22_gram229_run32_eq : (box27686_22_gram229_run0.bind (run row27686Orientation.signs 7 0xb265b573b273b753b732b3a9a9b8)) = box27686_22_gram229_run32 := by decide +kernel

private theorem box27686_22_gram229_run : box27686_22_gram227_right.bind (run row27686Orientation.signs 39 0xb265b573b273b753b732b3a9a9b852b6b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a940974087a3a983527390735371a341a04140313270984097409073807375a1a471847143717031) = box27686_22_gram229_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb265b573b273b753b732b3a9a9b852b6b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a940974087a3a983527390735371a341a04140313270984097409073807375a1a471847143717031 box27686_22_gram229_run0_eq (box27686_22_gram229_run32_eq)

def box27686_22_gram229 : Tree 12 := .close 39 0xb265b573b273b753b732b3a9a9b852b6b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a940974087a3a983527390735371a341a04140313270984097409073807375a1a471847143717031
private theorem box27686_22_gram229_checked : box27686_22_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram229_run (by decide +kernel)

def box27686_22_gram227 : Tree 12 := .split 17 0x84a78793984084a78793984084a78793849398a38073a94087a3a341a041a471a051 1 7 (-128157732565063) box27686_22_gram228 box27686_22_gram229
private theorem box27686_22_gram227_checked : box27686_22_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram226_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram227_run box27686_22_gram227_left_eq box27686_22_gram227_right_eq box27686_22_gram228_checked box27686_22_gram229_checked

private def box27686_22_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram226_right.bind (run row27686Orientation.signs 12 0x984084938073847184a7879398a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_22_gram230_run0 : Option (Grid 12) := box27686_22_gram230_run0Rows.map Grid.ofRows
private theorem box27686_22_gram230_run0_eq : (box27686_22_gram226_right.bind (run row27686Orientation.signs 12 0x984084938073847184a7879398a387a3a341a940a471a051)) = box27686_22_gram230_run0 := by decide +kernel

private theorem box27686_22_gram230_run : box27686_22_gram226_right.bind (run row27686Orientation.signs 12 0x984084938073847184a7879398a387a3a341a940a471a051) = box27686_22_gram230_run0 :=
  box27686_22_gram230_run0_eq

private def box27686_22_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram230_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram230_left : Option (Grid 12) := box27686_22_gram230_leftRows.map Grid.ofRows
private theorem box27686_22_gram230_left_eq : splitChild? row27686Orientation.signs box27686_22_gram230_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram230_left := by decide +kernel

private def box27686_22_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram230_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram230_right : Option (Grid 12) := box27686_22_gram230_rightRows.map Grid.ofRows
private theorem box27686_22_gram230_right_eq : splitChild? row27686Orientation.signs box27686_22_gram230_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram230_right := by decide +kernel

private def box27686_22_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram230_left.bind (run row27686Orientation.signs 22 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a04140319740a47143717031))).map Grid.toRows)
private def box27686_22_gram231_run0 : Option (Grid 12) := box27686_22_gram231_run0Rows.map Grid.ofRows
private theorem box27686_22_gram231_run0_eq : (box27686_22_gram230_left.bind (run row27686Orientation.signs 22 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a04140319740a47143717031)) = box27686_22_gram231_run0 := by decide +kernel

private theorem box27686_22_gram231_run : box27686_22_gram230_left.bind (run row27686Orientation.signs 22 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a04140319740a47143717031) = box27686_22_gram231_run0 :=
  box27686_22_gram231_run0_eq

def box27686_22_gram231 : Tree 12 := .close 22 0x40a9a9b8ba81a940b198b1939873917381739740b39887a3879398739073a341a04140319740a47143717031
private theorem box27686_22_gram231_checked : box27686_22_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram231_run (by decide +kernel)

private def box27686_22_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram230_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b1939173b3989873974087a352735371a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_22_gram232_run0 : Option (Grid 12) := box27686_22_gram232_run0Rows.map Grid.ofRows
private theorem box27686_22_gram232_run0_eq : (box27686_22_gram230_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b1939173b3989873974087a352735371a341a0414031327075a1a47143717031)) = box27686_22_gram232_run0 := by decide +kernel

private theorem box27686_22_gram232_run : box27686_22_gram230_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b1939173b3989873974087a352735371a341a0414031327075a1a47143717031) = box27686_22_gram232_run0 :=
  box27686_22_gram232_run0_eq

def box27686_22_gram232 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a8b1988173ba81a940b1988793b1939173b3989873974087a352735371a341a0414031327075a1a47143717031
private theorem box27686_22_gram232_checked : box27686_22_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram232_run (by decide +kernel)

def box27686_22_gram230 : Tree 12 := .split 12 0x984084938073847184a7879398a387a3a341a940a471a051 1 7 (-128157732565063) box27686_22_gram231 box27686_22_gram232
private theorem box27686_22_gram230_checked : box27686_22_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram226_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram230_run box27686_22_gram230_left_eq box27686_22_gram230_right_eq box27686_22_gram231_checked box27686_22_gram232_checked

def box27686_22_gram226 : Tree 12 := .split 6 0x907340319740507343717031 1 10 (150992513048507) box27686_22_gram227 box27686_22_gram230
private theorem box27686_22_gram226_checked : box27686_22_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram225_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram226_run box27686_22_gram226_left_eq box27686_22_gram226_right_eq box27686_22_gram227_checked box27686_22_gram230_checked

private def box27686_22_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram225_right.bind (run row27686Orientation.signs 24 0x8493984084a787938493984084a787938493984084a7879384939870974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_22_gram233_run0 : Option (Grid 12) := box27686_22_gram233_run0Rows.map Grid.ofRows
private theorem box27686_22_gram233_run0_eq : (box27686_22_gram225_right.bind (run row27686Orientation.signs 24 0x8493984084a787938493984084a787938493984084a7879384939870974090738073974087a3a3414031507343717031)) = box27686_22_gram233_run0 := by decide +kernel

private theorem box27686_22_gram233_run : box27686_22_gram225_right.bind (run row27686Orientation.signs 24 0x8493984084a787938493984084a787938493984084a7879384939870974090738073974087a3a3414031507343717031) = box27686_22_gram233_run0 :=
  box27686_22_gram233_run0_eq

private def box27686_22_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram233_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram233_left : Option (Grid 12) := box27686_22_gram233_leftRows.map Grid.ofRows
private theorem box27686_22_gram233_left_eq : splitChild? row27686Orientation.signs box27686_22_gram233_run0 0 0 1 10 (150992513048507) false = box27686_22_gram233_left := by decide +kernel

private def box27686_22_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram233_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram233_right : Option (Grid 12) := box27686_22_gram233_rightRows.map Grid.ofRows
private theorem box27686_22_gram233_right_eq : splitChild? row27686Orientation.signs box27686_22_gram233_run0 0 0 1 10 (150992513048507) true = box27686_22_gram233_right := by decide +kernel

private def box27686_22_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram233_left.bind (run row27686Orientation.signs 9 0x984084a787a387938493a471a051a3419840))).map Grid.toRows)
private def box27686_22_gram234_run0 : Option (Grid 12) := box27686_22_gram234_run0Rows.map Grid.ofRows
private theorem box27686_22_gram234_run0_eq : (box27686_22_gram233_left.bind (run row27686Orientation.signs 9 0x984084a787a387938493a471a051a3419840)) = box27686_22_gram234_run0 := by decide +kernel

private theorem box27686_22_gram234_run : box27686_22_gram233_left.bind (run row27686Orientation.signs 9 0x984084a787a387938493a471a051a3419840) = box27686_22_gram234_run0 :=
  box27686_22_gram234_run0_eq

private def box27686_22_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram234_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram234_left : Option (Grid 12) := box27686_22_gram234_leftRows.map Grid.ofRows
private theorem box27686_22_gram234_left_eq : splitChild? row27686Orientation.signs box27686_22_gram234_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram234_left := by decide +kernel

private def box27686_22_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram234_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram234_right : Option (Grid 12) := box27686_22_gram234_rightRows.map Grid.ofRows
private theorem box27686_22_gram234_right_eq : splitChild? row27686Orientation.signs box27686_22_gram234_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram234_right := by decide +kernel

private def box27686_22_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram234_left.bind (run row27686Orientation.signs 11 0xa094a983a0739073a341403197409073a47143717031))).map Grid.toRows)
private def box27686_22_gram235_run0 : Option (Grid 12) := box27686_22_gram235_run0Rows.map Grid.ofRows
private theorem box27686_22_gram235_run0_eq : (box27686_22_gram234_left.bind (run row27686Orientation.signs 11 0xa094a983a0739073a341403197409073a47143717031)) = box27686_22_gram235_run0 := by decide +kernel

private theorem box27686_22_gram235_run : box27686_22_gram234_left.bind (run row27686Orientation.signs 11 0xa094a983a0739073a341403197409073a47143717031) = box27686_22_gram235_run0 :=
  box27686_22_gram235_run0_eq

def box27686_22_gram235 : Tree 12 := .close 11 0xa094a983a0739073a341403197409073a47143717031
private theorem box27686_22_gram235_checked : box27686_22_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram235_run (by decide +kernel)

private def box27686_22_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram234_right.bind (run row27686Orientation.signs 17 0xa094a9839873a0739073a341a490974087a3a983a0739073a3414031a47143717031))).map Grid.toRows)
private def box27686_22_gram236_run0 : Option (Grid 12) := box27686_22_gram236_run0Rows.map Grid.ofRows
private theorem box27686_22_gram236_run0_eq : (box27686_22_gram234_right.bind (run row27686Orientation.signs 17 0xa094a9839873a0739073a341a490974087a3a983a0739073a3414031a47143717031)) = box27686_22_gram236_run0 := by decide +kernel

private theorem box27686_22_gram236_run : box27686_22_gram234_right.bind (run row27686Orientation.signs 17 0xa094a9839873a0739073a341a490974087a3a983a0739073a3414031a47143717031) = box27686_22_gram236_run0 :=
  box27686_22_gram236_run0_eq

def box27686_22_gram236 : Tree 12 := .close 17 0xa094a9839873a0739073a341a490974087a3a983a0739073a3414031a47143717031
private theorem box27686_22_gram236_checked : box27686_22_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram236_run (by decide +kernel)

def box27686_22_gram234 : Tree 12 := .split 9 0x984084a787a387938493a471a051a3419840 1 7 (-128157732565063) box27686_22_gram235 box27686_22_gram236
private theorem box27686_22_gram234_checked : box27686_22_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram234_run box27686_22_gram234_left_eq box27686_22_gram234_right_eq box27686_22_gram235_checked box27686_22_gram236_checked

private def box27686_22_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram233_right.bind (run row27686Orientation.signs 13 0x87a38793a341984084a787a3879384938073a471a051a3419840))).map Grid.toRows)
private def box27686_22_gram237_run0 : Option (Grid 12) := box27686_22_gram237_run0Rows.map Grid.ofRows
private theorem box27686_22_gram237_run0_eq : (box27686_22_gram233_right.bind (run row27686Orientation.signs 13 0x87a38793a341984084a787a3879384938073a471a051a3419840)) = box27686_22_gram237_run0 := by decide +kernel

private theorem box27686_22_gram237_run : box27686_22_gram233_right.bind (run row27686Orientation.signs 13 0x87a38793a341984084a787a3879384938073a471a051a3419840) = box27686_22_gram237_run0 :=
  box27686_22_gram237_run0_eq

private def box27686_22_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram237_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram237_left : Option (Grid 12) := box27686_22_gram237_leftRows.map Grid.ofRows
private theorem box27686_22_gram237_left_eq : splitChild? row27686Orientation.signs box27686_22_gram237_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram237_left := by decide +kernel

private def box27686_22_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram237_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram237_right : Option (Grid 12) := box27686_22_gram237_rightRows.map Grid.ofRows
private theorem box27686_22_gram237_right_eq : splitChild? row27686Orientation.signs box27686_22_gram237_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram237_right := by decide +kernel

private def box27686_22_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram237_left.bind (run row27686Orientation.signs 32 0x73b5b795b785b7837583b5738753b781537185b9b3a995b8b7a8b19885a78793b1938193ba839873b57395738573a9409740b39887a375a38793a983b78398739173a0739073a341403197409073a471437175317031))).map Grid.toRows)
private def box27686_22_gram238_run0 : Option (Grid 12) := box27686_22_gram238_run0Rows.map Grid.ofRows
private theorem box27686_22_gram238_run0_eq : (box27686_22_gram237_left.bind (run row27686Orientation.signs 32 0x73b5b795b785b7837583b5738753b781537185b9b3a995b8b7a8b19885a78793b1938193ba839873b57395738573a9409740b39887a375a38793a983b78398739173a0739073a341403197409073a471437175317031)) = box27686_22_gram238_run0 := by decide +kernel

private def box27686_22_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram238_run0.bind (run row27686Orientation.signs 11 0x73b5b795b785b7837583b5738753b781537185b9b3a9))).map Grid.toRows)
private def box27686_22_gram238_run32 : Option (Grid 12) := box27686_22_gram238_run32Rows.map Grid.ofRows
private theorem box27686_22_gram238_run32_eq : (box27686_22_gram238_run0.bind (run row27686Orientation.signs 11 0x73b5b795b785b7837583b5738753b781537185b9b3a9)) = box27686_22_gram238_run32 := by decide +kernel

private theorem box27686_22_gram238_run : box27686_22_gram237_left.bind (run row27686Orientation.signs 43 0x73b5b795b785b7837583b5738753b781537185b9b3a995b8b7a8b19885a78793b1938193ba839873b57395738573a9409740b39887a375a38793a983b78398739173a0739073a341403197409073a471437175317031) = box27686_22_gram238_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x73b5b795b785b7837583b5738753b781537185b9b3a995b8b7a8b19885a78793b1938193ba839873b57395738573a9409740b39887a375a38793a983b78398739173a0739073a341403197409073a471437175317031 box27686_22_gram238_run0_eq (box27686_22_gram238_run32_eq)

def box27686_22_gram238 : Tree 12 := .close 43 0x73b5b795b785b7837583b5738753b781537185b9b3a995b8b7a8b19885a78793b1938193ba839873b57395738573a9409740b39887a375a38793a983b78398739173a0739073a341403197409073a471437175317031
private theorem box27686_22_gram238_checked : box27686_22_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram237_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram238_run (by decide +kernel)

private def box27686_22_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram237_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375b2659873b573a2735273ba81b78132a0a9409740b7a8b1988793b1938193ba83b3989873a27391739073974087a35371a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_22_gram239_run0 : Option (Grid 12) := box27686_22_gram239_run0Rows.map Grid.ofRows
private theorem box27686_22_gram239_run0_eq : (box27686_22_gram237_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375b2659873b573a2735273ba81b78132a0a9409740b7a8b1988793b1938193ba83b3989873a27391739073974087a35371a341a0414031327075a1a47143717031)) = box27686_22_gram239_run0 := by decide +kernel

private def box27686_22_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram239_run0.bind (run row27686Orientation.signs 11 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_22_gram239_run32 : Option (Grid 12) := box27686_22_gram239_run32Rows.map Grid.ofRows
private theorem box27686_22_gram239_run32_eq : (box27686_22_gram239_run0.bind (run row27686Orientation.signs 11 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375)) = box27686_22_gram239_run32 := by decide +kernel

private theorem box27686_22_gram239_run : box27686_22_gram237_right.bind (run row27686Orientation.signs 43 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375b2659873b573a2735273ba81b78132a0a9409740b7a8b1988793b1938193ba83b3989873a27391739073974087a35371a341a0414031327075a1a47143717031) = box27686_22_gram239_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375b2659873b573a2735273ba81b78132a0a9409740b7a8b1988793b1938193ba83b3989873a27391739073974087a35371a341a0414031327075a1a47143717031 box27686_22_gram239_run0_eq (box27686_22_gram239_run32_eq)

def box27686_22_gram239 : Tree 12 := .close 43 0xb265b573b2735273b753b73232a0b3a9a9b8b7a8b375b2659873b573a2735273ba81b78132a0a9409740b7a8b1988793b1938193ba83b3989873a27391739073974087a35371a341a0414031327075a1a47143717031
private theorem box27686_22_gram239_checked : box27686_22_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram237_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram239_run (by decide +kernel)

def box27686_22_gram237 : Tree 12 := .split 13 0x87a38793a341984084a787a3879384938073a471a051a3419840 1 7 (-128157732565063) box27686_22_gram238 box27686_22_gram239
private theorem box27686_22_gram237_checked : box27686_22_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram233_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram237_run box27686_22_gram237_left_eq box27686_22_gram237_right_eq box27686_22_gram238_checked box27686_22_gram239_checked

def box27686_22_gram233 : Tree 12 := .split 24 0x8493984084a787938493984084a787938493984084a7879384939870974090738073974087a3a3414031507343717031 1 10 (150992513048507) box27686_22_gram234 box27686_22_gram237
private theorem box27686_22_gram233_checked : box27686_22_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram233_run box27686_22_gram233_left_eq box27686_22_gram233_right_eq box27686_22_gram234_checked box27686_22_gram237_checked

def box27686_22_gram225 : Tree 12 := .split 3 0x9541a4719741 3 7 (6571999275863) box27686_22_gram226 box27686_22_gram233
private theorem box27686_22_gram225_checked : box27686_22_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram225_run box27686_22_gram225_left_eq box27686_22_gram225_right_eq box27686_22_gram226_checked box27686_22_gram233_checked

def box27686_22_gram217 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139549281893457) box27686_22_gram218 box27686_22_gram225
private theorem box27686_22_gram217_checked : box27686_22_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram217_run box27686_22_gram217_left_eq box27686_22_gram217_right_eq box27686_22_gram218_checked box27686_22_gram225_checked

def box27686_22_gram199 : Tree 12 := .split 1 0x9173 1 10 (139583736444561) box27686_22_gram200 box27686_22_gram217
theorem box27686_22_gram199_checked : box27686_22_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram149_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram199_run box27686_22_gram199_left_eq box27686_22_gram199_right_eq box27686_22_gram200_checked box27686_22_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
