module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram352_run : box27686_18_gram351_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram351_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram351_left

private def box27686_18_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram351_left 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram352_left : Option (Grid 12) := box27686_18_gram352_leftRows.map Grid.ofRows
private theorem box27686_18_gram352_left_eq : splitChild? row27686Orientation.signs box27686_18_gram351_left 0 0 3 7 (-18970789882913) false = box27686_18_gram352_left := by decide +kernel

private def box27686_18_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram351_left 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram352_right : Option (Grid 12) := box27686_18_gram352_rightRows.map Grid.ofRows
private theorem box27686_18_gram352_right_eq : splitChild? row27686Orientation.signs box27686_18_gram351_left 0 0 3 7 (-18970789882913) true = box27686_18_gram352_right := by decide +kernel

private def box27686_18_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram352_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_18_gram353_run0 : Option (Grid 12) := box27686_18_gram353_run0Rows.map Grid.ofRows
private theorem box27686_18_gram353_run0_eq : (box27686_18_gram352_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_18_gram353_run0 := by decide +kernel

private theorem box27686_18_gram353_run : box27686_18_gram352_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_18_gram353_run0 :=
  box27686_18_gram353_run0_eq

private def box27686_18_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram353_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram353_left : Option (Grid 12) := box27686_18_gram353_leftRows.map Grid.ofRows
private theorem box27686_18_gram353_left_eq : splitChild? row27686Orientation.signs box27686_18_gram353_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram353_left := by decide +kernel

private def box27686_18_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram353_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram353_right : Option (Grid 12) := box27686_18_gram353_rightRows.map Grid.ofRows
private theorem box27686_18_gram353_right_eq : splitChild? row27686Orientation.signs box27686_18_gram353_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram353_right := by decide +kernel

private def box27686_18_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram353_left.bind (run row27686Orientation.signs 13 0x73a88793a37173a8a37173a887939871974087a3a37197317031))).map Grid.toRows)
private def box27686_18_gram354_run0 : Option (Grid 12) := box27686_18_gram354_run0Rows.map Grid.ofRows
private theorem box27686_18_gram354_run0_eq : (box27686_18_gram353_left.bind (run row27686Orientation.signs 13 0x73a88793a37173a8a37173a887939871974087a3a37197317031)) = box27686_18_gram354_run0 := by decide +kernel

private theorem box27686_18_gram354_run : box27686_18_gram353_left.bind (run row27686Orientation.signs 13 0x73a88793a37173a8a37173a887939871974087a3a37197317031) = box27686_18_gram354_run0 :=
  box27686_18_gram354_run0_eq

def box27686_18_gram354 : Tree 12 := .close 13 0x73a88793a37173a8a37173a887939871974087a3a37197317031
private theorem box27686_18_gram354_checked : box27686_18_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram354_run (by decide +kernel)

private def box27686_18_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram353_right.bind (run row27686Orientation.signs 20 0xb783b398879398739731974091409043987140313270974087a391439043a072a371437197317031))).map Grid.toRows)
private def box27686_18_gram355_run0 : Option (Grid 12) := box27686_18_gram355_run0Rows.map Grid.ofRows
private theorem box27686_18_gram355_run0_eq : (box27686_18_gram353_right.bind (run row27686Orientation.signs 20 0xb783b398879398739731974091409043987140313270974087a391439043a072a371437197317031)) = box27686_18_gram355_run0 := by decide +kernel

private theorem box27686_18_gram355_run : box27686_18_gram353_right.bind (run row27686Orientation.signs 20 0xb783b398879398739731974091409043987140313270974087a391439043a072a371437197317031) = box27686_18_gram355_run0 :=
  box27686_18_gram355_run0_eq

private def box27686_18_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram355_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram355_left : Option (Grid 12) := box27686_18_gram355_leftRows.map Grid.ofRows
private theorem box27686_18_gram355_left_eq : splitChild? row27686Orientation.signs box27686_18_gram355_run0 0 0 1 10 (126806222895172) false = box27686_18_gram355_left := by decide +kernel

private def box27686_18_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram355_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram355_right : Option (Grid 12) := box27686_18_gram355_rightRows.map Grid.ofRows
private theorem box27686_18_gram355_right_eq : splitChild? row27686Orientation.signs box27686_18_gram355_run0 0 0 1 10 (126806222895172) true = box27686_18_gram355_right := by decide +kernel

private def box27686_18_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram355_left.bind (run row27686Orientation.signs 13 0xa094a08480a3a983a341a041804184a7a38787a38493a471a371))).map Grid.toRows)
private def box27686_18_gram356_run0 : Option (Grid 12) := box27686_18_gram356_run0Rows.map Grid.ofRows
private theorem box27686_18_gram356_run0_eq : (box27686_18_gram355_left.bind (run row27686Orientation.signs 13 0xa094a08480a3a983a341a041804184a7a38787a38493a471a371)) = box27686_18_gram356_run0 := by decide +kernel

private theorem box27686_18_gram356_run : box27686_18_gram355_left.bind (run row27686Orientation.signs 13 0xa094a08480a3a983a341a041804184a7a38787a38493a471a371) = box27686_18_gram356_run0 :=
  box27686_18_gram356_run0_eq

def box27686_18_gram356 : Tree 12 := .close 13 0xa094a08480a3a983a341a041804184a7a38787a38493a471a371
private theorem box27686_18_gram356_checked : box27686_18_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram356_run (by decide +kernel)

private def box27686_18_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram355_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b781b3a9b398b198b265b1939873b5738173b79292a0a940b398b265b79497a387a392a3a9839873b573a27352735371a341a041a940b79487a3a07375a1a471a371))).map Grid.toRows)
private def box27686_18_gram357_run0 : Option (Grid 12) := box27686_18_gram357_run0Rows.map Grid.ofRows
private theorem box27686_18_gram357_run0_eq : (box27686_18_gram355_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b781b3a9b398b198b265b1939873b5738173b79292a0a940b398b265b79497a387a392a3a9839873b573a27352735371a341a041a940b79487a3a07375a1a471a371)) = box27686_18_gram357_run0 := by decide +kernel

private def box27686_18_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram357_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573ba32b781))).map Grid.toRows)
private def box27686_18_gram357_run32 : Option (Grid 12) := box27686_18_gram357_run32Rows.map Grid.ofRows
private theorem box27686_18_gram357_run32_eq : (box27686_18_gram357_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573ba32b781)) = box27686_18_gram357_run32 := by decide +kernel

private theorem box27686_18_gram357_run : box27686_18_gram355_right.bind (run row27686Orientation.signs 37 0x52b6b2a3b573ba32b781b3a9b398b198b265b1939873b5738173b79292a0a940b398b265b79497a387a392a3a9839873b573a27352735371a341a041a940b79487a3a07375a1a471a371) = box27686_18_gram357_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b2a3b573ba32b781b3a9b398b198b265b1939873b5738173b79292a0a940b398b265b79497a387a392a3a9839873b573a27352735371a341a041a940b79487a3a07375a1a471a371 box27686_18_gram357_run0_eq (box27686_18_gram357_run32_eq)

def box27686_18_gram357 : Tree 12 := .close 37 0x52b6b2a3b573ba32b781b3a9b398b198b265b1939873b5738173b79292a0a940b398b265b79497a387a392a3a9839873b573a27352735371a341a041a940b79487a3a07375a1a471a371
private theorem box27686_18_gram357_checked : box27686_18_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram357_run (by decide +kernel)

def box27686_18_gram355 : Tree 12 := .split 20 0xb783b398879398739731974091409043987140313270974087a391439043a072a371437197317031 1 10 (126806222895172) box27686_18_gram356 box27686_18_gram357
private theorem box27686_18_gram355_checked : box27686_18_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram353_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram355_run box27686_18_gram355_left_eq box27686_18_gram355_right_eq box27686_18_gram356_checked box27686_18_gram357_checked

def box27686_18_gram353 : Tree 12 := .split 3 0x403191434371 1 7 (-103808708221116) box27686_18_gram354 box27686_18_gram355
private theorem box27686_18_gram353_checked : box27686_18_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram352_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram353_run box27686_18_gram353_left_eq box27686_18_gram353_right_eq box27686_18_gram354_checked box27686_18_gram355_checked

private theorem box27686_18_gram358_run : box27686_18_gram352_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram352_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram352_right

private def box27686_18_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram352_right 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram358_left : Option (Grid 12) := box27686_18_gram358_leftRows.map Grid.ofRows
private theorem box27686_18_gram358_left_eq : splitChild? row27686Orientation.signs box27686_18_gram352_right 0 0 1 7 (-103808708221116) false = box27686_18_gram358_left := by decide +kernel

private def box27686_18_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram352_right 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram358_right : Option (Grid 12) := box27686_18_gram358_rightRows.map Grid.ofRows
private theorem box27686_18_gram358_right_eq : splitChild? row27686Orientation.signs box27686_18_gram352_right 0 0 1 7 (-103808708221116) true = box27686_18_gram358_right := by decide +kernel

private def box27686_18_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram358_left.bind (run row27686Orientation.signs 22 0xb783b3988793849398738041a9409840849380739871847184314031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram359_run0 : Option (Grid 12) := box27686_18_gram359_run0Rows.map Grid.ofRows
private theorem box27686_18_gram359_run0_eq : (box27686_18_gram358_left.bind (run row27686Orientation.signs 22 0xb783b3988793849398738041a9409840849380739871847184314031974087a3a073a471a371437197417031)) = box27686_18_gram359_run0 := by decide +kernel

private theorem box27686_18_gram359_run : box27686_18_gram358_left.bind (run row27686Orientation.signs 22 0xb783b3988793849398738041a9409840849380739871847184314031974087a3a073a471a371437197417031) = box27686_18_gram359_run0 :=
  box27686_18_gram359_run0_eq

private def box27686_18_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram359_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram359_left : Option (Grid 12) := box27686_18_gram359_leftRows.map Grid.ofRows
private theorem box27686_18_gram359_left_eq : splitChild? row27686Orientation.signs box27686_18_gram359_run0 0 0 1 10 (126806222895172) false = box27686_18_gram359_left := by decide +kernel

private def box27686_18_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram359_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram359_right : Option (Grid 12) := box27686_18_gram359_rightRows.map Grid.ofRows
private theorem box27686_18_gram359_right_eq : splitChild? row27686Orientation.signs box27686_18_gram359_run0 0 0 1 10 (126806222895172) true = box27686_18_gram359_right := by decide +kernel

private def box27686_18_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram359_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041))).map Grid.toRows)
private def box27686_18_gram360_run0 : Option (Grid 12) := box27686_18_gram360_run0Rows.map Grid.ofRows
private theorem box27686_18_gram360_run0_eq : (box27686_18_gram359_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041)) = box27686_18_gram360_run0 := by decide +kernel

private theorem box27686_18_gram360_run : box27686_18_gram359_left.bind (run row27686Orientation.signs 7 0xa094a08480a3a983a471a371a041) = box27686_18_gram360_run0 :=
  box27686_18_gram360_run0_eq

def box27686_18_gram360 : Tree 12 := .close 7 0xa094a08480a3a983a471a371a041
private theorem box27686_18_gram360_checked : box27686_18_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram359_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram360_run (by decide +kernel)

private def box27686_18_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram359_right.bind (run row27686Orientation.signs 25 0x85b995b8b59885a498a3a9839873b5739573857385715371a341a490a94084a7b79497a387a3a98375a154a1a471a371a041))).map Grid.toRows)
private def box27686_18_gram361_run0 : Option (Grid 12) := box27686_18_gram361_run0Rows.map Grid.ofRows
private theorem box27686_18_gram361_run0_eq : (box27686_18_gram359_right.bind (run row27686Orientation.signs 25 0x85b995b8b59885a498a3a9839873b5739573857385715371a341a490a94084a7b79497a387a3a98375a154a1a471a371a041)) = box27686_18_gram361_run0 := by decide +kernel

private theorem box27686_18_gram361_run : box27686_18_gram359_right.bind (run row27686Orientation.signs 25 0x85b995b8b59885a498a3a9839873b5739573857385715371a341a490a94084a7b79497a387a3a98375a154a1a471a371a041) = box27686_18_gram361_run0 :=
  box27686_18_gram361_run0_eq

def box27686_18_gram361 : Tree 12 := .close 25 0x85b995b8b59885a498a3a9839873b5739573857385715371a341a490a94084a7b79497a387a3a98375a154a1a471a371a041
private theorem box27686_18_gram361_checked : box27686_18_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram361_run (by decide +kernel)

def box27686_18_gram359 : Tree 12 := .split 22 0xb783b3988793849398738041a9409840849380739871847184314031974087a3a073a471a371437197417031 1 10 (126806222895172) box27686_18_gram360 box27686_18_gram361
private theorem box27686_18_gram359_checked : box27686_18_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram358_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram359_run box27686_18_gram359_left_eq box27686_18_gram359_right_eq box27686_18_gram360_checked box27686_18_gram361_checked

private def box27686_18_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram358_right.bind (run row27686Orientation.signs 23 0xb7838793a9409840849321738073987184715371a041843140313270974087a375a3a072a471a371437197417031))).map Grid.toRows)
private def box27686_18_gram362_run0 : Option (Grid 12) := box27686_18_gram362_run0Rows.map Grid.ofRows
private theorem box27686_18_gram362_run0_eq : (box27686_18_gram358_right.bind (run row27686Orientation.signs 23 0xb7838793a9409840849321738073987184715371a041843140313270974087a375a3a072a471a371437197417031)) = box27686_18_gram362_run0 := by decide +kernel

private theorem box27686_18_gram362_run : box27686_18_gram358_right.bind (run row27686Orientation.signs 23 0xb7838793a9409840849321738073987184715371a041843140313270974087a375a3a072a471a371437197417031) = box27686_18_gram362_run0 :=
  box27686_18_gram362_run0_eq

private def box27686_18_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram362_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram362_left : Option (Grid 12) := box27686_18_gram362_leftRows.map Grid.ofRows
private theorem box27686_18_gram362_left_eq : splitChild? row27686Orientation.signs box27686_18_gram362_run0 0 0 1 10 (126806222895172) false = box27686_18_gram362_left := by decide +kernel

private def box27686_18_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram362_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram362_right : Option (Grid 12) := box27686_18_gram362_rightRows.map Grid.ofRows
private theorem box27686_18_gram362_right_eq : splitChild? row27686Orientation.signs box27686_18_gram362_run0 0 0 1 10 (126806222895172) true = box27686_18_gram362_right := by decide +kernel

private def box27686_18_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram362_left.bind (run row27686Orientation.signs 15 0x40a880a4a094a9838073a341a041a49087a390a38493a983a471a371a041))).map Grid.toRows)
private def box27686_18_gram363_run0 : Option (Grid 12) := box27686_18_gram363_run0Rows.map Grid.ofRows
private theorem box27686_18_gram363_run0_eq : (box27686_18_gram362_left.bind (run row27686Orientation.signs 15 0x40a880a4a094a9838073a341a041a49087a390a38493a983a471a371a041)) = box27686_18_gram363_run0 := by decide +kernel

private theorem box27686_18_gram363_run : box27686_18_gram362_left.bind (run row27686Orientation.signs 15 0x40a880a4a094a9838073a341a041a49087a390a38493a983a471a371a041) = box27686_18_gram363_run0 :=
  box27686_18_gram363_run0_eq

def box27686_18_gram363 : Tree 12 := .close 15 0x40a880a4a094a9838073a341a041a49087a390a38493a983a471a371a041
private theorem box27686_18_gram363_checked : box27686_18_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram363_run (by decide +kernel)

private def box27686_18_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram362_right.bind (run row27686Orientation.signs 32 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b7928571862192a0a94061a5b265b573857382738173a65363526320b3989873527360525371a0419740b79497a387a392a390a3a983a2735273507375a1a471a371))).map Grid.toRows)
private def box27686_18_gram364_run0 : Option (Grid 12) := box27686_18_gram364_run0Rows.map Grid.ofRows
private theorem box27686_18_gram364_run0_eq : (box27686_18_gram362_right.bind (run row27686Orientation.signs 32 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b7928571862192a0a94061a5b265b573857382738173a65363526320b3989873527360525371a0419740b79497a387a392a390a3a983a2735273507375a1a471a371)) = box27686_18_gram364_run0 := by decide +kernel

private def box27686_18_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram364_run0.bind (run row27686Orientation.signs 25 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b792))).map Grid.toRows)
private def box27686_18_gram364_run32 : Option (Grid 12) := box27686_18_gram364_run32Rows.map Grid.ofRows
private theorem box27686_18_gram364_run32_eq : (box27686_18_gram364_run0.bind (run row27686Orientation.signs 25 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b792)) = box27686_18_gram364_run32 := by decide +kernel

private theorem box27686_18_gram364_run : box27686_18_gram362_right.bind (run row27686Orientation.signs 57 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b7928571862192a0a94061a5b265b573857382738173a65363526320b3989873527360525371a0419740b79497a387a392a390a3a983a2735273507375a1a471a371) = box27686_18_gram364_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b7928571862192a0a94061a5b265b573857382738173a65363526320b3989873527360525371a0419740b79497a387a392a390a3a983a2735273507375a1a471a371 box27686_18_gram364_run0_eq (box27686_18_gram364_run32_eq)

def box27686_18_gram364 : Tree 12 := .close 57 0x536263b8b3a886b5b375b573ba32b732b7a8b3a8b375b265b573b792ba32b7a8b375b265b573b792b352ba32b265b573b7928571862192a0a94061a5b265b573857382738173a65363526320b3989873527360525371a0419740b79497a387a392a390a3a983a2735273507375a1a471a371
private theorem box27686_18_gram364_checked : box27686_18_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram362_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram364_run (by decide +kernel)

def box27686_18_gram362 : Tree 12 := .split 23 0xb7838793a9409840849321738073987184715371a041843140313270974087a375a3a072a471a371437197417031 1 10 (126806222895172) box27686_18_gram363 box27686_18_gram364
private theorem box27686_18_gram362_checked : box27686_18_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram362_run box27686_18_gram362_left_eq box27686_18_gram362_right_eq box27686_18_gram363_checked box27686_18_gram364_checked

def box27686_18_gram358 : Tree 12 := .split 0 0x0 1 7 (-103808708221116) box27686_18_gram359 box27686_18_gram362
private theorem box27686_18_gram358_checked : box27686_18_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram358_run box27686_18_gram358_left_eq box27686_18_gram358_right_eq box27686_18_gram359_checked box27686_18_gram362_checked

def box27686_18_gram352 : Tree 12 := .split 0 0x0 3 7 (-18970789882913) box27686_18_gram353 box27686_18_gram358
theorem box27686_18_gram352_checked : box27686_18_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram352_run box27686_18_gram352_left_eq box27686_18_gram352_right_eq box27686_18_gram353_checked box27686_18_gram358_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
