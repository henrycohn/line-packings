module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram372_left.bind (run row27686Orientation.signs 6 0x914087a3a341403191434371))).map Grid.toRows)
private def box27686_15_gram373_run0 : Option (Grid 12) := box27686_15_gram373_run0Rows.map Grid.ofRows
private theorem box27686_15_gram373_run0_eq : (box27686_15_gram372_left.bind (run row27686Orientation.signs 6 0x914087a3a341403191434371)) = box27686_15_gram373_run0 := by decide +kernel

private theorem box27686_15_gram373_run : box27686_15_gram372_left.bind (run row27686Orientation.signs 6 0x914087a3a341403191434371) = box27686_15_gram373_run0 :=
  box27686_15_gram373_run0_eq

private def box27686_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram373_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram373_left : Option (Grid 12) := box27686_15_gram373_leftRows.map Grid.ofRows
private theorem box27686_15_gram373_left_eq : splitChild? row27686Orientation.signs box27686_15_gram373_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram373_left := by decide +kernel

private def box27686_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram373_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram373_right : Option (Grid 12) := box27686_15_gram373_rightRows.map Grid.ofRows
private theorem box27686_15_gram373_right_eq : splitChild? row27686Orientation.signs box27686_15_gram373_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram373_right := by decide +kernel

private def box27686_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram373_left.bind (run row27686Orientation.signs 12 0x984084a7879384938073987140319740a471437197417031))).map Grid.toRows)
private def box27686_15_gram374_run0 : Option (Grid 12) := box27686_15_gram374_run0Rows.map Grid.ofRows
private theorem box27686_15_gram374_run0_eq : (box27686_15_gram373_left.bind (run row27686Orientation.signs 12 0x984084a7879384938073987140319740a471437197417031)) = box27686_15_gram374_run0 := by decide +kernel

private theorem box27686_15_gram374_run : box27686_15_gram373_left.bind (run row27686Orientation.signs 12 0x984084a7879384938073987140319740a471437197417031) = box27686_15_gram374_run0 :=
  box27686_15_gram374_run0_eq

private def box27686_15_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram374_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram374_left : Option (Grid 12) := box27686_15_gram374_leftRows.map Grid.ofRows
private theorem box27686_15_gram374_left_eq : splitChild? row27686Orientation.signs box27686_15_gram374_run0 0 0 1 10 (148913746987458) false = box27686_15_gram374_left := by decide +kernel

private def box27686_15_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram374_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram374_right : Option (Grid 12) := box27686_15_gram374_rightRows.map Grid.ofRows
private theorem box27686_15_gram374_right_eq : splitChild? row27686Orientation.signs box27686_15_gram374_run0 0 0 1 10 (148913746987458) true = box27686_15_gram374_right := by decide +kernel

private def box27686_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram374_left.bind (run row27686Orientation.signs 10 0x8793a9409740a04187a3a98375a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram375_run0 : Option (Grid 12) := box27686_15_gram375_run0Rows.map Grid.ofRows
private theorem box27686_15_gram375_run0_eq : (box27686_15_gram374_left.bind (run row27686Orientation.signs 10 0x8793a9409740a04187a3a98375a1a471a371a051)) = box27686_15_gram375_run0 := by decide +kernel

private theorem box27686_15_gram375_run : box27686_15_gram374_left.bind (run row27686Orientation.signs 10 0x8793a9409740a04187a3a98375a1a471a371a051) = box27686_15_gram375_run0 :=
  box27686_15_gram375_run0_eq

private def box27686_15_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram375_run0 0 0 3 7 (-2410771900524) false).map Grid.toRows)
private def box27686_15_gram375_left : Option (Grid 12) := box27686_15_gram375_leftRows.map Grid.ofRows
private theorem box27686_15_gram375_left_eq : splitChild? row27686Orientation.signs box27686_15_gram375_run0 0 0 3 7 (-2410771900524) false = box27686_15_gram375_left := by decide +kernel

private def box27686_15_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram375_run0 0 0 3 7 (-2410771900524) true).map Grid.toRows)
private def box27686_15_gram375_right : Option (Grid 12) := box27686_15_gram375_rightRows.map Grid.ofRows
private theorem box27686_15_gram375_right_eq : splitChild? row27686Orientation.signs box27686_15_gram375_run0 0 0 3 7 (-2410771900524) true = box27686_15_gram375_right := by decide +kernel

private def box27686_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram375_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a2735273b7813270b3a9b398b79497a38793b193a98398739173a37153717031))).map Grid.toRows)
private def box27686_15_gram376_run0 : Option (Grid 12) := box27686_15_gram376_run0Rows.map Grid.ofRows
private theorem box27686_15_gram376_run0_eq : (box27686_15_gram375_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a2735273b7813270b3a9b398b79497a38793b193a98398739173a37153717031)) = box27686_15_gram376_run0 := by decide +kernel

private theorem box27686_15_gram376_run : box27686_15_gram375_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573a2735273b7813270b3a9b398b79497a38793b193a98398739173a37153717031) = box27686_15_gram376_run0 :=
  box27686_15_gram376_run0_eq

def box27686_15_gram376 : Tree 12 := .close 19 0x52b6b2a3b573a2735273b7813270b3a9b398b79497a38793b193a98398739173a37153717031
private theorem box27686_15_gram376_checked : box27686_15_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram376_run (by decide +kernel)

private def box27686_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram375_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273b781a341a4903270b3a9b398b79497a390a38793b193a983987391738173a073a371537143717031))).map Grid.toRows)
private def box27686_15_gram377_run0 : Option (Grid 12) := box27686_15_gram377_run0Rows.map Grid.ofRows
private theorem box27686_15_gram377_run0_eq : (box27686_15_gram375_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273b781a341a4903270b3a9b398b79497a390a38793b193a983987391738173a073a371537143717031)) = box27686_15_gram377_run0 := by decide +kernel

private theorem box27686_15_gram377_run : box27686_15_gram375_right.bind (run row27686Orientation.signs 25 0x52b6b2a3b573a2735273b781a341a4903270b3a9b398b79497a390a38793b193a983987391738173a073a371537143717031) = box27686_15_gram377_run0 :=
  box27686_15_gram377_run0_eq

def box27686_15_gram377 : Tree 12 := .close 25 0x52b6b2a3b573a2735273b781a341a4903270b3a9b398b79497a390a38793b193a983987391738173a073a371537143717031
private theorem box27686_15_gram377_checked : box27686_15_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram377_run (by decide +kernel)

def box27686_15_gram375 : Tree 12 := .split 10 0x8793a9409740a04187a3a98375a1a471a371a051 3 7 (-2410771900524) box27686_15_gram376 box27686_15_gram377
private theorem box27686_15_gram375_checked : box27686_15_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram375_run box27686_15_gram375_left_eq box27686_15_gram375_right_eq box27686_15_gram376_checked box27686_15_gram377_checked

private def box27686_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram374_right.bind (run row27686Orientation.signs 6 0x9740879387a3a34175a1a471))).map Grid.toRows)
private def box27686_15_gram378_run0 : Option (Grid 12) := box27686_15_gram378_run0Rows.map Grid.ofRows
private theorem box27686_15_gram378_run0_eq : (box27686_15_gram374_right.bind (run row27686Orientation.signs 6 0x9740879387a3a34175a1a471)) = box27686_15_gram378_run0 := by decide +kernel

private theorem box27686_15_gram378_run : box27686_15_gram374_right.bind (run row27686Orientation.signs 6 0x9740879387a3a34175a1a471) = box27686_15_gram378_run0 :=
  box27686_15_gram378_run0_eq

private def box27686_15_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram378_run0 0 0 3 7 (-2410771900524) false).map Grid.toRows)
private def box27686_15_gram378_left : Option (Grid 12) := box27686_15_gram378_leftRows.map Grid.ofRows
private theorem box27686_15_gram378_left_eq : splitChild? row27686Orientation.signs box27686_15_gram378_run0 0 0 3 7 (-2410771900524) false = box27686_15_gram378_left := by decide +kernel

private def box27686_15_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram378_run0 0 0 3 7 (-2410771900524) true).map Grid.toRows)
private def box27686_15_gram378_right : Option (Grid 12) := box27686_15_gram378_rightRows.map Grid.ofRows
private theorem box27686_15_gram378_right_eq : splitChild? row27686Orientation.signs box27686_15_gram378_run0 0 0 3 7 (-2410771900524) true = box27686_15_gram378_right := by decide +kernel

private def box27686_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram378_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba81b781b398b198b7948793b19397839873a273527391738173537132709740b39887a375a398737031))).map Grid.toRows)
private def box27686_15_gram379_run0 : Option (Grid 12) := box27686_15_gram379_run0Rows.map Grid.ofRows
private theorem box27686_15_gram379_run0_eq : (box27686_15_gram378_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba81b781b398b198b7948793b19397839873a273527391738173537132709740b39887a375a398737031)) = box27686_15_gram379_run0 := by decide +kernel

private theorem box27686_15_gram379_run : box27686_15_gram378_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b573ba81b781b398b198b7948793b19397839873a273527391738173537132709740b39887a375a398737031) = box27686_15_gram379_run0 :=
  box27686_15_gram379_run0_eq

def box27686_15_gram379 : Tree 12 := .close 24 0x52b6b2a3b573ba81b781b398b198b7948793b19397839873a273527391738173537132709740b39887a375a398737031
private theorem box27686_15_gram379_checked : box27686_15_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram379_run (by decide +kernel)

private def box27686_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram378_right.bind (run row27686Orientation.signs 32 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265b794879397839873b573a2739273527321739073a051a341403192a03270a9409740b398b79487a375a3b78397839873a273a073907350735371437170313270))).map Grid.toRows)
private def box27686_15_gram380_run0 : Option (Grid 12) := box27686_15_gram380_run0Rows.map Grid.ofRows
private theorem box27686_15_gram380_run0_eq : (box27686_15_gram378_right.bind (run row27686Orientation.signs 32 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265b794879397839873b573a2739273527321739073a051a341403192a03270a9409740b398b79487a375a3b78397839873a273a073907350735371437170313270)) = box27686_15_gram380_run0 := by decide +kernel

private def box27686_15_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram380_run0.bind (run row27686Orientation.signs 20 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265))).map Grid.toRows)
private def box27686_15_gram380_run32 : Option (Grid 12) := box27686_15_gram380_run32Rows.map Grid.ofRows
private theorem box27686_15_gram380_run32_eq : (box27686_15_gram380_run0.bind (run row27686Orientation.signs 20 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265)) = box27686_15_gram380_run32 := by decide +kernel

private theorem box27686_15_gram380_run : box27686_15_gram378_right.bind (run row27686Orientation.signs 52 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265b794879397839873b573a2739273527321739073a051a341403192a03270a9409740b398b79487a375a3b78397839873a273a073907350735371437170313270) = box27686_15_gram380_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265b794879397839873b573a2739273527321739073a051a341403192a03270a9409740b398b79487a375a3b78397839873a273a073907350735371437170313270 box27686_15_gram380_run0_eq (box27686_15_gram380_run32_eq)

def box27686_15_gram380 : Tree 12 := .close 52 0xb1626152b132b3a9a9b8b2a852b6b265b2a3b1939873b57382739173b792ba32a9409740b398b265b794879397839873b573a2739273527321739073a051a341403192a03270a9409740b398b79487a375a3b78397839873a273a073907350735371437170313270
private theorem box27686_15_gram380_checked : box27686_15_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram380_run (by decide +kernel)

def box27686_15_gram378 : Tree 12 := .split 6 0x9740879387a3a34175a1a471 3 7 (-2410771900524) box27686_15_gram379 box27686_15_gram380
private theorem box27686_15_gram378_checked : box27686_15_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram378_run box27686_15_gram378_left_eq box27686_15_gram378_right_eq box27686_15_gram379_checked box27686_15_gram380_checked

def box27686_15_gram374 : Tree 12 := .split 12 0x984084a7879384938073987140319740a471437197417031 1 10 (148913746987458) box27686_15_gram375 box27686_15_gram378
private theorem box27686_15_gram374_checked : box27686_15_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram374_run box27686_15_gram374_left_eq box27686_15_gram374_right_eq box27686_15_gram375_checked box27686_15_gram378_checked

private def box27686_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram373_right.bind (run row27686Orientation.signs 19 0x984084932173807398718471503140313270974087a38473914387a1a3715371437197417031))).map Grid.toRows)
private def box27686_15_gram381_run0 : Option (Grid 12) := box27686_15_gram381_run0Rows.map Grid.ofRows
private theorem box27686_15_gram381_run0_eq : (box27686_15_gram373_right.bind (run row27686Orientation.signs 19 0x984084932173807398718471503140313270974087a38473914387a1a3715371437197417031)) = box27686_15_gram381_run0 := by decide +kernel

private theorem box27686_15_gram381_run : box27686_15_gram373_right.bind (run row27686Orientation.signs 19 0x984084932173807398718471503140313270974087a38473914387a1a3715371437197417031) = box27686_15_gram381_run0 :=
  box27686_15_gram381_run0_eq

private def box27686_15_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram381_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram381_left : Option (Grid 12) := box27686_15_gram381_leftRows.map Grid.ofRows
private theorem box27686_15_gram381_left_eq : splitChild? row27686Orientation.signs box27686_15_gram381_run0 0 0 1 10 (148913746987458) false = box27686_15_gram381_left := by decide +kernel

private def box27686_15_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram381_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram381_right : Option (Grid 12) := box27686_15_gram381_rightRows.map Grid.ofRows
private theorem box27686_15_gram381_right_eq : splitChild? row27686Orientation.signs box27686_15_gram381_run0 0 0 1 10 (148913746987458) true = box27686_15_gram381_right := by decide +kernel

private def box27686_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram381_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58793a6536352a9409740632087a3a983a273527360525371a341527375a1a471a371a051a041))).map Grid.toRows)
private def box27686_15_gram382_run0 : Option (Grid 12) := box27686_15_gram382_run0Rows.map Grid.ofRows
private theorem box27686_15_gram382_run0_eq : (box27686_15_gram381_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58793a6536352a9409740632087a3a983a273527360525371a341527375a1a471a371a051a041)) = box27686_15_gram382_run0 := by decide +kernel

private def box27686_15_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram382_run0.bind (run row27686Orientation.signs 2 0x61a5a621))).map Grid.toRows)
private def box27686_15_gram382_run32 : Option (Grid 12) := box27686_15_gram382_run32Rows.map Grid.ofRows
private theorem box27686_15_gram382_run32_eq : (box27686_15_gram382_run0.bind (run row27686Orientation.signs 2 0x61a5a621)) = box27686_15_gram382_run32 := by decide +kernel

private theorem box27686_15_gram382_run : box27686_15_gram381_left.bind (run row27686Orientation.signs 34 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58793a6536352a9409740632087a3a983a273527360525371a341527375a1a471a371a051a041) = box27686_15_gram382_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58793a6536352a9409740632087a3a983a273527360525371a341527375a1a471a371a051a041 box27686_15_gram382_run0_eq (box27686_15_gram382_run32_eq)

private def box27686_15_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram382_run32 0 0 3 7 (-2410771900524) false).map Grid.toRows)
private def box27686_15_gram382_left : Option (Grid 12) := box27686_15_gram382_leftRows.map Grid.ofRows
private theorem box27686_15_gram382_left_eq : splitChild? row27686Orientation.signs box27686_15_gram382_run32 0 0 3 7 (-2410771900524) false = box27686_15_gram382_left := by decide +kernel

private def box27686_15_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram382_run32 0 0 3 7 (-2410771900524) true).map Grid.toRows)
private def box27686_15_gram382_right : Option (Grid 12) := box27686_15_gram382_rightRows.map Grid.ofRows
private theorem box27686_15_gram382_right_eq : splitChild? row27686Orientation.signs box27686_15_gram382_run32 0 0 3 7 (-2410771900524) true = box27686_15_gram382_right := by decide +kernel

private def box27686_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram382_left.bind (run row27686Orientation.signs 32 0x529696a5a693957395629671a621632196b861a59873a27352739173217376929671a621862192a03270a940974097a387a375a392a3a983a27382732173a0737653a37170313270))).map Grid.toRows)
private def box27686_15_gram383_run0 : Option (Grid 12) := box27686_15_gram383_run0Rows.map Grid.ofRows
private theorem box27686_15_gram383_run0_eq : (box27686_15_gram382_left.bind (run row27686Orientation.signs 32 0x529696a5a693957395629671a621632196b861a59873a27352739173217376929671a621862192a03270a940974097a387a375a392a3a983a27382732173a0737653a37170313270)) = box27686_15_gram383_run0 := by decide +kernel

private def box27686_15_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram383_run0.bind (run row27686Orientation.signs 4 0x529696a5a6939573))).map Grid.toRows)
private def box27686_15_gram383_run32 : Option (Grid 12) := box27686_15_gram383_run32Rows.map Grid.ofRows
private theorem box27686_15_gram383_run32_eq : (box27686_15_gram383_run0.bind (run row27686Orientation.signs 4 0x529696a5a6939573)) = box27686_15_gram383_run32 := by decide +kernel

private theorem box27686_15_gram383_run : box27686_15_gram382_left.bind (run row27686Orientation.signs 36 0x529696a5a693957395629671a621632196b861a59873a27352739173217376929671a621862192a03270a940974097a387a375a392a3a983a27382732173a0737653a37170313270) = box27686_15_gram383_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x529696a5a693957395629671a621632196b861a59873a27352739173217376929671a621862192a03270a940974097a387a375a392a3a983a27382732173a0737653a37170313270 box27686_15_gram383_run0_eq (box27686_15_gram383_run32_eq)

def box27686_15_gram383 : Tree 12 := .close 36 0x529696a5a693957395629671a621632196b861a59873a27352739173217376929671a621862192a03270a940974097a387a375a392a3a983a27382732173a0737653a37170313270
private theorem box27686_15_gram383_checked : box27686_15_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram383_run (by decide +kernel)

private def box27686_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram382_right.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a27352739173217376929671a051a3414031a621862192a03270974061a597a387a392a390a3a983a273827381732173a07350737653a3716371537143717031a6213270))).map Grid.toRows)
private def box27686_15_gram384_run0 : Option (Grid 12) := box27686_15_gram384_run0Rows.map Grid.ofRows
private theorem box27686_15_gram384_run0_eq : (box27686_15_gram382_right.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a27352739173217376929671a051a3414031a621862192a03270974061a597a387a392a390a3a983a273827381732173a07350737653a3716371537143717031a6213270)) = box27686_15_gram384_run0 := by decide +kernel

private def box27686_15_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram384_run0.bind (run row27686Orientation.signs 23 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a2735273))).map Grid.toRows)
private def box27686_15_gram384_run32 : Option (Grid 12) := box27686_15_gram384_run32Rows.map Grid.ofRows
private theorem box27686_15_gram384_run32_eq : (box27686_15_gram384_run0.bind (run row27686Orientation.signs 23 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a2735273)) = box27686_15_gram384_run32 := by decide +kernel

private theorem box27686_15_gram384_run : box27686_15_gram382_right.bind (run row27686Orientation.signs 55 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a27352739173217376929671a051a3414031a621862192a03270974061a597a387a392a390a3a983a273827381732173a07350737653a3716371537143717031a6213270) = box27686_15_gram384_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a27352739173217376929671a051a3414031a621862192a03270974061a597a387a392a390a3a983a273827381732173a07350737653a3716371537143717031a6213270 box27686_15_gram384_run0_eq (box27686_15_gram384_run32_eq)

def box27686_15_gram384 : Tree 12 := .close 55 0x7693967397537692637297629562769196715371762192a0a940974096b861a597a375a392a3a9839873a27352739173217376929671a051a3414031a621862192a03270974061a597a387a392a390a3a983a273827381732173a07350737653a3716371537143717031a6213270
private theorem box27686_15_gram384_checked : box27686_15_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram384_run (by decide +kernel)

def box27686_15_gram382 : Tree 12 := .split 34 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58793a6536352a9409740632087a3a983a273527360525371a341527375a1a471a371a051a041 3 7 (-2410771900524) box27686_15_gram383 box27686_15_gram384
private theorem box27686_15_gram382_checked : box27686_15_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram382_run box27686_15_gram382_left_eq box27686_15_gram382_right_eq box27686_15_gram383_checked box27686_15_gram384_checked

private def box27686_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram381_right.bind (run row27686Orientation.signs 32 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a9409740914061a590a376a2a621a94061a5a62161a5a0515031a62161a5a67587939783a65363525371632087a375a3a273527360525371a3415273507375a1a471))).map Grid.toRows)
private def box27686_15_gram385_run0 : Option (Grid 12) := box27686_15_gram385_run0Rows.map Grid.ofRows
private theorem box27686_15_gram385_run0_eq : (box27686_15_gram381_right.bind (run row27686Orientation.signs 32 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a9409740914061a590a376a2a621a94061a5a62161a5a0515031a62161a5a67587939783a65363525371632087a375a3a273527360525371a3415273507375a1a471)) = box27686_15_gram385_run0 := by decide +kernel

private def box27686_15_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram385_run0.bind (run row27686Orientation.signs 32 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a940))).map Grid.toRows)
private def box27686_15_gram385_run32 : Option (Grid 12) := box27686_15_gram385_run32Rows.map Grid.ofRows
private theorem box27686_15_gram385_run32_eq : (box27686_15_gram385_run0.bind (run row27686Orientation.signs 32 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a940)) = box27686_15_gram385_run32 := by decide +kernel

private def box27686_15_gram385_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram385_run32.bind (run row27686Orientation.signs 17 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651))).map Grid.toRows)
private def box27686_15_gram385_run64 : Option (Grid 12) := box27686_15_gram385_run64Rows.map Grid.ofRows
private theorem box27686_15_gram385_run64_eq : (box27686_15_gram385_run32.bind (run row27686Orientation.signs 17 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651)) = box27686_15_gram385_run64 := by decide +kernel

private theorem box27686_15_gram385_run : box27686_15_gram381_right.bind (run row27686Orientation.signs 81 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a9409740914061a590a376a2a621a94061a5a62161a5a0515031a62161a5a67587939783a65363525371632087a375a3a273527360525371a3415273507375a1a471) = box27686_15_gram385_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a9409740914061a590a376a2a621a94061a5a62161a5a0515031a62161a5a67587939783a65363525371632087a375a3a273527360525371a3415273507375a1a471 box27686_15_gram385_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a940 box27686_15_gram385_run32_eq (box27686_15_gram385_run64_eq))

private def box27686_15_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram385_run64 0 0 3 7 (-2410771900524) false).map Grid.toRows)
private def box27686_15_gram385_left : Option (Grid 12) := box27686_15_gram385_leftRows.map Grid.ofRows
private theorem box27686_15_gram385_left_eq : splitChild? row27686Orientation.signs box27686_15_gram385_run64 0 0 3 7 (-2410771900524) false = box27686_15_gram385_left := by decide +kernel

private def box27686_15_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram385_run64 0 0 3 7 (-2410771900524) true).map Grid.toRows)
private def box27686_15_gram385_right : Option (Grid 12) := box27686_15_gram385_rightRows.map Grid.ofRows
private theorem box27686_15_gram385_right_eq : splitChild? row27686Orientation.signs box27686_15_gram385_run64 0 0 3 7 (-2410771900524) true = box27686_15_gram385_right := by decide +kernel

private def box27686_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram385_left.bind (run row27686Orientation.signs 23 0x769396739753769263729762956276919681637192a03270974086b996b892a397839873a2735273917370313270))).map Grid.toRows)
private def box27686_15_gram386_run0 : Option (Grid 12) := box27686_15_gram386_run0Rows.map Grid.ofRows
private theorem box27686_15_gram386_run0_eq : (box27686_15_gram385_left.bind (run row27686Orientation.signs 23 0x769396739753769263729762956276919681637192a03270974086b996b892a397839873a2735273917370313270)) = box27686_15_gram386_run0 := by decide +kernel

private theorem box27686_15_gram386_run : box27686_15_gram385_left.bind (run row27686Orientation.signs 23 0x769396739753769263729762956276919681637192a03270974086b996b892a397839873a2735273917370313270) = box27686_15_gram386_run0 :=
  box27686_15_gram386_run0_eq

def box27686_15_gram386 : Tree 12 := .close 23 0x769396739753769263729762956276919681637192a03270974086b996b892a397839873a2735273917370313270
private theorem box27686_15_gram386_checked : box27686_15_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram385_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram386_run (by decide +kernel)

private def box27686_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram385_right.bind (run row27686Orientation.signs 32 0x76939673975376926372976295627691968163715371862192a03270a9409740914086b996b861a5a67575a392a390a397839873a2738273527381732173a0739143769196815371437182617031a62186213270))).map Grid.toRows)
private def box27686_15_gram387_run0 : Option (Grid 12) := box27686_15_gram387_run0Rows.map Grid.ofRows
private theorem box27686_15_gram387_run0_eq : (box27686_15_gram385_right.bind (run row27686Orientation.signs 32 0x76939673975376926372976295627691968163715371862192a03270a9409740914086b996b861a5a67575a392a390a397839873a2738273527381732173a0739143769196815371437182617031a62186213270)) = box27686_15_gram387_run0 := by decide +kernel

private def box27686_15_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram387_run0.bind (run row27686Orientation.signs 10 0x7693967397537692637297629562769196816371))).map Grid.toRows)
private def box27686_15_gram387_run32 : Option (Grid 12) := box27686_15_gram387_run32Rows.map Grid.ofRows
private theorem box27686_15_gram387_run32_eq : (box27686_15_gram387_run0.bind (run row27686Orientation.signs 10 0x7693967397537692637297629562769196816371)) = box27686_15_gram387_run32 := by decide +kernel

private theorem box27686_15_gram387_run : box27686_15_gram385_right.bind (run row27686Orientation.signs 42 0x76939673975376926372976295627691968163715371862192a03270a9409740914086b996b861a5a67575a392a390a397839873a2738273527381732173a0739143769196815371437182617031a62186213270) = box27686_15_gram387_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x76939673975376926372976295627691968163715371862192a03270a9409740914086b996b861a5a67575a392a390a397839873a2738273527381732173a0739143769196815371437182617031a62186213270 box27686_15_gram387_run0_eq (box27686_15_gram387_run32_eq)

def box27686_15_gram387 : Tree 12 := .close 42 0x76939673975376926372976295627691968163715371862192a03270a9409740914086b996b861a5a67575a392a390a397839873a2738273527381732173a0739143769196815371437182617031a62186213270
private theorem box27686_15_gram387_checked : box27686_15_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram385_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram387_run (by decide +kernel)

def box27686_15_gram385 : Tree 12 := .split 81 0x86b996b861a59681a651862186b996b861a59681a621862186b996b861a59671a651a621862186b996b861a59671a651a6218621a940914086b996b861a58793987376a29671a651a6218621974086b961a590a39873827376a29671a651a621a9409740914061a590a376a2a621a94061a5a62161a5a0515031a62161a5a67587939783a65363525371632087a375a3a273527360525371a3415273507375a1a471 3 7 (-2410771900524) box27686_15_gram386 box27686_15_gram387
private theorem box27686_15_gram385_checked : box27686_15_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram385_run box27686_15_gram385_left_eq box27686_15_gram385_right_eq box27686_15_gram386_checked box27686_15_gram387_checked

def box27686_15_gram381 : Tree 12 := .split 19 0x984084932173807398718471503140313270974087a38473914387a1a3715371437197417031 1 10 (148913746987458) box27686_15_gram382 box27686_15_gram385
private theorem box27686_15_gram381_checked : box27686_15_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram373_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram381_run box27686_15_gram381_left_eq box27686_15_gram381_right_eq box27686_15_gram382_checked box27686_15_gram385_checked

def box27686_15_gram373 : Tree 12 := .split 6 0x914087a3a341403191434371 1 7 (-102650048262245) box27686_15_gram374 box27686_15_gram381
theorem box27686_15_gram373_checked : box27686_15_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram372_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram373_run box27686_15_gram373_left_eq box27686_15_gram373_right_eq box27686_15_gram374_checked box27686_15_gram381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
