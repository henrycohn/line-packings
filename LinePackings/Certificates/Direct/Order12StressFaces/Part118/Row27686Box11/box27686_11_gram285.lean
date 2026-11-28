module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram284_left.bind (run row27686Orientation.signs 6 0x974191409531403191434371))).map Grid.toRows)
private def box27686_11_gram285_run0 : Option (Grid 12) := box27686_11_gram285_run0Rows.map Grid.ofRows
private theorem box27686_11_gram285_run0_eq : (box27686_11_gram284_left.bind (run row27686Orientation.signs 6 0x974191409531403191434371)) = box27686_11_gram285_run0 := by decide +kernel

private theorem box27686_11_gram285_run : box27686_11_gram284_left.bind (run row27686Orientation.signs 6 0x974191409531403191434371) = box27686_11_gram285_run0 :=
  box27686_11_gram285_run0_eq

private def box27686_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram285_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram285_left : Option (Grid 12) := box27686_11_gram285_leftRows.map Grid.ofRows
private theorem box27686_11_gram285_left_eq : splitChild? row27686Orientation.signs box27686_11_gram285_run0 0 0 1 10 (136074157382387) false = box27686_11_gram285_left := by decide +kernel

private def box27686_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram285_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram285_right : Option (Grid 12) := box27686_11_gram285_rightRows.map Grid.ofRows
private theorem box27686_11_gram285_right_eq : splitChild? row27686Orientation.signs box27686_11_gram285_run0 0 0 1 10 (136074157382387) true = box27686_11_gram285_right := by decide +kernel

private theorem box27686_11_gram286_run : box27686_11_gram285_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram285_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram285_left

private def box27686_11_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram285_left 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram286_left : Option (Grid 12) := box27686_11_gram286_leftRows.map Grid.ofRows
private theorem box27686_11_gram286_left_eq : splitChild? row27686Orientation.signs box27686_11_gram285_left 0 0 3 7 (-22143845714880) false = box27686_11_gram286_left := by decide +kernel

private def box27686_11_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram285_left 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram286_right : Option (Grid 12) := box27686_11_gram286_rightRows.map Grid.ofRows
private theorem box27686_11_gram286_right_eq : splitChild? row27686Orientation.signs box27686_11_gram285_left 0 0 3 7 (-22143845714880) true = box27686_11_gram286_right := by decide +kernel

private theorem box27686_11_gram287_run : box27686_11_gram286_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram286_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram286_left

private def box27686_11_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram286_left 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram287_left : Option (Grid 12) := box27686_11_gram287_leftRows.map Grid.ofRows
private theorem box27686_11_gram287_left_eq : splitChild? row27686Orientation.signs box27686_11_gram286_left 0 0 1 7 (-101108986783526) false = box27686_11_gram287_left := by decide +kernel

private def box27686_11_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram286_left 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram287_right : Option (Grid 12) := box27686_11_gram287_rightRows.map Grid.ofRows
private theorem box27686_11_gram287_right_eq : splitChild? row27686Orientation.signs box27686_11_gram286_left 0 0 1 7 (-101108986783526) true = box27686_11_gram287_right := by decide +kernel

private def box27686_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram287_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_11_gram288_run0 : Option (Grid 12) := box27686_11_gram288_run0Rows.map Grid.ofRows
private theorem box27686_11_gram288_run0_eq : (box27686_11_gram287_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_11_gram288_run0 := by decide +kernel

private theorem box27686_11_gram288_run : box27686_11_gram287_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_11_gram288_run0 :=
  box27686_11_gram288_run0_eq

def box27686_11_gram288 : Tree 12 := .close 3 0x417343717341
private theorem box27686_11_gram288_checked : box27686_11_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram288_run (by decide +kernel)

private def box27686_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram287_right.bind (run row27686Orientation.signs 3 0x317471434371))).map Grid.toRows)
private def box27686_11_gram289_run0 : Option (Grid 12) := box27686_11_gram289_run0Rows.map Grid.ofRows
private theorem box27686_11_gram289_run0_eq : (box27686_11_gram287_right.bind (run row27686Orientation.signs 3 0x317471434371)) = box27686_11_gram289_run0 := by decide +kernel

private theorem box27686_11_gram289_run : box27686_11_gram287_right.bind (run row27686Orientation.signs 3 0x317471434371) = box27686_11_gram289_run0 :=
  box27686_11_gram289_run0_eq

def box27686_11_gram289 : Tree 12 := .close 3 0x317471434371
private theorem box27686_11_gram289_checked : box27686_11_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram287_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram289_run (by decide +kernel)

def box27686_11_gram287 : Tree 12 := .split 0 0x0 1 7 (-101108986783526) box27686_11_gram288 box27686_11_gram289
private theorem box27686_11_gram287_checked : box27686_11_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram286_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram287_run box27686_11_gram287_left_eq box27686_11_gram287_right_eq box27686_11_gram288_checked box27686_11_gram289_checked

private theorem box27686_11_gram290_run : box27686_11_gram286_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram286_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram286_right

private def box27686_11_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram286_right 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram290_left : Option (Grid 12) := box27686_11_gram290_leftRows.map Grid.ofRows
private theorem box27686_11_gram290_left_eq : splitChild? row27686Orientation.signs box27686_11_gram286_right 0 0 1 7 (-101108986783526) false = box27686_11_gram290_left := by decide +kernel

private def box27686_11_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram286_right 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram290_right : Option (Grid 12) := box27686_11_gram290_rightRows.map Grid.ofRows
private theorem box27686_11_gram290_right_eq : splitChild? row27686Orientation.signs box27686_11_gram286_right 0 0 1 7 (-101108986783526) true = box27686_11_gram290_right := by decide +kernel

private def box27686_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram290_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_11_gram291_run0 : Option (Grid 12) := box27686_11_gram291_run0Rows.map Grid.ofRows
private theorem box27686_11_gram291_run0_eq : (box27686_11_gram290_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_11_gram291_run0 := by decide +kernel

private theorem box27686_11_gram291_run : box27686_11_gram290_left.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_11_gram291_run0 :=
  box27686_11_gram291_run0_eq

def box27686_11_gram291 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_11_gram291_checked : box27686_11_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram291_run (by decide +kernel)

private def box27686_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram290_right.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b1a5b265b2a39873b5738273817387a1ba81b781b198b193917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031))).map Grid.toRows)
private def box27686_11_gram292_run0 : Option (Grid 12) := box27686_11_gram292_run0Rows.map Grid.ofRows
private theorem box27686_11_gram292_run0_eq : (box27686_11_gram290_right.bind (run row27686Orientation.signs 32 0xb562b532b281b398b19852b6b1a5b265b2a39873b5738273817387a1ba81b781b198b193917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031)) = box27686_11_gram292_run0 := by decide +kernel

private def box27686_11_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram292_run0.bind (run row27686Orientation.signs 8 0xb562b532b281b398b19852b6b1a5b265))).map Grid.toRows)
private def box27686_11_gram292_run32 : Option (Grid 12) := box27686_11_gram292_run32Rows.map Grid.ofRows
private theorem box27686_11_gram292_run32_eq : (box27686_11_gram292_run0.bind (run row27686Orientation.signs 8 0xb562b532b281b398b19852b6b1a5b265)) = box27686_11_gram292_run32 := by decide +kernel

private theorem box27686_11_gram292_run : box27686_11_gram290_right.bind (run row27686Orientation.signs 40 0xb562b532b281b398b19852b6b1a5b265b2a39873b5738273817387a1ba81b781b198b193917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031) = box27686_11_gram292_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb562b532b281b398b19852b6b1a5b265b2a39873b5738273817387a1ba81b781b198b193917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031 box27686_11_gram292_run0_eq (box27686_11_gram292_run32_eq)

def box27686_11_gram292 : Tree 12 := .close 40 0xb562b532b281b398b19852b6b1a5b265b2a39873b5738273817387a1ba81b781b198b193917381739740b398b794879397839873a273527321739871537140313270974087a375a375a1a37143717031
private theorem box27686_11_gram292_checked : box27686_11_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram292_run (by decide +kernel)

def box27686_11_gram290 : Tree 12 := .split 0 0x0 1 7 (-101108986783526) box27686_11_gram291 box27686_11_gram292
private theorem box27686_11_gram290_checked : box27686_11_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram286_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram290_run box27686_11_gram290_left_eq box27686_11_gram290_right_eq box27686_11_gram291_checked box27686_11_gram292_checked

def box27686_11_gram286 : Tree 12 := .split 0 0x0 3 7 (-22143845714880) box27686_11_gram287 box27686_11_gram290
private theorem box27686_11_gram286_checked : box27686_11_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram286_run box27686_11_gram286_left_eq box27686_11_gram286_right_eq box27686_11_gram287_checked box27686_11_gram290_checked

private def box27686_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram285_right.bind (run row27686Orientation.signs 5 0xa051504175a154a1a471))).map Grid.toRows)
private def box27686_11_gram293_run0 : Option (Grid 12) := box27686_11_gram293_run0Rows.map Grid.ofRows
private theorem box27686_11_gram293_run0_eq : (box27686_11_gram285_right.bind (run row27686Orientation.signs 5 0xa051504175a154a1a471)) = box27686_11_gram293_run0 := by decide +kernel

private theorem box27686_11_gram293_run : box27686_11_gram285_right.bind (run row27686Orientation.signs 5 0xa051504175a154a1a471) = box27686_11_gram293_run0 :=
  box27686_11_gram293_run0_eq

private def box27686_11_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram293_run0 0 0 3 7 (-22143845714880) false).map Grid.toRows)
private def box27686_11_gram293_left : Option (Grid 12) := box27686_11_gram293_leftRows.map Grid.ofRows
private theorem box27686_11_gram293_left_eq : splitChild? row27686Orientation.signs box27686_11_gram293_run0 0 0 3 7 (-22143845714880) false = box27686_11_gram293_left := by decide +kernel

private def box27686_11_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram293_run0 0 0 3 7 (-22143845714880) true).map Grid.toRows)
private def box27686_11_gram293_right : Option (Grid 12) := box27686_11_gram293_rightRows.map Grid.ofRows
private theorem box27686_11_gram293_right_eq : splitChild? row27686Orientation.signs box27686_11_gram293_run0 0 0 3 7 (-22143845714880) true = box27686_11_gram293_right := by decide +kernel

private theorem box27686_11_gram294_run : box27686_11_gram293_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram293_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram293_left

private def box27686_11_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram293_left 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram294_left : Option (Grid 12) := box27686_11_gram294_leftRows.map Grid.ofRows
private theorem box27686_11_gram294_left_eq : splitChild? row27686Orientation.signs box27686_11_gram293_left 0 0 1 7 (-101108986783526) false = box27686_11_gram294_left := by decide +kernel

private def box27686_11_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram293_left 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram294_right : Option (Grid 12) := box27686_11_gram294_rightRows.map Grid.ofRows
private theorem box27686_11_gram294_right_eq : splitChild? row27686Orientation.signs box27686_11_gram293_left 0 0 1 7 (-101108986783526) true = box27686_11_gram294_right := by decide +kernel

private def box27686_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram294_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_11_gram295_run0 : Option (Grid 12) := box27686_11_gram295_run0Rows.map Grid.ofRows
private theorem box27686_11_gram295_run0_eq : (box27686_11_gram294_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_11_gram295_run0 := by decide +kernel

private theorem box27686_11_gram295_run : box27686_11_gram294_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_11_gram295_run0 :=
  box27686_11_gram295_run0_eq

def box27686_11_gram295 : Tree 12 := .close 3 0x417343717341
private theorem box27686_11_gram295_checked : box27686_11_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram294_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram295_run (by decide +kernel)

private def box27686_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram294_right.bind (run row27686Orientation.signs 3 0x317471434371))).map Grid.toRows)
private def box27686_11_gram296_run0 : Option (Grid 12) := box27686_11_gram296_run0Rows.map Grid.ofRows
private theorem box27686_11_gram296_run0_eq : (box27686_11_gram294_right.bind (run row27686Orientation.signs 3 0x317471434371)) = box27686_11_gram296_run0 := by decide +kernel

private theorem box27686_11_gram296_run : box27686_11_gram294_right.bind (run row27686Orientation.signs 3 0x317471434371) = box27686_11_gram296_run0 :=
  box27686_11_gram296_run0_eq

def box27686_11_gram296 : Tree 12 := .close 3 0x317471434371
private theorem box27686_11_gram296_checked : box27686_11_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram296_run (by decide +kernel)

def box27686_11_gram294 : Tree 12 := .split 0 0x0 1 7 (-101108986783526) box27686_11_gram295 box27686_11_gram296
private theorem box27686_11_gram294_checked : box27686_11_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram294_run box27686_11_gram294_left_eq box27686_11_gram294_right_eq box27686_11_gram295_checked box27686_11_gram296_checked

private def box27686_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram293_right.bind (run row27686Orientation.signs 11 0x984084718793849380919871974087a380a3a3717031))).map Grid.toRows)
private def box27686_11_gram297_run0 : Option (Grid 12) := box27686_11_gram297_run0Rows.map Grid.ofRows
private theorem box27686_11_gram297_run0_eq : (box27686_11_gram293_right.bind (run row27686Orientation.signs 11 0x984084718793849380919871974087a380a3a3717031)) = box27686_11_gram297_run0 := by decide +kernel

private theorem box27686_11_gram297_run : box27686_11_gram293_right.bind (run row27686Orientation.signs 11 0x984084718793849380919871974087a380a3a3717031) = box27686_11_gram297_run0 :=
  box27686_11_gram297_run0_eq

private def box27686_11_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram297_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram297_left : Option (Grid 12) := box27686_11_gram297_leftRows.map Grid.ofRows
private theorem box27686_11_gram297_left_eq : splitChild? row27686Orientation.signs box27686_11_gram297_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram297_left := by decide +kernel

private def box27686_11_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram297_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram297_right : Option (Grid 12) := box27686_11_gram297_rightRows.map Grid.ofRows
private theorem box27686_11_gram297_right_eq : splitChild? row27686Orientation.signs box27686_11_gram297_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram297_right := by decide +kernel

private def box27686_11_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram297_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b573b352b732753252b6b265b573b273b781b7a8ba81b398b1988793b193987352739173817353719740b39887939873403132709840974087a3849375a18471a37143717031))).map Grid.toRows)
private def box27686_11_gram298_run0 : Option (Grid 12) := box27686_11_gram298_run0Rows.map Grid.ofRows
private theorem box27686_11_gram298_run0_eq : (box27686_11_gram297_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b573b352b732753252b6b265b573b273b781b7a8ba81b398b1988793b193987352739173817353719740b39887939873403132709840974087a3849375a18471a37143717031)) = box27686_11_gram298_run0 := by decide +kernel

private def box27686_11_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram298_run0.bind (run row27686Orientation.signs 6 0x43b9b375b793b573b352b732))).map Grid.toRows)
private def box27686_11_gram298_run32 : Option (Grid 12) := box27686_11_gram298_run32Rows.map Grid.ofRows
private theorem box27686_11_gram298_run32_eq : (box27686_11_gram298_run0.bind (run row27686Orientation.signs 6 0x43b9b375b793b573b352b732)) = box27686_11_gram298_run32 := by decide +kernel

private theorem box27686_11_gram298_run : box27686_11_gram297_left.bind (run row27686Orientation.signs 38 0x43b9b375b793b573b352b732753252b6b265b573b273b781b7a8ba81b398b1988793b193987352739173817353719740b39887939873403132709840974087a3849375a18471a37143717031) = box27686_11_gram298_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x43b9b375b793b573b352b732753252b6b265b573b273b781b7a8ba81b398b1988793b193987352739173817353719740b39887939873403132709840974087a3849375a18471a37143717031 box27686_11_gram298_run0_eq (box27686_11_gram298_run32_eq)

def box27686_11_gram298 : Tree 12 := .close 38 0x43b9b375b793b573b352b732753252b6b265b573b273b781b7a8ba81b398b1988793b193987352739173817353719740b39887939873403132709840974087a3849375a18471a37143717031
private theorem box27686_11_gram298_checked : box27686_11_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram298_run (by decide +kernel)

private def box27686_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram297_right.bind (run row27686Orientation.signs 32 0x9273a6536352a9406320b398b7948793b783908398736052a05180415041973197409140b398879384939873527391738073904354718741a0415031403132709840974087a38493a98375a1a4718471a3715371437197317031))).map Grid.toRows)
private def box27686_11_gram299_run0 : Option (Grid 12) := box27686_11_gram299_run0Rows.map Grid.ofRows
private theorem box27686_11_gram299_run0_eq : (box27686_11_gram297_right.bind (run row27686Orientation.signs 32 0x9273a6536352a9406320b398b7948793b783908398736052a05180415041973197409140b398879384939873527391738073904354718741a0415031403132709840974087a38493a98375a1a4718471a3715371437197317031)) = box27686_11_gram299_run0 := by decide +kernel

private def box27686_11_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram299_run0.bind (run row27686Orientation.signs 13 0x9273a6536352a9406320b398b7948793b783908398736052a051))).map Grid.toRows)
private def box27686_11_gram299_run32 : Option (Grid 12) := box27686_11_gram299_run32Rows.map Grid.ofRows
private theorem box27686_11_gram299_run32_eq : (box27686_11_gram299_run0.bind (run row27686Orientation.signs 13 0x9273a6536352a9406320b398b7948793b783908398736052a051)) = box27686_11_gram299_run32 := by decide +kernel

private theorem box27686_11_gram299_run : box27686_11_gram297_right.bind (run row27686Orientation.signs 45 0x9273a6536352a9406320b398b7948793b783908398736052a05180415041973197409140b398879384939873527391738073904354718741a0415031403132709840974087a38493a98375a1a4718471a3715371437197317031) = box27686_11_gram299_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9273a6536352a9406320b398b7948793b783908398736052a05180415041973197409140b398879384939873527391738073904354718741a0415031403132709840974087a38493a98375a1a4718471a3715371437197317031 box27686_11_gram299_run0_eq (box27686_11_gram299_run32_eq)

private def box27686_11_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram299_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram299_left : Option (Grid 12) := box27686_11_gram299_leftRows.map Grid.ofRows
private theorem box27686_11_gram299_left_eq : splitChild? row27686Orientation.signs box27686_11_gram299_run32 0 0 1 10 (147729214248674) false = box27686_11_gram299_left := by decide +kernel

private def box27686_11_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram299_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram299_right : Option (Grid 12) := box27686_11_gram299_rightRows.map Grid.ofRows
private theorem box27686_11_gram299_right_eq : splitChild? row27686Orientation.signs box27686_11_gram299_run32 0 0 1 10 (147729214248674) true = box27686_11_gram299_right := by decide +kernel

private def box27686_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram299_left.bind (run row27686Orientation.signs 32 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3a9839873b573a2735273a6537653b7926352605285715371a051a341a041504197319140b26587a375a392a390a3a983b573a273527375a154a1a471a371a051))).map Grid.toRows)
private def box27686_11_gram300_run0 : Option (Grid 12) := box27686_11_gram300_run0Rows.map Grid.ofRows
private theorem box27686_11_gram300_run0_eq : (box27686_11_gram299_left.bind (run row27686Orientation.signs 32 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3a9839873b573a2735273a6537653b7926352605285715371a051a341a041504197319140b26587a375a392a390a3a983b573a273527375a154a1a471a371a051)) = box27686_11_gram300_run0 := by decide +kernel

private def box27686_11_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram300_run0.bind (run row27686Orientation.signs 32 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3))).map Grid.toRows)
private def box27686_11_gram300_run32 : Option (Grid 12) := box27686_11_gram300_run32Rows.map Grid.ofRows
private theorem box27686_11_gram300_run32_eq : (box27686_11_gram300_run0.bind (run row27686Orientation.signs 32 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3)) = box27686_11_gram300_run32 := by decide +kernel

private def box27686_11_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram300_run32.bind (run row27686Orientation.signs 5 0x85b985a9a9b895b69673))).map Grid.toRows)
private def box27686_11_gram300_run64 : Option (Grid 12) := box27686_11_gram300_run64Rows.map Grid.ofRows
private theorem box27686_11_gram300_run64_eq : (box27686_11_gram300_run32.bind (run row27686Orientation.signs 5 0x85b985a9a9b895b69673)) = box27686_11_gram300_run64 := by decide +kernel

private theorem box27686_11_gram300_run : box27686_11_gram299_left.bind (run row27686Orientation.signs 69 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3a9839873b573a2735273a6537653b7926352605285715371a051a341a041504197319140b26587a375a392a390a3a983b573a273527375a154a1a471a371a051) = box27686_11_gram300_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3a9839873b573a2735273a6537653b7926352605285715371a051a341a041504197319140b26587a375a392a390a3a983b573a273527375a154a1a471a371a051 box27686_11_gram300_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3 box27686_11_gram300_run32_eq (box27686_11_gram300_run64_eq))

def box27686_11_gram300 : Tree 12 := .close 69 0x85b985a9a9b895b69673b573975376536352ba32763263b9b7a8b39895b6b375b2659873b573957385735273b792ba32537192a0a9409610b39861a5b265b79497a387a375a392a390a3a9839873b573a2735273a6537653b7926352605285715371a051a341a041504197319140b26587a375a392a390a3a983b573a273527375a154a1a471a371a051
private theorem box27686_11_gram300_checked : box27686_11_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram299_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram300_run (by decide +kernel)

private def box27686_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram299_right.bind (run row27686Orientation.signs 32 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b2659873b573a27352737653b79263526052ba325371a051a041504192a032a0a940961061a5a675b26587a392a3a983b573a273527375a154a1a471a371a051a041))).map Grid.toRows)
private def box27686_11_gram301_run0 : Option (Grid 12) := box27686_11_gram301_run0Rows.map Grid.ofRows
private theorem box27686_11_gram301_run0_eq : (box27686_11_gram299_right.bind (run row27686Orientation.signs 32 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b2659873b573a27352737653b79263526052ba325371a051a041504192a032a0a940961061a5a675b26587a392a3a983b573a273527375a154a1a471a371a051a041)) = box27686_11_gram301_run0 := by decide +kernel

private def box27686_11_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram301_run0.bind (run row27686Orientation.signs 18 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b265))).map Grid.toRows)
private def box27686_11_gram301_run32 : Option (Grid 12) := box27686_11_gram301_run32Rows.map Grid.ofRows
private theorem box27686_11_gram301_run32_eq : (box27686_11_gram301_run0.bind (run row27686Orientation.signs 18 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b265)) = box27686_11_gram301_run32 := by decide +kernel

private theorem box27686_11_gram301_run : box27686_11_gram299_right.bind (run row27686Orientation.signs 50 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b2659873b573a27352737653b79263526052ba325371a051a041504192a032a0a940961061a5a675b26587a392a3a983b573a273527375a154a1a471a371a051a041) = box27686_11_gram301_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b2659873b573a27352737653b79263526052ba325371a051a041504192a032a0a940961061a5a675b26587a392a3a983b573a273527375a154a1a471a371a051a041 box27686_11_gram301_run0_eq (box27686_11_gram301_run32_eq)

def box27686_11_gram301 : Tree 12 := .close 50 0x52b652969673b57395737653b7926352763292a032a0961063b9b7a8b39895b6b375b2659873b573a27352737653b79263526052ba325371a051a041504192a032a0a940961061a5a675b26587a392a3a983b573a273527375a154a1a471a371a051a041
private theorem box27686_11_gram301_checked : box27686_11_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram299_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram301_run (by decide +kernel)

def box27686_11_gram299 : Tree 12 := .split 45 0x9273a6536352a9406320b398b7948793b783908398736052a05180415041973197409140b398879384939873527391738073904354718741a0415031403132709840974087a38493a98375a1a4718471a3715371437197317031 1 10 (147729214248674) box27686_11_gram300 box27686_11_gram301
private theorem box27686_11_gram299_checked : box27686_11_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram297_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram299_run box27686_11_gram299_left_eq box27686_11_gram299_right_eq box27686_11_gram300_checked box27686_11_gram301_checked

def box27686_11_gram297 : Tree 12 := .split 11 0x984084718793849380919871974087a380a3a3717031 1 7 (-101108986783526) box27686_11_gram298 box27686_11_gram299
private theorem box27686_11_gram297_checked : box27686_11_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram293_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram297_run box27686_11_gram297_left_eq box27686_11_gram297_right_eq box27686_11_gram298_checked box27686_11_gram299_checked

def box27686_11_gram293 : Tree 12 := .split 5 0xa051504175a154a1a471 3 7 (-22143845714880) box27686_11_gram294 box27686_11_gram297
private theorem box27686_11_gram293_checked : box27686_11_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram293_run box27686_11_gram293_left_eq box27686_11_gram293_right_eq box27686_11_gram294_checked box27686_11_gram297_checked

def box27686_11_gram285 : Tree 12 := .split 6 0x974191409531403191434371 1 10 (136074157382387) box27686_11_gram286 box27686_11_gram293
theorem box27686_11_gram285_checked : box27686_11_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram285_run box27686_11_gram285_left_eq box27686_11_gram285_right_eq box27686_11_gram286_checked box27686_11_gram293_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
