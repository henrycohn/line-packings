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
private theorem box27686_18_gram25_run : box27686_18_gram24_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram24_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram24_left

private def box27686_18_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram24_left 0 0 3 7 (-30879648521717) false).map Grid.toRows)
private def box27686_18_gram25_left : Option (Grid 12) := box27686_18_gram25_leftRows.map Grid.ofRows
private theorem box27686_18_gram25_left_eq : splitChild? row27686Orientation.signs box27686_18_gram24_left 0 0 3 7 (-30879648521717) false = box27686_18_gram25_left := by decide +kernel

private def box27686_18_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram24_left 0 0 3 7 (-30879648521717) true).map Grid.toRows)
private def box27686_18_gram25_right : Option (Grid 12) := box27686_18_gram25_rightRows.map Grid.ofRows
private theorem box27686_18_gram25_right_eq : splitChild? row27686Orientation.signs box27686_18_gram24_left 0 0 3 7 (-30879648521717) true = box27686_18_gram25_right := by decide +kernel

private theorem box27686_18_gram26_run : box27686_18_gram25_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram25_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram25_left

private def box27686_18_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram25_left 0 0 1 7 (-161302494906259) false).map Grid.toRows)
private def box27686_18_gram26_left : Option (Grid 12) := box27686_18_gram26_leftRows.map Grid.ofRows
private theorem box27686_18_gram26_left_eq : splitChild? row27686Orientation.signs box27686_18_gram25_left 0 0 1 7 (-161302494906259) false = box27686_18_gram26_left := by decide +kernel

private def box27686_18_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram25_left 0 0 1 7 (-161302494906259) true).map Grid.toRows)
private def box27686_18_gram26_right : Option (Grid 12) := box27686_18_gram26_rightRows.map Grid.ofRows
private theorem box27686_18_gram26_right_eq : splitChild? row27686Orientation.signs box27686_18_gram25_left 0 0 1 7 (-161302494906259) true = box27686_18_gram26_right := by decide +kernel

private def box27686_18_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram26_left.bind (run row27686Orientation.signs 8 0x21704391954191745471974075417041))).map Grid.toRows)
private def box27686_18_gram27_run0 : Option (Grid 12) := box27686_18_gram27_run0Rows.map Grid.ofRows
private theorem box27686_18_gram27_run0_eq : (box27686_18_gram26_left.bind (run row27686Orientation.signs 8 0x21704391954191745471974075417041)) = box27686_18_gram27_run0 := by decide +kernel

private theorem box27686_18_gram27_run : box27686_18_gram26_left.bind (run row27686Orientation.signs 8 0x21704391954191745471974075417041) = box27686_18_gram27_run0 :=
  box27686_18_gram27_run0_eq

private def box27686_18_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram27_run0 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram27_left : Option (Grid 12) := box27686_18_gram27_leftRows.map Grid.ofRows
private theorem box27686_18_gram27_left_eq : splitChild? row27686Orientation.signs box27686_18_gram27_run0 0 0 1 10 (69312436210029) false = box27686_18_gram27_left := by decide +kernel

private def box27686_18_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram27_run0 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram27_right : Option (Grid 12) := box27686_18_gram27_rightRows.map Grid.ofRows
private theorem box27686_18_gram27_right_eq : splitChild? row27686Orientation.signs box27686_18_gram27_run0 0 0 1 10 (69312436210029) true = box27686_18_gram27_right := by decide +kernel

private def box27686_18_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram27_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a475a154a1a471a271a251852175215321702121a771a4a152a471a271a25182a752a721a771a475a1a271a451a2519230321021a75471a25121a771a4a451a251))).map Grid.toRows)
private def box27686_18_gram28_run0 : Option (Grid 12) := box27686_18_gram28_run0Rows.map Grid.ofRows
private theorem box27686_18_gram28_run0_eq : (box27686_18_gram27_left.bind (run row27686Orientation.signs 32 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a475a154a1a471a271a251852175215321702121a771a4a152a471a271a25182a752a721a771a475a1a271a451a2519230321021a75471a25121a771a4a451a251)) = box27686_18_gram28_run0 := by decide +kernel

private def box27686_18_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram28_run0.bind (run row27686Orientation.signs 16 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a4))).map Grid.toRows)
private def box27686_18_gram28_run32 : Option (Grid 12) := box27686_18_gram28_run32Rows.map Grid.ofRows
private theorem box27686_18_gram28_run32_eq : (box27686_18_gram28_run0.bind (run row27686Orientation.signs 16 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a4)) = box27686_18_gram28_run32 := by decide +kernel

private theorem box27686_18_gram28_run : box27686_18_gram27_left.bind (run row27686Orientation.signs 48 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a475a154a1a471a271a251852175215321702121a771a4a152a471a271a25182a752a721a771a475a1a271a451a2519230321021a75471a25121a771a4a451a251) = box27686_18_gram28_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a475a154a1a471a271a251852175215321702121a771a4a152a471a271a25182a752a721a771a475a1a271a451a2519230321021a75471a25121a771a4a451a251 box27686_18_gram28_run0_eq (box27686_18_gram28_run32_eq)

def box27686_18_gram28 : Tree 12 := .close 48 0x987387a2985282a1a271a2517341952143709270974082a752a721a7437571a475a154a1a471a271a251852175215321702121a771a4a152a471a271a25182a752a721a771a475a1a271a451a2519230321021a75471a25121a771a4a451a251
private theorem box27686_18_gram28_checked : box27686_18_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram28_run (by decide +kernel)

private def box27686_18_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram27_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_18_gram29_run0 : Option (Grid 12) := box27686_18_gram29_run0Rows.map Grid.ofRows
private theorem box27686_18_gram29_run0_eq : (box27686_18_gram27_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_18_gram29_run0 := by decide +kernel

private theorem box27686_18_gram29_run : box27686_18_gram27_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_18_gram29_run0 :=
  box27686_18_gram29_run0_eq

private def box27686_18_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram29_run0 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram29_left : Option (Grid 12) := box27686_18_gram29_leftRows.map Grid.ofRows
private theorem box27686_18_gram29_left_eq : splitChild? row27686Orientation.signs box27686_18_gram29_run0 0 0 3 7 (-54697365799326) false = box27686_18_gram29_left := by decide +kernel

private def box27686_18_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram29_run0 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram29_right : Option (Grid 12) := box27686_18_gram29_rightRows.map Grid.ofRows
private theorem box27686_18_gram29_right_eq : splitChild? row27686Orientation.signs box27686_18_gram29_run0 0 0 3 7 (-54697365799326) true = box27686_18_gram29_right := by decide +kernel

private def box27686_18_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram29_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130))).map Grid.toRows)
private def box27686_18_gram30_run0 : Option (Grid 12) := box27686_18_gram30_run0Rows.map Grid.ofRows
private theorem box27686_18_gram30_run0_eq : (box27686_18_gram29_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130)) = box27686_18_gram30_run0 := by decide +kernel

private theorem box27686_18_gram30_run : box27686_18_gram29_left.bind (run row27686Orientation.signs 12 0x73a88793a341734198319173a47143709740713070317130) = box27686_18_gram30_run0 :=
  box27686_18_gram30_run0_eq

def box27686_18_gram30 : Tree 12 := .close 12 0x73a88793a341734198319173a47143709740713070317130
private theorem box27686_18_gram30_checked : box27686_18_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram30_run (by decide +kernel)

private def box27686_18_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram29_right.bind (run row27686Orientation.signs 25 0xa0417130879390738091a4719831974091737031403197409140713090734371703140319740713043717031403143707130))).map Grid.toRows)
private def box27686_18_gram31_run0 : Option (Grid 12) := box27686_18_gram31_run0Rows.map Grid.ofRows
private theorem box27686_18_gram31_run0_eq : (box27686_18_gram29_right.bind (run row27686Orientation.signs 25 0xa0417130879390738091a4719831974091737031403197409140713090734371703140319740713043717031403143707130)) = box27686_18_gram31_run0 := by decide +kernel

private theorem box27686_18_gram31_run : box27686_18_gram29_right.bind (run row27686Orientation.signs 25 0xa0417130879390738091a4719831974091737031403197409140713090734371703140319740713043717031403143707130) = box27686_18_gram31_run0 :=
  box27686_18_gram31_run0_eq

private def box27686_18_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram31_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram31_left : Option (Grid 12) := box27686_18_gram31_leftRows.map Grid.ofRows
private theorem box27686_18_gram31_left_eq : splitChild? row27686Orientation.signs box27686_18_gram31_run0 0 0 1 10 (92309950884086) false = box27686_18_gram31_left := by decide +kernel

private def box27686_18_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram31_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram31_right : Option (Grid 12) := box27686_18_gram31_rightRows.map Grid.ofRows
private theorem box27686_18_gram31_right_eq : splitChild? row27686Orientation.signs box27686_18_gram31_run0 0 0 1 10 (92309950884086) true = box27686_18_gram31_right := by decide +kernel

private def box27686_18_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram31_left.bind (run row27686Orientation.signs 20 0x80a7a09787a380a38793a983a0839073a341a0417031a9709870713073a887a380a3a083a471a341))).map Grid.toRows)
private def box27686_18_gram32_run0 : Option (Grid 12) := box27686_18_gram32_run0Rows.map Grid.ofRows
private theorem box27686_18_gram32_run0_eq : (box27686_18_gram31_left.bind (run row27686Orientation.signs 20 0x80a7a09787a380a38793a983a0839073a341a0417031a9709870713073a887a380a3a083a471a341)) = box27686_18_gram32_run0 := by decide +kernel

private theorem box27686_18_gram32_run : box27686_18_gram31_left.bind (run row27686Orientation.signs 20 0x80a7a09787a380a38793a983a0839073a341a0417031a9709870713073a887a380a3a083a471a341) = box27686_18_gram32_run0 :=
  box27686_18_gram32_run0_eq

def box27686_18_gram32 : Tree 12 := .close 20 0x80a7a09787a380a38793a983a0839073a341a0417031a9709870713073a887a380a3a083a471a341
private theorem box27686_18_gram32_checked : box27686_18_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram32_run (by decide +kernel)

private def box27686_18_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram31_right.bind (run row27686Orientation.signs 9 0x73a88793a341987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_18_gram33_run0 : Option (Grid 12) := box27686_18_gram33_run0Rows.map Grid.ofRows
private theorem box27686_18_gram33_run0_eq : (box27686_18_gram31_right.bind (run row27686Orientation.signs 9 0x73a88793a341987087a380a3a471a341a041)) = box27686_18_gram33_run0 := by decide +kernel

private theorem box27686_18_gram33_run : box27686_18_gram31_right.bind (run row27686Orientation.signs 9 0x73a88793a341987087a380a3a471a341a041) = box27686_18_gram33_run0 :=
  box27686_18_gram33_run0_eq

def box27686_18_gram33 : Tree 12 := .close 9 0x73a88793a341987087a380a3a471a341a041
private theorem box27686_18_gram33_checked : box27686_18_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram33_run (by decide +kernel)

def box27686_18_gram31 : Tree 12 := .split 25 0xa0417130879390738091a4719831974091737031403197409140713090734371703140319740713043717031403143707130 1 10 (92309950884086) box27686_18_gram32 box27686_18_gram33
private theorem box27686_18_gram31_checked : box27686_18_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram31_run box27686_18_gram31_left_eq box27686_18_gram31_right_eq box27686_18_gram32_checked box27686_18_gram33_checked

def box27686_18_gram29 : Tree 12 := .split 1 0xa974 3 7 (-54697365799326) box27686_18_gram30 box27686_18_gram31
private theorem box27686_18_gram29_checked : box27686_18_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram29_run box27686_18_gram29_left_eq box27686_18_gram29_right_eq box27686_18_gram30_checked box27686_18_gram31_checked

def box27686_18_gram27 : Tree 12 := .split 8 0x21704391954191745471974075417041 1 10 (69312436210029) box27686_18_gram28 box27686_18_gram29
private theorem box27686_18_gram27_checked : box27686_18_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram26_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram27_run box27686_18_gram27_left_eq box27686_18_gram27_right_eq box27686_18_gram28_checked box27686_18_gram29_checked

private theorem box27686_18_gram34_run : box27686_18_gram26_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram26_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram26_right

private def box27686_18_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram26_right 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram34_left : Option (Grid 12) := box27686_18_gram34_leftRows.map Grid.ofRows
private theorem box27686_18_gram34_left_eq : splitChild? row27686Orientation.signs box27686_18_gram26_right 0 0 1 10 (69312436210029) false = box27686_18_gram34_left := by decide +kernel

private def box27686_18_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram26_right 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram34_right : Option (Grid 12) := box27686_18_gram34_rightRows.map Grid.ofRows
private theorem box27686_18_gram34_right_eq : splitChild? row27686Orientation.signs box27686_18_gram26_right 0 0 1 10 (69312436210029) true = box27686_18_gram34_right := by decide +kernel

private theorem box27686_18_gram35_run : box27686_18_gram34_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram34_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram34_left

private def box27686_18_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram34_left 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram35_left : Option (Grid 12) := box27686_18_gram35_leftRows.map Grid.ofRows
private theorem box27686_18_gram35_left_eq : splitChild? row27686Orientation.signs box27686_18_gram34_left 0 0 3 7 (-54697365799326) false = box27686_18_gram35_left := by decide +kernel

private def box27686_18_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram34_left 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram35_right : Option (Grid 12) := box27686_18_gram35_rightRows.map Grid.ofRows
private theorem box27686_18_gram35_right_eq : splitChild? row27686Orientation.signs box27686_18_gram34_left 0 0 3 7 (-54697365799326) true = box27686_18_gram35_right := by decide +kernel

private theorem box27686_18_gram36_run : box27686_18_gram35_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram35_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram35_left

private def box27686_18_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram35_left 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram36_left : Option (Grid 12) := box27686_18_gram36_leftRows.map Grid.ofRows
private theorem box27686_18_gram36_left_eq : splitChild? row27686Orientation.signs box27686_18_gram35_left 0 0 1 7 (-138304980232202) false = box27686_18_gram36_left := by decide +kernel

private def box27686_18_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram35_left 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram36_right : Option (Grid 12) := box27686_18_gram36_rightRows.map Grid.ofRows
private theorem box27686_18_gram36_right_eq : splitChild? row27686Orientation.signs box27686_18_gram35_left 0 0 1 7 (-138304980232202) true = box27686_18_gram36_right := by decide +kernel

private def box27686_18_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram36_left.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_18_gram37_run0 : Option (Grid 12) := box27686_18_gram37_run0Rows.map Grid.ofRows
private theorem box27686_18_gram37_run0_eq : (box27686_18_gram36_left.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_18_gram37_run0 := by decide +kernel

private theorem box27686_18_gram37_run : box27686_18_gram36_left.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_18_gram37_run0 :=
  box27686_18_gram37_run0_eq

def box27686_18_gram37 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_18_gram37_checked : box27686_18_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram36_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram37_run (by decide +kernel)

private def box27686_18_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram36_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371))).map Grid.toRows)
private def box27686_18_gram38_run0 : Option (Grid 12) := box27686_18_gram38_run0Rows.map Grid.ofRows
private theorem box27686_18_gram38_run0_eq : (box27686_18_gram36_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371)) = box27686_18_gram38_run0 := by decide +kernel

private theorem box27686_18_gram38_run : box27686_18_gram36_right.bind (run row27686Orientation.signs 4 0x734143a7a471a371) = box27686_18_gram38_run0 :=
  box27686_18_gram38_run0_eq

def box27686_18_gram38 : Tree 12 := .close 4 0x734143a7a471a371
private theorem box27686_18_gram38_checked : box27686_18_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram36_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram38_run (by decide +kernel)

def box27686_18_gram36 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram37 box27686_18_gram38
private theorem box27686_18_gram36_checked : box27686_18_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram35_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram36_run box27686_18_gram36_left_eq box27686_18_gram36_right_eq box27686_18_gram37_checked box27686_18_gram38_checked

private theorem box27686_18_gram39_run : box27686_18_gram35_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram35_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram35_right

private def box27686_18_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram35_right 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram39_left : Option (Grid 12) := box27686_18_gram39_leftRows.map Grid.ofRows
private theorem box27686_18_gram39_left_eq : splitChild? row27686Orientation.signs box27686_18_gram35_right 0 0 1 7 (-138304980232202) false = box27686_18_gram39_left := by decide +kernel

private def box27686_18_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram35_right 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram39_right : Option (Grid 12) := box27686_18_gram39_rightRows.map Grid.ofRows
private theorem box27686_18_gram39_right_eq : splitChild? row27686Orientation.signs box27686_18_gram35_right 0 0 1 7 (-138304980232202) true = box27686_18_gram39_right := by decide +kernel

private def box27686_18_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_18_gram40_run0 : Option (Grid 12) := box27686_18_gram40_run0Rows.map Grid.ofRows
private theorem box27686_18_gram40_run0_eq : (box27686_18_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_18_gram40_run0 := by decide +kernel

private theorem box27686_18_gram40_run : box27686_18_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_18_gram40_run0 :=
  box27686_18_gram40_run0_eq

def box27686_18_gram40 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_18_gram40_checked : box27686_18_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram39_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram40_run (by decide +kernel)

private def box27686_18_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram39_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031))).map Grid.toRows)
private def box27686_18_gram41_run0 : Option (Grid 12) := box27686_18_gram41_run0Rows.map Grid.ofRows
private theorem box27686_18_gram41_run0_eq : (box27686_18_gram39_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031)) = box27686_18_gram41_run0 := by decide +kernel

private theorem box27686_18_gram41_run : box27686_18_gram39_right.bind (run row27686Orientation.signs 10 0x73a8879398319173974097419173a37197417031) = box27686_18_gram41_run0 :=
  box27686_18_gram41_run0_eq

def box27686_18_gram41 : Tree 12 := .close 10 0x73a8879398319173974097419173a37197417031
private theorem box27686_18_gram41_checked : box27686_18_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram41_run (by decide +kernel)

def box27686_18_gram39 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram40 box27686_18_gram41
private theorem box27686_18_gram39_checked : box27686_18_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram39_run box27686_18_gram39_left_eq box27686_18_gram39_right_eq box27686_18_gram40_checked box27686_18_gram41_checked

def box27686_18_gram35 : Tree 12 := .split 0 0x0 3 7 (-54697365799326) box27686_18_gram36 box27686_18_gram39
private theorem box27686_18_gram35_checked : box27686_18_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram35_run box27686_18_gram35_left_eq box27686_18_gram35_right_eq box27686_18_gram36_checked box27686_18_gram39_checked

private theorem box27686_18_gram42_run : box27686_18_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram34_right

private def box27686_18_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram34_right 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram42_left : Option (Grid 12) := box27686_18_gram42_leftRows.map Grid.ofRows
private theorem box27686_18_gram42_left_eq : splitChild? row27686Orientation.signs box27686_18_gram34_right 0 0 3 7 (-54697365799326) false = box27686_18_gram42_left := by decide +kernel

private def box27686_18_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram34_right 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram42_right : Option (Grid 12) := box27686_18_gram42_rightRows.map Grid.ofRows
private theorem box27686_18_gram42_right_eq : splitChild? row27686Orientation.signs box27686_18_gram34_right 0 0 3 7 (-54697365799326) true = box27686_18_gram42_right := by decide +kernel

private theorem box27686_18_gram43_run : box27686_18_gram42_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram42_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram42_left

private def box27686_18_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram42_left 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram43_left : Option (Grid 12) := box27686_18_gram43_leftRows.map Grid.ofRows
private theorem box27686_18_gram43_left_eq : splitChild? row27686Orientation.signs box27686_18_gram42_left 0 0 1 7 (-138304980232202) false = box27686_18_gram43_left := by decide +kernel

private def box27686_18_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram42_left 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram43_right : Option (Grid 12) := box27686_18_gram43_rightRows.map Grid.ofRows
private theorem box27686_18_gram43_right_eq : splitChild? row27686Orientation.signs box27686_18_gram42_left 0 0 1 7 (-138304980232202) true = box27686_18_gram43_right := by decide +kernel

private def box27686_18_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram43_left.bind (run row27686Orientation.signs 4 0x7143437143a7a471))).map Grid.toRows)
private def box27686_18_gram44_run0 : Option (Grid 12) := box27686_18_gram44_run0Rows.map Grid.ofRows
private theorem box27686_18_gram44_run0_eq : (box27686_18_gram43_left.bind (run row27686Orientation.signs 4 0x7143437143a7a471)) = box27686_18_gram44_run0 := by decide +kernel

private theorem box27686_18_gram44_run : box27686_18_gram43_left.bind (run row27686Orientation.signs 4 0x7143437143a7a471) = box27686_18_gram44_run0 :=
  box27686_18_gram44_run0_eq

def box27686_18_gram44 : Tree 12 := .close 4 0x7143437143a7a471
private theorem box27686_18_gram44_checked : box27686_18_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram43_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram44_run (by decide +kernel)

private def box27686_18_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram43_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram45_run0 : Option (Grid 12) := box27686_18_gram45_run0Rows.map Grid.ofRows
private theorem box27686_18_gram45_run0_eq : (box27686_18_gram43_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_18_gram45_run0 := by decide +kernel

private theorem box27686_18_gram45_run : box27686_18_gram43_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_18_gram45_run0 :=
  box27686_18_gram45_run0_eq

def box27686_18_gram45 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_18_gram45_checked : box27686_18_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram43_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram45_run (by decide +kernel)

def box27686_18_gram43 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram44 box27686_18_gram45
private theorem box27686_18_gram43_checked : box27686_18_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram43_run box27686_18_gram43_left_eq box27686_18_gram43_right_eq box27686_18_gram44_checked box27686_18_gram45_checked

private theorem box27686_18_gram46_run : box27686_18_gram42_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram42_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram42_right

private def box27686_18_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram42_right 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram46_left : Option (Grid 12) := box27686_18_gram46_leftRows.map Grid.ofRows
private theorem box27686_18_gram46_left_eq : splitChild? row27686Orientation.signs box27686_18_gram42_right 0 0 1 7 (-138304980232202) false = box27686_18_gram46_left := by decide +kernel

private def box27686_18_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram42_right 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram46_right : Option (Grid 12) := box27686_18_gram46_rightRows.map Grid.ofRows
private theorem box27686_18_gram46_right_eq : splitChild? row27686Orientation.signs box27686_18_gram42_right 0 0 1 7 (-138304980232202) true = box27686_18_gram46_right := by decide +kernel

private def box27686_18_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram46_left.bind (run row27686Orientation.signs 13 0x73a8879398319173a341734143714351974054a1a47197417031))).map Grid.toRows)
private def box27686_18_gram47_run0 : Option (Grid 12) := box27686_18_gram47_run0Rows.map Grid.ofRows
private theorem box27686_18_gram47_run0_eq : (box27686_18_gram46_left.bind (run row27686Orientation.signs 13 0x73a8879398319173a341734143714351974054a1a47197417031)) = box27686_18_gram47_run0 := by decide +kernel

private theorem box27686_18_gram47_run : box27686_18_gram46_left.bind (run row27686Orientation.signs 13 0x73a8879398319173a341734143714351974054a1a47197417031) = box27686_18_gram47_run0 :=
  box27686_18_gram47_run0_eq

def box27686_18_gram47 : Tree 12 := .close 13 0x73a8879398319173a341734143714351974054a1a47197417031
private theorem box27686_18_gram47_checked : box27686_18_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram47_run (by decide +kernel)

private def box27686_18_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram46_right.bind (run row27686Orientation.signs 17 0x73a8879398319173974373419740a371437197414375917375a154a1a47197417031))).map Grid.toRows)
private def box27686_18_gram48_run0 : Option (Grid 12) := box27686_18_gram48_run0Rows.map Grid.ofRows
private theorem box27686_18_gram48_run0_eq : (box27686_18_gram46_right.bind (run row27686Orientation.signs 17 0x73a8879398319173974373419740a371437197414375917375a154a1a47197417031)) = box27686_18_gram48_run0 := by decide +kernel

private theorem box27686_18_gram48_run : box27686_18_gram46_right.bind (run row27686Orientation.signs 17 0x73a8879398319173974373419740a371437197414375917375a154a1a47197417031) = box27686_18_gram48_run0 :=
  box27686_18_gram48_run0_eq

def box27686_18_gram48 : Tree 12 := .close 17 0x73a8879398319173974373419740a371437197414375917375a154a1a47197417031
private theorem box27686_18_gram48_checked : box27686_18_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram46_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram48_run (by decide +kernel)

def box27686_18_gram46 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram47 box27686_18_gram48
private theorem box27686_18_gram46_checked : box27686_18_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram46_run box27686_18_gram46_left_eq box27686_18_gram46_right_eq box27686_18_gram47_checked box27686_18_gram48_checked

def box27686_18_gram42 : Tree 12 := .split 0 0x0 3 7 (-54697365799326) box27686_18_gram43 box27686_18_gram46
private theorem box27686_18_gram42_checked : box27686_18_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram42_run box27686_18_gram42_left_eq box27686_18_gram42_right_eq box27686_18_gram43_checked box27686_18_gram46_checked

def box27686_18_gram34 : Tree 12 := .split 0 0x0 1 10 (69312436210029) box27686_18_gram35 box27686_18_gram42
private theorem box27686_18_gram34_checked : box27686_18_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram26_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram34_run box27686_18_gram34_left_eq box27686_18_gram34_right_eq box27686_18_gram35_checked box27686_18_gram42_checked

def box27686_18_gram26 : Tree 12 := .split 0 0x0 1 7 (-161302494906259) box27686_18_gram27 box27686_18_gram34
private theorem box27686_18_gram26_checked : box27686_18_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram26_run box27686_18_gram26_left_eq box27686_18_gram26_right_eq box27686_18_gram27_checked box27686_18_gram34_checked

private theorem box27686_18_gram49_run : box27686_18_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram25_right

private def box27686_18_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram25_right 0 0 1 7 (-161302494906259) false).map Grid.toRows)
private def box27686_18_gram49_left : Option (Grid 12) := box27686_18_gram49_leftRows.map Grid.ofRows
private theorem box27686_18_gram49_left_eq : splitChild? row27686Orientation.signs box27686_18_gram25_right 0 0 1 7 (-161302494906259) false = box27686_18_gram49_left := by decide +kernel

private def box27686_18_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram25_right 0 0 1 7 (-161302494906259) true).map Grid.toRows)
private def box27686_18_gram49_right : Option (Grid 12) := box27686_18_gram49_rightRows.map Grid.ofRows
private theorem box27686_18_gram49_right_eq : splitChild? row27686Orientation.signs box27686_18_gram25_right 0 0 1 7 (-161302494906259) true = box27686_18_gram49_right := by decide +kernel

private def box27686_18_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram49_left.bind (run row27686Orientation.signs 32 0x9073a071703173219740713032109073703173217130213032107031732171302130321070317321974071302130321091747031732121303210a972a271827192319740923071302130321021a791749173327197417041))).map Grid.toRows)
private def box27686_18_gram50_run0 : Option (Grid 12) := box27686_18_gram50_run0Rows.map Grid.ofRows
private theorem box27686_18_gram50_run0_eq : (box27686_18_gram49_left.bind (run row27686Orientation.signs 32 0x9073a071703173219740713032109073703173217130213032107031732171302130321070317321974071302130321091747031732121303210a972a271827192319740923071302130321021a791749173327197417041)) = box27686_18_gram50_run0 := by decide +kernel

private def box27686_18_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram50_run0.bind (run row27686Orientation.signs 12 0x9073a0717031732197407130321090737031732171302130))).map Grid.toRows)
private def box27686_18_gram50_run32 : Option (Grid 12) := box27686_18_gram50_run32Rows.map Grid.ofRows
private theorem box27686_18_gram50_run32_eq : (box27686_18_gram50_run0.bind (run row27686Orientation.signs 12 0x9073a0717031732197407130321090737031732171302130)) = box27686_18_gram50_run32 := by decide +kernel

private theorem box27686_18_gram50_run : box27686_18_gram49_left.bind (run row27686Orientation.signs 44 0x9073a071703173219740713032109073703173217130213032107031732171302130321070317321974071302130321091747031732121303210a972a271827192319740923071302130321021a791749173327197417041) = box27686_18_gram50_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9073a071703173219740713032109073703173217130213032107031732171302130321070317321974071302130321091747031732121303210a972a271827192319740923071302130321021a791749173327197417041 box27686_18_gram50_run0_eq (box27686_18_gram50_run32_eq)

private def box27686_18_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram50_run32 0 0 1 10 (70267846707956) false).map Grid.toRows)
private def box27686_18_gram50_left : Option (Grid 12) := box27686_18_gram50_leftRows.map Grid.ofRows
private theorem box27686_18_gram50_left_eq : splitChild? row27686Orientation.signs box27686_18_gram50_run32 0 0 1 10 (70267846707956) false = box27686_18_gram50_left := by decide +kernel

private def box27686_18_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram50_run32 0 0 1 10 (70267846707956) true).map Grid.toRows)
private def box27686_18_gram50_right : Option (Grid 12) := box27686_18_gram50_rightRows.map Grid.ofRows
private theorem box27686_18_gram50_right_eq : splitChild? row27686Orientation.signs box27686_18_gram50_run32 0 0 1 10 (70267846707956) true = box27686_18_gram50_right := by decide +kernel

private def box27686_18_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram50_left.bind (run row27686Orientation.signs 9 0x81a2819282a18291a271a25121a79273a251))).map Grid.toRows)
private def box27686_18_gram51_run0 : Option (Grid 12) := box27686_18_gram51_run0Rows.map Grid.ofRows
private theorem box27686_18_gram51_run0_eq : (box27686_18_gram50_left.bind (run row27686Orientation.signs 9 0x81a2819282a18291a271a25121a79273a251)) = box27686_18_gram51_run0 := by decide +kernel

private theorem box27686_18_gram51_run : box27686_18_gram50_left.bind (run row27686Orientation.signs 9 0x81a2819282a18291a271a25121a79273a251) = box27686_18_gram51_run0 :=
  box27686_18_gram51_run0_eq

def box27686_18_gram51 : Tree 12 := .close 9 0x81a2819282a18291a271a25121a79273a251
private theorem box27686_18_gram51_checked : box27686_18_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram50_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram51_run (by decide +kernel)

private def box27686_18_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram50_right.bind (run row27686Orientation.signs 4 0xa041a47143709740))).map Grid.toRows)
private def box27686_18_gram52_run0 : Option (Grid 12) := box27686_18_gram52_run0Rows.map Grid.ofRows
private theorem box27686_18_gram52_run0_eq : (box27686_18_gram50_right.bind (run row27686Orientation.signs 4 0xa041a47143709740)) = box27686_18_gram52_run0 := by decide +kernel

private theorem box27686_18_gram52_run : box27686_18_gram50_right.bind (run row27686Orientation.signs 4 0xa041a47143709740) = box27686_18_gram52_run0 :=
  box27686_18_gram52_run0_eq

private def box27686_18_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram52_run0 0 0 1 10 (92787656133050) false).map Grid.toRows)
private def box27686_18_gram52_left : Option (Grid 12) := box27686_18_gram52_leftRows.map Grid.ofRows
private theorem box27686_18_gram52_left_eq : splitChild? row27686Orientation.signs box27686_18_gram52_run0 0 0 1 10 (92787656133050) false = box27686_18_gram52_left := by decide +kernel

private def box27686_18_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram52_run0 0 0 1 10 (92787656133050) true).map Grid.toRows)
private def box27686_18_gram52_right : Option (Grid 12) := box27686_18_gram52_rightRows.map Grid.ofRows
private theorem box27686_18_gram52_right_eq : splitChild? row27686Orientation.signs box27686_18_gram52_run0 0 0 1 10 (92787656133050) true = box27686_18_gram52_right := by decide +kernel

private def box27686_18_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram52_left.bind (run row27686Orientation.signs 9 0xa094a983a041987087a380a3a471a071a341))).map Grid.toRows)
private def box27686_18_gram53_run0 : Option (Grid 12) := box27686_18_gram53_run0Rows.map Grid.ofRows
private theorem box27686_18_gram53_run0_eq : (box27686_18_gram52_left.bind (run row27686Orientation.signs 9 0xa094a983a041987087a380a3a471a071a341)) = box27686_18_gram53_run0 := by decide +kernel

private theorem box27686_18_gram53_run : box27686_18_gram52_left.bind (run row27686Orientation.signs 9 0xa094a983a041987087a380a3a471a071a341) = box27686_18_gram53_run0 :=
  box27686_18_gram53_run0_eq

def box27686_18_gram53 : Tree 12 := .close 9 0xa094a983a041987087a380a3a471a071a341
private theorem box27686_18_gram53_checked : box27686_18_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram53_run (by decide +kernel)

private def box27686_18_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram52_right.bind (run row27686Orientation.signs 17 0xa097a094a983a341a490987080a98793a983987080a3a041a97087a3a471a341a041))).map Grid.toRows)
private def box27686_18_gram54_run0 : Option (Grid 12) := box27686_18_gram54_run0Rows.map Grid.ofRows
private theorem box27686_18_gram54_run0_eq : (box27686_18_gram52_right.bind (run row27686Orientation.signs 17 0xa097a094a983a341a490987080a98793a983987080a3a041a97087a3a471a341a041)) = box27686_18_gram54_run0 := by decide +kernel

private theorem box27686_18_gram54_run : box27686_18_gram52_right.bind (run row27686Orientation.signs 17 0xa097a094a983a341a490987080a98793a983987080a3a041a97087a3a471a341a041) = box27686_18_gram54_run0 :=
  box27686_18_gram54_run0_eq

def box27686_18_gram54 : Tree 12 := .close 17 0xa097a094a983a341a490987080a98793a983987080a3a041a97087a3a471a341a041
private theorem box27686_18_gram54_checked : box27686_18_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram54_run (by decide +kernel)

def box27686_18_gram52 : Tree 12 := .split 4 0xa041a47143709740 1 10 (92787656133050) box27686_18_gram53 box27686_18_gram54
private theorem box27686_18_gram52_checked : box27686_18_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram52_run box27686_18_gram52_left_eq box27686_18_gram52_right_eq box27686_18_gram53_checked box27686_18_gram54_checked

def box27686_18_gram50 : Tree 12 := .split 44 0x9073a071703173219740713032109073703173217130213032107031732171302130321070317321974071302130321091747031732121303210a972a271827192319740923071302130321021a791749173327197417041 1 10 (70267846707956) box27686_18_gram51 box27686_18_gram52
private theorem box27686_18_gram50_checked : box27686_18_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram49_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram50_run box27686_18_gram50_left_eq box27686_18_gram50_right_eq box27686_18_gram51_checked box27686_18_gram52_checked

private theorem box27686_18_gram55_run : box27686_18_gram49_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram49_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram49_right

private def box27686_18_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram49_right 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram55_left : Option (Grid 12) := box27686_18_gram55_leftRows.map Grid.ofRows
private theorem box27686_18_gram55_left_eq : splitChild? row27686Orientation.signs box27686_18_gram49_right 0 0 1 10 (69312436210029) false = box27686_18_gram55_left := by decide +kernel

private def box27686_18_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram49_right 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram55_right : Option (Grid 12) := box27686_18_gram55_rightRows.map Grid.ofRows
private theorem box27686_18_gram55_right_eq : splitChild? row27686Orientation.signs box27686_18_gram49_right 0 0 1 10 (69312436210029) true = box27686_18_gram55_right := by decide +kernel

private def box27686_18_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram55_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_18_gram56_run0 : Option (Grid 12) := box27686_18_gram56_run0Rows.map Grid.ofRows
private theorem box27686_18_gram56_run0_eq : (box27686_18_gram55_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram56_run0 := by decide +kernel

private theorem box27686_18_gram56_run : box27686_18_gram55_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram56_run0 :=
  box27686_18_gram56_run0_eq

private def box27686_18_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram56_run0 0 0 3 7 (-7061931244108) false).map Grid.toRows)
private def box27686_18_gram56_left : Option (Grid 12) := box27686_18_gram56_leftRows.map Grid.ofRows
private theorem box27686_18_gram56_left_eq : splitChild? row27686Orientation.signs box27686_18_gram56_run0 0 0 3 7 (-7061931244108) false = box27686_18_gram56_left := by decide +kernel

private def box27686_18_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram56_run0 0 0 3 7 (-7061931244108) true).map Grid.toRows)
private def box27686_18_gram56_right : Option (Grid 12) := box27686_18_gram56_rightRows.map Grid.ofRows
private theorem box27686_18_gram56_right_eq : splitChild? row27686Orientation.signs box27686_18_gram56_run0 0 0 3 7 (-7061931244108) true = box27686_18_gram56_right := by decide +kernel

private theorem box27686_18_gram57_run : box27686_18_gram56_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram56_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram56_left

private def box27686_18_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram56_left 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram57_left : Option (Grid 12) := box27686_18_gram57_leftRows.map Grid.ofRows
private theorem box27686_18_gram57_left_eq : splitChild? row27686Orientation.signs box27686_18_gram56_left 0 0 1 7 (-138304980232202) false = box27686_18_gram57_left := by decide +kernel

private def box27686_18_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram56_left 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram57_right : Option (Grid 12) := box27686_18_gram57_rightRows.map Grid.ofRows
private theorem box27686_18_gram57_right_eq : splitChild? row27686Orientation.signs box27686_18_gram56_left 0 0 1 7 (-138304980232202) true = box27686_18_gram57_right := by decide +kernel

private def box27686_18_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram57_left.bind (run row27686Orientation.signs 14 0x809198319173907397404031437143704351a941a471547197417031))).map Grid.toRows)
private def box27686_18_gram58_run0 : Option (Grid 12) := box27686_18_gram58_run0Rows.map Grid.ofRows
private theorem box27686_18_gram58_run0_eq : (box27686_18_gram57_left.bind (run row27686Orientation.signs 14 0x809198319173907397404031437143704351a941a471547197417031)) = box27686_18_gram58_run0 := by decide +kernel

private theorem box27686_18_gram58_run : box27686_18_gram57_left.bind (run row27686Orientation.signs 14 0x809198319173907397404031437143704351a941a471547197417031) = box27686_18_gram58_run0 :=
  box27686_18_gram58_run0_eq

private def box27686_18_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram58_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram58_left : Option (Grid 12) := box27686_18_gram58_leftRows.map Grid.ofRows
private theorem box27686_18_gram58_left_eq : splitChild? row27686Orientation.signs box27686_18_gram58_run0 0 0 1 10 (46314921535971) false = box27686_18_gram58_left := by decide +kernel

private def box27686_18_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram58_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram58_right : Option (Grid 12) := box27686_18_gram58_rightRows.map Grid.ofRows
private theorem box27686_18_gram58_right_eq : splitChild? row27686Orientation.signs box27686_18_gram58_run0 0 0 1 10 (46314921535971) true = box27686_18_gram58_right := by decide +kernel

private def box27686_18_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram58_left.bind (run row27686Orientation.signs 14 0x10a5a094a98398a19870a94087a380a3a983a083a341a0415041a471))).map Grid.toRows)
private def box27686_18_gram59_run0 : Option (Grid 12) := box27686_18_gram59_run0Rows.map Grid.ofRows
private theorem box27686_18_gram59_run0_eq : (box27686_18_gram58_left.bind (run row27686Orientation.signs 14 0x10a5a094a98398a19870a94087a380a3a983a083a341a0415041a471)) = box27686_18_gram59_run0 := by decide +kernel

private theorem box27686_18_gram59_run : box27686_18_gram58_left.bind (run row27686Orientation.signs 14 0x10a5a094a98398a19870a94087a380a3a983a083a341a0415041a471) = box27686_18_gram59_run0 :=
  box27686_18_gram59_run0_eq

def box27686_18_gram59 : Tree 12 := .close 14 0x10a5a094a98398a19870a94087a380a3a983a083a341a0415041a471
private theorem box27686_18_gram59_checked : box27686_18_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram58_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram59_run (by decide +kernel)

private def box27686_18_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram58_right.bind (run row27686Orientation.signs 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471))).map Grid.toRows)
private def box27686_18_gram60_run0 : Option (Grid 12) := box27686_18_gram60_run0Rows.map Grid.ofRows
private theorem box27686_18_gram60_run0_eq : (box27686_18_gram58_right.bind (run row27686Orientation.signs 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471)) = box27686_18_gram60_run0 := by decide +kernel

private theorem box27686_18_gram60_run : box27686_18_gram58_right.bind (run row27686Orientation.signs 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471) = box27686_18_gram60_run0 :=
  box27686_18_gram60_run0_eq

def box27686_18_gram60 : Tree 12 := .close 14 0x10a5a094a98398a1987087a380a3a983a083a341a0415041a971a471
private theorem box27686_18_gram60_checked : box27686_18_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram58_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram60_run (by decide +kernel)

def box27686_18_gram58 : Tree 12 := .split 14 0x809198319173907397404031437143704351a941a471547197417031 1 10 (46314921535971) box27686_18_gram59 box27686_18_gram60
private theorem box27686_18_gram58_checked : box27686_18_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram58_run box27686_18_gram58_left_eq box27686_18_gram58_right_eq box27686_18_gram59_checked box27686_18_gram60_checked

private def box27686_18_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram57_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_18_gram61_run0 : Option (Grid 12) := box27686_18_gram61_run0Rows.map Grid.ofRows
private theorem box27686_18_gram61_run0_eq : (box27686_18_gram57_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_18_gram61_run0 := by decide +kernel

private theorem box27686_18_gram61_run : box27686_18_gram57_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_18_gram61_run0 :=
  box27686_18_gram61_run0_eq

private def box27686_18_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram61_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram61_left : Option (Grid 12) := box27686_18_gram61_leftRows.map Grid.ofRows
private theorem box27686_18_gram61_left_eq : splitChild? row27686Orientation.signs box27686_18_gram61_run0 0 0 1 10 (46314921535971) false = box27686_18_gram61_left := by decide +kernel

private def box27686_18_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram61_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram61_right : Option (Grid 12) := box27686_18_gram61_rightRows.map Grid.ofRows
private theorem box27686_18_gram61_right_eq : splitChild? row27686Orientation.signs box27686_18_gram61_run0 0 0 1 10 (46314921535971) true = box27686_18_gram61_right := by decide +kernel

private def box27686_18_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram62_run0 : Option (Grid 12) := box27686_18_gram62_run0Rows.map Grid.ofRows
private theorem box27686_18_gram62_run0_eq : (box27686_18_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_18_gram62_run0 := by decide +kernel

private theorem box27686_18_gram62_run : box27686_18_gram61_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_18_gram62_run0 :=
  box27686_18_gram62_run0_eq

def box27686_18_gram62 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_18_gram62_checked : box27686_18_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram62_run (by decide +kernel)

private def box27686_18_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram61_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram63_run0 : Option (Grid 12) := box27686_18_gram63_run0Rows.map Grid.ofRows
private theorem box27686_18_gram63_run0_eq : (box27686_18_gram61_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471)) = box27686_18_gram63_run0 := by decide +kernel

private theorem box27686_18_gram63_run : box27686_18_gram61_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471) = box27686_18_gram63_run0 :=
  box27686_18_gram63_run0_eq

def box27686_18_gram63 : Tree 12 := .close 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471
private theorem box27686_18_gram63_checked : box27686_18_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram63_run (by decide +kernel)

def box27686_18_gram61 : Tree 12 := .split 2 0x54717031 1 10 (46314921535971) box27686_18_gram62 box27686_18_gram63
private theorem box27686_18_gram61_checked : box27686_18_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram61_run box27686_18_gram61_left_eq box27686_18_gram61_right_eq box27686_18_gram62_checked box27686_18_gram63_checked

def box27686_18_gram57 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram58 box27686_18_gram61
private theorem box27686_18_gram57_checked : box27686_18_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram57_run box27686_18_gram57_left_eq box27686_18_gram57_right_eq box27686_18_gram58_checked box27686_18_gram61_checked

private def box27686_18_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram56_right.bind (run row27686Orientation.signs 2 0x91737653))).map Grid.toRows)
private def box27686_18_gram64_run0 : Option (Grid 12) := box27686_18_gram64_run0Rows.map Grid.ofRows
private theorem box27686_18_gram64_run0_eq : (box27686_18_gram56_right.bind (run row27686Orientation.signs 2 0x91737653)) = box27686_18_gram64_run0 := by decide +kernel

private theorem box27686_18_gram64_run : box27686_18_gram56_right.bind (run row27686Orientation.signs 2 0x91737653) = box27686_18_gram64_run0 :=
  box27686_18_gram64_run0_eq

private def box27686_18_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram64_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram64_left : Option (Grid 12) := box27686_18_gram64_leftRows.map Grid.ofRows
private theorem box27686_18_gram64_left_eq : splitChild? row27686Orientation.signs box27686_18_gram64_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram64_left := by decide +kernel

private def box27686_18_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram64_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram64_right : Option (Grid 12) := box27686_18_gram64_rightRows.map Grid.ofRows
private theorem box27686_18_gram64_right_eq : splitChild? row27686Orientation.signs box27686_18_gram64_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram64_right := by decide +kernel

private def box27686_18_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram64_left.bind (run row27686Orientation.signs 26 0x637021303210639761737653637296706370974021306097907376534371437097406320321021a7607275a1a471327197417031))).map Grid.toRows)
private def box27686_18_gram65_run0 : Option (Grid 12) := box27686_18_gram65_run0Rows.map Grid.ofRows
private theorem box27686_18_gram65_run0_eq : (box27686_18_gram64_left.bind (run row27686Orientation.signs 26 0x637021303210639761737653637296706370974021306097907376534371437097406320321021a7607275a1a471327197417031)) = box27686_18_gram65_run0 := by decide +kernel

private theorem box27686_18_gram65_run : box27686_18_gram64_left.bind (run row27686Orientation.signs 26 0x637021303210639761737653637296706370974021306097907376534371437097406320321021a7607275a1a471327197417031) = box27686_18_gram65_run0 :=
  box27686_18_gram65_run0_eq

private def box27686_18_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram65_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram65_left : Option (Grid 12) := box27686_18_gram65_leftRows.map Grid.ofRows
private theorem box27686_18_gram65_left_eq : splitChild? row27686Orientation.signs box27686_18_gram65_run0 0 0 1 10 (46314921535971) false = box27686_18_gram65_left := by decide +kernel

private def box27686_18_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram65_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram65_right : Option (Grid 12) := box27686_18_gram65_rightRows.map Grid.ofRows
private theorem box27686_18_gram65_right_eq : splitChild? row27686Orientation.signs box27686_18_gram65_run0 0 0 1 10 (46314921535971) true = box27686_18_gram65_right := by decide +kernel

private def box27686_18_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram65_left.bind (run row27686Orientation.signs 24 0x21a882a721a7827687a387939863765386a1a271a651a251a3415321637021a7527661a5a67563759673765375a1a251))).map Grid.toRows)
private def box27686_18_gram66_run0 : Option (Grid 12) := box27686_18_gram66_run0Rows.map Grid.ofRows
private theorem box27686_18_gram66_run0_eq : (box27686_18_gram65_left.bind (run row27686Orientation.signs 24 0x21a882a721a7827687a387939863765386a1a271a651a251a3415321637021a7527661a5a67563759673765375a1a251)) = box27686_18_gram66_run0 := by decide +kernel

private theorem box27686_18_gram66_run : box27686_18_gram65_left.bind (run row27686Orientation.signs 24 0x21a882a721a7827687a387939863765386a1a271a651a251a3415321637021a7527661a5a67563759673765375a1a251) = box27686_18_gram66_run0 :=
  box27686_18_gram66_run0_eq

def box27686_18_gram66 : Tree 12 := .close 24 0x21a882a721a7827687a387939863765386a1a271a651a251a3415321637021a7527661a5a67563759673765375a1a251
private theorem box27686_18_gram66_checked : box27686_18_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram66_run (by decide +kernel)

private def box27686_18_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram65_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_18_gram67_run0 : Option (Grid 12) := box27686_18_gram67_run0Rows.map Grid.ofRows
private theorem box27686_18_gram67_run0_eq : (box27686_18_gram65_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_18_gram67_run0 := by decide +kernel

private theorem box27686_18_gram67_run : box27686_18_gram65_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_18_gram67_run0 :=
  box27686_18_gram67_run0_eq

def box27686_18_gram67 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_18_gram67_checked : box27686_18_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram67_run (by decide +kernel)

def box27686_18_gram65 : Tree 12 := .split 26 0x637021303210639761737653637296706370974021306097907376534371437097406320321021a7607275a1a471327197417031 1 10 (46314921535971) box27686_18_gram66 box27686_18_gram67
private theorem box27686_18_gram65_checked : box27686_18_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram65_run box27686_18_gram65_left_eq box27686_18_gram65_right_eq box27686_18_gram66_checked box27686_18_gram67_checked

private def box27686_18_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_18_gram68_run0 : Option (Grid 12) := box27686_18_gram68_run0Rows.map Grid.ofRows
private theorem box27686_18_gram68_run0_eq : (box27686_18_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_18_gram68_run0 := by decide +kernel

private theorem box27686_18_gram68_run : box27686_18_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_18_gram68_run0 :=
  box27686_18_gram68_run0_eq

private def box27686_18_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram68_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram68_left : Option (Grid 12) := box27686_18_gram68_leftRows.map Grid.ofRows
private theorem box27686_18_gram68_left_eq : splitChild? row27686Orientation.signs box27686_18_gram68_run0 0 0 1 10 (46314921535971) false = box27686_18_gram68_left := by decide +kernel

private def box27686_18_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram68_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram68_right : Option (Grid 12) := box27686_18_gram68_rightRows.map Grid.ofRows
private theorem box27686_18_gram68_right_eq : splitChild? row27686Orientation.signs box27686_18_gram68_run0 0 0 1 10 (46314921535971) true = box27686_18_gram68_right := by decide +kernel

private def box27686_18_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_18_gram69_run0 : Option (Grid 12) := box27686_18_gram69_run0Rows.map Grid.ofRows
private theorem box27686_18_gram69_run0_eq : (box27686_18_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_18_gram69_run0 := by decide +kernel

private theorem box27686_18_gram69_run : box27686_18_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_18_gram69_run0 :=
  box27686_18_gram69_run0_eq

private def box27686_18_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram69_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram69_left : Option (Grid 12) := box27686_18_gram69_leftRows.map Grid.ofRows
private theorem box27686_18_gram69_left_eq : splitChild? row27686Orientation.signs box27686_18_gram69_run0 0 0 3 7 (4846927394696) false = box27686_18_gram69_left := by decide +kernel

private def box27686_18_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram69_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram69_right : Option (Grid 12) := box27686_18_gram69_rightRows.map Grid.ofRows
private theorem box27686_18_gram69_right_eq : splitChild? row27686Orientation.signs box27686_18_gram69_run0 0 0 3 7 (4846927394696) true = box27686_18_gram69_right := by decide +kernel

private def box27686_18_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a3a3419173437197404375a371))).map Grid.toRows)
private def box27686_18_gram70_run0 : Option (Grid 12) := box27686_18_gram70_run0Rows.map Grid.ofRows
private theorem box27686_18_gram70_run0_eq : (box27686_18_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a3a3419173437197404375a371)) = box27686_18_gram70_run0 := by decide +kernel

private theorem box27686_18_gram70_run : box27686_18_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a3a3419173437197404375a371) = box27686_18_gram70_run0 :=
  box27686_18_gram70_run0_eq

def box27686_18_gram70 : Tree 12 := .close 10 0x987387a1987187a3a3419173437197404375a371
private theorem box27686_18_gram70_checked : box27686_18_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram70_run (by decide +kernel)

private def box27686_18_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram69_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a341437143709740a3717031))).map Grid.toRows)
private def box27686_18_gram71_run0 : Option (Grid 12) := box27686_18_gram71_run0Rows.map Grid.ofRows
private theorem box27686_18_gram71_run0_eq : (box27686_18_gram69_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a341437143709740a3717031)) = box27686_18_gram71_run0 := by decide +kernel

private theorem box27686_18_gram71_run : box27686_18_gram69_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a341437143709740a3717031) = box27686_18_gram71_run0 :=
  box27686_18_gram71_run0_eq

def box27686_18_gram71 : Tree 12 := .close 11 0x987387a1987187a39173a341437143709740a3717031
private theorem box27686_18_gram71_checked : box27686_18_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram71_run (by decide +kernel)

def box27686_18_gram69 : Tree 12 := .split 3 0x437575a154a1 3 7 (4846927394696) box27686_18_gram70 box27686_18_gram71
private theorem box27686_18_gram69_checked : box27686_18_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram69_run box27686_18_gram69_left_eq box27686_18_gram69_right_eq box27686_18_gram70_checked box27686_18_gram71_checked

private def box27686_18_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram68_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_18_gram72_run0 : Option (Grid 12) := box27686_18_gram72_run0Rows.map Grid.ofRows
private theorem box27686_18_gram72_run0_eq : (box27686_18_gram68_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_18_gram72_run0 := by decide +kernel

private theorem box27686_18_gram72_run : box27686_18_gram68_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_18_gram72_run0 :=
  box27686_18_gram72_run0_eq

private def box27686_18_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram72_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram72_left : Option (Grid 12) := box27686_18_gram72_leftRows.map Grid.ofRows
private theorem box27686_18_gram72_left_eq : splitChild? row27686Orientation.signs box27686_18_gram72_run0 0 0 3 7 (4846927394696) false = box27686_18_gram72_left := by decide +kernel

private def box27686_18_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram72_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram72_right : Option (Grid 12) := box27686_18_gram72_rightRows.map Grid.ofRows
private theorem box27686_18_gram72_right_eq : splitChild? row27686Orientation.signs box27686_18_gram72_run0 0 0 3 7 (4846927394696) true = box27686_18_gram72_right := by decide +kernel

private def box27686_18_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram72_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371))).map Grid.toRows)
private def box27686_18_gram73_run0 : Option (Grid 12) := box27686_18_gram73_run0Rows.map Grid.ofRows
private theorem box27686_18_gram73_run0_eq : (box27686_18_gram72_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371)) = box27686_18_gram73_run0 := by decide +kernel

private theorem box27686_18_gram73_run : box27686_18_gram72_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371) = box27686_18_gram73_run0 :=
  box27686_18_gram73_run0_eq

def box27686_18_gram73 : Tree 12 := .close 8 0x987387a19871974087a3a34191434371
private theorem box27686_18_gram73_checked : box27686_18_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram73_run (by decide +kernel)

private def box27686_18_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram72_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370))).map Grid.toRows)
private def box27686_18_gram74_run0 : Option (Grid 12) := box27686_18_gram74_run0Rows.map Grid.ofRows
private theorem box27686_18_gram74_run0_eq : (box27686_18_gram72_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370)) = box27686_18_gram74_run0 := by decide +kernel

private theorem box27686_18_gram74_run : box27686_18_gram72_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370) = box27686_18_gram74_run0 :=
  box27686_18_gram74_run0_eq

def box27686_18_gram74 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3414370
private theorem box27686_18_gram74_checked : box27686_18_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram74_run (by decide +kernel)

def box27686_18_gram72 : Tree 12 := .split 3 0x435154a1a471 3 7 (4846927394696) box27686_18_gram73 box27686_18_gram74
private theorem box27686_18_gram72_checked : box27686_18_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram72_run box27686_18_gram72_left_eq box27686_18_gram72_right_eq box27686_18_gram73_checked box27686_18_gram74_checked

def box27686_18_gram68 : Tree 12 := .split 3 0x547197417031 1 10 (46314921535971) box27686_18_gram69 box27686_18_gram72
private theorem box27686_18_gram68_checked : box27686_18_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram68_run box27686_18_gram68_left_eq box27686_18_gram68_right_eq box27686_18_gram69_checked box27686_18_gram72_checked

def box27686_18_gram64 : Tree 12 := .split 2 0x91737653 1 7 (-138304980232202) box27686_18_gram65 box27686_18_gram68
private theorem box27686_18_gram64_checked : box27686_18_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram64_run box27686_18_gram64_left_eq box27686_18_gram64_right_eq box27686_18_gram65_checked box27686_18_gram68_checked

def box27686_18_gram56 : Tree 12 := .split 1 0x75a1 3 7 (-7061931244108) box27686_18_gram57 box27686_18_gram64
private theorem box27686_18_gram56_checked : box27686_18_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram55_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram56_run box27686_18_gram56_left_eq box27686_18_gram56_right_eq box27686_18_gram57_checked box27686_18_gram64_checked

private theorem box27686_18_gram75_run : box27686_18_gram55_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram55_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram55_right

private def box27686_18_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram55_right 0 0 3 7 (-7061931244108) false).map Grid.toRows)
private def box27686_18_gram75_left : Option (Grid 12) := box27686_18_gram75_leftRows.map Grid.ofRows
private theorem box27686_18_gram75_left_eq : splitChild? row27686Orientation.signs box27686_18_gram55_right 0 0 3 7 (-7061931244108) false = box27686_18_gram75_left := by decide +kernel

private def box27686_18_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram55_right 0 0 3 7 (-7061931244108) true).map Grid.toRows)
private def box27686_18_gram75_right : Option (Grid 12) := box27686_18_gram75_rightRows.map Grid.ofRows
private theorem box27686_18_gram75_right_eq : splitChild? row27686Orientation.signs box27686_18_gram55_right 0 0 3 7 (-7061931244108) true = box27686_18_gram75_right := by decide +kernel

private theorem box27686_18_gram76_run : box27686_18_gram75_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram75_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram75_left

private def box27686_18_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram75_left 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram76_left : Option (Grid 12) := box27686_18_gram76_leftRows.map Grid.ofRows
private theorem box27686_18_gram76_left_eq : splitChild? row27686Orientation.signs box27686_18_gram75_left 0 0 1 7 (-138304980232202) false = box27686_18_gram76_left := by decide +kernel

private def box27686_18_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram75_left 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram76_right : Option (Grid 12) := box27686_18_gram76_rightRows.map Grid.ofRows
private theorem box27686_18_gram76_right_eq : splitChild? row27686Orientation.signs box27686_18_gram75_left 0 0 1 7 (-138304980232202) true = box27686_18_gram76_right := by decide +kernel

private def box27686_18_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram76_left.bind (run row27686Orientation.signs 14 0x80919173907397404031907343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_18_gram77_run0 : Option (Grid 12) := box27686_18_gram77_run0Rows.map Grid.ofRows
private theorem box27686_18_gram77_run0_eq : (box27686_18_gram76_left.bind (run row27686Orientation.signs 14 0x80919173907397404031907343714351a941974054a1a47197417031)) = box27686_18_gram77_run0 := by decide +kernel

private theorem box27686_18_gram77_run : box27686_18_gram76_left.bind (run row27686Orientation.signs 14 0x80919173907397404031907343714351a941974054a1a47197417031) = box27686_18_gram77_run0 :=
  box27686_18_gram77_run0_eq

private def box27686_18_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram77_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram77_left : Option (Grid 12) := box27686_18_gram77_leftRows.map Grid.ofRows
private theorem box27686_18_gram77_left_eq : splitChild? row27686Orientation.signs box27686_18_gram77_run0 0 0 1 10 (92309950884086) false = box27686_18_gram77_left := by decide +kernel

private def box27686_18_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram77_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram77_right : Option (Grid 12) := box27686_18_gram77_rightRows.map Grid.ofRows
private theorem box27686_18_gram77_right_eq : splitChild? row27686Orientation.signs box27686_18_gram77_run0 0 0 1 10 (92309950884086) true = box27686_18_gram77_right := by decide +kernel

private def box27686_18_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram77_left.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a083a341a041))).map Grid.toRows)
private def box27686_18_gram78_run0 : Option (Grid 12) := box27686_18_gram78_run0Rows.map Grid.ofRows
private theorem box27686_18_gram78_run0_eq : (box27686_18_gram77_left.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a083a341a041)) = box27686_18_gram78_run0 := by decide +kernel

private theorem box27686_18_gram78_run : box27686_18_gram77_left.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a083a341a041) = box27686_18_gram78_run0 :=
  box27686_18_gram78_run0_eq

def box27686_18_gram78 : Tree 12 := .close 8 0x73a88793987087a380a3a083a341a041
private theorem box27686_18_gram78_checked : box27686_18_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram78_run (by decide +kernel)

private def box27686_18_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram77_right.bind (run row27686Orientation.signs 22 0xa097a094a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_18_gram79_run0 : Option (Grid 12) := box27686_18_gram79_run0Rows.map Grid.ofRows
private theorem box27686_18_gram79_run0_eq : (box27686_18_gram77_right.bind (run row27686Orientation.signs 22 0xa097a094a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471)) = box27686_18_gram79_run0 := by decide +kernel

private theorem box27686_18_gram79_run : box27686_18_gram77_right.bind (run row27686Orientation.signs 22 0xa097a094a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471) = box27686_18_gram79_run0 :=
  box27686_18_gram79_run0_eq

def box27686_18_gram79 : Tree 12 := .close 22 0xa097a094a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471
private theorem box27686_18_gram79_checked : box27686_18_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram77_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram79_run (by decide +kernel)

def box27686_18_gram77 : Tree 12 := .split 14 0x80919173907397404031907343714351a941974054a1a47197417031 1 10 (92309950884086) box27686_18_gram78 box27686_18_gram79
private theorem box27686_18_gram77_checked : box27686_18_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram76_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram77_run box27686_18_gram77_left_eq box27686_18_gram77_right_eq box27686_18_gram78_checked box27686_18_gram79_checked

private def box27686_18_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram76_right.bind (run row27686Orientation.signs 13 0x9173974091409741403191434371a941437575a154a1a4717031))).map Grid.toRows)
private def box27686_18_gram80_run0 : Option (Grid 12) := box27686_18_gram80_run0Rows.map Grid.ofRows
private theorem box27686_18_gram80_run0_eq : (box27686_18_gram76_right.bind (run row27686Orientation.signs 13 0x9173974091409741403191434371a941437575a154a1a4717031)) = box27686_18_gram80_run0 := by decide +kernel

private theorem box27686_18_gram80_run : box27686_18_gram76_right.bind (run row27686Orientation.signs 13 0x9173974091409741403191434371a941437575a154a1a4717031) = box27686_18_gram80_run0 :=
  box27686_18_gram80_run0_eq

private def box27686_18_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram80_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram80_left : Option (Grid 12) := box27686_18_gram80_leftRows.map Grid.ofRows
private theorem box27686_18_gram80_left_eq : splitChild? row27686Orientation.signs box27686_18_gram80_run0 0 0 1 10 (92309950884086) false = box27686_18_gram80_left := by decide +kernel

private def box27686_18_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram80_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram80_right : Option (Grid 12) := box27686_18_gram80_rightRows.map Grid.ofRows
private theorem box27686_18_gram80_right_eq : splitChild? row27686Orientation.signs box27686_18_gram80_run0 0 0 1 10 (92309950884086) true = box27686_18_gram80_right := by decide +kernel

private def box27686_18_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram80_left.bind (run row27686Orientation.signs 17 0x981081a780a7a09491748793a9839783807387a1987187a3a341a041a083a471a341))).map Grid.toRows)
private def box27686_18_gram81_run0 : Option (Grid 12) := box27686_18_gram81_run0Rows.map Grid.ofRows
private theorem box27686_18_gram81_run0_eq : (box27686_18_gram80_left.bind (run row27686Orientation.signs 17 0x981081a780a7a09491748793a9839783807387a1987187a3a341a041a083a471a341)) = box27686_18_gram81_run0 := by decide +kernel

private theorem box27686_18_gram81_run : box27686_18_gram80_left.bind (run row27686Orientation.signs 17 0x981081a780a7a09491748793a9839783807387a1987187a3a341a041a083a471a341) = box27686_18_gram81_run0 :=
  box27686_18_gram81_run0_eq

def box27686_18_gram81 : Tree 12 := .close 17 0x981081a780a7a09491748793a9839783807387a1987187a3a341a041a083a471a341
private theorem box27686_18_gram81_checked : box27686_18_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram81_run (by decide +kernel)

private def box27686_18_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram80_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_18_gram82_run0 : Option (Grid 12) := box27686_18_gram82_run0Rows.map Grid.ofRows
private theorem box27686_18_gram82_run0_eq : (box27686_18_gram80_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_18_gram82_run0 := by decide +kernel

private theorem box27686_18_gram82_run : box27686_18_gram80_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_18_gram82_run0 :=
  box27686_18_gram82_run0_eq

private def box27686_18_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram82_run0 0 0 3 7 (-18970789882913) false).map Grid.toRows)
private def box27686_18_gram82_left : Option (Grid 12) := box27686_18_gram82_leftRows.map Grid.ofRows
private theorem box27686_18_gram82_left_eq : splitChild? row27686Orientation.signs box27686_18_gram82_run0 0 0 3 7 (-18970789882913) false = box27686_18_gram82_left := by decide +kernel

private def box27686_18_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram82_run0 0 0 3 7 (-18970789882913) true).map Grid.toRows)
private def box27686_18_gram82_right : Option (Grid 12) := box27686_18_gram82_rightRows.map Grid.ofRows
private theorem box27686_18_gram82_right_eq : splitChild? row27686Orientation.signs box27686_18_gram82_run0 0 0 3 7 (-18970789882913) true = box27686_18_gram82_right := by decide +kernel

private def box27686_18_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram82_left.bind (run row27686Orientation.signs 32 0xa0848493a0839873807387a18091a3417031a490a940984073a884a787a380a387938493a983a08391738091a3419831a490a9409740a983a083917390738091a0419831403197409173a37143717031))).map Grid.toRows)
private def box27686_18_gram83_run0 : Option (Grid 12) := box27686_18_gram83_run0Rows.map Grid.ofRows
private theorem box27686_18_gram83_run0_eq : (box27686_18_gram82_left.bind (run row27686Orientation.signs 32 0xa0848493a0839873807387a18091a3417031a490a940984073a884a787a380a387938493a983a08391738091a3419831a490a9409740a983a083917390738091a0419831403197409173a37143717031)) = box27686_18_gram83_run0 := by decide +kernel

private def box27686_18_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram83_run0.bind (run row27686Orientation.signs 8 0xa0848493a0839873807387a18091a341))).map Grid.toRows)
private def box27686_18_gram83_run32 : Option (Grid 12) := box27686_18_gram83_run32Rows.map Grid.ofRows
private theorem box27686_18_gram83_run32_eq : (box27686_18_gram83_run0.bind (run row27686Orientation.signs 8 0xa0848493a0839873807387a18091a341)) = box27686_18_gram83_run32 := by decide +kernel

private theorem box27686_18_gram83_run : box27686_18_gram82_left.bind (run row27686Orientation.signs 40 0xa0848493a0839873807387a18091a3417031a490a940984073a884a787a380a387938493a983a08391738091a3419831a490a9409740a983a083917390738091a0419831403197409173a37143717031) = box27686_18_gram83_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa0848493a0839873807387a18091a3417031a490a940984073a884a787a380a387938493a983a08391738091a3419831a490a9409740a983a083917390738091a0419831403197409173a37143717031 box27686_18_gram83_run0_eq (box27686_18_gram83_run32_eq)

def box27686_18_gram83 : Tree 12 := .close 40 0xa0848493a0839873807387a18091a3417031a490a940984073a884a787a380a387938493a983a08391738091a3419831a490a9409740a983a083917390738091a0419831403197409173a37143717031
private theorem box27686_18_gram83_checked : box27686_18_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram83_run (by decide +kernel)

private def box27686_18_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram82_right.bind (run row27686Orientation.signs 14 0xa940a0839173907380919740914091739073974087a3a073a3717031))).map Grid.toRows)
private def box27686_18_gram84_run0 : Option (Grid 12) := box27686_18_gram84_run0Rows.map Grid.ofRows
private theorem box27686_18_gram84_run0_eq : (box27686_18_gram82_right.bind (run row27686Orientation.signs 14 0xa940a0839173907380919740914091739073974087a3a073a3717031)) = box27686_18_gram84_run0 := by decide +kernel

private theorem box27686_18_gram84_run : box27686_18_gram82_right.bind (run row27686Orientation.signs 14 0xa940a0839173907380919740914091739073974087a3a073a3717031) = box27686_18_gram84_run0 :=
  box27686_18_gram84_run0_eq

private def box27686_18_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram84_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram84_left : Option (Grid 12) := box27686_18_gram84_leftRows.map Grid.ofRows
private theorem box27686_18_gram84_left_eq : splitChild? row27686Orientation.signs box27686_18_gram84_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram84_left := by decide +kernel

private def box27686_18_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram84_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram84_right : Option (Grid 12) := box27686_18_gram84_rightRows.map Grid.ofRows
private theorem box27686_18_gram84_right_eq : splitChild? row27686Orientation.signs box27686_18_gram84_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram84_right := by decide +kernel

private def box27686_18_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram84_left.bind (run row27686Orientation.signs 13 0x987398a087a09740a09480a3a983a083a0739871a471a3717031))).map Grid.toRows)
private def box27686_18_gram85_run0 : Option (Grid 12) := box27686_18_gram85_run0Rows.map Grid.ofRows
private theorem box27686_18_gram85_run0_eq : (box27686_18_gram84_left.bind (run row27686Orientation.signs 13 0x987398a087a09740a09480a3a983a083a0739871a471a3717031)) = box27686_18_gram85_run0 := by decide +kernel

private theorem box27686_18_gram85_run : box27686_18_gram84_left.bind (run row27686Orientation.signs 13 0x987398a087a09740a09480a3a983a083a0739871a471a3717031) = box27686_18_gram85_run0 :=
  box27686_18_gram85_run0_eq

def box27686_18_gram85 : Tree 12 := .close 13 0x987398a087a09740a09480a3a983a083a0739871a471a3717031
private theorem box27686_18_gram85_checked : box27686_18_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram85_run (by decide +kernel)

private def box27686_18_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram84_right.bind (run row27686Orientation.signs 14 0x30a880a7a09790a4a09497a380a38793a983a0739871a471a3717031))).map Grid.toRows)
private def box27686_18_gram86_run0 : Option (Grid 12) := box27686_18_gram86_run0Rows.map Grid.ofRows
private theorem box27686_18_gram86_run0_eq : (box27686_18_gram84_right.bind (run row27686Orientation.signs 14 0x30a880a7a09790a4a09497a380a38793a983a0739871a471a3717031)) = box27686_18_gram86_run0 := by decide +kernel

private theorem box27686_18_gram86_run : box27686_18_gram84_right.bind (run row27686Orientation.signs 14 0x30a880a7a09790a4a09497a380a38793a983a0739871a471a3717031) = box27686_18_gram86_run0 :=
  box27686_18_gram86_run0_eq

def box27686_18_gram86 : Tree 12 := .close 14 0x30a880a7a09790a4a09497a380a38793a983a0739871a471a3717031
private theorem box27686_18_gram86_checked : box27686_18_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram86_run (by decide +kernel)

def box27686_18_gram84 : Tree 12 := .split 14 0xa940a0839173907380919740914091739073974087a3a073a3717031 1 7 (-126806222895173) box27686_18_gram85 box27686_18_gram86
private theorem box27686_18_gram84_checked : box27686_18_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram84_run box27686_18_gram84_left_eq box27686_18_gram84_right_eq box27686_18_gram85_checked box27686_18_gram86_checked

def box27686_18_gram82 : Tree 12 := .split 2 0xa341a471 3 7 (-18970789882913) box27686_18_gram83 box27686_18_gram84
private theorem box27686_18_gram82_checked : box27686_18_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram82_run box27686_18_gram82_left_eq box27686_18_gram82_right_eq box27686_18_gram83_checked box27686_18_gram84_checked

def box27686_18_gram80 : Tree 12 := .split 13 0x9173974091409741403191434371a941437575a154a1a4717031 1 10 (92309950884086) box27686_18_gram81 box27686_18_gram82
private theorem box27686_18_gram80_checked : box27686_18_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram80_run box27686_18_gram80_left_eq box27686_18_gram80_right_eq box27686_18_gram81_checked box27686_18_gram82_checked

def box27686_18_gram76 : Tree 12 := .split 0 0x0 1 7 (-138304980232202) box27686_18_gram77 box27686_18_gram80
private theorem box27686_18_gram76_checked : box27686_18_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram75_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram76_run box27686_18_gram76_left_eq box27686_18_gram76_right_eq box27686_18_gram77_checked box27686_18_gram80_checked

private def box27686_18_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram75_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_18_gram87_run0 : Option (Grid 12) := box27686_18_gram87_run0Rows.map Grid.ofRows
private theorem box27686_18_gram87_run0_eq : (box27686_18_gram75_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_18_gram87_run0 := by decide +kernel

private theorem box27686_18_gram87_run : box27686_18_gram75_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_18_gram87_run0 :=
  box27686_18_gram87_run0_eq

private def box27686_18_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram87_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram87_left : Option (Grid 12) := box27686_18_gram87_leftRows.map Grid.ofRows
private theorem box27686_18_gram87_left_eq : splitChild? row27686Orientation.signs box27686_18_gram87_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram87_left := by decide +kernel

private def box27686_18_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram87_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram87_right : Option (Grid 12) := box27686_18_gram87_rightRows.map Grid.ofRows
private theorem box27686_18_gram87_right_eq : splitChild? row27686Orientation.signs box27686_18_gram87_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram87_right := by decide +kernel

private def box27686_18_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram87_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031))).map Grid.toRows)
private def box27686_18_gram88_run0 : Option (Grid 12) := box27686_18_gram88_run0Rows.map Grid.ofRows
private theorem box27686_18_gram88_run0_eq : (box27686_18_gram87_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031)) = box27686_18_gram88_run0 := by decide +kernel

private theorem box27686_18_gram88_run : box27686_18_gram87_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031) = box27686_18_gram88_run0 :=
  box27686_18_gram88_run0_eq

private def box27686_18_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram88_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram88_left : Option (Grid 12) := box27686_18_gram88_leftRows.map Grid.ofRows
private theorem box27686_18_gram88_left_eq : splitChild? row27686Orientation.signs box27686_18_gram88_run0 0 0 1 10 (92309950884086) false = box27686_18_gram88_left := by decide +kernel

private def box27686_18_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram88_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram88_right : Option (Grid 12) := box27686_18_gram88_rightRows.map Grid.ofRows
private theorem box27686_18_gram88_right_eq : splitChild? row27686Orientation.signs box27686_18_gram88_run0 0 0 1 10 (92309950884086) true = box27686_18_gram88_right := by decide +kernel

private def box27686_18_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram88_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_18_gram89_run0 : Option (Grid 12) := box27686_18_gram89_run0Rows.map Grid.ofRows
private theorem box27686_18_gram89_run0_eq : (box27686_18_gram88_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341)) = box27686_18_gram89_run0 := by decide +kernel

private theorem box27686_18_gram89_run : box27686_18_gram88_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341) = box27686_18_gram89_run0 :=
  box27686_18_gram89_run0_eq

def box27686_18_gram89 : Tree 12 := .close 9 0x987387a1987087a38073a34187a3a471a341
private theorem box27686_18_gram89_checked : box27686_18_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram89_run (by decide +kernel)

private def box27686_18_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram88_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341))).map Grid.toRows)
private def box27686_18_gram90_run0 : Option (Grid 12) := box27686_18_gram90_run0Rows.map Grid.ofRows
private theorem box27686_18_gram90_run0_eq : (box27686_18_gram88_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341)) = box27686_18_gram90_run0 := by decide +kernel

private theorem box27686_18_gram90_run : box27686_18_gram88_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341) = box27686_18_gram90_run0 :=
  box27686_18_gram90_run0_eq

private def box27686_18_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram90_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram90_left : Option (Grid 12) := box27686_18_gram90_leftRows.map Grid.ofRows
private theorem box27686_18_gram90_left_eq : splitChild? row27686Orientation.signs box27686_18_gram90_run0 0 0 3 7 (4846927394696) false = box27686_18_gram90_left := by decide +kernel

private def box27686_18_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram90_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram90_right : Option (Grid 12) := box27686_18_gram90_rightRows.map Grid.ofRows
private theorem box27686_18_gram90_right_eq : splitChild? row27686Orientation.signs box27686_18_gram90_run0 0 0 3 7 (4846927394696) true = box27686_18_gram90_right := by decide +kernel

private def box27686_18_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram90_left.bind (run row27686Orientation.signs 14 0xa097a094a9839073a3419870a9408073a041974087a3907343717031))).map Grid.toRows)
private def box27686_18_gram91_run0 : Option (Grid 12) := box27686_18_gram91_run0Rows.map Grid.ofRows
private theorem box27686_18_gram91_run0_eq : (box27686_18_gram90_left.bind (run row27686Orientation.signs 14 0xa097a094a9839073a3419870a9408073a041974087a3907343717031)) = box27686_18_gram91_run0 := by decide +kernel

private theorem box27686_18_gram91_run : box27686_18_gram90_left.bind (run row27686Orientation.signs 14 0xa097a094a9839073a3419870a9408073a041974087a3907343717031) = box27686_18_gram91_run0 :=
  box27686_18_gram91_run0_eq

def box27686_18_gram91 : Tree 12 := .close 14 0xa097a094a9839073a3419870a9408073a041974087a3907343717031
private theorem box27686_18_gram91_checked : box27686_18_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram91_run (by decide +kernel)

private def box27686_18_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram90_right.bind (run row27686Orientation.signs 11 0xa097a094a983a073a341987097409073807343717031))).map Grid.toRows)
private def box27686_18_gram92_run0 : Option (Grid 12) := box27686_18_gram92_run0Rows.map Grid.ofRows
private theorem box27686_18_gram92_run0_eq : (box27686_18_gram90_right.bind (run row27686Orientation.signs 11 0xa097a094a983a073a341987097409073807343717031)) = box27686_18_gram92_run0 := by decide +kernel

private theorem box27686_18_gram92_run : box27686_18_gram90_right.bind (run row27686Orientation.signs 11 0xa097a094a983a073a341987097409073807343717031) = box27686_18_gram92_run0 :=
  box27686_18_gram92_run0_eq

def box27686_18_gram92 : Tree 12 := .close 11 0xa097a094a983a073a341987097409073807343717031
private theorem box27686_18_gram92_checked : box27686_18_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram90_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram92_run (by decide +kernel)

def box27686_18_gram90 : Tree 12 := .split 6 0xa05187a3507375a1a471a341 3 7 (4846927394696) box27686_18_gram91 box27686_18_gram92
private theorem box27686_18_gram90_checked : box27686_18_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram88_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram90_run box27686_18_gram90_left_eq box27686_18_gram90_right_eq box27686_18_gram91_checked box27686_18_gram92_checked

def box27686_18_gram88 : Tree 12 := .split 7 0x4371a94143709740a47197417031 1 10 (92309950884086) box27686_18_gram89 box27686_18_gram90
private theorem box27686_18_gram88_checked : box27686_18_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram87_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram88_run box27686_18_gram88_left_eq box27686_18_gram88_right_eq box27686_18_gram89_checked box27686_18_gram90_checked

private def box27686_18_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram87_right.bind (run row27686Orientation.signs 9 0x917343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_18_gram93_run0 : Option (Grid 12) := box27686_18_gram93_run0Rows.map Grid.ofRows
private theorem box27686_18_gram93_run0_eq : (box27686_18_gram87_right.bind (run row27686Orientation.signs 9 0x917343714351a941974054a1a47197417031)) = box27686_18_gram93_run0 := by decide +kernel

private theorem box27686_18_gram93_run : box27686_18_gram87_right.bind (run row27686Orientation.signs 9 0x917343714351a941974054a1a47197417031) = box27686_18_gram93_run0 :=
  box27686_18_gram93_run0_eq

private def box27686_18_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram93_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram93_left : Option (Grid 12) := box27686_18_gram93_leftRows.map Grid.ofRows
private theorem box27686_18_gram93_left_eq : splitChild? row27686Orientation.signs box27686_18_gram93_run0 0 0 1 10 (92309950884086) false = box27686_18_gram93_left := by decide +kernel

private def box27686_18_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram93_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram93_right : Option (Grid 12) := box27686_18_gram93_rightRows.map Grid.ofRows
private theorem box27686_18_gram93_right_eq : splitChild? row27686Orientation.signs box27686_18_gram93_run0 0 0 1 10 (92309950884086) true = box27686_18_gram93_right := by decide +kernel

private def box27686_18_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram93_left.bind (run row27686Orientation.signs 14 0x874184908190981084a7917484939783807387a1987187a3a341a471))).map Grid.toRows)
private def box27686_18_gram94_run0 : Option (Grid 12) := box27686_18_gram94_run0Rows.map Grid.ofRows
private theorem box27686_18_gram94_run0_eq : (box27686_18_gram93_left.bind (run row27686Orientation.signs 14 0x874184908190981084a7917484939783807387a1987187a3a341a471)) = box27686_18_gram94_run0 := by decide +kernel

private theorem box27686_18_gram94_run : box27686_18_gram93_left.bind (run row27686Orientation.signs 14 0x874184908190981084a7917484939783807387a1987187a3a341a471) = box27686_18_gram94_run0 :=
  box27686_18_gram94_run0_eq

def box27686_18_gram94 : Tree 12 := .close 14 0x874184908190981084a7917484939783807387a1987187a3a341a471
private theorem box27686_18_gram94_checked : box27686_18_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram94_run (by decide +kernel)

private def box27686_18_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram93_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_18_gram95_run0 : Option (Grid 12) := box27686_18_gram95_run0Rows.map Grid.ofRows
private theorem box27686_18_gram95_run0_eq : (box27686_18_gram93_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram95_run0 := by decide +kernel

private theorem box27686_18_gram95_run : box27686_18_gram93_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram95_run0 :=
  box27686_18_gram95_run0_eq

private def box27686_18_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram95_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram95_left : Option (Grid 12) := box27686_18_gram95_leftRows.map Grid.ofRows
private theorem box27686_18_gram95_left_eq : splitChild? row27686Orientation.signs box27686_18_gram95_run0 0 0 3 7 (4846927394696) false = box27686_18_gram95_left := by decide +kernel

private def box27686_18_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram95_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram95_right : Option (Grid 12) := box27686_18_gram95_rightRows.map Grid.ofRows
private theorem box27686_18_gram95_right_eq : splitChild? row27686Orientation.signs box27686_18_gram95_run0 0 0 3 7 (4846927394696) true = box27686_18_gram95_right := by decide +kernel

private def box27686_18_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram95_left.bind (run row27686Orientation.signs 9 0x974087a39173a34140319740a37143717031))).map Grid.toRows)
private def box27686_18_gram96_run0 : Option (Grid 12) := box27686_18_gram96_run0Rows.map Grid.ofRows
private theorem box27686_18_gram96_run0_eq : (box27686_18_gram95_left.bind (run row27686Orientation.signs 9 0x974087a39173a34140319740a37143717031)) = box27686_18_gram96_run0 := by decide +kernel

private theorem box27686_18_gram96_run : box27686_18_gram95_left.bind (run row27686Orientation.signs 9 0x974087a39173a34140319740a37143717031) = box27686_18_gram96_run0 :=
  box27686_18_gram96_run0_eq

private def box27686_18_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram96_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram96_left : Option (Grid 12) := box27686_18_gram96_leftRows.map Grid.ofRows
private theorem box27686_18_gram96_left_eq : splitChild? row27686Orientation.signs box27686_18_gram96_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram96_left := by decide +kernel

private def box27686_18_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram96_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram96_right : Option (Grid 12) := box27686_18_gram96_rightRows.map Grid.ofRows
private theorem box27686_18_gram96_right_eq : splitChild? row27686Orientation.signs box27686_18_gram96_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram96_right := by decide +kernel

private def box27686_18_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram96_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_18_gram97_run0 : Option (Grid 12) := box27686_18_gram97_run0Rows.map Grid.ofRows
private theorem box27686_18_gram97_run0_eq : (box27686_18_gram96_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_18_gram97_run0 := by decide +kernel

private theorem box27686_18_gram97_run : box27686_18_gram96_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_18_gram97_run0 :=
  box27686_18_gram97_run0_eq

def box27686_18_gram97 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_18_gram97_checked : box27686_18_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram96_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram97_run (by decide +kernel)

private def box27686_18_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram96_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a370a940a094a983a073907380739871a471a3717031))).map Grid.toRows)
private def box27686_18_gram98_run0 : Option (Grid 12) := box27686_18_gram98_run0Rows.map Grid.ofRows
private theorem box27686_18_gram98_run0_eq : (box27686_18_gram96_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a370a940a094a983a073907380739871a471a3717031)) = box27686_18_gram98_run0 := by decide +kernel

private theorem box27686_18_gram98_run : box27686_18_gram96_right.bind (run row27686Orientation.signs 15 0xa983a34198a0a490a370a940a094a983a073907380739871a471a3717031) = box27686_18_gram98_run0 :=
  box27686_18_gram98_run0_eq

def box27686_18_gram98 : Tree 12 := .close 15 0xa983a34198a0a490a370a940a094a983a073907380739871a471a3717031
private theorem box27686_18_gram98_checked : box27686_18_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram96_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram98_run (by decide +kernel)

def box27686_18_gram96 : Tree 12 := .split 9 0x974087a39173a34140319740a37143717031 1 7 (-126806222895173) box27686_18_gram97 box27686_18_gram98
private theorem box27686_18_gram96_checked : box27686_18_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram95_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram96_run box27686_18_gram96_left_eq box27686_18_gram96_right_eq box27686_18_gram97_checked box27686_18_gram98_checked

private theorem box27686_18_gram99_run : box27686_18_gram95_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram95_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram95_right

private def box27686_18_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram95_right 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram99_left : Option (Grid 12) := box27686_18_gram99_leftRows.map Grid.ofRows
private theorem box27686_18_gram99_left_eq : splitChild? row27686Orientation.signs box27686_18_gram95_right 0 0 1 7 (-126806222895173) false = box27686_18_gram99_left := by decide +kernel

private def box27686_18_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram95_right 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram99_right : Option (Grid 12) := box27686_18_gram99_rightRows.map Grid.ofRows
private theorem box27686_18_gram99_right_eq : splitChild? row27686Orientation.signs box27686_18_gram95_right 0 0 1 7 (-126806222895173) true = box27686_18_gram99_right := by decide +kernel

private def box27686_18_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram99_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_18_gram100_run0 : Option (Grid 12) := box27686_18_gram100_run0Rows.map Grid.ofRows
private theorem box27686_18_gram100_run0_eq : (box27686_18_gram99_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_18_gram100_run0 := by decide +kernel

private theorem box27686_18_gram100_run : box27686_18_gram99_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_18_gram100_run0 :=
  box27686_18_gram100_run0_eq

def box27686_18_gram100 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_18_gram100_checked : box27686_18_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram100_run (by decide +kernel)

private def box27686_18_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram99_right.bind (run row27686Orientation.signs 9 0x9074978387a19871403187a3a37143717031))).map Grid.toRows)
private def box27686_18_gram101_run0 : Option (Grid 12) := box27686_18_gram101_run0Rows.map Grid.ofRows
private theorem box27686_18_gram101_run0_eq : (box27686_18_gram99_right.bind (run row27686Orientation.signs 9 0x9074978387a19871403187a3a37143717031)) = box27686_18_gram101_run0 := by decide +kernel

private theorem box27686_18_gram101_run : box27686_18_gram99_right.bind (run row27686Orientation.signs 9 0x9074978387a19871403187a3a37143717031) = box27686_18_gram101_run0 :=
  box27686_18_gram101_run0_eq

def box27686_18_gram101 : Tree 12 := .close 9 0x9074978387a19871403187a3a37143717031
private theorem box27686_18_gram101_checked : box27686_18_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram101_run (by decide +kernel)

def box27686_18_gram99 : Tree 12 := .split 0 0x0 1 7 (-126806222895173) box27686_18_gram100 box27686_18_gram101
private theorem box27686_18_gram99_checked : box27686_18_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram99_run box27686_18_gram99_left_eq box27686_18_gram99_right_eq box27686_18_gram100_checked box27686_18_gram101_checked

def box27686_18_gram95 : Tree 12 := .split 1 0xa471 3 7 (4846927394696) box27686_18_gram96 box27686_18_gram99
private theorem box27686_18_gram95_checked : box27686_18_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram95_run box27686_18_gram95_left_eq box27686_18_gram95_right_eq box27686_18_gram96_checked box27686_18_gram99_checked

def box27686_18_gram93 : Tree 12 := .split 9 0x917343714351a941974054a1a47197417031 1 10 (92309950884086) box27686_18_gram94 box27686_18_gram95
private theorem box27686_18_gram93_checked : box27686_18_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram93_run box27686_18_gram93_left_eq box27686_18_gram93_right_eq box27686_18_gram94_checked box27686_18_gram95_checked

def box27686_18_gram87 : Tree 12 := .split 1 0x9173 1 7 (-138304980232202) box27686_18_gram88 box27686_18_gram93
private theorem box27686_18_gram87_checked : box27686_18_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram75_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram87_run box27686_18_gram87_left_eq box27686_18_gram87_right_eq box27686_18_gram88_checked box27686_18_gram93_checked

def box27686_18_gram75 : Tree 12 := .split 0 0x0 3 7 (-7061931244108) box27686_18_gram76 box27686_18_gram87
private theorem box27686_18_gram75_checked : box27686_18_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram75_run box27686_18_gram75_left_eq box27686_18_gram75_right_eq box27686_18_gram76_checked box27686_18_gram87_checked

def box27686_18_gram55 : Tree 12 := .split 0 0x0 1 10 (69312436210029) box27686_18_gram56 box27686_18_gram75
private theorem box27686_18_gram55_checked : box27686_18_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram49_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram55_run box27686_18_gram55_left_eq box27686_18_gram55_right_eq box27686_18_gram56_checked box27686_18_gram75_checked

def box27686_18_gram49 : Tree 12 := .split 0 0x0 1 7 (-161302494906259) box27686_18_gram50 box27686_18_gram55
private theorem box27686_18_gram49_checked : box27686_18_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram49_run box27686_18_gram49_left_eq box27686_18_gram49_right_eq box27686_18_gram50_checked box27686_18_gram55_checked

def box27686_18_gram25 : Tree 12 := .split 0 0x0 3 7 (-30879648521717) box27686_18_gram26 box27686_18_gram49
theorem box27686_18_gram25_checked : box27686_18_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram25_run box27686_18_gram25_left_eq box27686_18_gram25_right_eq box27686_18_gram26_checked box27686_18_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
