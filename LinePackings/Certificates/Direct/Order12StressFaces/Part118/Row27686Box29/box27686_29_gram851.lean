module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram850_left.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_29_gram851_run0 : Option (Grid 12) := box27686_29_gram851_run0Rows.map Grid.ofRows
private theorem box27686_29_gram851_run0_eq : (box27686_29_gram850_left.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_29_gram851_run0 := by decide +kernel

private theorem box27686_29_gram851_run : box27686_29_gram850_left.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_29_gram851_run0 :=
  box27686_29_gram851_run0_eq

private def box27686_29_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram851_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram851_left : Option (Grid 12) := box27686_29_gram851_leftRows.map Grid.ofRows
private theorem box27686_29_gram851_left_eq : splitChild? row27686Orientation.signs box27686_29_gram851_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram851_left := by decide +kernel

private def box27686_29_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram851_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram851_right : Option (Grid 12) := box27686_29_gram851_rightRows.map Grid.ofRows
private theorem box27686_29_gram851_right_eq : splitChild? row27686Orientation.signs box27686_29_gram851_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram851_right := by decide +kernel

private def box27686_29_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram851_left.bind (run row27686Orientation.signs 16 0x984084a787938493807398719740403187a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_29_gram852_run0 : Option (Grid 12) := box27686_29_gram852_run0Rows.map Grid.ofRows
private theorem box27686_29_gram852_run0_eq : (box27686_29_gram851_left.bind (run row27686Orientation.signs 16 0x984084a787938493807398719740403187a391739143a471a371437197417031)) = box27686_29_gram852_run0 := by decide +kernel

private theorem box27686_29_gram852_run : box27686_29_gram851_left.bind (run row27686Orientation.signs 16 0x984084a787938493807398719740403187a391739143a471a371437197417031) = box27686_29_gram852_run0 :=
  box27686_29_gram852_run0_eq

private def box27686_29_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram852_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram852_left : Option (Grid 12) := box27686_29_gram852_leftRows.map Grid.ofRows
private theorem box27686_29_gram852_left_eq : splitChild? row27686Orientation.signs box27686_29_gram852_run0 0 0 1 10 (152048157180319) false = box27686_29_gram852_left := by decide +kernel

private def box27686_29_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram852_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram852_right : Option (Grid 12) := box27686_29_gram852_rightRows.map Grid.ofRows
private theorem box27686_29_gram852_right_eq : splitChild? row27686Orientation.signs box27686_29_gram852_run0 0 0 1 10 (152048157180319) true = box27686_29_gram852_right := by decide +kernel

private def box27686_29_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram852_left.bind (run row27686Orientation.signs 6 0xa0515371a341507375a1a471))).map Grid.toRows)
private def box27686_29_gram853_run0 : Option (Grid 12) := box27686_29_gram853_run0Rows.map Grid.ofRows
private theorem box27686_29_gram853_run0_eq : (box27686_29_gram852_left.bind (run row27686Orientation.signs 6 0xa0515371a341507375a1a471)) = box27686_29_gram853_run0 := by decide +kernel

private theorem box27686_29_gram853_run : box27686_29_gram852_left.bind (run row27686Orientation.signs 6 0xa0515371a341507375a1a471) = box27686_29_gram853_run0 :=
  box27686_29_gram853_run0_eq

private def box27686_29_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram853_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram853_left : Option (Grid 12) := box27686_29_gram853_leftRows.map Grid.ofRows
private theorem box27686_29_gram853_left_eq : splitChild? row27686Orientation.signs box27686_29_gram853_run0 0 0 3 7 (3761456756494) false = box27686_29_gram853_left := by decide +kernel

private def box27686_29_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram853_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram853_right : Option (Grid 12) := box27686_29_gram853_rightRows.map Grid.ofRows
private theorem box27686_29_gram853_right_eq : splitChild? row27686Orientation.signs box27686_29_gram853_run0 0 0 3 7 (3761456756494) true = box27686_29_gram853_right := by decide +kernel

private def box27686_29_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram853_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573a9b8b7a8b39887939873ba81b78192a0a9409740b198b193987391738173b39887a38793a9839873a2735273a0739073a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_29_gram854_run0 : Option (Grid 12) := box27686_29_gram854_run0Rows.map Grid.ofRows
private theorem box27686_29_gram854_run0_eq : (box27686_29_gram853_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573a9b8b7a8b39887939873ba81b78192a0a9409740b198b193987391738173b39887a38793a9839873a2735273a0739073a34140313270974087a3907343717031)) = box27686_29_gram854_run0 := by decide +kernel

private def box27686_29_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram854_run0.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573))).map Grid.toRows)
private def box27686_29_gram854_run32 : Option (Grid 12) := box27686_29_gram854_run32Rows.map Grid.ofRows
private theorem box27686_29_gram854_run32_eq : (box27686_29_gram854_run0.bind (run row27686Orientation.signs 23 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573)) = box27686_29_gram854_run32 := by decide +kernel

private theorem box27686_29_gram854_run : box27686_29_gram853_left.bind (run row27686Orientation.signs 55 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573a9b8b7a8b39887939873ba81b78192a0a9409740b198b193987391738173b39887a38793a9839873a2735273a0739073a34140313270974087a3907343717031) = box27686_29_gram854_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573a9b8b7a8b39887939873ba81b78192a0a9409740b198b193987391738173b39887a38793a9839873a2735273a0739073a34140313270974087a3907343717031 box27686_29_gram854_run0_eq (box27686_29_gram854_run32_eq)

def box27686_29_gram854 : Tree 12 := .close 55 0x52b6b265b573b273b732b3a9a9b8b7a8b265ba93b573b375b732a940b265b5739073b792b397b26597a392a3b573a9b8b7a8b39887939873ba81b78192a0a9409740b198b193987391738173b39887a38793a9839873a2735273a0739073a34140313270974087a3907343717031
private theorem box27686_29_gram854_checked : box27686_29_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram854_run (by decide +kernel)

private def box27686_29_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram853_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1989873917381739073ba81b1988793b1939740b398987391739073974087a3a27352732173a0739073a34140313270537143717031))).map Grid.toRows)
private def box27686_29_gram855_run0 : Option (Grid 12) := box27686_29_gram855_run0Rows.map Grid.ofRows
private theorem box27686_29_gram855_run0_eq : (box27686_29_gram853_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1989873917381739073ba81b1988793b1939740b398987391739073974087a3a27352732173a0739073a34140313270537143717031)) = box27686_29_gram855_run0 := by decide +kernel

private def box27686_29_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram855_run0.bind (run row27686Orientation.signs 13 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81))).map Grid.toRows)
private def box27686_29_gram855_run32 : Option (Grid 12) := box27686_29_gram855_run32Rows.map Grid.ofRows
private theorem box27686_29_gram855_run32_eq : (box27686_29_gram855_run0.bind (run row27686Orientation.signs 13 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81)) = box27686_29_gram855_run32 := by decide +kernel

private theorem box27686_29_gram855_run : box27686_29_gram853_right.bind (run row27686Orientation.signs 45 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1989873917381739073ba81b1988793b1939740b398987391739073974087a3a27352732173a0739073a34140313270537143717031) = box27686_29_gram855_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1989873917381739073ba81b1988793b1939740b398987391739073974087a3a27352732173a0739073a34140313270537143717031 box27686_29_gram855_run0_eq (box27686_29_gram855_run32_eq)

def box27686_29_gram855 : Tree 12 := .close 45 0xa152a25152b6b573b273b732b3a9a9b8b7a8b2658793b573ba81b781a9409740b7a8b398b1989873917381739073ba81b1988793b1939740b398987391739073974087a3a27352732173a0739073a34140313270537143717031
private theorem box27686_29_gram855_checked : box27686_29_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram853_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram855_run (by decide +kernel)

def box27686_29_gram853 : Tree 12 := .split 6 0xa0515371a341507375a1a471 3 7 (3761456756494) box27686_29_gram854 box27686_29_gram855
private theorem box27686_29_gram853_checked : box27686_29_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram852_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram853_run box27686_29_gram853_left_eq box27686_29_gram853_right_eq box27686_29_gram854_checked box27686_29_gram855_checked

private def box27686_29_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram852_right.bind (run row27686Orientation.signs 6 0x50315371507375a1a471a341))).map Grid.toRows)
private def box27686_29_gram856_run0 : Option (Grid 12) := box27686_29_gram856_run0Rows.map Grid.ofRows
private theorem box27686_29_gram856_run0_eq : (box27686_29_gram852_right.bind (run row27686Orientation.signs 6 0x50315371507375a1a471a341)) = box27686_29_gram856_run0 := by decide +kernel

private theorem box27686_29_gram856_run : box27686_29_gram852_right.bind (run row27686Orientation.signs 6 0x50315371507375a1a471a341) = box27686_29_gram856_run0 :=
  box27686_29_gram856_run0_eq

private def box27686_29_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram856_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram856_left : Option (Grid 12) := box27686_29_gram856_leftRows.map Grid.ofRows
private theorem box27686_29_gram856_left_eq : splitChild? row27686Orientation.signs box27686_29_gram856_run0 0 0 3 7 (3761456756494) false = box27686_29_gram856_left := by decide +kernel

private def box27686_29_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram856_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram856_right : Option (Grid 12) := box27686_29_gram856_rightRows.map Grid.ofRows
private theorem box27686_29_gram856_right_eq : splitChild? row27686Orientation.signs box27686_29_gram856_run0 0 0 3 7 (3761456756494) true = box27686_29_gram856_right := by decide +kernel

private def box27686_29_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram856_left.bind (run row27686Orientation.signs 32 0x7052753252b6b573b732b7a8b2a8b398b26587939873b573a273ba81b7819740b7a8b398b198b193ba839873827352739173817390739740b39887a375a387939873a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_29_gram857_run0 : Option (Grid 12) := box27686_29_gram857_run0Rows.map Grid.ofRows
private theorem box27686_29_gram857_run0_eq : (box27686_29_gram856_left.bind (run row27686Orientation.signs 32 0x7052753252b6b573b732b7a8b2a8b398b26587939873b573a273ba81b7819740b7a8b398b198b193ba839873827352739173817390739740b39887a375a387939873a34140313270974087a3907343717031)) = box27686_29_gram857_run0 := by decide +kernel

private def box27686_29_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram857_run0.bind (run row27686Orientation.signs 9 0x7052753252b6b573b732b7a8b2a8b398b265))).map Grid.toRows)
private def box27686_29_gram857_run32 : Option (Grid 12) := box27686_29_gram857_run32Rows.map Grid.ofRows
private theorem box27686_29_gram857_run32_eq : (box27686_29_gram857_run0.bind (run row27686Orientation.signs 9 0x7052753252b6b573b732b7a8b2a8b398b265)) = box27686_29_gram857_run32 := by decide +kernel

private theorem box27686_29_gram857_run : box27686_29_gram856_left.bind (run row27686Orientation.signs 41 0x7052753252b6b573b732b7a8b2a8b398b26587939873b573a273ba81b7819740b7a8b398b198b193ba839873827352739173817390739740b39887a375a387939873a34140313270974087a3907343717031) = box27686_29_gram857_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7052753252b6b573b732b7a8b2a8b398b26587939873b573a273ba81b7819740b7a8b398b198b193ba839873827352739173817390739740b39887a375a387939873a34140313270974087a3907343717031 box27686_29_gram857_run0_eq (box27686_29_gram857_run32_eq)

def box27686_29_gram857 : Tree 12 := .close 41 0x7052753252b6b573b732b7a8b2a8b398b26587939873b573a273ba81b7819740b7a8b398b198b193ba839873827352739173817390739740b39887a375a387939873a34140313270974087a3907343717031
private theorem box27686_29_gram857_checked : box27686_29_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram856_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram857_run (by decide +kernel)

private def box27686_29_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram856_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b3a9a9b8b7a8b398b26587939873b573ba81a9409740b7a8b398b198b193ba83b7839873527391738173907397409140b39887a375a387939873a073a34140313270974087a343717031))).map Grid.toRows)
private def box27686_29_gram858_run0 : Option (Grid 12) := box27686_29_gram858_run0Rows.map Grid.ofRows
private theorem box27686_29_gram858_run0_eq : (box27686_29_gram856_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b3a9a9b8b7a8b398b26587939873b573ba81a9409740b7a8b398b198b193ba83b7839873527391738173907397409140b39887a375a387939873a073a34140313270974087a343717031)) = box27686_29_gram858_run0 := by decide +kernel

private def box27686_29_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram858_run0.bind (run row27686Orientation.signs 10 0x52b6b573b273b732b781b3a9a9b8b7a8b398b265))).map Grid.toRows)
private def box27686_29_gram858_run32 : Option (Grid 12) := box27686_29_gram858_run32Rows.map Grid.ofRows
private theorem box27686_29_gram858_run32_eq : (box27686_29_gram858_run0.bind (run row27686Orientation.signs 10 0x52b6b573b273b732b781b3a9a9b8b7a8b398b265)) = box27686_29_gram858_run32 := by decide +kernel

private theorem box27686_29_gram858_run : box27686_29_gram856_right.bind (run row27686Orientation.signs 42 0x52b6b573b273b732b781b3a9a9b8b7a8b398b26587939873b573ba81a9409740b7a8b398b198b193ba83b7839873527391738173907397409140b39887a375a387939873a073a34140313270974087a343717031) = box27686_29_gram858_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b573b273b732b781b3a9a9b8b7a8b398b26587939873b573ba81a9409740b7a8b398b198b193ba83b7839873527391738173907397409140b39887a375a387939873a073a34140313270974087a343717031 box27686_29_gram858_run0_eq (box27686_29_gram858_run32_eq)

def box27686_29_gram858 : Tree 12 := .close 42 0x52b6b573b273b732b781b3a9a9b8b7a8b398b26587939873b573ba81a9409740b7a8b398b198b193ba83b7839873527391738173907397409140b39887a375a387939873a073a34140313270974087a343717031
private theorem box27686_29_gram858_checked : box27686_29_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram856_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram858_run (by decide +kernel)

def box27686_29_gram856 : Tree 12 := .split 6 0x50315371507375a1a471a341 3 7 (3761456756494) box27686_29_gram857 box27686_29_gram858
private theorem box27686_29_gram856_checked : box27686_29_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram852_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram856_run box27686_29_gram856_left_eq box27686_29_gram856_right_eq box27686_29_gram857_checked box27686_29_gram858_checked

def box27686_29_gram852 : Tree 12 := .split 16 0x984084a787938493807398719740403187a391739143a471a371437197417031 1 10 (152048157180319) box27686_29_gram853 box27686_29_gram856
private theorem box27686_29_gram852_checked : box27686_29_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram851_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram852_run box27686_29_gram852_left_eq box27686_29_gram852_right_eq box27686_29_gram853_checked box27686_29_gram856_checked

private def box27686_29_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram851_right.bind (run row27686Orientation.signs 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031))).map Grid.toRows)
private def box27686_29_gram859_run0 : Option (Grid 12) := box27686_29_gram859_run0Rows.map Grid.ofRows
private theorem box27686_29_gram859_run0_eq : (box27686_29_gram851_right.bind (run row27686Orientation.signs 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031)) = box27686_29_gram859_run0 := by decide +kernel

private theorem box27686_29_gram859_run : box27686_29_gram851_right.bind (run row27686Orientation.signs 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031) = box27686_29_gram859_run0 :=
  box27686_29_gram859_run0_eq

private def box27686_29_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram859_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram859_left : Option (Grid 12) := box27686_29_gram859_leftRows.map Grid.ofRows
private theorem box27686_29_gram859_left_eq : splitChild? row27686Orientation.signs box27686_29_gram859_run0 0 0 1 10 (152048157180319) false = box27686_29_gram859_left := by decide +kernel

private def box27686_29_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram859_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram859_right : Option (Grid 12) := box27686_29_gram859_rightRows.map Grid.ofRows
private theorem box27686_29_gram859_right_eq : splitChild? row27686Orientation.signs box27686_29_gram859_run0 0 0 1 10 (152048157180319) true = box27686_29_gram859_right := by decide +kernel

private def box27686_29_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram859_left.bind (run row27686Orientation.signs 3 0xa98375a1a471))).map Grid.toRows)
private def box27686_29_gram860_run0 : Option (Grid 12) := box27686_29_gram860_run0Rows.map Grid.ofRows
private theorem box27686_29_gram860_run0_eq : (box27686_29_gram859_left.bind (run row27686Orientation.signs 3 0xa98375a1a471)) = box27686_29_gram860_run0 := by decide +kernel

private theorem box27686_29_gram860_run : box27686_29_gram859_left.bind (run row27686Orientation.signs 3 0xa98375a1a471) = box27686_29_gram860_run0 :=
  box27686_29_gram860_run0_eq

private def box27686_29_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram860_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram860_left : Option (Grid 12) := box27686_29_gram860_leftRows.map Grid.ofRows
private theorem box27686_29_gram860_left_eq : splitChild? row27686Orientation.signs box27686_29_gram860_run0 0 0 3 7 (3761456756494) false = box27686_29_gram860_left := by decide +kernel

private def box27686_29_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram860_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram860_right : Option (Grid 12) := box27686_29_gram860_rightRows.map Grid.ofRows
private theorem box27686_29_gram860_right_eq : splitChild? row27686Orientation.signs box27686_29_gram860_run0 0 0 3 7 (3761456756494) true = box27686_29_gram860_right := by decide +kernel

private def box27686_29_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram860_left.bind (run row27686Orientation.signs 17 0x8793974090a3a9406320605250315273a0735371a3414031327075a3537143717031))).map Grid.toRows)
private def box27686_29_gram861_run0 : Option (Grid 12) := box27686_29_gram861_run0Rows.map Grid.ofRows
private theorem box27686_29_gram861_run0_eq : (box27686_29_gram860_left.bind (run row27686Orientation.signs 17 0x8793974090a3a9406320605250315273a0735371a3414031327075a3537143717031)) = box27686_29_gram861_run0 := by decide +kernel

private theorem box27686_29_gram861_run : box27686_29_gram860_left.bind (run row27686Orientation.signs 17 0x8793974090a3a9406320605250315273a0735371a3414031327075a3537143717031) = box27686_29_gram861_run0 :=
  box27686_29_gram861_run0_eq

private def box27686_29_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram861_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram861_left : Option (Grid 12) := box27686_29_gram861_leftRows.map Grid.ofRows
private theorem box27686_29_gram861_left_eq : splitChild? row27686Orientation.signs box27686_29_gram861_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram861_left := by decide +kernel

private def box27686_29_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram861_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram861_right : Option (Grid 12) := box27686_29_gram861_rightRows.map Grid.ofRows
private theorem box27686_29_gram861_right_eq : splitChild? row27686Orientation.signs box27686_29_gram861_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram861_right := by decide +kernel

private def box27686_29_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram861_left.bind (run row27686Orientation.signs 32 0x9265927397539562965296b8529692a39873967395738621632192a09670a940974061a587a3a2738273527381732173a0739073a6537653635260525371a34140313270974087a3527375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram862_run0 : Option (Grid 12) := box27686_29_gram862_run0Rows.map Grid.ofRows
private theorem box27686_29_gram862_run0_eq : (box27686_29_gram861_left.bind (run row27686Orientation.signs 32 0x9265927397539562965296b8529692a39873967395738621632192a09670a940974061a587a3a2738273527381732173a0739073a6537653635260525371a34140313270974087a3527375a1a471a371537143717031)) = box27686_29_gram862_run0 := by decide +kernel

private def box27686_29_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram862_run0.bind (run row27686Orientation.signs 11 0x9265927397539562965296b8529692a3987396739573))).map Grid.toRows)
private def box27686_29_gram862_run32 : Option (Grid 12) := box27686_29_gram862_run32Rows.map Grid.ofRows
private theorem box27686_29_gram862_run32_eq : (box27686_29_gram862_run0.bind (run row27686Orientation.signs 11 0x9265927397539562965296b8529692a3987396739573)) = box27686_29_gram862_run32 := by decide +kernel

private theorem box27686_29_gram862_run : box27686_29_gram861_left.bind (run row27686Orientation.signs 43 0x9265927397539562965296b8529692a39873967395738621632192a09670a940974061a587a3a2738273527381732173a0739073a6537653635260525371a34140313270974087a3527375a1a471a371537143717031) = box27686_29_gram862_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9265927397539562965296b8529692a39873967395738621632192a09670a940974061a587a3a2738273527381732173a0739073a6537653635260525371a34140313270974087a3527375a1a471a371537143717031 box27686_29_gram862_run0_eq (box27686_29_gram862_run32_eq)

def box27686_29_gram862 : Tree 12 := .close 43 0x9265927397539562965296b8529692a39873967395738621632192a09670a940974061a587a3a2738273527381732173a0739073a6537653635260525371a34140313270974087a3527375a1a471a371537143717031
private theorem box27686_29_gram862_checked : box27686_29_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram862_run (by decide +kernel)

private def box27686_29_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram861_right.bind (run row27686Orientation.signs 32 0x9562965296b8529692a3987396739573769263528621632192a09670a940974061a587a392a390a3a2738273527381732173a073a6537653635260525371a34140313270a94087a375a3527375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram863_run0 : Option (Grid 12) := box27686_29_gram863_run0Rows.map Grid.ofRows
private theorem box27686_29_gram863_run0_eq : (box27686_29_gram861_right.bind (run row27686Orientation.signs 32 0x9562965296b8529692a3987396739573769263528621632192a09670a940974061a587a392a390a3a2738273527381732173a073a6537653635260525371a34140313270a94087a375a3527375a1a471a371537143717031)) = box27686_29_gram863_run0 := by decide +kernel

private def box27686_29_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram863_run0.bind (run row27686Orientation.signs 12 0x9562965296b8529692a39873967395737692635286216321))).map Grid.toRows)
private def box27686_29_gram863_run32 : Option (Grid 12) := box27686_29_gram863_run32Rows.map Grid.ofRows
private theorem box27686_29_gram863_run32_eq : (box27686_29_gram863_run0.bind (run row27686Orientation.signs 12 0x9562965296b8529692a39873967395737692635286216321)) = box27686_29_gram863_run32 := by decide +kernel

private theorem box27686_29_gram863_run : box27686_29_gram861_right.bind (run row27686Orientation.signs 44 0x9562965296b8529692a3987396739573769263528621632192a09670a940974061a587a392a390a3a2738273527381732173a073a6537653635260525371a34140313270a94087a375a3527375a1a471a371537143717031) = box27686_29_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9562965296b8529692a3987396739573769263528621632192a09670a940974061a587a392a390a3a2738273527381732173a073a6537653635260525371a34140313270a94087a375a3527375a1a471a371537143717031 box27686_29_gram863_run0_eq (box27686_29_gram863_run32_eq)

def box27686_29_gram863 : Tree 12 := .close 44 0x9562965296b8529692a3987396739573769263528621632192a09670a940974061a587a392a390a3a2738273527381732173a073a6537653635260525371a34140313270a94087a375a3527375a1a471a371537143717031
private theorem box27686_29_gram863_checked : box27686_29_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram863_run (by decide +kernel)

def box27686_29_gram861 : Tree 12 := .split 17 0x8793974090a3a9406320605250315273a0735371a3414031327075a3537143717031 1 7 (-102453057852049) box27686_29_gram862 box27686_29_gram863
private theorem box27686_29_gram861_checked : box27686_29_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram860_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram861_run box27686_29_gram861_left_eq box27686_29_gram861_right_eq box27686_29_gram862_checked box27686_29_gram863_checked

private def box27686_29_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram860_right.bind (run row27686Orientation.signs 6 0x403132706372437170313270))).map Grid.toRows)
private def box27686_29_gram864_run0 : Option (Grid 12) := box27686_29_gram864_run0Rows.map Grid.ofRows
private theorem box27686_29_gram864_run0_eq : (box27686_29_gram860_right.bind (run row27686Orientation.signs 6 0x403132706372437170313270)) = box27686_29_gram864_run0 := by decide +kernel

private theorem box27686_29_gram864_run : box27686_29_gram860_right.bind (run row27686Orientation.signs 6 0x403132706372437170313270) = box27686_29_gram864_run0 :=
  box27686_29_gram864_run0_eq

private def box27686_29_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram864_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram864_left : Option (Grid 12) := box27686_29_gram864_leftRows.map Grid.ofRows
private theorem box27686_29_gram864_left_eq : splitChild? row27686Orientation.signs box27686_29_gram864_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram864_left := by decide +kernel

private def box27686_29_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram864_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram864_right : Option (Grid 12) := box27686_29_gram864_rightRows.map Grid.ofRows
private theorem box27686_29_gram864_right_eq : splitChild? row27686Orientation.signs box27686_29_gram864_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram864_right := by decide +kernel

private def box27686_29_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram864_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873b573a273a6536352a9409740b398b794a983b783987352732173a073907363728741a341403132709740b18487a3849391439043a4718471a371537143717031))).map Grid.toRows)
private def box27686_29_gram865_run0 : Option (Grid 12) := box27686_29_gram865_run0Rows.map Grid.ofRows
private theorem box27686_29_gram865_run0_eq : (box27686_29_gram864_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873b573a273a6536352a9409740b398b794a983b783987352732173a073907363728741a341403132709740b18487a3849391439043a4718471a371537143717031)) = box27686_29_gram865_run0 := by decide +kernel

private def box27686_29_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram865_run0.bind (run row27686Orientation.signs 18 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873))).map Grid.toRows)
private def box27686_29_gram865_run32 : Option (Grid 12) := box27686_29_gram865_run32Rows.map Grid.ofRows
private theorem box27686_29_gram865_run32_eq : (box27686_29_gram865_run0.bind (run row27686Orientation.signs 18 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873)) = box27686_29_gram865_run32 := by decide +kernel

private theorem box27686_29_gram865_run : box27686_29_gram864_left.bind (run row27686Orientation.signs 50 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873b573a273a6536352a9409740b398b794a983b783987352732173a073907363728741a341403132709740b18487a3849391439043a4718471a371537143717031) = box27686_29_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873b573a273a6536352a9409740b398b794a983b783987352732173a073907363728741a341403132709740b18487a3849391439043a4718471a371537143717031 box27686_29_gram865_run0_eq (box27686_29_gram865_run32_eq)

def box27686_29_gram865 : Tree 12 := .close 50 0x21b661a5b175b7a3b2a3ba32b732b781b261a621b3a9b398b19861a5b265b19381939873b573a273a6536352a9409740b398b794a983b783987352732173a073907363728741a341403132709740b18487a3849391439043a4718471a371537143717031
private theorem box27686_29_gram865_checked : box27686_29_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram865_run (by decide +kernel)

private def box27686_29_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram864_right.bind (run row27686Orientation.signs 32 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398b79487a392a390a387939873a27352732173a07376536372607260525371a341503140313270a940974087a35273a0737653904375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram866_run0 : Option (Grid 12) := box27686_29_gram866_run0Rows.map Grid.ofRows
private theorem box27686_29_gram866_run0_eq : (box27686_29_gram864_right.bind (run row27686Orientation.signs 32 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398b79487a392a390a387939873a27352732173a07376536372607260525371a341503140313270a940974087a35273a0737653904375a1a471a371537143717031)) = box27686_29_gram866_run0 := by decide +kernel

private def box27686_29_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram866_run0.bind (run row27686Orientation.signs 32 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398))).map Grid.toRows)
private def box27686_29_gram866_run32 : Option (Grid 12) := box27686_29_gram866_run32Rows.map Grid.ofRows
private theorem box27686_29_gram866_run32_eq : (box27686_29_gram866_run0.bind (run row27686Orientation.signs 32 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398)) = box27686_29_gram866_run32 := by decide +kernel

private def box27686_29_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram866_run32.bind (run row27686Orientation.signs 8 0x52b6b59696a5b265b2a3ba93a6939562))).map Grid.toRows)
private def box27686_29_gram866_run64 : Option (Grid 12) := box27686_29_gram866_run64Rows.map Grid.ofRows
private theorem box27686_29_gram866_run64_eq : (box27686_29_gram866_run32.bind (run row27686Orientation.signs 8 0x52b6b59696a5b265b2a3ba93a6939562)) = box27686_29_gram866_run64 := by decide +kernel

private theorem box27686_29_gram866_run : box27686_29_gram864_right.bind (run row27686Orientation.signs 72 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398b79487a392a390a387939873a27352732173a07376536372607260525371a341503140313270a940974087a35273a0737653904375a1a471a371537143717031) = box27686_29_gram866_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398b79487a392a390a387939873a27352732173a07376536372607260525371a341503140313270a940974087a35273a0737653904375a1a471a371537143717031 box27686_29_gram866_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398 box27686_29_gram866_run32_eq (box27686_29_gram866_run64_eq))

def box27686_29_gram866 : Tree 12 := .close 72 0x52b6b59696a5b265b2a3ba93a69395629652b3526352b532b261a621b398b198529661a5b265b18492a38493b19398739673b573957391738173a653b79276926352632192a09670a94097409140b398b79487a392a390a387939873a27352732173a07376536372607260525371a341503140313270a940974087a35273a0737653904375a1a471a371537143717031
private theorem box27686_29_gram866_checked : box27686_29_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram866_run (by decide +kernel)

def box27686_29_gram864 : Tree 12 := .split 6 0x403132706372437170313270 1 7 (-102453057852049) box27686_29_gram865 box27686_29_gram866
private theorem box27686_29_gram864_checked : box27686_29_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram860_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram864_run box27686_29_gram864_left_eq box27686_29_gram864_right_eq box27686_29_gram865_checked box27686_29_gram866_checked

def box27686_29_gram860 : Tree 12 := .split 3 0xa98375a1a471 3 7 (3761456756494) box27686_29_gram861 box27686_29_gram864
private theorem box27686_29_gram860_checked : box27686_29_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram859_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram860_run box27686_29_gram860_left_eq box27686_29_gram860_right_eq box27686_29_gram861_checked box27686_29_gram864_checked

private def box27686_29_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram859_right.bind (run row27686Orientation.signs 7 0xa341a940a983a07375a1a471a341))).map Grid.toRows)
private def box27686_29_gram867_run0 : Option (Grid 12) := box27686_29_gram867_run0Rows.map Grid.ofRows
private theorem box27686_29_gram867_run0_eq : (box27686_29_gram859_right.bind (run row27686Orientation.signs 7 0xa341a940a983a07375a1a471a341)) = box27686_29_gram867_run0 := by decide +kernel

private theorem box27686_29_gram867_run : box27686_29_gram859_right.bind (run row27686Orientation.signs 7 0xa341a940a983a07375a1a471a341) = box27686_29_gram867_run0 :=
  box27686_29_gram867_run0_eq

private def box27686_29_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram867_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram867_left : Option (Grid 12) := box27686_29_gram867_leftRows.map Grid.ofRows
private theorem box27686_29_gram867_left_eq : splitChild? row27686Orientation.signs box27686_29_gram867_run0 0 0 3 7 (3761456756494) false = box27686_29_gram867_left := by decide +kernel

private def box27686_29_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram867_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram867_right : Option (Grid 12) := box27686_29_gram867_rightRows.map Grid.ofRows
private theorem box27686_29_gram867_right_eq : splitChild? row27686Orientation.signs box27686_29_gram867_run0 0 0 3 7 (3761456756494) true = box27686_29_gram867_right := by decide +kernel

private def box27686_29_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram867_left.bind (run row27686Orientation.signs 32 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0b7a8b398b198b193ba839873a27352739173217387a197409140b3a8b39887a381a390a398735371a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_29_gram868_run0 : Option (Grid 12) := box27686_29_gram868_run0Rows.map Grid.ofRows
private theorem box27686_29_gram868_run0_eq : (box27686_29_gram867_left.bind (run row27686Orientation.signs 32 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0b7a8b398b198b193ba839873a27352739173217387a197409140b3a8b39887a381a390a398735371a34140313270a940974087a375a390a3a073537143717031)) = box27686_29_gram868_run0 := by decide +kernel

private def box27686_29_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram868_run0.bind (run row27686Orientation.signs 17 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0))).map Grid.toRows)
private def box27686_29_gram868_run32 : Option (Grid 12) := box27686_29_gram868_run32Rows.map Grid.ofRows
private theorem box27686_29_gram868_run32_eq : (box27686_29_gram868_run0.bind (run row27686Orientation.signs 17 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0)) = box27686_29_gram868_run32 := by decide +kernel

private theorem box27686_29_gram868_run : box27686_29_gram867_left.bind (run row27686Orientation.signs 49 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0b7a8b398b198b193ba839873a27352739173217387a197409140b3a8b39887a381a390a398735371a34140313270a940974087a375a390a3a073537143717031) = box27686_29_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0b7a8b398b198b193ba839873a27352739173217387a197409140b3a8b39887a381a390a398735371a34140313270a940974087a375a390a3a073537143717031 box27686_29_gram868_run0_eq (box27686_29_gram868_run32_eq)

def box27686_29_gram868 : Tree 12 := .close 49 0x52b6b5735273b792b56292a0b7a8b2a8b26592a3b573a273827382a1ba81b78132a0b7a8b398b198b193ba839873a27352739173217387a197409140b3a8b39887a381a390a398735371a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_29_gram868_checked : box27686_29_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram868_run (by decide +kernel)

private def box27686_29_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram867_right.bind (run row27686Orientation.signs 32 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a390a3b193ba815371b398b1939873a2738273917387a1a94097409140b3a8b39887a381a390a39873a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_29_gram869_run0 : Option (Grid 12) := box27686_29_gram869_run0Rows.map Grid.ofRows
private theorem box27686_29_gram869_run0_eq : (box27686_29_gram867_right.bind (run row27686Orientation.signs 32 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a390a3b193ba815371b398b1939873a2738273917387a1a94097409140b3a8b39887a381a390a39873a34140313270a940974087a375a390a3a073537143717031)) = box27686_29_gram869_run0 := by decide +kernel

private def box27686_29_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram869_run0.bind (run row27686Orientation.signs 32 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a3))).map Grid.toRows)
private def box27686_29_gram869_run32 : Option (Grid 12) := box27686_29_gram869_run32Rows.map Grid.ofRows
private theorem box27686_29_gram869_run32_eq : (box27686_29_gram869_run0.bind (run row27686Orientation.signs 32 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a3)) = box27686_29_gram869_run32 := by decide +kernel

private theorem box27686_29_gram869_run : box27686_29_gram867_right.bind (run row27686Orientation.signs 64 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a390a3b193ba815371b398b1939873a2738273917387a1a94097409140b3a8b39887a381a390a39873a34140313270a940974087a375a390a3a073537143717031) = box27686_29_gram869_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a390a3b193ba815371b398b1939873a2738273917387a1a94097409140b3a8b39887a381a390a39873a34140313270a940974087a375a390a3a073537143717031 box27686_29_gram869_run0_eq (box27686_29_gram869_run32_eq)

def box27686_29_gram869 : Tree 12 := .close 64 0xb265b5735273b253b7925372b56252b6b375b265b573b792b562b7a8b2a8b398b2659873b573a273527382a1ba81b781537192a032a09740b7a8b19875a392a390a3b193ba815371b398b1939873a2738273917387a1a94097409140b3a8b39887a381a390a39873a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_29_gram869_checked : box27686_29_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram867_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram869_run (by decide +kernel)

def box27686_29_gram867 : Tree 12 := .split 7 0xa341a940a983a07375a1a471a341 3 7 (3761456756494) box27686_29_gram868 box27686_29_gram869
private theorem box27686_29_gram867_checked : box27686_29_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram859_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram867_run box27686_29_gram867_left_eq box27686_29_gram867_right_eq box27686_29_gram868_checked box27686_29_gram869_checked

def box27686_29_gram859 : Tree 12 := .split 15 0x98408493981080738471403184a787a3914387a1a471a371437197417031 1 10 (152048157180319) box27686_29_gram860 box27686_29_gram867
private theorem box27686_29_gram859_checked : box27686_29_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram859_run box27686_29_gram859_left_eq box27686_29_gram859_right_eq box27686_29_gram860_checked box27686_29_gram867_checked

def box27686_29_gram851 : Tree 12 := .split 4 0x9230914343713270 1 7 (-108078129635757) box27686_29_gram852 box27686_29_gram859
theorem box27686_29_gram851_checked : box27686_29_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram850_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram851_run box27686_29_gram851_left_eq box27686_29_gram851_right_eq box27686_29_gram852_checked box27686_29_gram859_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
