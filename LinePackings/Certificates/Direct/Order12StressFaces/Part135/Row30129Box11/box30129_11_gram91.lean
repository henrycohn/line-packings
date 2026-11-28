module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_11_gram91_run0 : Option (Grid 12) := box30129_11_gram91_run0Rows.map Grid.ofRows
private theorem box30129_11_gram91_run0_eq : (box30129_11_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_11_gram91_run0 := by decide +kernel

private theorem box30129_11_gram91_run : box30129_11_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_11_gram91_run0 :=
  box30129_11_gram91_run0_eq

private def box30129_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram91_run0 0 0 2 8 (-137605077452749) false).map Grid.toRows)
private def box30129_11_gram91_left : Option (Grid 12) := box30129_11_gram91_leftRows.map Grid.ofRows
private theorem box30129_11_gram91_left_eq : splitChild? row30129Orientation.signs box30129_11_gram91_run0 0 0 2 8 (-137605077452749) false = box30129_11_gram91_left := by decide +kernel

private def box30129_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram91_run0 0 0 2 8 (-137605077452749) true).map Grid.toRows)
private def box30129_11_gram91_right : Option (Grid 12) := box30129_11_gram91_rightRows.map Grid.ofRows
private theorem box30129_11_gram91_right_eq : splitChild? row30129Orientation.signs box30129_11_gram91_run0 0 0 2 8 (-137605077452749) true = box30129_11_gram91_right := by decide +kernel

private theorem box30129_11_gram92_run : box30129_11_gram91_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram91_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram91_left

private def box30129_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram91_left 0 0 5 8 (-85394599893381) false).map Grid.toRows)
private def box30129_11_gram92_left : Option (Grid 12) := box30129_11_gram92_leftRows.map Grid.ofRows
private theorem box30129_11_gram92_left_eq : splitChild? row30129Orientation.signs box30129_11_gram91_left 0 0 5 8 (-85394599893381) false = box30129_11_gram92_left := by decide +kernel

private def box30129_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram91_left 0 0 5 8 (-85394599893381) true).map Grid.toRows)
private def box30129_11_gram92_right : Option (Grid 12) := box30129_11_gram92_rightRows.map Grid.ofRows
private theorem box30129_11_gram92_right_eq : splitChild? row30129Orientation.signs box30129_11_gram91_left 0 0 5 8 (-85394599893381) true = box30129_11_gram92_right := by decide +kernel

private def box30129_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram92_left.bind (run row30129Orientation.signs 25 0x615265b861b886b581b58594b1948194b5849154658286525498219881b561b48594b1949154918598b464b854b886b5b485))).map Grid.toRows)
private def box30129_11_gram93_run0 : Option (Grid 12) := box30129_11_gram93_run0Rows.map Grid.ofRows
private theorem box30129_11_gram93_run0_eq : (box30129_11_gram92_left.bind (run row30129Orientation.signs 25 0x615265b861b886b581b58594b1948194b5849154658286525498219881b561b48594b1949154918598b464b854b886b5b485)) = box30129_11_gram93_run0 := by decide +kernel

private theorem box30129_11_gram93_run : box30129_11_gram92_left.bind (run row30129Orientation.signs 25 0x615265b861b886b581b58594b1948194b5849154658286525498219881b561b48594b1949154918598b464b854b886b5b485) = box30129_11_gram93_run0 :=
  box30129_11_gram93_run0_eq

def box30129_11_gram93 : Tree 12 := .close 25 0x615265b861b886b581b58594b1948194b5849154658286525498219881b561b48594b1949154918598b464b854b886b5b485
private theorem box30129_11_gram93_checked : box30129_11_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram92_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram93_run (by decide +kernel)

private theorem box30129_11_gram94_run : box30129_11_gram92_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram92_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram92_right

private def box30129_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram92_right 0 0 4 5 (160862829727333) false).map Grid.toRows)
private def box30129_11_gram94_left : Option (Grid 12) := box30129_11_gram94_leftRows.map Grid.ofRows
private theorem box30129_11_gram94_left_eq : splitChild? row30129Orientation.signs box30129_11_gram92_right 0 0 4 5 (160862829727333) false = box30129_11_gram94_left := by decide +kernel

private def box30129_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram92_right 0 0 4 5 (160862829727333) true).map Grid.toRows)
private def box30129_11_gram94_right : Option (Grid 12) := box30129_11_gram94_rightRows.map Grid.ofRows
private theorem box30129_11_gram94_right_eq : splitChild? row30129Orientation.signs box30129_11_gram92_right 0 0 4 5 (160862829727333) true = box30129_11_gram94_right := by decide +kernel

private theorem box30129_11_gram95_run : box30129_11_gram94_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram94_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram94_left

private def box30129_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram94_left 0 0 2 8 (-172913095737228) false).map Grid.toRows)
private def box30129_11_gram95_left : Option (Grid 12) := box30129_11_gram95_leftRows.map Grid.ofRows
private theorem box30129_11_gram95_left_eq : splitChild? row30129Orientation.signs box30129_11_gram94_left 0 0 2 8 (-172913095737228) false = box30129_11_gram95_left := by decide +kernel

private def box30129_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram94_left 0 0 2 8 (-172913095737228) true).map Grid.toRows)
private def box30129_11_gram95_right : Option (Grid 12) := box30129_11_gram95_rightRows.map Grid.ofRows
private theorem box30129_11_gram95_right_eq : splitChild? row30129Orientation.signs box30129_11_gram94_left 0 0 2 8 (-172913095737228) true = box30129_11_gram95_right := by decide +kernel

private def box30129_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram95_left.bind (run row30129Orientation.signs 4 0x8652658286528562))).map Grid.toRows)
private def box30129_11_gram96_run0 : Option (Grid 12) := box30129_11_gram96_run0Rows.map Grid.ofRows
private theorem box30129_11_gram96_run0_eq : (box30129_11_gram95_left.bind (run row30129Orientation.signs 4 0x8652658286528562)) = box30129_11_gram96_run0 := by decide +kernel

private theorem box30129_11_gram96_run : box30129_11_gram95_left.bind (run row30129Orientation.signs 4 0x8652658286528562) = box30129_11_gram96_run0 :=
  box30129_11_gram96_run0_eq

private def box30129_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram96_run0 0 0 4 5 (138989706259904) false).map Grid.toRows)
private def box30129_11_gram96_left : Option (Grid 12) := box30129_11_gram96_leftRows.map Grid.ofRows
private theorem box30129_11_gram96_left_eq : splitChild? row30129Orientation.signs box30129_11_gram96_run0 0 0 4 5 (138989706259904) false = box30129_11_gram96_left := by decide +kernel

private def box30129_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram96_run0 0 0 4 5 (138989706259904) true).map Grid.toRows)
private def box30129_11_gram96_right : Option (Grid 12) := box30129_11_gram96_rightRows.map Grid.ofRows
private theorem box30129_11_gram96_right_eq : splitChild? row30129Orientation.signs box30129_11_gram96_run0 0 0 4 5 (138989706259904) true = box30129_11_gram96_right := by decide +kernel

private theorem box30129_11_gram97_run : box30129_11_gram96_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram96_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram96_left

private def box30129_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram96_left 0 0 5 8 (-65927161683757) false).map Grid.toRows)
private def box30129_11_gram97_left : Option (Grid 12) := box30129_11_gram97_leftRows.map Grid.ofRows
private theorem box30129_11_gram97_left_eq : splitChild? row30129Orientation.signs box30129_11_gram96_left 0 0 5 8 (-65927161683757) false = box30129_11_gram97_left := by decide +kernel

private def box30129_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram96_left 0 0 5 8 (-65927161683757) true).map Grid.toRows)
private def box30129_11_gram97_right : Option (Grid 12) := box30129_11_gram97_rightRows.map Grid.ofRows
private theorem box30129_11_gram97_right_eq : splitChild? row30129Orientation.signs box30129_11_gram96_left 0 0 5 8 (-65927161683757) true = box30129_11_gram97_right := by decide +kernel

private def box30129_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram97_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582))).map Grid.toRows)
private def box30129_11_gram98_run0 : Option (Grid 12) := box30129_11_gram98_run0Rows.map Grid.ofRows
private theorem box30129_11_gram98_run0_eq : (box30129_11_gram97_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582)) = box30129_11_gram98_run0 := by decide +kernel

private theorem box30129_11_gram98_run : box30129_11_gram97_left.bind (run row30129Orientation.signs 6 0x856265b886b5658286526582) = box30129_11_gram98_run0 :=
  box30129_11_gram98_run0_eq

def box30129_11_gram98 : Tree 12 := .close 6 0x856265b886b5658286526582
private theorem box30129_11_gram98_checked : box30129_11_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram97_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram98_run (by decide +kernel)

private def box30129_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_11_gram99_run0 : Option (Grid 12) := box30129_11_gram99_run0Rows.map Grid.ofRows
private theorem box30129_11_gram99_run0_eq : (box30129_11_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_11_gram99_run0 := by decide +kernel

private theorem box30129_11_gram99_run : box30129_11_gram97_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_11_gram99_run0 :=
  box30129_11_gram99_run0_eq

def box30129_11_gram99 : Tree 12 := .close 2 0x856265b8
private theorem box30129_11_gram99_checked : box30129_11_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram99_run (by decide +kernel)

def box30129_11_gram97 : Tree 12 := .split 0 0x0 5 8 (-65927161683757) box30129_11_gram98 box30129_11_gram99
private theorem box30129_11_gram97_checked : box30129_11_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram97_run box30129_11_gram97_left_eq box30129_11_gram97_right_eq box30129_11_gram98_checked box30129_11_gram99_checked

private theorem box30129_11_gram100_run : box30129_11_gram96_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram96_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram96_right

private def box30129_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram96_right 0 0 5 8 (-65927161683757) false).map Grid.toRows)
private def box30129_11_gram100_left : Option (Grid 12) := box30129_11_gram100_leftRows.map Grid.ofRows
private theorem box30129_11_gram100_left_eq : splitChild? row30129Orientation.signs box30129_11_gram96_right 0 0 5 8 (-65927161683757) false = box30129_11_gram100_left := by decide +kernel

private def box30129_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram96_right 0 0 5 8 (-65927161683757) true).map Grid.toRows)
private def box30129_11_gram100_right : Option (Grid 12) := box30129_11_gram100_rightRows.map Grid.ofRows
private theorem box30129_11_gram100_right_eq : splitChild? row30129Orientation.signs box30129_11_gram96_right 0 0 5 8 (-65927161683757) true = box30129_11_gram100_right := by decide +kernel

private def box30129_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram100_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_11_gram101_run0 : Option (Grid 12) := box30129_11_gram101_run0Rows.map Grid.ofRows
private theorem box30129_11_gram101_run0_eq : (box30129_11_gram100_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_11_gram101_run0 := by decide +kernel

private theorem box30129_11_gram101_run : box30129_11_gram100_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_11_gram101_run0 :=
  box30129_11_gram101_run0_eq

def box30129_11_gram101 : Tree 12 := .close 1 0x8054
private theorem box30129_11_gram101_checked : box30129_11_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram101_run (by decide +kernel)

private def box30129_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8))).map Grid.toRows)
private def box30129_11_gram102_run0 : Option (Grid 12) := box30129_11_gram102_run0Rows.map Grid.ofRows
private theorem box30129_11_gram102_run0_eq : (box30129_11_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8)) = box30129_11_gram102_run0 := by decide +kernel

private theorem box30129_11_gram102_run : box30129_11_gram100_right.bind (run row30129Orientation.signs 2 0x856265b8) = box30129_11_gram102_run0 :=
  box30129_11_gram102_run0_eq

def box30129_11_gram102 : Tree 12 := .close 2 0x856265b8
private theorem box30129_11_gram102_checked : box30129_11_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram102_run (by decide +kernel)

def box30129_11_gram100 : Tree 12 := .split 0 0x0 5 8 (-65927161683757) box30129_11_gram101 box30129_11_gram102
private theorem box30129_11_gram100_checked : box30129_11_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram100_run box30129_11_gram100_left_eq box30129_11_gram100_right_eq box30129_11_gram101_checked box30129_11_gram102_checked

def box30129_11_gram96 : Tree 12 := .split 4 0x8652658286528562 4 5 (138989706259904) box30129_11_gram97 box30129_11_gram100
private theorem box30129_11_gram96_checked : box30129_11_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram96_run box30129_11_gram96_left_eq box30129_11_gram96_right_eq box30129_11_gram97_checked box30129_11_gram100_checked

private def box30129_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram95_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_11_gram103_run0 : Option (Grid 12) := box30129_11_gram103_run0Rows.map Grid.ofRows
private theorem box30129_11_gram103_run0_eq : (box30129_11_gram95_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_11_gram103_run0 := by decide +kernel

private theorem box30129_11_gram103_run : box30129_11_gram95_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_11_gram103_run0 :=
  box30129_11_gram103_run0_eq

private def box30129_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram103_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram103_left : Option (Grid 12) := box30129_11_gram103_leftRows.map Grid.ofRows
private theorem box30129_11_gram103_left_eq : splitChild? row30129Orientation.signs box30129_11_gram103_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram103_left := by decide +kernel

private def box30129_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram103_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram103_right : Option (Grid 12) := box30129_11_gram103_rightRows.map Grid.ofRows
private theorem box30129_11_gram103_right_eq : splitChild? row30129Orientation.signs box30129_11_gram103_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram103_right := by decide +kernel

private def box30129_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram103_left.bind (run row30129Orientation.signs 23 0x42b886b5b2656582865286b56582865286b56582865286b5658286b56582865286b5658286b5b485b285a2856582))).map Grid.toRows)
private def box30129_11_gram104_run0 : Option (Grid 12) := box30129_11_gram104_run0Rows.map Grid.ofRows
private theorem box30129_11_gram104_run0_eq : (box30129_11_gram103_left.bind (run row30129Orientation.signs 23 0x42b886b5b2656582865286b56582865286b56582865286b5658286b56582865286b5658286b5b485b285a2856582)) = box30129_11_gram104_run0 := by decide +kernel

private theorem box30129_11_gram104_run : box30129_11_gram103_left.bind (run row30129Orientation.signs 23 0x42b886b5b2656582865286b56582865286b56582865286b5658286b56582865286b5658286b5b485b285a2856582) = box30129_11_gram104_run0 :=
  box30129_11_gram104_run0_eq

private def box30129_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram104_run0 0 0 4 5 (138989706259904) false).map Grid.toRows)
private def box30129_11_gram104_left : Option (Grid 12) := box30129_11_gram104_leftRows.map Grid.ofRows
private theorem box30129_11_gram104_left_eq : splitChild? row30129Orientation.signs box30129_11_gram104_run0 0 0 4 5 (138989706259904) false = box30129_11_gram104_left := by decide +kernel

private def box30129_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram104_run0 0 0 4 5 (138989706259904) true).map Grid.toRows)
private def box30129_11_gram104_right : Option (Grid 12) := box30129_11_gram104_rightRows.map Grid.ofRows
private theorem box30129_11_gram104_right_eq : splitChild? row30129Orientation.signs box30129_11_gram104_run0 0 0 4 5 (138989706259904) true = box30129_11_gram104_right := by decide +kernel

private def box30129_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram104_left.bind (run row30129Orientation.signs 32 0x654164206120604240516450406560544062605250425041406264b886b56485605465828652405164b842b886b5b265658286525042425186b52194915465828652))).map Grid.toRows)
private def box30129_11_gram105_run0 : Option (Grid 12) := box30129_11_gram105_run0Rows.map Grid.ofRows
private theorem box30129_11_gram105_run0_eq : (box30129_11_gram104_left.bind (run row30129Orientation.signs 32 0x654164206120604240516450406560544062605250425041406264b886b56485605465828652405164b842b886b5b265658286525042425186b52194915465828652)) = box30129_11_gram105_run0 := by decide +kernel

private def box30129_11_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram105_run0.bind (run row30129Orientation.signs 1 0x6541))).map Grid.toRows)
private def box30129_11_gram105_run32 : Option (Grid 12) := box30129_11_gram105_run32Rows.map Grid.ofRows
private theorem box30129_11_gram105_run32_eq : (box30129_11_gram105_run0.bind (run row30129Orientation.signs 1 0x6541)) = box30129_11_gram105_run32 := by decide +kernel

private theorem box30129_11_gram105_run : box30129_11_gram104_left.bind (run row30129Orientation.signs 33 0x654164206120604240516450406560544062605250425041406264b886b56485605465828652405164b842b886b5b265658286525042425186b52194915465828652) = box30129_11_gram105_run32 :=
  run_from_eq row30129Orientation.signs 32 1 0x654164206120604240516450406560544062605250425041406264b886b56485605465828652405164b842b886b5b265658286525042425186b52194915465828652 box30129_11_gram105_run0_eq (box30129_11_gram105_run32_eq)

def box30129_11_gram105 : Tree 12 := .close 33 0x654164206120604240516450406560544062605250425041406264b886b56485605465828652405164b842b886b5b265658286525042425186b52194915465828652
private theorem box30129_11_gram105_checked : box30129_11_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram105_run (by decide +kernel)

private def box30129_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram104_right.bind (run row30129Orientation.signs 32 0x60737642604264514051704161206085406280525042425140515041215064856085406260525042504171a44062425164b872a57195b485a485608575a4219491548062805260525041))).map Grid.toRows)
private def box30129_11_gram106_run0 : Option (Grid 12) := box30129_11_gram106_run0Rows.map Grid.ofRows
private theorem box30129_11_gram106_run0_eq : (box30129_11_gram104_right.bind (run row30129Orientation.signs 32 0x60737642604264514051704161206085406280525042425140515041215064856085406260525042504171a44062425164b872a57195b485a485608575a4219491548062805260525041)) = box30129_11_gram106_run0 := by decide +kernel

private def box30129_11_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram106_run0.bind (run row30129Orientation.signs 5 0x60737642604264514051))).map Grid.toRows)
private def box30129_11_gram106_run32 : Option (Grid 12) := box30129_11_gram106_run32Rows.map Grid.ofRows
private theorem box30129_11_gram106_run32_eq : (box30129_11_gram106_run0.bind (run row30129Orientation.signs 5 0x60737642604264514051)) = box30129_11_gram106_run32 := by decide +kernel

private theorem box30129_11_gram106_run : box30129_11_gram104_right.bind (run row30129Orientation.signs 37 0x60737642604264514051704161206085406280525042425140515041215064856085406260525042504171a44062425164b872a57195b485a485608575a4219491548062805260525041) = box30129_11_gram106_run32 :=
  run_from_eq row30129Orientation.signs 32 5 0x60737642604264514051704161206085406280525042425140515041215064856085406260525042504171a44062425164b872a57195b485a485608575a4219491548062805260525041 box30129_11_gram106_run0_eq (box30129_11_gram106_run32_eq)

def box30129_11_gram106 : Tree 12 := .close 37 0x60737642604264514051704161206085406280525042425140515041215064856085406260525042504171a44062425164b872a57195b485a485608575a4219491548062805260525041
private theorem box30129_11_gram106_checked : box30129_11_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram106_run (by decide +kernel)

def box30129_11_gram104 : Tree 12 := .split 23 0x42b886b5b2656582865286b56582865286b56582865286b5658286b56582865286b5658286b5b485b285a2856582 4 5 (138989706259904) box30129_11_gram105 box30129_11_gram106
private theorem box30129_11_gram104_checked : box30129_11_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram103_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram104_run box30129_11_gram104_left_eq box30129_11_gram104_right_eq box30129_11_gram105_checked box30129_11_gram106_checked

private def box30129_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram103_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_11_gram107_run0 : Option (Grid 12) := box30129_11_gram107_run0Rows.map Grid.ofRows
private theorem box30129_11_gram107_run0_eq : (box30129_11_gram103_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_11_gram107_run0 := by decide +kernel

private theorem box30129_11_gram107_run : box30129_11_gram103_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_11_gram107_run0 :=
  box30129_11_gram107_run0_eq

def box30129_11_gram107 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_11_gram107_checked : box30129_11_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram107_run (by decide +kernel)

def box30129_11_gram103 : Tree 12 := .split 4 0x6582865265828652 5 8 (-55445285149240) box30129_11_gram104 box30129_11_gram107
private theorem box30129_11_gram103_checked : box30129_11_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram95_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram103_run box30129_11_gram103_left_eq box30129_11_gram103_right_eq box30129_11_gram104_checked box30129_11_gram107_checked

def box30129_11_gram95 : Tree 12 := .split 0 0x0 2 8 (-172913095737228) box30129_11_gram96 box30129_11_gram103
private theorem box30129_11_gram95_checked : box30129_11_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram95_run box30129_11_gram95_left_eq box30129_11_gram95_right_eq box30129_11_gram96_checked box30129_11_gram103_checked

private theorem box30129_11_gram108_run : box30129_11_gram94_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram94_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram94_right

private def box30129_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram94_right 0 0 2 8 (-172913095737228) false).map Grid.toRows)
private def box30129_11_gram108_left : Option (Grid 12) := box30129_11_gram108_leftRows.map Grid.ofRows
private theorem box30129_11_gram108_left_eq : splitChild? row30129Orientation.signs box30129_11_gram94_right 0 0 2 8 (-172913095737228) false = box30129_11_gram108_left := by decide +kernel

private def box30129_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram94_right 0 0 2 8 (-172913095737228) true).map Grid.toRows)
private def box30129_11_gram108_right : Option (Grid 12) := box30129_11_gram108_rightRows.map Grid.ofRows
private theorem box30129_11_gram108_right_eq : splitChild? row30129Orientation.signs box30129_11_gram94_right 0 0 2 8 (-172913095737228) true = box30129_11_gram108_right := by decide +kernel

private def box30129_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram108_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_11_gram109_run0 : Option (Grid 12) := box30129_11_gram109_run0Rows.map Grid.ofRows
private theorem box30129_11_gram109_run0_eq : (box30129_11_gram108_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_11_gram109_run0 := by decide +kernel

private theorem box30129_11_gram109_run : box30129_11_gram108_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_11_gram109_run0 :=
  box30129_11_gram109_run0_eq

def box30129_11_gram109 : Tree 12 := .close 2 0x80548562
private theorem box30129_11_gram109_checked : box30129_11_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram109_run (by decide +kernel)

private def box30129_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram108_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_11_gram110_run0 : Option (Grid 12) := box30129_11_gram110_run0Rows.map Grid.ofRows
private theorem box30129_11_gram110_run0_eq : (box30129_11_gram108_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_11_gram110_run0 := by decide +kernel

private theorem box30129_11_gram110_run : box30129_11_gram108_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_11_gram110_run0 :=
  box30129_11_gram110_run0_eq

private def box30129_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram110_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram110_left : Option (Grid 12) := box30129_11_gram110_leftRows.map Grid.ofRows
private theorem box30129_11_gram110_left_eq : splitChild? row30129Orientation.signs box30129_11_gram110_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram110_left := by decide +kernel

private def box30129_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram110_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram110_right : Option (Grid 12) := box30129_11_gram110_rightRows.map Grid.ofRows
private theorem box30129_11_gram110_right_eq : splitChild? row30129Orientation.signs box30129_11_gram110_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram110_right := by decide +kernel

private def box30129_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram110_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_11_gram111_run0 : Option (Grid 12) := box30129_11_gram111_run0Rows.map Grid.ofRows
private theorem box30129_11_gram111_run0_eq : (box30129_11_gram110_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_11_gram111_run0 := by decide +kernel

private theorem box30129_11_gram111_run : box30129_11_gram110_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_11_gram111_run0 :=
  box30129_11_gram111_run0_eq

def box30129_11_gram111 : Tree 12 := .close 1 0x8054
private theorem box30129_11_gram111_checked : box30129_11_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram111_run (by decide +kernel)

private def box30129_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram110_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_11_gram112_run0 : Option (Grid 12) := box30129_11_gram112_run0Rows.map Grid.ofRows
private theorem box30129_11_gram112_run0_eq : (box30129_11_gram110_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_11_gram112_run0 := by decide +kernel

private theorem box30129_11_gram112_run : box30129_11_gram110_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_11_gram112_run0 :=
  box30129_11_gram112_run0_eq

def box30129_11_gram112 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_11_gram112_checked : box30129_11_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram112_run (by decide +kernel)

def box30129_11_gram110 : Tree 12 := .split 4 0x6582865265828652 5 8 (-55445285149240) box30129_11_gram111 box30129_11_gram112
private theorem box30129_11_gram110_checked : box30129_11_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram108_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram110_run box30129_11_gram110_left_eq box30129_11_gram110_right_eq box30129_11_gram111_checked box30129_11_gram112_checked

def box30129_11_gram108 : Tree 12 := .split 0 0x0 2 8 (-172913095737228) box30129_11_gram109 box30129_11_gram110
private theorem box30129_11_gram108_checked : box30129_11_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram108_run box30129_11_gram108_left_eq box30129_11_gram108_right_eq box30129_11_gram109_checked box30129_11_gram110_checked

def box30129_11_gram94 : Tree 12 := .split 0 0x0 4 5 (160862829727333) box30129_11_gram95 box30129_11_gram108
private theorem box30129_11_gram94_checked : box30129_11_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram94_run box30129_11_gram94_left_eq box30129_11_gram94_right_eq box30129_11_gram95_checked box30129_11_gram108_checked

def box30129_11_gram92 : Tree 12 := .split 0 0x0 5 8 (-85394599893381) box30129_11_gram93 box30129_11_gram94
private theorem box30129_11_gram92_checked : box30129_11_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram92_run box30129_11_gram92_left_eq box30129_11_gram92_right_eq box30129_11_gram93_checked box30129_11_gram94_checked

private theorem box30129_11_gram113_run : box30129_11_gram91_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram91_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram91_right

private def box30129_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram91_right 0 0 5 8 (-85394599893381) false).map Grid.toRows)
private def box30129_11_gram113_left : Option (Grid 12) := box30129_11_gram113_leftRows.map Grid.ofRows
private theorem box30129_11_gram113_left_eq : splitChild? row30129Orientation.signs box30129_11_gram91_right 0 0 5 8 (-85394599893381) false = box30129_11_gram113_left := by decide +kernel

private def box30129_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram91_right 0 0 5 8 (-85394599893381) true).map Grid.toRows)
private def box30129_11_gram113_right : Option (Grid 12) := box30129_11_gram113_rightRows.map Grid.ofRows
private theorem box30129_11_gram113_right_eq : splitChild? row30129Orientation.signs box30129_11_gram91_right 0 0 5 8 (-85394599893381) true = box30129_11_gram113_right := by decide +kernel

private def box30129_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram113_left.bind (run row30129Orientation.signs 32 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194b5849284a2548254915465b26152a052a9425042b2a142515498219881b5b2a572a5a295ba85a985a485a285428598b485b4b194b584915464b854b886b5b485))).map Grid.toRows)
private def box30129_11_gram114_run0 : Option (Grid 12) := box30129_11_gram114_run0Rows.map Grid.ofRows
private theorem box30129_11_gram114_run0_eq : (box30129_11_gram113_left.bind (run row30129Orientation.signs 32 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194b5849284a2548254915465b26152a052a9425042b2a142515498219881b5b2a572a5a295ba85a985a485a285428598b485b4b194b584915464b854b886b5b485)) = box30129_11_gram114_run0 := by decide +kernel

private def box30129_11_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram114_run0.bind (run row30129Orientation.signs 32 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194))).map Grid.toRows)
private def box30129_11_gram114_run32 : Option (Grid 12) := box30129_11_gram114_run32Rows.map Grid.ofRows
private theorem box30129_11_gram114_run32_eq : (box30129_11_gram114_run0.bind (run row30129Orientation.signs 32 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194)) = box30129_11_gram114_run32 := by decide +kernel

private def box30129_11_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram114_run32.bind (run row30129Orientation.signs 6 0x50a4a074a064506460546073))).map Grid.toRows)
private def box30129_11_gram114_run64 : Option (Grid 12) := box30129_11_gram114_run64Rows.map Grid.ofRows
private theorem box30129_11_gram114_run64_eq : (box30129_11_gram114_run32.bind (run row30129Orientation.signs 6 0x50a4a074a064506460546073)) = box30129_11_gram114_run64 := by decide +kernel

private theorem box30129_11_gram114_run : box30129_11_gram113_left.bind (run row30129Orientation.signs 70 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194b5849284a2548254915465b26152a052a9425042b2a142515498219881b5b2a572a5a295ba85a985a485a285428598b485b4b194b584915464b854b886b5b485) = box30129_11_gram114_run64 :=
  run_from_eq row30129Orientation.signs 32 38 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194b5849284a2548254915465b26152a052a9425042b2a142515498219881b5b2a572a5a295ba85a985a485a285428598b485b4b194b584915464b854b886b5b485 box30129_11_gram114_run0_eq (run_from_eq row30129Orientation.signs 32 6 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194 box30129_11_gram114_run32_eq (box30129_11_gram114_run64_eq))

def box30129_11_gram114 : Tree 12 := .close 70 0x50a4a074a064506460546073706365826052a64276426542a04270425042645142514051502164ba61ba72a954b872984298a6b586b592a5ba85a985a485a285218561b472a48594b1948194b5849284a2548254915465b26152a052a9425042b2a142515498219881b5b2a572a5a295ba85a985a485a285428598b485b4b194b584915464b854b886b5b485
private theorem box30129_11_gram114_checked : box30129_11_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram114_run (by decide +kernel)

private theorem box30129_11_gram115_run : box30129_11_gram113_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram113_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram113_right

private def box30129_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram113_right 0 0 4 5 (160862829727333) false).map Grid.toRows)
private def box30129_11_gram115_left : Option (Grid 12) := box30129_11_gram115_leftRows.map Grid.ofRows
private theorem box30129_11_gram115_left_eq : splitChild? row30129Orientation.signs box30129_11_gram113_right 0 0 4 5 (160862829727333) false = box30129_11_gram115_left := by decide +kernel

private def box30129_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram113_right 0 0 4 5 (160862829727333) true).map Grid.toRows)
private def box30129_11_gram115_right : Option (Grid 12) := box30129_11_gram115_rightRows.map Grid.ofRows
private theorem box30129_11_gram115_right_eq : splitChild? row30129Orientation.signs box30129_11_gram113_right 0 0 4 5 (160862829727333) true = box30129_11_gram115_right := by decide +kernel

private def box30129_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram115_left.bind (run row30129Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box30129_11_gram116_run0 : Option (Grid 12) := box30129_11_gram116_run0Rows.map Grid.ofRows
private theorem box30129_11_gram116_run0_eq : (box30129_11_gram115_left.bind (run row30129Orientation.signs 2 0x91544251)) = box30129_11_gram116_run0 := by decide +kernel

private theorem box30129_11_gram116_run : box30129_11_gram115_left.bind (run row30129Orientation.signs 2 0x91544251) = box30129_11_gram116_run0 :=
  box30129_11_gram116_run0_eq

private def box30129_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram116_run0 0 0 2 8 (-102297059168270) false).map Grid.toRows)
private def box30129_11_gram116_left : Option (Grid 12) := box30129_11_gram116_leftRows.map Grid.ofRows
private theorem box30129_11_gram116_left_eq : splitChild? row30129Orientation.signs box30129_11_gram116_run0 0 0 2 8 (-102297059168270) false = box30129_11_gram116_left := by decide +kernel

private def box30129_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram116_run0 0 0 2 8 (-102297059168270) true).map Grid.toRows)
private def box30129_11_gram116_right : Option (Grid 12) := box30129_11_gram116_rightRows.map Grid.ofRows
private theorem box30129_11_gram116_right_eq : splitChild? row30129Orientation.signs box30129_11_gram116_run0 0 0 2 8 (-102297059168270) true = box30129_11_gram116_right := by decide +kernel

private def box30129_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram116_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_11_gram117_run0 : Option (Grid 12) := box30129_11_gram117_run0Rows.map Grid.ofRows
private theorem box30129_11_gram117_run0_eq : (box30129_11_gram116_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_11_gram117_run0 := by decide +kernel

private theorem box30129_11_gram117_run : box30129_11_gram116_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_11_gram117_run0 :=
  box30129_11_gram117_run0_eq

private def box30129_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram117_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram117_left : Option (Grid 12) := box30129_11_gram117_leftRows.map Grid.ofRows
private theorem box30129_11_gram117_left_eq : splitChild? row30129Orientation.signs box30129_11_gram117_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram117_left := by decide +kernel

private def box30129_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram117_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram117_right : Option (Grid 12) := box30129_11_gram117_rightRows.map Grid.ofRows
private theorem box30129_11_gram117_right_eq : splitChild? row30129Orientation.signs box30129_11_gram117_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram117_right := by decide +kernel

private def box30129_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram117_left.bind (run row30129Orientation.signs 23 0x64b886b52194658242b886b5b265658286b56582425186b5658286b52194658242b886b5b485b285a285b2656582))).map Grid.toRows)
private def box30129_11_gram118_run0 : Option (Grid 12) := box30129_11_gram118_run0Rows.map Grid.ofRows
private theorem box30129_11_gram118_run0_eq : (box30129_11_gram117_left.bind (run row30129Orientation.signs 23 0x64b886b52194658242b886b5b265658286b56582425186b5658286b52194658242b886b5b485b285a285b2656582)) = box30129_11_gram118_run0 := by decide +kernel

private theorem box30129_11_gram118_run : box30129_11_gram117_left.bind (run row30129Orientation.signs 23 0x64b886b52194658242b886b5b265658286b56582425186b5658286b52194658242b886b5b485b285a285b2656582) = box30129_11_gram118_run0 :=
  box30129_11_gram118_run0_eq

private def box30129_11_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram118_run0 0 0 4 5 (138989706259904) false).map Grid.toRows)
private def box30129_11_gram118_left : Option (Grid 12) := box30129_11_gram118_leftRows.map Grid.ofRows
private theorem box30129_11_gram118_left_eq : splitChild? row30129Orientation.signs box30129_11_gram118_run0 0 0 4 5 (138989706259904) false = box30129_11_gram118_left := by decide +kernel

private def box30129_11_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram118_run0 0 0 4 5 (138989706259904) true).map Grid.toRows)
private def box30129_11_gram118_right : Option (Grid 12) := box30129_11_gram118_rightRows.map Grid.ofRows
private theorem box30129_11_gram118_right_eq : splitChild? row30129Orientation.signs box30129_11_gram118_run0 0 0 4 5 (138989706259904) true = box30129_11_gram118_right := by decide +kernel

private def box30129_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram118_left.bind (run row30129Orientation.signs 25 0xb054b482b06260524052504250b1b1202154b054b562b0624062b052b28460545042405164b5b294b1949154645250424251))).map Grid.toRows)
private def box30129_11_gram119_run0 : Option (Grid 12) := box30129_11_gram119_run0Rows.map Grid.ofRows
private theorem box30129_11_gram119_run0_eq : (box30129_11_gram118_left.bind (run row30129Orientation.signs 25 0xb054b482b06260524052504250b1b1202154b054b562b0624062b052b28460545042405164b5b294b1949154645250424251)) = box30129_11_gram119_run0 := by decide +kernel

private theorem box30129_11_gram119_run : box30129_11_gram118_left.bind (run row30129Orientation.signs 25 0xb054b482b06260524052504250b1b1202154b054b562b0624062b052b28460545042405164b5b294b1949154645250424251) = box30129_11_gram119_run0 :=
  box30129_11_gram119_run0_eq

def box30129_11_gram119 : Tree 12 := .close 25 0xb054b482b06260524052504250b1b1202154b054b562b0624062b052b28460545042405164b5b294b1949154645250424251
private theorem box30129_11_gram119_checked : box30129_11_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram118_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram119_run (by decide +kernel)

private def box30129_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram118_right.bind (run row30129Orientation.signs 32 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b06240627642704250424251405172a56485b294b084a25421546054658280628052605250424251405142b886b564b5b485a485b26575a4b19491542154658250424251))).map Grid.toRows)
private def box30129_11_gram120_run0 : Option (Grid 12) := box30129_11_gram120_run0Rows.map Grid.ofRows
private theorem box30129_11_gram120_run0_eq : (box30129_11_gram118_right.bind (run row30129Orientation.signs 32 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b06240627642704250424251405172a56485b294b084a25421546054658280628052605250424251405142b886b564b5b485a485b26575a4b19491542154658250424251)) = box30129_11_gram120_run0 := by decide +kernel

private def box30129_11_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram120_run0.bind (run row30129Orientation.signs 20 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b0624062))).map Grid.toRows)
private def box30129_11_gram120_run32 : Option (Grid 12) := box30129_11_gram120_run32Rows.map Grid.ofRows
private theorem box30129_11_gram120_run32_eq : (box30129_11_gram120_run0.bind (run row30129Orientation.signs 20 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b0624062)) = box30129_11_gram120_run32 := by decide +kernel

private theorem box30129_11_gram120_run : box30129_11_gram118_right.bind (run row30129Orientation.signs 52 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b06240627642704250424251405172a56485b294b084a25421546054658280628052605250424251405142b886b564b5b485a485b26575a4b19491542154658250424251) = box30129_11_gram120_run32 :=
  run_from_eq row30129Orientation.signs 32 20 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b06240627642704250424251405172a56485b294b084a25421546054658280628052605250424251405142b886b564b5b485a485b26575a4b19491542154658250424251 box30129_11_gram120_run0_eq (box30129_11_gram120_run32_eq)

def box30129_11_gram120 : Tree 12 := .close 52 0x206460734062405276427042604250b14251405121b072406420b12064b560b5b0547063b06240627642704250424251405172a56485b294b084a25421546054658280628052605250424251405142b886b564b5b485a485b26575a4b19491542154658250424251
private theorem box30129_11_gram120_checked : box30129_11_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram118_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram120_run (by decide +kernel)

def box30129_11_gram118 : Tree 12 := .split 23 0x64b886b52194658242b886b5b265658286b56582425186b5658286b52194658242b886b5b485b285a285b2656582 4 5 (138989706259904) box30129_11_gram119 box30129_11_gram120
private theorem box30129_11_gram118_checked : box30129_11_gram118.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram117_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram118_run box30129_11_gram118_left_eq box30129_11_gram118_right_eq box30129_11_gram119_checked box30129_11_gram120_checked

private def box30129_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram117_right.bind (run row30129Orientation.signs 31 0x64b82194658285628652425142b8b28686b5b485219465828562865242b8b28686b565828562865286b56582865286b56582865286b56582865286b56582))).map Grid.toRows)
private def box30129_11_gram121_run0 : Option (Grid 12) := box30129_11_gram121_run0Rows.map Grid.ofRows
private theorem box30129_11_gram121_run0_eq : (box30129_11_gram117_right.bind (run row30129Orientation.signs 31 0x64b82194658285628652425142b8b28686b5b485219465828562865242b8b28686b565828562865286b56582865286b56582865286b56582865286b56582)) = box30129_11_gram121_run0 := by decide +kernel

private theorem box30129_11_gram121_run : box30129_11_gram117_right.bind (run row30129Orientation.signs 31 0x64b82194658285628652425142b8b28686b5b485219465828562865242b8b28686b565828562865286b56582865286b56582865286b56582865286b56582) = box30129_11_gram121_run0 :=
  box30129_11_gram121_run0_eq

private def box30129_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram121_run0 0 0 4 5 (138989706259904) false).map Grid.toRows)
private def box30129_11_gram121_left : Option (Grid 12) := box30129_11_gram121_leftRows.map Grid.ofRows
private theorem box30129_11_gram121_left_eq : splitChild? row30129Orientation.signs box30129_11_gram121_run0 0 0 4 5 (138989706259904) false = box30129_11_gram121_left := by decide +kernel

private def box30129_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram121_run0 0 0 4 5 (138989706259904) true).map Grid.toRows)
private def box30129_11_gram121_right : Option (Grid 12) := box30129_11_gram121_rightRows.map Grid.ofRows
private theorem box30129_11_gram121_right_eq : splitChild? row30129Orientation.signs box30129_11_gram121_run0 0 0 4 5 (138989706259904) true = box30129_11_gram121_right := by decide +kernel

private def box30129_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram121_left.bind (run row30129Orientation.signs 9 0x645161202154605464525042405150424251))).map Grid.toRows)
private def box30129_11_gram122_run0 : Option (Grid 12) := box30129_11_gram122_run0Rows.map Grid.ofRows
private theorem box30129_11_gram122_run0_eq : (box30129_11_gram121_left.bind (run row30129Orientation.signs 9 0x645161202154605464525042405150424251)) = box30129_11_gram122_run0 := by decide +kernel

private theorem box30129_11_gram122_run : box30129_11_gram121_left.bind (run row30129Orientation.signs 9 0x645161202154605464525042405150424251) = box30129_11_gram122_run0 :=
  box30129_11_gram122_run0_eq

def box30129_11_gram122 : Tree 12 := .close 9 0x645161202154605464525042405150424251
private theorem box30129_11_gram122_checked : box30129_11_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram122_run (by decide +kernel)

private def box30129_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram121_right.bind (run row30129Orientation.signs 17 0x6052604242514051504164b842b8b28686b5b4852154406264526052504242515041))).map Grid.toRows)
private def box30129_11_gram123_run0 : Option (Grid 12) := box30129_11_gram123_run0Rows.map Grid.ofRows
private theorem box30129_11_gram123_run0_eq : (box30129_11_gram121_right.bind (run row30129Orientation.signs 17 0x6052604242514051504164b842b8b28686b5b4852154406264526052504242515041)) = box30129_11_gram123_run0 := by decide +kernel

private theorem box30129_11_gram123_run : box30129_11_gram121_right.bind (run row30129Orientation.signs 17 0x6052604242514051504164b842b8b28686b5b4852154406264526052504242515041) = box30129_11_gram123_run0 :=
  box30129_11_gram123_run0_eq

def box30129_11_gram123 : Tree 12 := .close 17 0x6052604242514051504164b842b8b28686b5b4852154406264526052504242515041
private theorem box30129_11_gram123_checked : box30129_11_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram123_run (by decide +kernel)

def box30129_11_gram121 : Tree 12 := .split 31 0x64b82194658285628652425142b8b28686b5b485219465828562865242b8b28686b565828562865286b56582865286b56582865286b56582865286b56582 4 5 (138989706259904) box30129_11_gram122 box30129_11_gram123
private theorem box30129_11_gram121_checked : box30129_11_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram117_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram121_run box30129_11_gram121_left_eq box30129_11_gram121_right_eq box30129_11_gram122_checked box30129_11_gram123_checked

def box30129_11_gram117 : Tree 12 := .split 1 0x8652 5 8 (-55445285149240) box30129_11_gram118 box30129_11_gram121
private theorem box30129_11_gram117_checked : box30129_11_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram117_run box30129_11_gram117_left_eq box30129_11_gram117_right_eq box30129_11_gram118_checked box30129_11_gram121_checked

private theorem box30129_11_gram124_run : box30129_11_gram116_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram116_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram116_right

private def box30129_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram116_right 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram124_left : Option (Grid 12) := box30129_11_gram124_leftRows.map Grid.ofRows
private theorem box30129_11_gram124_left_eq : splitChild? row30129Orientation.signs box30129_11_gram116_right 0 0 5 8 (-55445285149240) false = box30129_11_gram124_left := by decide +kernel

private def box30129_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram116_right 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram124_right : Option (Grid 12) := box30129_11_gram124_rightRows.map Grid.ofRows
private theorem box30129_11_gram124_right_eq : splitChild? row30129Orientation.signs box30129_11_gram116_right 0 0 5 8 (-55445285149240) true = box30129_11_gram124_right := by decide +kernel

private def box30129_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram124_left.bind (run row30129Orientation.signs 32 0xb842425142b8b49821b5b2656582b562b185b284b184215486b281529842425142b8b26581a4b28421546582b56242b8b265b28486b2658242512194b28486b2425142b82194b28442512194425142b821a5b485b285a2859854))).map Grid.toRows)
private def box30129_11_gram125_run0 : Option (Grid 12) := box30129_11_gram125_run0Rows.map Grid.ofRows
private theorem box30129_11_gram125_run0_eq : (box30129_11_gram124_left.bind (run row30129Orientation.signs 32 0xb842425142b8b49821b5b2656582b562b185b284b184215486b281529842425142b8b26581a4b28421546582b56242b8b265b28486b2658242512194b28486b2425142b82194b28442512194425142b821a5b485b285a2859854)) = box30129_11_gram125_run0 := by decide +kernel

private def box30129_11_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram125_run0.bind (run row30129Orientation.signs 13 0xb842425142b8b49821b5b2656582b562b185b284b184215486b2))).map Grid.toRows)
private def box30129_11_gram125_run32 : Option (Grid 12) := box30129_11_gram125_run32Rows.map Grid.ofRows
private theorem box30129_11_gram125_run32_eq : (box30129_11_gram125_run0.bind (run row30129Orientation.signs 13 0xb842425142b8b49821b5b2656582b562b185b284b184215486b2)) = box30129_11_gram125_run32 := by decide +kernel

private theorem box30129_11_gram125_run : box30129_11_gram124_left.bind (run row30129Orientation.signs 45 0xb842425142b8b49821b5b2656582b562b185b284b184215486b281529842425142b8b26581a4b28421546582b56242b8b265b28486b2658242512194b28486b2425142b82194b28442512194425142b821a5b485b285a2859854) = box30129_11_gram125_run32 :=
  run_from_eq row30129Orientation.signs 32 13 0xb842425142b8b49821b5b2656582b562b185b284b184215486b281529842425142b8b26581a4b28421546582b56242b8b265b28486b2658242512194b28486b2425142b82194b28442512194425142b821a5b485b285a2859854 box30129_11_gram125_run0_eq (box30129_11_gram125_run32_eq)

def box30129_11_gram125 : Tree 12 := .close 45 0xb842425142b8b49821b5b2656582b562b185b284b184215486b281529842425142b8b26581a4b28421546582b56242b8b265b28486b2658242512194b28486b2425142b82194b28442512194425142b821a5b485b285a2859854
private theorem box30129_11_gram125_checked : box30129_11_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram125_run (by decide +kernel)

private def box30129_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram124_right.bind (run row30129Orientation.signs 32 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842984142b8b28465828152b451425142b886b5b1852185b2652194b18465828152425142b886b5b2652194658242b886b5b26581a4658286b5a485b28565828652))).map Grid.toRows)
private def box30129_11_gram126_run0 : Option (Grid 12) := box30129_11_gram126_run0Rows.map Grid.ofRows
private theorem box30129_11_gram126_run0_eq : (box30129_11_gram124_right.bind (run row30129Orientation.signs 32 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842984142b8b28465828152b451425142b886b5b1852185b2652194b18465828152425142b886b5b2652194658242b886b5b26581a4658286b5a485b28565828652)) = box30129_11_gram126_run0 := by decide +kernel

private def box30129_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram126_run0.bind (run row30129Orientation.signs 22 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842))).map Grid.toRows)
private def box30129_11_gram126_run32 : Option (Grid 12) := box30129_11_gram126_run32Rows.map Grid.ofRows
private theorem box30129_11_gram126_run32_eq : (box30129_11_gram126_run0.bind (run row30129Orientation.signs 22 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842)) = box30129_11_gram126_run32 := by decide +kernel

private theorem box30129_11_gram126_run : box30129_11_gram124_right.bind (run row30129Orientation.signs 54 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842984142b8b28465828152b451425142b886b5b1852185b2652194b18465828152425142b886b5b2652194658242b886b5b26581a4658286b5a485b28565828652) = box30129_11_gram126_run32 :=
  run_from_eq row30129Orientation.signs 32 22 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842984142b8b28465828152b451425142b886b5b1852185b2652194b18465828152425142b886b5b2652194658242b886b5b26581a4658286b5a485b28565828652 box30129_11_gram126_run0_eq (box30129_11_gram126_run32_eq)

def box30129_11_gram126 : Tree 12 := .close 54 0xb541542142b821b5b265b165b184618465826482b56264b842b8b498619896b586b5b284b482b56261529842984142b8b28465828152b451425142b886b5b1852185b2652194b18465828152425142b886b5b2652194658242b886b5b26581a4658286b5a485b28565828652
private theorem box30129_11_gram126_checked : box30129_11_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram126_run (by decide +kernel)

def box30129_11_gram124 : Tree 12 := .split 0 0x0 5 8 (-55445285149240) box30129_11_gram125 box30129_11_gram126
private theorem box30129_11_gram124_checked : box30129_11_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram116_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram124_run box30129_11_gram124_left_eq box30129_11_gram124_right_eq box30129_11_gram125_checked box30129_11_gram126_checked

def box30129_11_gram116 : Tree 12 := .split 2 0x91544251 2 8 (-102297059168270) box30129_11_gram117 box30129_11_gram124
private theorem box30129_11_gram116_checked : box30129_11_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram116_run box30129_11_gram116_left_eq box30129_11_gram116_right_eq box30129_11_gram117_checked box30129_11_gram124_checked

private def box30129_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram115_right.bind (run row30129Orientation.signs 11 0x50412195b48575a481a471a498549154a45140515041))).map Grid.toRows)
private def box30129_11_gram127_run0 : Option (Grid 12) := box30129_11_gram127_run0Rows.map Grid.ofRows
private theorem box30129_11_gram127_run0_eq : (box30129_11_gram115_right.bind (run row30129Orientation.signs 11 0x50412195b48575a481a471a498549154a45140515041)) = box30129_11_gram127_run0 := by decide +kernel

private theorem box30129_11_gram127_run : box30129_11_gram115_right.bind (run row30129Orientation.signs 11 0x50412195b48575a481a471a498549154a45140515041) = box30129_11_gram127_run0 :=
  box30129_11_gram127_run0_eq

private def box30129_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram127_run0 0 0 2 8 (-102297059168270) false).map Grid.toRows)
private def box30129_11_gram127_left : Option (Grid 12) := box30129_11_gram127_leftRows.map Grid.ofRows
private theorem box30129_11_gram127_left_eq : splitChild? row30129Orientation.signs box30129_11_gram127_run0 0 0 2 8 (-102297059168270) false = box30129_11_gram127_left := by decide +kernel

private def box30129_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram127_run0 0 0 2 8 (-102297059168270) true).map Grid.toRows)
private def box30129_11_gram127_right : Option (Grid 12) := box30129_11_gram127_rightRows.map Grid.ofRows
private theorem box30129_11_gram127_right_eq : splitChild? row30129Orientation.signs box30129_11_gram127_run0 0 0 2 8 (-102297059168270) true = box30129_11_gram127_right := by decide +kernel

private def box30129_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram127_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_11_gram128_run0 : Option (Grid 12) := box30129_11_gram128_run0Rows.map Grid.ofRows
private theorem box30129_11_gram128_run0_eq : (box30129_11_gram127_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286b5658286b565828652)) = box30129_11_gram128_run0 := by decide +kernel

private theorem box30129_11_gram128_run : box30129_11_gram127_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286b5658286b565828652) = box30129_11_gram128_run0 :=
  box30129_11_gram128_run0_eq

private def box30129_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram128_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram128_left : Option (Grid 12) := box30129_11_gram128_leftRows.map Grid.ofRows
private theorem box30129_11_gram128_left_eq : splitChild? row30129Orientation.signs box30129_11_gram128_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram128_left := by decide +kernel

private def box30129_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram128_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram128_right : Option (Grid 12) := box30129_11_gram128_rightRows.map Grid.ofRows
private theorem box30129_11_gram128_right_eq : splitChild? row30129Orientation.signs box30129_11_gram128_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram128_right := by decide +kernel

private def box30129_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram128_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_11_gram129_run0 : Option (Grid 12) := box30129_11_gram129_run0Rows.map Grid.ofRows
private theorem box30129_11_gram129_run0_eq : (box30129_11_gram128_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_11_gram129_run0 := by decide +kernel

private theorem box30129_11_gram129_run : box30129_11_gram128_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_11_gram129_run0 :=
  box30129_11_gram129_run0_eq

def box30129_11_gram129 : Tree 12 := .close 1 0x8054
private theorem box30129_11_gram129_checked : box30129_11_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram128_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram129_run (by decide +kernel)

private def box30129_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram128_right.bind (run row30129Orientation.signs 32 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285a28560856582508285628062865280524051504186b565825082856280628652405186b56085658250828062865286b5608565828062865286b5658286528052))).map Grid.toRows)
private def box30129_11_gram130_run0 : Option (Grid 12) := box30129_11_gram130_run0Rows.map Grid.ofRows
private theorem box30129_11_gram130_run0_eq : (box30129_11_gram128_right.bind (run row30129Orientation.signs 32 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285a28560856582508285628062865280524051504186b565825082856280628652405186b56085658250828062865286b5608565828062865286b5658286528052)) = box30129_11_gram130_run0 := by decide +kernel

private def box30129_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram130_run0.bind (run row30129Orientation.signs 30 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285))).map Grid.toRows)
private def box30129_11_gram130_run32 : Option (Grid 12) := box30129_11_gram130_run32Rows.map Grid.ofRows
private theorem box30129_11_gram130_run32_eq : (box30129_11_gram130_run0.bind (run row30129Orientation.signs 30 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285)) = box30129_11_gram130_run32 := by decide +kernel

private theorem box30129_11_gram130_run : box30129_11_gram128_right.bind (run row30129Orientation.signs 62 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285a28560856582508285628062865280524051504186b565825082856280628652405186b56085658250828062865286b5608565828062865286b5658286528052) = box30129_11_gram130_run32 :=
  run_from_eq row30129Orientation.signs 32 30 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285a28560856582508285628062865280524051504186b565825082856280628652405186b56085658250828062865286b5608565828062865286b5658286528052 box30129_11_gram130_run0_eq (box30129_11_gram130_run32_eq)

def box30129_11_gram130 : Tree 12 := .close 62 0x206440626042405150416420421064b842b8b28686b560b5b0842174658250828562b06280624062865240515041428064b842b8b28686b572a5b285a28560856582508285628062865280524051504186b565825082856280628652405186b56085658250828062865286b5608565828062865286b5658286528052
private theorem box30129_11_gram130_checked : box30129_11_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram130_run (by decide +kernel)

def box30129_11_gram128 : Tree 12 := .split 9 0x86b5658286b5658286b5658286b565828652 5 8 (-55445285149240) box30129_11_gram129 box30129_11_gram130
private theorem box30129_11_gram128_checked : box30129_11_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram127_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram128_run box30129_11_gram128_left_eq box30129_11_gram128_right_eq box30129_11_gram129_checked box30129_11_gram130_checked

private theorem box30129_11_gram131_run : box30129_11_gram127_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram127_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram127_right

private def box30129_11_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram127_right 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram131_left : Option (Grid 12) := box30129_11_gram131_leftRows.map Grid.ofRows
private theorem box30129_11_gram131_left_eq : splitChild? row30129Orientation.signs box30129_11_gram127_right 0 0 5 8 (-55445285149240) false = box30129_11_gram131_left := by decide +kernel

private def box30129_11_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram127_right 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram131_right : Option (Grid 12) := box30129_11_gram131_rightRows.map Grid.ofRows
private theorem box30129_11_gram131_right_eq : splitChild? row30129Orientation.signs box30129_11_gram127_right 0 0 5 8 (-55445285149240) true = box30129_11_gram131_right := by decide +kernel

private def box30129_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram131_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_11_gram132_run0 : Option (Grid 12) := box30129_11_gram132_run0Rows.map Grid.ofRows
private theorem box30129_11_gram132_run0_eq : (box30129_11_gram131_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_11_gram132_run0 := by decide +kernel

private theorem box30129_11_gram132_run : box30129_11_gram131_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_11_gram132_run0 :=
  box30129_11_gram132_run0_eq

def box30129_11_gram132 : Tree 12 := .close 1 0x8054
private theorem box30129_11_gram132_checked : box30129_11_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram131_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram132_run (by decide +kernel)

private def box30129_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram131_right.bind (run row30129Orientation.signs 16 0x2174425142b8b2652174658242b886b5b265658286b572a5b285a28565828652))).map Grid.toRows)
private def box30129_11_gram133_run0 : Option (Grid 12) := box30129_11_gram133_run0Rows.map Grid.ofRows
private theorem box30129_11_gram133_run0_eq : (box30129_11_gram131_right.bind (run row30129Orientation.signs 16 0x2174425142b8b2652174658242b886b5b265658286b572a5b285a28565828652)) = box30129_11_gram133_run0 := by decide +kernel

private theorem box30129_11_gram133_run : box30129_11_gram131_right.bind (run row30129Orientation.signs 16 0x2174425142b8b2652174658242b886b5b265658286b572a5b285a28565828652) = box30129_11_gram133_run0 :=
  box30129_11_gram133_run0_eq

private def box30129_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram133_run0 0 0 4 5 (182735953194762) false).map Grid.toRows)
private def box30129_11_gram133_left : Option (Grid 12) := box30129_11_gram133_leftRows.map Grid.ofRows
private theorem box30129_11_gram133_left_eq : splitChild? row30129Orientation.signs box30129_11_gram133_run0 0 0 4 5 (182735953194762) false = box30129_11_gram133_left := by decide +kernel

private def box30129_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram133_run0 0 0 4 5 (182735953194762) true).map Grid.toRows)
private def box30129_11_gram133_right : Option (Grid 12) := box30129_11_gram133_rightRows.map Grid.ofRows
private theorem box30129_11_gram133_right_eq : splitChild? row30129Orientation.signs box30129_11_gram133_run0 0 0 4 5 (182735953194762) true = box30129_11_gram133_right := by decide +kernel

private def box30129_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram133_left.bind (run row30129Orientation.signs 28 0xb65161206085b1658052506161b5b1856085b18461546451619886b5658264528152615280529842425164b886b521852194915481524251))).map Grid.toRows)
private def box30129_11_gram134_run0 : Option (Grid 12) := box30129_11_gram134_run0Rows.map Grid.ofRows
private theorem box30129_11_gram134_run0_eq : (box30129_11_gram133_left.bind (run row30129Orientation.signs 28 0xb65161206085b1658052506161b5b1856085b18461546451619886b5658264528152615280529842425164b886b521852194915481524251)) = box30129_11_gram134_run0 := by decide +kernel

private theorem box30129_11_gram134_run : box30129_11_gram133_left.bind (run row30129Orientation.signs 28 0xb65161206085b1658052506161b5b1856085b18461546451619886b5658264528152615280529842425164b886b521852194915481524251) = box30129_11_gram134_run0 :=
  box30129_11_gram134_run0_eq

def box30129_11_gram134 : Tree 12 := .close 28 0xb65161206085b1658052506161b5b1856085b18461546451619886b5658264528152615280529842425164b886b521852194915481524251
private theorem box30129_11_gram134_checked : box30129_11_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram133_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram134_run (by decide +kernel)

private def box30129_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram133_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_11_gram135_run0 : Option (Grid 12) := box30129_11_gram135_run0Rows.map Grid.ofRows
private theorem box30129_11_gram135_run0_eq : (box30129_11_gram133_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_11_gram135_run0 := by decide +kernel

private theorem box30129_11_gram135_run : box30129_11_gram133_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_11_gram135_run0 :=
  box30129_11_gram135_run0_eq

def box30129_11_gram135 : Tree 12 := .close 1 0x8054
private theorem box30129_11_gram135_checked : box30129_11_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram133_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram135_run (by decide +kernel)

def box30129_11_gram133 : Tree 12 := .split 16 0x2174425142b8b2652174658242b886b5b265658286b572a5b285a28565828652 4 5 (182735953194762) box30129_11_gram134 box30129_11_gram135
private theorem box30129_11_gram133_checked : box30129_11_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram131_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram133_run box30129_11_gram133_left_eq box30129_11_gram133_right_eq box30129_11_gram134_checked box30129_11_gram135_checked

def box30129_11_gram131 : Tree 12 := .split 0 0x0 5 8 (-55445285149240) box30129_11_gram132 box30129_11_gram133
private theorem box30129_11_gram131_checked : box30129_11_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram127_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram131_run box30129_11_gram131_left_eq box30129_11_gram131_right_eq box30129_11_gram132_checked box30129_11_gram133_checked

def box30129_11_gram127 : Tree 12 := .split 11 0x50412195b48575a481a471a498549154a45140515041 2 8 (-102297059168270) box30129_11_gram128 box30129_11_gram131
private theorem box30129_11_gram127_checked : box30129_11_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram115_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram127_run box30129_11_gram127_left_eq box30129_11_gram127_right_eq box30129_11_gram128_checked box30129_11_gram131_checked

def box30129_11_gram115 : Tree 12 := .split 0 0x0 4 5 (160862829727333) box30129_11_gram116 box30129_11_gram127
private theorem box30129_11_gram115_checked : box30129_11_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram115_run box30129_11_gram115_left_eq box30129_11_gram115_right_eq box30129_11_gram116_checked box30129_11_gram127_checked

def box30129_11_gram113 : Tree 12 := .split 0 0x0 5 8 (-85394599893381) box30129_11_gram114 box30129_11_gram115
private theorem box30129_11_gram113_checked : box30129_11_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram113_run box30129_11_gram113_left_eq box30129_11_gram113_right_eq box30129_11_gram114_checked box30129_11_gram115_checked

def box30129_11_gram91 : Tree 12 := .split 2 0xb4855041 2 8 (-137605077452749) box30129_11_gram92 box30129_11_gram113
theorem box30129_11_gram91_checked : box30129_11_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram91_run box30129_11_gram91_left_eq box30129_11_gram91_right_eq box30129_11_gram92_checked box30129_11_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
