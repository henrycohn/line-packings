module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_20_gram94_run : box12112_20_gram76_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram76_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram76_right

private def box12112_20_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram76_right 0 0 2 3 (51095343690603) false).map Grid.toRows)
private def box12112_20_gram94_left : Option (Grid 12) := box12112_20_gram94_leftRows.map Grid.ofRows
private theorem box12112_20_gram94_left_eq : splitChild? row12112Orientation.signs box12112_20_gram76_right 0 0 2 3 (51095343690603) false = box12112_20_gram94_left := by decide +kernel

private def box12112_20_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram76_right 0 0 2 3 (51095343690603) true).map Grid.toRows)
private def box12112_20_gram94_right : Option (Grid 12) := box12112_20_gram94_rightRows.map Grid.ofRows
private theorem box12112_20_gram94_right_eq : splitChild? row12112Orientation.signs box12112_20_gram76_right 0 0 2 3 (51095343690603) true = box12112_20_gram94_right := by decide +kernel

private def box12112_20_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram94_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_20_gram95_run0 : Option (Grid 12) := box12112_20_gram95_run0Rows.map Grid.ofRows
private theorem box12112_20_gram95_run0_eq : (box12112_20_gram94_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_20_gram95_run0 := by decide +kernel

private theorem box12112_20_gram95_run : box12112_20_gram94_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_20_gram95_run0 :=
  box12112_20_gram95_run0_eq

private def box12112_20_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram95_run0 0 0 3 6 (-53692747327481) false).map Grid.toRows)
private def box12112_20_gram95_left : Option (Grid 12) := box12112_20_gram95_leftRows.map Grid.ofRows
private theorem box12112_20_gram95_left_eq : splitChild? row12112Orientation.signs box12112_20_gram95_run0 0 0 3 6 (-53692747327481) false = box12112_20_gram95_left := by decide +kernel

private def box12112_20_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram95_run0 0 0 3 6 (-53692747327481) true).map Grid.toRows)
private def box12112_20_gram95_right : Option (Grid 12) := box12112_20_gram95_rightRows.map Grid.ofRows
private theorem box12112_20_gram95_right_eq : splitChild? row12112Orientation.signs box12112_20_gram95_run0 0 0 3 6 (-53692747327481) true = box12112_20_gram95_right := by decide +kernel

private def box12112_20_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram95_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_20_gram96_run0 : Option (Grid 12) := box12112_20_gram96_run0Rows.map Grid.ofRows
private theorem box12112_20_gram96_run0_eq : (box12112_20_gram95_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_20_gram96_run0 := by decide +kernel

private theorem box12112_20_gram96_run : box12112_20_gram95_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_20_gram96_run0 :=
  box12112_20_gram96_run0_eq

private def box12112_20_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram96_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram96_left : Option (Grid 12) := box12112_20_gram96_leftRows.map Grid.ofRows
private theorem box12112_20_gram96_left_eq : splitChild? row12112Orientation.signs box12112_20_gram96_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram96_left := by decide +kernel

private def box12112_20_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram96_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram96_right : Option (Grid 12) := box12112_20_gram96_rightRows.map Grid.ofRows
private theorem box12112_20_gram96_right_eq : splitChild? row12112Orientation.signs box12112_20_gram96_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram96_right := by decide +kernel

private def box12112_20_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram96_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram97_run0 : Option (Grid 12) := box12112_20_gram97_run0Rows.map Grid.ofRows
private theorem box12112_20_gram97_run0_eq : (box12112_20_gram96_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram97_run0 := by decide +kernel

private theorem box12112_20_gram97_run : box12112_20_gram96_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram97_run0 :=
  box12112_20_gram97_run0_eq

private def box12112_20_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram97_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram97_left : Option (Grid 12) := box12112_20_gram97_leftRows.map Grid.ofRows
private theorem box12112_20_gram97_left_eq : splitChild? row12112Orientation.signs box12112_20_gram97_run0 0 0 2 3 (37750531277426) false = box12112_20_gram97_left := by decide +kernel

private def box12112_20_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram97_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram97_right : Option (Grid 12) := box12112_20_gram97_rightRows.map Grid.ofRows
private theorem box12112_20_gram97_right_eq : splitChild? row12112Orientation.signs box12112_20_gram97_run0 0 0 2 3 (37750531277426) true = box12112_20_gram97_right := by decide +kernel

private def box12112_20_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram97_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_20_gram98_run0 : Option (Grid 12) := box12112_20_gram98_run0Rows.map Grid.ofRows
private theorem box12112_20_gram98_run0_eq : (box12112_20_gram97_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_20_gram98_run0 := by decide +kernel

private theorem box12112_20_gram98_run : box12112_20_gram97_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_20_gram98_run0 :=
  box12112_20_gram98_run0_eq

private def box12112_20_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram98_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram98_left : Option (Grid 12) := box12112_20_gram98_leftRows.map Grid.ofRows
private theorem box12112_20_gram98_left_eq : splitChild? row12112Orientation.signs box12112_20_gram98_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram98_left := by decide +kernel

private def box12112_20_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram98_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram98_right : Option (Grid 12) := box12112_20_gram98_rightRows.map Grid.ofRows
private theorem box12112_20_gram98_right_eq : splitChild? row12112Orientation.signs box12112_20_gram98_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram98_right := by decide +kernel

private def box12112_20_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram98_left.bind (run row12112Orientation.signs 10 0x3296926393629271927692867683867372638632))).map Grid.toRows)
private def box12112_20_gram99_run0 : Option (Grid 12) := box12112_20_gram99_run0Rows.map Grid.ofRows
private theorem box12112_20_gram99_run0_eq : (box12112_20_gram98_left.bind (run row12112Orientation.signs 10 0x3296926393629271927692867683867372638632)) = box12112_20_gram99_run0 := by decide +kernel

private theorem box12112_20_gram99_run : box12112_20_gram98_left.bind (run row12112Orientation.signs 10 0x3296926393629271927692867683867372638632) = box12112_20_gram99_run0 :=
  box12112_20_gram99_run0_eq

def box12112_20_gram99 : Tree 12 := .close 10 0x3296926393629271927692867683867372638632
private theorem box12112_20_gram99_checked : box12112_20_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram99_run (by decide +kernel)

private def box12112_20_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram98_right.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_20_gram100_run0 : Option (Grid 12) := box12112_20_gram100_run0Rows.map Grid.ofRows
private theorem box12112_20_gram100_run0_eq : (box12112_20_gram98_right.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_20_gram100_run0 := by decide +kernel

private theorem box12112_20_gram100_run : box12112_20_gram98_right.bind (run row12112Orientation.signs 2 0x86736532) = box12112_20_gram100_run0 :=
  box12112_20_gram100_run0_eq

private def box12112_20_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram100_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram100_left : Option (Grid 12) := box12112_20_gram100_leftRows.map Grid.ofRows
private theorem box12112_20_gram100_left_eq : splitChild? row12112Orientation.signs box12112_20_gram100_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram100_left := by decide +kernel

private def box12112_20_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram100_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram100_right : Option (Grid 12) := box12112_20_gram100_rightRows.map Grid.ofRows
private theorem box12112_20_gram100_right_eq : splitChild? row12112Orientation.signs box12112_20_gram100_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram100_right := by decide +kernel

private def box12112_20_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram100_left.bind (run row12112Orientation.signs 10 0x3296928595635396958293629271928672838632))).map Grid.toRows)
private def box12112_20_gram101_run0 : Option (Grid 12) := box12112_20_gram101_run0Rows.map Grid.ofRows
private theorem box12112_20_gram101_run0_eq : (box12112_20_gram100_left.bind (run row12112Orientation.signs 10 0x3296928595635396958293629271928672838632)) = box12112_20_gram101_run0 := by decide +kernel

private theorem box12112_20_gram101_run : box12112_20_gram100_left.bind (run row12112Orientation.signs 10 0x3296928595635396958293629271928672838632) = box12112_20_gram101_run0 :=
  box12112_20_gram101_run0_eq

def box12112_20_gram101 : Tree 12 := .close 10 0x3296928595635396958293629271928672838632
private theorem box12112_20_gram101_checked : box12112_20_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram101_run (by decide +kernel)

private def box12112_20_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram100_right.bind (run row12112Orientation.signs 17 0x92656593928395639582927192769365958291726532713292867683728353828632))).map Grid.toRows)
private def box12112_20_gram102_run0 : Option (Grid 12) := box12112_20_gram102_run0Rows.map Grid.ofRows
private theorem box12112_20_gram102_run0_eq : (box12112_20_gram100_right.bind (run row12112Orientation.signs 17 0x92656593928395639582927192769365958291726532713292867683728353828632)) = box12112_20_gram102_run0 := by decide +kernel

private theorem box12112_20_gram102_run : box12112_20_gram100_right.bind (run row12112Orientation.signs 17 0x92656593928395639582927192769365958291726532713292867683728353828632) = box12112_20_gram102_run0 :=
  box12112_20_gram102_run0_eq

def box12112_20_gram102 : Tree 12 := .close 17 0x92656593928395639582927192769365958291726532713292867683728353828632
private theorem box12112_20_gram102_checked : box12112_20_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram100_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram102_run (by decide +kernel)

def box12112_20_gram100 : Tree 12 := .split 2 0x86736532 2 8 (-150397822255977) box12112_20_gram101 box12112_20_gram102
private theorem box12112_20_gram100_checked : box12112_20_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram100_run box12112_20_gram100_left_eq box12112_20_gram100_right_eq box12112_20_gram101_checked box12112_20_gram102_checked

def box12112_20_gram98 : Tree 12 := .split 1 0x2130 3 6 (-65572734031517) box12112_20_gram99 box12112_20_gram100
private theorem box12112_20_gram98_checked : box12112_20_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram98_run box12112_20_gram98_left_eq box12112_20_gram98_right_eq box12112_20_gram99_checked box12112_20_gram100_checked

private def box12112_20_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram97_right.bind (run row12112Orientation.signs 20 0x65939563659295829562936292718296729692867683918372639362863265328132713292712130))).map Grid.toRows)
private def box12112_20_gram103_run0 : Option (Grid 12) := box12112_20_gram103_run0Rows.map Grid.ofRows
private theorem box12112_20_gram103_run0_eq : (box12112_20_gram97_right.bind (run row12112Orientation.signs 20 0x65939563659295829562936292718296729692867683918372639362863265328132713292712130)) = box12112_20_gram103_run0 := by decide +kernel

private theorem box12112_20_gram103_run : box12112_20_gram97_right.bind (run row12112Orientation.signs 20 0x65939563659295829562936292718296729692867683918372639362863265328132713292712130) = box12112_20_gram103_run0 :=
  box12112_20_gram103_run0_eq

def box12112_20_gram103 : Tree 12 := .close 20 0x65939563659295829562936292718296729692867683918372639362863265328132713292712130
private theorem box12112_20_gram103_checked : box12112_20_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram97_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram103_run (by decide +kernel)

def box12112_20_gram97 : Tree 12 := .split 1 0x7283 2 3 (37750531277426) box12112_20_gram98 box12112_20_gram103
private theorem box12112_20_gram97_checked : box12112_20_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram97_run box12112_20_gram97_left_eq box12112_20_gram97_right_eq box12112_20_gram98_checked box12112_20_gram103_checked

private theorem box12112_20_gram104_run : box12112_20_gram96_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram96_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram96_right

private def box12112_20_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram96_right 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram104_left : Option (Grid 12) := box12112_20_gram104_leftRows.map Grid.ofRows
private theorem box12112_20_gram104_left_eq : splitChild? row12112Orientation.signs box12112_20_gram96_right 0 0 2 3 (37750531277426) false = box12112_20_gram104_left := by decide +kernel

private def box12112_20_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram96_right 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram104_right : Option (Grid 12) := box12112_20_gram104_rightRows.map Grid.ofRows
private theorem box12112_20_gram104_right_eq : splitChild? row12112Orientation.signs box12112_20_gram96_right 0 0 2 3 (37750531277426) true = box12112_20_gram104_right := by decide +kernel

private def box12112_20_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram104_left.bind (run row12112Orientation.signs 2 0x72835382))).map Grid.toRows)
private def box12112_20_gram105_run0 : Option (Grid 12) := box12112_20_gram105_run0Rows.map Grid.ofRows
private theorem box12112_20_gram105_run0_eq : (box12112_20_gram104_left.bind (run row12112Orientation.signs 2 0x72835382)) = box12112_20_gram105_run0 := by decide +kernel

private theorem box12112_20_gram105_run : box12112_20_gram104_left.bind (run row12112Orientation.signs 2 0x72835382) = box12112_20_gram105_run0 :=
  box12112_20_gram105_run0_eq

private def box12112_20_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram105_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram105_left : Option (Grid 12) := box12112_20_gram105_leftRows.map Grid.ofRows
private theorem box12112_20_gram105_left_eq : splitChild? row12112Orientation.signs box12112_20_gram105_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram105_left := by decide +kernel

private def box12112_20_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram105_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram105_right : Option (Grid 12) := box12112_20_gram105_rightRows.map Grid.ofRows
private theorem box12112_20_gram105_right_eq : splitChild? row12112Orientation.signs box12112_20_gram105_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram105_right := by decide +kernel

private def box12112_20_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram105_left.bind (run row12112Orientation.signs 7 0x8296928595639365958686326532))).map Grid.toRows)
private def box12112_20_gram106_run0 : Option (Grid 12) := box12112_20_gram106_run0Rows.map Grid.ofRows
private theorem box12112_20_gram106_run0_eq : (box12112_20_gram105_left.bind (run row12112Orientation.signs 7 0x8296928595639365958686326532)) = box12112_20_gram106_run0 := by decide +kernel

private theorem box12112_20_gram106_run : box12112_20_gram105_left.bind (run row12112Orientation.signs 7 0x8296928595639365958686326532) = box12112_20_gram106_run0 :=
  box12112_20_gram106_run0_eq

def box12112_20_gram106 : Tree 12 := .close 7 0x8296928595639365958686326532
private theorem box12112_20_gram106_checked : box12112_20_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram106_run (by decide +kernel)

private def box12112_20_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram105_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293659586b276768386326532))).map Grid.toRows)
private def box12112_20_gram107_run0 : Option (Grid 12) := box12112_20_gram107_run0Rows.map Grid.ofRows
private theorem box12112_20_gram107_run0_eq : (box12112_20_gram105_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293659586b276768386326532)) = box12112_20_gram107_run0 := by decide +kernel

private theorem box12112_20_gram107_run : box12112_20_gram105_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293659586b276768386326532) = box12112_20_gram107_run0 :=
  box12112_20_gram107_run0_eq

private def box12112_20_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram107_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram107_left : Option (Grid 12) := box12112_20_gram107_leftRows.map Grid.ofRows
private theorem box12112_20_gram107_left_eq : splitChild? row12112Orientation.signs box12112_20_gram107_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram107_left := by decide +kernel

private def box12112_20_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram107_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram107_right : Option (Grid 12) := box12112_20_gram107_rightRows.map Grid.ofRows
private theorem box12112_20_gram107_right_eq : splitChild? row12112Orientation.signs box12112_20_gram107_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram107_right := by decide +kernel

private def box12112_20_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram107_left.bind (run row12112Orientation.signs 7 0x9286927692857683956353828632))).map Grid.toRows)
private def box12112_20_gram108_run0 : Option (Grid 12) := box12112_20_gram108_run0Rows.map Grid.ofRows
private theorem box12112_20_gram108_run0_eq : (box12112_20_gram107_left.bind (run row12112Orientation.signs 7 0x9286927692857683956353828632)) = box12112_20_gram108_run0 := by decide +kernel

private theorem box12112_20_gram108_run : box12112_20_gram107_left.bind (run row12112Orientation.signs 7 0x9286927692857683956353828632) = box12112_20_gram108_run0 :=
  box12112_20_gram108_run0_eq

def box12112_20_gram108 : Tree 12 := .close 7 0x9286927692857683956353828632
private theorem box12112_20_gram108_checked : box12112_20_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram108_run (by decide +kernel)

private def box12112_20_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram107_right.bind (run row12112Orientation.signs 10 0x82969276928576b37683728395635382b3728632))).map Grid.toRows)
private def box12112_20_gram109_run0 : Option (Grid 12) := box12112_20_gram109_run0Rows.map Grid.ofRows
private theorem box12112_20_gram109_run0_eq : (box12112_20_gram107_right.bind (run row12112Orientation.signs 10 0x82969276928576b37683728395635382b3728632)) = box12112_20_gram109_run0 := by decide +kernel

private theorem box12112_20_gram109_run : box12112_20_gram107_right.bind (run row12112Orientation.signs 10 0x82969276928576b37683728395635382b3728632) = box12112_20_gram109_run0 :=
  box12112_20_gram109_run0_eq

def box12112_20_gram109 : Tree 12 := .close 10 0x82969276928576b37683728395635382b3728632
private theorem box12112_20_gram109_checked : box12112_20_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram109_run (by decide +kernel)

def box12112_20_gram107 : Tree 12 := .split 12 0xb263b372b263b372b263b37293659586b276768386326532 2 8 (-127490167093845) box12112_20_gram108 box12112_20_gram109
private theorem box12112_20_gram107_checked : box12112_20_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram107_run box12112_20_gram107_left_eq box12112_20_gram107_right_eq box12112_20_gram108_checked box12112_20_gram109_checked

def box12112_20_gram105 : Tree 12 := .split 2 0x72835382 3 6 (-65572734031517) box12112_20_gram106 box12112_20_gram107
private theorem box12112_20_gram105_checked : box12112_20_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram105_run box12112_20_gram105_left_eq box12112_20_gram105_right_eq box12112_20_gram106_checked box12112_20_gram107_checked

private def box12112_20_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram104_right.bind (run row12112Orientation.signs 4 0x9271728386322130))).map Grid.toRows)
private def box12112_20_gram110_run0 : Option (Grid 12) := box12112_20_gram110_run0Rows.map Grid.ofRows
private theorem box12112_20_gram110_run0_eq : (box12112_20_gram104_right.bind (run row12112Orientation.signs 4 0x9271728386322130)) = box12112_20_gram110_run0 := by decide +kernel

private theorem box12112_20_gram110_run : box12112_20_gram104_right.bind (run row12112Orientation.signs 4 0x9271728386322130) = box12112_20_gram110_run0 :=
  box12112_20_gram110_run0_eq

private def box12112_20_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram110_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram110_left : Option (Grid 12) := box12112_20_gram110_leftRows.map Grid.ofRows
private theorem box12112_20_gram110_left_eq : splitChild? row12112Orientation.signs box12112_20_gram110_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram110_left := by decide +kernel

private def box12112_20_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram110_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram110_right : Option (Grid 12) := box12112_20_gram110_rightRows.map Grid.ofRows
private theorem box12112_20_gram110_right_eq : splitChild? row12112Orientation.signs box12112_20_gram110_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram110_right := by decide +kernel

private def box12112_20_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram110_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632))).map Grid.toRows)
private def box12112_20_gram111_run0 : Option (Grid 12) := box12112_20_gram111_run0Rows.map Grid.ofRows
private theorem box12112_20_gram111_run0_eq : (box12112_20_gram110_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632)) = box12112_20_gram111_run0 := by decide +kernel

private theorem box12112_20_gram111_run : box12112_20_gram110_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632) = box12112_20_gram111_run0 :=
  box12112_20_gram111_run0_eq

def box12112_20_gram111 : Tree 12 := .close 6 0x928692767683926393628632
private theorem box12112_20_gram111_checked : box12112_20_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram111_run (by decide +kernel)

private def box12112_20_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram110_right.bind (run row12112Orientation.signs 10 0x9286927692857683956286328296926393626532))).map Grid.toRows)
private def box12112_20_gram112_run0 : Option (Grid 12) := box12112_20_gram112_run0Rows.map Grid.ofRows
private theorem box12112_20_gram112_run0_eq : (box12112_20_gram110_right.bind (run row12112Orientation.signs 10 0x9286927692857683956286328296926393626532)) = box12112_20_gram112_run0 := by decide +kernel

private theorem box12112_20_gram112_run : box12112_20_gram110_right.bind (run row12112Orientation.signs 10 0x9286927692857683956286328296926393626532) = box12112_20_gram112_run0 :=
  box12112_20_gram112_run0_eq

def box12112_20_gram112 : Tree 12 := .close 10 0x9286927692857683956286328296926393626532
private theorem box12112_20_gram112_checked : box12112_20_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram112_run (by decide +kernel)

def box12112_20_gram110 : Tree 12 := .split 4 0x9271728386322130 3 6 (-65572734031517) box12112_20_gram111 box12112_20_gram112
private theorem box12112_20_gram110_checked : box12112_20_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram110_run box12112_20_gram110_left_eq box12112_20_gram110_right_eq box12112_20_gram111_checked box12112_20_gram112_checked

def box12112_20_gram104 : Tree 12 := .split 0 0x0 2 3 (37750531277426) box12112_20_gram105 box12112_20_gram110
private theorem box12112_20_gram104_checked : box12112_20_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram104_run box12112_20_gram104_left_eq box12112_20_gram104_right_eq box12112_20_gram105_checked box12112_20_gram110_checked

def box12112_20_gram96 : Tree 12 := .split 2 0x86737263 2 8 (-138943994674911) box12112_20_gram97 box12112_20_gram104
private theorem box12112_20_gram96_checked : box12112_20_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram95_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram96_run box12112_20_gram96_left_eq box12112_20_gram96_right_eq box12112_20_gram97_checked box12112_20_gram104_checked

private def box12112_20_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram95_right.bind (run row12112Orientation.signs 2 0x72636130))).map Grid.toRows)
private def box12112_20_gram113_run0 : Option (Grid 12) := box12112_20_gram113_run0Rows.map Grid.ofRows
private theorem box12112_20_gram113_run0_eq : (box12112_20_gram95_right.bind (run row12112Orientation.signs 2 0x72636130)) = box12112_20_gram113_run0 := by decide +kernel

private theorem box12112_20_gram113_run : box12112_20_gram95_right.bind (run row12112Orientation.signs 2 0x72636130) = box12112_20_gram113_run0 :=
  box12112_20_gram113_run0_eq

private def box12112_20_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram113_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram113_left : Option (Grid 12) := box12112_20_gram113_leftRows.map Grid.ofRows
private theorem box12112_20_gram113_left_eq : splitChild? row12112Orientation.signs box12112_20_gram113_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram113_left := by decide +kernel

private def box12112_20_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram113_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram113_right : Option (Grid 12) := box12112_20_gram113_rightRows.map Grid.ofRows
private theorem box12112_20_gram113_right_eq : splitChild? row12112Orientation.signs box12112_20_gram113_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram113_right := by decide +kernel

private theorem box12112_20_gram114_run : box12112_20_gram113_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram113_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram113_left

private def box12112_20_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram113_left 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram114_left : Option (Grid 12) := box12112_20_gram114_leftRows.map Grid.ofRows
private theorem box12112_20_gram114_left_eq : splitChild? row12112Orientation.signs box12112_20_gram113_left 0 0 2 3 (37750531277426) false = box12112_20_gram114_left := by decide +kernel

private def box12112_20_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram113_left 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram114_right : Option (Grid 12) := box12112_20_gram114_rightRows.map Grid.ofRows
private theorem box12112_20_gram114_right_eq : splitChild? row12112Orientation.signs box12112_20_gram113_left 0 0 2 3 (37750531277426) true = box12112_20_gram114_right := by decide +kernel

private def box12112_20_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram114_left.bind (run row12112Orientation.signs 5 0x76835162865265322130))).map Grid.toRows)
private def box12112_20_gram115_run0 : Option (Grid 12) := box12112_20_gram115_run0Rows.map Grid.ofRows
private theorem box12112_20_gram115_run0_eq : (box12112_20_gram114_left.bind (run row12112Orientation.signs 5 0x76835162865265322130)) = box12112_20_gram115_run0 := by decide +kernel

private theorem box12112_20_gram115_run : box12112_20_gram114_left.bind (run row12112Orientation.signs 5 0x76835162865265322130) = box12112_20_gram115_run0 :=
  box12112_20_gram115_run0_eq

private def box12112_20_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram115_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram115_left : Option (Grid 12) := box12112_20_gram115_leftRows.map Grid.ofRows
private theorem box12112_20_gram115_left_eq : splitChild? row12112Orientation.signs box12112_20_gram115_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram115_left := by decide +kernel

private def box12112_20_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram115_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram115_right : Option (Grid 12) := box12112_20_gram115_rightRows.map Grid.ofRows
private theorem box12112_20_gram115_right_eq : splitChild? row12112Orientation.signs box12112_20_gram115_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram115_right := by decide +kernel

private def box12112_20_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram115_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_20_gram116_run0 : Option (Grid 12) := box12112_20_gram116_run0Rows.map Grid.ofRows
private theorem box12112_20_gram116_run0_eq : (box12112_20_gram115_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_20_gram116_run0 := by decide +kernel

private theorem box12112_20_gram116_run : box12112_20_gram115_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_20_gram116_run0 :=
  box12112_20_gram116_run0_eq

private def box12112_20_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram116_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram116_left : Option (Grid 12) := box12112_20_gram116_leftRows.map Grid.ofRows
private theorem box12112_20_gram116_left_eq : splitChild? row12112Orientation.signs box12112_20_gram116_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram116_left := by decide +kernel

private def box12112_20_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram116_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram116_right : Option (Grid 12) := box12112_20_gram116_rightRows.map Grid.ofRows
private theorem box12112_20_gram116_right_eq : splitChild? row12112Orientation.signs box12112_20_gram116_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram116_right := by decide +kernel

private def box12112_20_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram116_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_20_gram117_run0 : Option (Grid 12) := box12112_20_gram117_run0Rows.map Grid.ofRows
private theorem box12112_20_gram117_run0_eq : (box12112_20_gram116_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_20_gram117_run0 := by decide +kernel

private theorem box12112_20_gram117_run : box12112_20_gram116_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_20_gram117_run0 :=
  box12112_20_gram117_run0_eq

private def box12112_20_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram117_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram117_left : Option (Grid 12) := box12112_20_gram117_leftRows.map Grid.ofRows
private theorem box12112_20_gram117_left_eq : splitChild? row12112Orientation.signs box12112_20_gram117_run0 0 0 2 3 (31078125070838) false = box12112_20_gram117_left := by decide +kernel

private def box12112_20_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram117_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram117_right : Option (Grid 12) := box12112_20_gram117_rightRows.map Grid.ofRows
private theorem box12112_20_gram117_right_eq : splitChild? row12112Orientation.signs box12112_20_gram117_run0 0 0 2 3 (31078125070838) true = box12112_20_gram117_right := by decide +kernel

private def box12112_20_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram117_left.bind (run row12112Orientation.signs 17 0x32969286869393659582927676329271917676837283917286326532713261322130))).map Grid.toRows)
private def box12112_20_gram118_run0 : Option (Grid 12) := box12112_20_gram118_run0Rows.map Grid.ofRows
private theorem box12112_20_gram118_run0_eq : (box12112_20_gram117_left.bind (run row12112Orientation.signs 17 0x32969286869393659582927676329271917676837283917286326532713261322130)) = box12112_20_gram118_run0 := by decide +kernel

private theorem box12112_20_gram118_run : box12112_20_gram117_left.bind (run row12112Orientation.signs 17 0x32969286869393659582927676329271917676837283917286326532713261322130) = box12112_20_gram118_run0 :=
  box12112_20_gram118_run0_eq

def box12112_20_gram118 : Tree 12 := .close 17 0x32969286869393659582927676329271917676837283917286326532713261322130
private theorem box12112_20_gram118_checked : box12112_20_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram117_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram118_run (by decide +kernel)

private def box12112_20_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram117_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_20_gram119_run0 : Option (Grid 12) := box12112_20_gram119_run0Rows.map Grid.ofRows
private theorem box12112_20_gram119_run0_eq : (box12112_20_gram117_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_20_gram119_run0 := by decide +kernel

private theorem box12112_20_gram119_run : box12112_20_gram117_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_20_gram119_run0 :=
  box12112_20_gram119_run0_eq

def box12112_20_gram119 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_20_gram119_checked : box12112_20_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram117_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram119_run (by decide +kernel)

def box12112_20_gram117 : Tree 12 := .split 3 0x928672838632 2 3 (31078125070838) box12112_20_gram118 box12112_20_gram119
private theorem box12112_20_gram117_checked : box12112_20_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram116_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram117_run box12112_20_gram117_left_eq box12112_20_gram117_right_eq box12112_20_gram118_checked box12112_20_gram119_checked

private def box12112_20_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram116_right.bind (run row12112Orientation.signs 10 0x9283927193659582917265327132928672838632))).map Grid.toRows)
private def box12112_20_gram120_run0 : Option (Grid 12) := box12112_20_gram120_run0Rows.map Grid.ofRows
private theorem box12112_20_gram120_run0_eq : (box12112_20_gram116_right.bind (run row12112Orientation.signs 10 0x9283927193659582917265327132928672838632)) = box12112_20_gram120_run0 := by decide +kernel

private theorem box12112_20_gram120_run : box12112_20_gram116_right.bind (run row12112Orientation.signs 10 0x9283927193659582917265327132928672838632) = box12112_20_gram120_run0 :=
  box12112_20_gram120_run0_eq

private def box12112_20_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram120_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram120_left : Option (Grid 12) := box12112_20_gram120_leftRows.map Grid.ofRows
private theorem box12112_20_gram120_left_eq : splitChild? row12112Orientation.signs box12112_20_gram120_run0 0 0 2 3 (31078125070838) false = box12112_20_gram120_left := by decide +kernel

private def box12112_20_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram120_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram120_right : Option (Grid 12) := box12112_20_gram120_rightRows.map Grid.ofRows
private theorem box12112_20_gram120_right_eq : splitChild? row12112Orientation.signs box12112_20_gram120_run0 0 0 2 3 (31078125070838) true = box12112_20_gram120_right := by decide +kernel

private def box12112_20_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram120_left.bind (run row12112Orientation.signs 3 0x829692639362))).map Grid.toRows)
private def box12112_20_gram121_run0 : Option (Grid 12) := box12112_20_gram121_run0Rows.map Grid.ofRows
private theorem box12112_20_gram121_run0_eq : (box12112_20_gram120_left.bind (run row12112Orientation.signs 3 0x829692639362)) = box12112_20_gram121_run0 := by decide +kernel

private theorem box12112_20_gram121_run : box12112_20_gram120_left.bind (run row12112Orientation.signs 3 0x829692639362) = box12112_20_gram121_run0 :=
  box12112_20_gram121_run0_eq

def box12112_20_gram121 : Tree 12 := .close 3 0x829692639362
private theorem box12112_20_gram121_checked : box12112_20_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram121_run (by decide +kernel)

private def box12112_20_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram120_right.bind (run row12112Orientation.signs 3 0x829692638632))).map Grid.toRows)
private def box12112_20_gram122_run0 : Option (Grid 12) := box12112_20_gram122_run0Rows.map Grid.ofRows
private theorem box12112_20_gram122_run0_eq : (box12112_20_gram120_right.bind (run row12112Orientation.signs 3 0x829692638632)) = box12112_20_gram122_run0 := by decide +kernel

private theorem box12112_20_gram122_run : box12112_20_gram120_right.bind (run row12112Orientation.signs 3 0x829692638632) = box12112_20_gram122_run0 :=
  box12112_20_gram122_run0_eq

def box12112_20_gram122 : Tree 12 := .close 3 0x829692638632
private theorem box12112_20_gram122_checked : box12112_20_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram122_run (by decide +kernel)

def box12112_20_gram120 : Tree 12 := .split 10 0x9283927193659582917265327132928672838632 2 3 (31078125070838) box12112_20_gram121 box12112_20_gram122
private theorem box12112_20_gram120_checked : box12112_20_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram116_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram120_run box12112_20_gram120_left_eq box12112_20_gram120_right_eq box12112_20_gram121_checked box12112_20_gram122_checked

def box12112_20_gram116 : Tree 12 := .split 1 0x7263 2 8 (-150397822255977) box12112_20_gram117 box12112_20_gram120
private theorem box12112_20_gram116_checked : box12112_20_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram116_run box12112_20_gram116_left_eq box12112_20_gram116_right_eq box12112_20_gram117_checked box12112_20_gram120_checked

private def box12112_20_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram115_right.bind (run row12112Orientation.signs 5 0x75635163865265326132))).map Grid.toRows)
private def box12112_20_gram123_run0 : Option (Grid 12) := box12112_20_gram123_run0Rows.map Grid.ofRows
private theorem box12112_20_gram123_run0_eq : (box12112_20_gram115_right.bind (run row12112Orientation.signs 5 0x75635163865265326132)) = box12112_20_gram123_run0 := by decide +kernel

private theorem box12112_20_gram123_run : box12112_20_gram115_right.bind (run row12112Orientation.signs 5 0x75635163865265326132) = box12112_20_gram123_run0 :=
  box12112_20_gram123_run0_eq

private def box12112_20_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram123_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram123_left : Option (Grid 12) := box12112_20_gram123_leftRows.map Grid.ofRows
private theorem box12112_20_gram123_left_eq : splitChild? row12112Orientation.signs box12112_20_gram123_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram123_left := by decide +kernel

private def box12112_20_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram123_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram123_right : Option (Grid 12) := box12112_20_gram123_rightRows.map Grid.ofRows
private theorem box12112_20_gram123_right_eq : splitChild? row12112Orientation.signs box12112_20_gram123_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram123_right := by decide +kernel

private def box12112_20_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram123_left.bind (run row12112Orientation.signs 3 0x728575327283))).map Grid.toRows)
private def box12112_20_gram124_run0 : Option (Grid 12) := box12112_20_gram124_run0Rows.map Grid.ofRows
private theorem box12112_20_gram124_run0_eq : (box12112_20_gram123_left.bind (run row12112Orientation.signs 3 0x728575327283)) = box12112_20_gram124_run0 := by decide +kernel

private theorem box12112_20_gram124_run : box12112_20_gram123_left.bind (run row12112Orientation.signs 3 0x728575327283) = box12112_20_gram124_run0 :=
  box12112_20_gram124_run0_eq

private def box12112_20_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram124_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram124_left : Option (Grid 12) := box12112_20_gram124_leftRows.map Grid.ofRows
private theorem box12112_20_gram124_left_eq : splitChild? row12112Orientation.signs box12112_20_gram124_run0 0 0 2 3 (31078125070838) false = box12112_20_gram124_left := by decide +kernel

private def box12112_20_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram124_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram124_right : Option (Grid 12) := box12112_20_gram124_rightRows.map Grid.ofRows
private theorem box12112_20_gram124_right_eq : splitChild? row12112Orientation.signs box12112_20_gram124_run0 0 0 2 3 (31078125070838) true = box12112_20_gram124_right := by decide +kernel

private def box12112_20_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram124_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5a194b263b3729172b532b1329783b263b3729365b263b1639582b372b263b372b263b3728132713292719286b276768372838163516386326532613251322130))).map Grid.toRows)
private def box12112_20_gram125_run0 : Option (Grid 12) := box12112_20_gram125_run0Rows.map Grid.ofRows
private theorem box12112_20_gram125_run0_eq : (box12112_20_gram124_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5a194b263b3729172b532b1329783b263b3729365b263b1639582b372b263b372b263b3728132713292719286b276768372838163516386326532613251322130)) = box12112_20_gram125_run0 := by decide +kernel

private def box12112_20_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram125_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5))).map Grid.toRows)
private def box12112_20_gram125_run32 : Option (Grid 12) := box12112_20_gram125_run32Rows.map Grid.ofRows
private theorem box12112_20_gram125_run32_eq : (box12112_20_gram125_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5)) = box12112_20_gram125_run32 := by decide +kernel

private theorem box12112_20_gram125_run : box12112_20_gram124_left.bind (run row12112Orientation.signs 46 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5a194b263b3729172b532b1329783b263b3729365b263b1639582b372b263b372b263b3728132713292719286b276768372838163516386326532613251322130) = box12112_20_gram125_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5a194b263b3729172b532b1329783b263b3729365b263b1639582b372b263b372b263b3728132713292719286b276768372838163516386326532613251322130 box12112_20_gram125_run0_eq (box12112_20_gram125_run32_eq)

def box12112_20_gram125 : Tree 12 := .close 46 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b13251bab1a5a194b263b3729172b532b1329783b263b3729365b263b1639582b372b263b372b263b3728132713292719286b276768372838163516386326532613251322130
private theorem box12112_20_gram125_checked : box12112_20_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram125_run (by decide +kernel)

private def box12112_20_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram124_right.bind (run row12112Orientation.signs 10 0x8296926393629271928672839172863271322130))).map Grid.toRows)
private def box12112_20_gram126_run0 : Option (Grid 12) := box12112_20_gram126_run0Rows.map Grid.ofRows
private theorem box12112_20_gram126_run0_eq : (box12112_20_gram124_right.bind (run row12112Orientation.signs 10 0x8296926393629271928672839172863271322130)) = box12112_20_gram126_run0 := by decide +kernel

private theorem box12112_20_gram126_run : box12112_20_gram124_right.bind (run row12112Orientation.signs 10 0x8296926393629271928672839172863271322130) = box12112_20_gram126_run0 :=
  box12112_20_gram126_run0_eq

def box12112_20_gram126 : Tree 12 := .close 10 0x8296926393629271928672839172863271322130
private theorem box12112_20_gram126_checked : box12112_20_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram126_run (by decide +kernel)

def box12112_20_gram124 : Tree 12 := .split 3 0x728575327283 2 3 (31078125070838) box12112_20_gram125 box12112_20_gram126
private theorem box12112_20_gram124_checked : box12112_20_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram124_run box12112_20_gram124_left_eq box12112_20_gram124_right_eq box12112_20_gram125_checked box12112_20_gram126_checked

private def box12112_20_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram123_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b163b3729286b2767683728353828632))).map Grid.toRows)
private def box12112_20_gram127_run0 : Option (Grid 12) := box12112_20_gram127_run0Rows.map Grid.ofRows
private theorem box12112_20_gram127_run0_eq : (box12112_20_gram123_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b163b3729286b2767683728353828632)) = box12112_20_gram127_run0 := by decide +kernel

private theorem box12112_20_gram127_run : box12112_20_gram123_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b163b3729286b2767683728353828632) = box12112_20_gram127_run0 :=
  box12112_20_gram127_run0_eq

private def box12112_20_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram127_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram127_left : Option (Grid 12) := box12112_20_gram127_leftRows.map Grid.ofRows
private theorem box12112_20_gram127_left_eq : splitChild? row12112Orientation.signs box12112_20_gram127_run0 0 0 2 3 (31078125070838) false = box12112_20_gram127_left := by decide +kernel

private def box12112_20_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram127_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram127_right : Option (Grid 12) := box12112_20_gram127_rightRows.map Grid.ofRows
private theorem box12112_20_gram127_right_eq : splitChild? row12112Orientation.signs box12112_20_gram127_run0 0 0 2 3 (31078125070838) true = box12112_20_gram127_right := by decide +kernel

private def box12112_20_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram127_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b37275326532b1327132513291867283b26381635382b3729172b832863261322130))).map Grid.toRows)
private def box12112_20_gram128_run0 : Option (Grid 12) := box12112_20_gram128_run0Rows.map Grid.ofRows
private theorem box12112_20_gram128_run0_eq : (box12112_20_gram127_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b37275326532b1327132513291867283b26381635382b3729172b832863261322130)) = box12112_20_gram128_run0 := by decide +kernel

private theorem box12112_20_gram128_run : box12112_20_gram127_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b37275326532b1327132513291867283b26381635382b3729172b832863261322130) = box12112_20_gram128_run0 :=
  box12112_20_gram128_run0_eq

def box12112_20_gram128 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b37275326532b1327132513291867283b26381635382b3729172b832863261322130
private theorem box12112_20_gram128_checked : box12112_20_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram127_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram128_run (by decide +kernel)

private def box12112_20_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram127_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram129_run0 : Option (Grid 12) := box12112_20_gram129_run0Rows.map Grid.ofRows
private theorem box12112_20_gram129_run0_eq : (box12112_20_gram127_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_20_gram129_run0 := by decide +kernel

private theorem box12112_20_gram129_run : box12112_20_gram127_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_20_gram129_run0 :=
  box12112_20_gram129_run0_eq

def box12112_20_gram129 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_20_gram129_checked : box12112_20_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram129_run (by decide +kernel)

def box12112_20_gram127 : Tree 12 := .split 13 0xb263b372b263b372b263b163b3729286b2767683728353828632 2 3 (31078125070838) box12112_20_gram128 box12112_20_gram129
private theorem box12112_20_gram127_checked : box12112_20_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram127_run box12112_20_gram127_left_eq box12112_20_gram127_right_eq box12112_20_gram128_checked box12112_20_gram129_checked

def box12112_20_gram123 : Tree 12 := .split 5 0x75635163865265326132 2 8 (-150397822255977) box12112_20_gram124 box12112_20_gram127
private theorem box12112_20_gram123_checked : box12112_20_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram115_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram123_run box12112_20_gram123_left_eq box12112_20_gram123_right_eq box12112_20_gram124_checked box12112_20_gram127_checked

def box12112_20_gram115 : Tree 12 := .split 5 0x76835162865265322130 3 6 (-41812760623445) box12112_20_gram116 box12112_20_gram123
private theorem box12112_20_gram115_checked : box12112_20_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram115_run box12112_20_gram115_left_eq box12112_20_gram115_right_eq box12112_20_gram116_checked box12112_20_gram123_checked

private def box12112_20_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram114_right.bind (run row12112Orientation.signs 12 0x713292717285753275217283516286326532613251322130))).map Grid.toRows)
private def box12112_20_gram130_run0 : Option (Grid 12) := box12112_20_gram130_run0Rows.map Grid.ofRows
private theorem box12112_20_gram130_run0_eq : (box12112_20_gram114_right.bind (run row12112Orientation.signs 12 0x713292717285753275217283516286326532613251322130)) = box12112_20_gram130_run0 := by decide +kernel

private theorem box12112_20_gram130_run : box12112_20_gram114_right.bind (run row12112Orientation.signs 12 0x713292717285753275217283516286326532613251322130) = box12112_20_gram130_run0 :=
  box12112_20_gram130_run0_eq

private def box12112_20_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram130_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram130_left : Option (Grid 12) := box12112_20_gram130_leftRows.map Grid.ofRows
private theorem box12112_20_gram130_left_eq : splitChild? row12112Orientation.signs box12112_20_gram130_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram130_left := by decide +kernel

private def box12112_20_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram130_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram130_right : Option (Grid 12) := box12112_20_gram130_rightRows.map Grid.ofRows
private theorem box12112_20_gram130_right_eq : splitChild? row12112Orientation.signs box12112_20_gram130_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram130_right := by decide +kernel

private def box12112_20_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram130_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_20_gram131_run0 : Option (Grid 12) := box12112_20_gram131_run0Rows.map Grid.ofRows
private theorem box12112_20_gram131_run0_eq : (box12112_20_gram130_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_20_gram131_run0 := by decide +kernel

private theorem box12112_20_gram131_run : box12112_20_gram130_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_20_gram131_run0 :=
  box12112_20_gram131_run0_eq

def box12112_20_gram131 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_20_gram131_checked : box12112_20_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram130_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram131_run (by decide +kernel)

private def box12112_20_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram130_right.bind (run row12112Orientation.signs 6 0x867393625062653261326032))).map Grid.toRows)
private def box12112_20_gram132_run0 : Option (Grid 12) := box12112_20_gram132_run0Rows.map Grid.ofRows
private theorem box12112_20_gram132_run0_eq : (box12112_20_gram130_right.bind (run row12112Orientation.signs 6 0x867393625062653261326032)) = box12112_20_gram132_run0 := by decide +kernel

private theorem box12112_20_gram132_run : box12112_20_gram130_right.bind (run row12112Orientation.signs 6 0x867393625062653261326032) = box12112_20_gram132_run0 :=
  box12112_20_gram132_run0_eq

private def box12112_20_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram132_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram132_left : Option (Grid 12) := box12112_20_gram132_leftRows.map Grid.ofRows
private theorem box12112_20_gram132_left_eq : splitChild? row12112Orientation.signs box12112_20_gram132_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram132_left := by decide +kernel

private def box12112_20_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram132_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram132_right : Option (Grid 12) := box12112_20_gram132_rightRows.map Grid.ofRows
private theorem box12112_20_gram132_right_eq : splitChild? row12112Orientation.signs box12112_20_gram132_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram132_right := by decide +kernel

private def box12112_20_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram132_left.bind (run row12112Orientation.signs 6 0x719691767683918386328132))).map Grid.toRows)
private def box12112_20_gram133_run0 : Option (Grid 12) := box12112_20_gram133_run0Rows.map Grid.ofRows
private theorem box12112_20_gram133_run0_eq : (box12112_20_gram132_left.bind (run row12112Orientation.signs 6 0x719691767683918386328132)) = box12112_20_gram133_run0 := by decide +kernel

private theorem box12112_20_gram133_run : box12112_20_gram132_left.bind (run row12112Orientation.signs 6 0x719691767683918386328132) = box12112_20_gram133_run0 :=
  box12112_20_gram133_run0_eq

def box12112_20_gram133 : Tree 12 := .close 6 0x719691767683918386328132
private theorem box12112_20_gram133_checked : box12112_20_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram132_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram133_run (by decide +kernel)

private def box12112_20_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram132_right.bind (run row12112Orientation.signs 32 0x864186908490648061988196908680639172849140819071869061988196928690869065918386929582956293627032849190718196928672858193918386929362926393629062753271327032927192867285918350828132))).map Grid.toRows)
private def box12112_20_gram134_run0 : Option (Grid 12) := box12112_20_gram134_run0Rows.map Grid.ofRows
private theorem box12112_20_gram134_run0_eq : (box12112_20_gram132_right.bind (run row12112Orientation.signs 32 0x864186908490648061988196908680639172849140819071869061988196928690869065918386929582956293627032849190718196928672858193918386929362926393629062753271327032927192867285918350828132)) = box12112_20_gram134_run0 := by decide +kernel

private def box12112_20_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram134_run0.bind (run row12112Orientation.signs 13 0x8641869084906480619881969086806391728491408190718690))).map Grid.toRows)
private def box12112_20_gram134_run32 : Option (Grid 12) := box12112_20_gram134_run32Rows.map Grid.ofRows
private theorem box12112_20_gram134_run32_eq : (box12112_20_gram134_run0.bind (run row12112Orientation.signs 13 0x8641869084906480619881969086806391728491408190718690)) = box12112_20_gram134_run32 := by decide +kernel

private theorem box12112_20_gram134_run : box12112_20_gram132_right.bind (run row12112Orientation.signs 45 0x864186908490648061988196908680639172849140819071869061988196928690869065918386929582956293627032849190718196928672858193918386929362926393629062753271327032927192867285918350828132) = box12112_20_gram134_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x864186908490648061988196908680639172849140819071869061988196928690869065918386929582956293627032849190718196928672858193918386929362926393629062753271327032927192867285918350828132 box12112_20_gram134_run0_eq (box12112_20_gram134_run32_eq)

def box12112_20_gram134 : Tree 12 := .close 45 0x864186908490648061988196908680639172849140819071869061988196928690869065918386929582956293627032849190718196928672858193918386929362926393629062753271327032927192867285918350828132
private theorem box12112_20_gram134_checked : box12112_20_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram134_run (by decide +kernel)

def box12112_20_gram132 : Tree 12 := .split 6 0x867393625062653261326032 2 8 (-150397822255977) box12112_20_gram133 box12112_20_gram134
private theorem box12112_20_gram132_checked : box12112_20_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram130_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram132_run box12112_20_gram132_left_eq box12112_20_gram132_right_eq box12112_20_gram133_checked box12112_20_gram134_checked

def box12112_20_gram130 : Tree 12 := .split 12 0x713292717285753275217283516286326532613251322130 3 6 (-41812760623445) box12112_20_gram131 box12112_20_gram132
private theorem box12112_20_gram130_checked : box12112_20_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram130_run box12112_20_gram130_left_eq box12112_20_gram130_right_eq box12112_20_gram131_checked box12112_20_gram132_checked

def box12112_20_gram114 : Tree 12 := .split 0 0x0 2 3 (37750531277426) box12112_20_gram115 box12112_20_gram130
private theorem box12112_20_gram114_checked : box12112_20_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram114_run box12112_20_gram114_left_eq box12112_20_gram114_right_eq box12112_20_gram115_checked box12112_20_gram130_checked

private theorem box12112_20_gram135_run : box12112_20_gram113_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram113_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram113_right

private def box12112_20_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram113_right 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram135_left : Option (Grid 12) := box12112_20_gram135_leftRows.map Grid.ofRows
private theorem box12112_20_gram135_left_eq : splitChild? row12112Orientation.signs box12112_20_gram113_right 0 0 2 3 (37750531277426) false = box12112_20_gram135_left := by decide +kernel

private def box12112_20_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram113_right 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram135_right : Option (Grid 12) := box12112_20_gram135_rightRows.map Grid.ofRows
private theorem box12112_20_gram135_right_eq : splitChild? row12112Orientation.signs box12112_20_gram113_right 0 0 2 3 (37750531277426) true = box12112_20_gram135_right := by decide +kernel

private def box12112_20_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram135_left.bind (run row12112Orientation.signs 12 0xb276b1657683863272838163516351628652653261322130))).map Grid.toRows)
private def box12112_20_gram136_run0 : Option (Grid 12) := box12112_20_gram136_run0Rows.map Grid.ofRows
private theorem box12112_20_gram136_run0_eq : (box12112_20_gram135_left.bind (run row12112Orientation.signs 12 0xb276b1657683863272838163516351628652653261322130)) = box12112_20_gram136_run0 := by decide +kernel

private theorem box12112_20_gram136_run : box12112_20_gram135_left.bind (run row12112Orientation.signs 12 0xb276b1657683863272838163516351628652653261322130) = box12112_20_gram136_run0 :=
  box12112_20_gram136_run0_eq

private def box12112_20_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram136_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram136_left : Option (Grid 12) := box12112_20_gram136_leftRows.map Grid.ofRows
private theorem box12112_20_gram136_left_eq : splitChild? row12112Orientation.signs box12112_20_gram136_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram136_left := by decide +kernel

private def box12112_20_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram136_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram136_right : Option (Grid 12) := box12112_20_gram136_rightRows.map Grid.ofRows
private theorem box12112_20_gram136_right_eq : splitChild? row12112Orientation.signs box12112_20_gram136_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram136_right := by decide +kernel

private def box12112_20_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram136_left.bind (run row12112Orientation.signs 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629286))).map Grid.toRows)
private def box12112_20_gram137_run0 : Option (Grid 12) := box12112_20_gram137_run0Rows.map Grid.ofRows
private theorem box12112_20_gram137_run0_eq : (box12112_20_gram136_left.bind (run row12112Orientation.signs 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629286)) = box12112_20_gram137_run0 := by decide +kernel

private theorem box12112_20_gram137_run : box12112_20_gram136_left.bind (run row12112Orientation.signs 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629286) = box12112_20_gram137_run0 :=
  box12112_20_gram137_run0_eq

private def box12112_20_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram137_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram137_left : Option (Grid 12) := box12112_20_gram137_leftRows.map Grid.ofRows
private theorem box12112_20_gram137_left_eq : splitChild? row12112Orientation.signs box12112_20_gram137_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram137_left := by decide +kernel

private def box12112_20_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram137_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram137_right : Option (Grid 12) := box12112_20_gram137_rightRows.map Grid.ofRows
private theorem box12112_20_gram137_right_eq : splitChild? row12112Orientation.signs box12112_20_gram137_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram137_right := by decide +kernel

private def box12112_20_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram137_left.bind (run row12112Orientation.signs 18 0x9762763272969286928576b386939563b372956293629283936265329286728353828632))).map Grid.toRows)
private def box12112_20_gram138_run0 : Option (Grid 12) := box12112_20_gram138_run0Rows.map Grid.ofRows
private theorem box12112_20_gram138_run0_eq : (box12112_20_gram137_left.bind (run row12112Orientation.signs 18 0x9762763272969286928576b386939563b372956293629283936265329286728353828632)) = box12112_20_gram138_run0 := by decide +kernel

private theorem box12112_20_gram138_run : box12112_20_gram137_left.bind (run row12112Orientation.signs 18 0x9762763272969286928576b386939563b372956293629283936265329286728353828632) = box12112_20_gram138_run0 :=
  box12112_20_gram138_run0_eq

def box12112_20_gram138 : Tree 12 := .close 18 0x9762763272969286928576b386939563b372956293629283936265329286728353828632
private theorem box12112_20_gram138_checked : box12112_20_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram138_run (by decide +kernel)

private def box12112_20_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram137_right.bind (run row12112Orientation.signs 19 0x9286927686b376b3b873b387b873b832b387b873b2639263b832b387768392837283b8328632))).map Grid.toRows)
private def box12112_20_gram139_run0 : Option (Grid 12) := box12112_20_gram139_run0Rows.map Grid.ofRows
private theorem box12112_20_gram139_run0_eq : (box12112_20_gram137_right.bind (run row12112Orientation.signs 19 0x9286927686b376b3b873b387b873b832b387b873b2639263b832b387768392837283b8328632)) = box12112_20_gram139_run0 := by decide +kernel

private theorem box12112_20_gram139_run : box12112_20_gram137_right.bind (run row12112Orientation.signs 19 0x9286927686b376b3b873b387b873b832b387b873b2639263b832b387768392837283b8328632) = box12112_20_gram139_run0 :=
  box12112_20_gram139_run0_eq

def box12112_20_gram139 : Tree 12 := .close 19 0x9286927686b376b3b873b387b873b832b387b873b2639263b832b387768392837283b8328632
private theorem box12112_20_gram139_checked : box12112_20_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram139_run (by decide +kernel)

def box12112_20_gram137 : Tree 12 := .split 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629286 2 8 (-127490167093845) box12112_20_gram138 box12112_20_gram139
private theorem box12112_20_gram137_checked : box12112_20_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram137_run box12112_20_gram137_left_eq box12112_20_gram137_right_eq box12112_20_gram138_checked box12112_20_gram139_checked

private def box12112_20_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram136_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_20_gram140_run0 : Option (Grid 12) := box12112_20_gram140_run0Rows.map Grid.ofRows
private theorem box12112_20_gram140_run0_eq : (box12112_20_gram136_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372)) = box12112_20_gram140_run0 := by decide +kernel

private theorem box12112_20_gram140_run : box12112_20_gram136_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372) = box12112_20_gram140_run0 :=
  box12112_20_gram140_run0_eq

private def box12112_20_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram140_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram140_left : Option (Grid 12) := box12112_20_gram140_leftRows.map Grid.ofRows
private theorem box12112_20_gram140_left_eq : splitChild? row12112Orientation.signs box12112_20_gram140_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram140_left := by decide +kernel

private def box12112_20_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram140_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram140_right : Option (Grid 12) := box12112_20_gram140_rightRows.map Grid.ofRows
private theorem box12112_20_gram140_right_eq : splitChild? row12112Orientation.signs box12112_20_gram140_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram140_right := by decide +kernel

private def box12112_20_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram140_left.bind (run row12112Orientation.signs 5 0xb3729286728353828632))).map Grid.toRows)
private def box12112_20_gram141_run0 : Option (Grid 12) := box12112_20_gram141_run0Rows.map Grid.ofRows
private theorem box12112_20_gram141_run0_eq : (box12112_20_gram140_left.bind (run row12112Orientation.signs 5 0xb3729286728353828632)) = box12112_20_gram141_run0 := by decide +kernel

private theorem box12112_20_gram141_run : box12112_20_gram140_left.bind (run row12112Orientation.signs 5 0xb3729286728353828632) = box12112_20_gram141_run0 :=
  box12112_20_gram141_run0_eq

private def box12112_20_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram141_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram141_left : Option (Grid 12) := box12112_20_gram141_leftRows.map Grid.ofRows
private theorem box12112_20_gram141_left_eq : splitChild? row12112Orientation.signs box12112_20_gram141_run0 0 0 2 3 (31078125070838) false = box12112_20_gram141_left := by decide +kernel

private def box12112_20_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram141_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram141_right : Option (Grid 12) := box12112_20_gram141_rightRows.map Grid.ofRows
private theorem box12112_20_gram141_right_eq : splitChild? row12112Orientation.signs box12112_20_gram141_run0 0 0 2 3 (31078125070838) true = box12112_20_gram141_right := by decide +kernel

private def box12112_20_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram141_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130))).map Grid.toRows)
private def box12112_20_gram142_run0 : Option (Grid 12) := box12112_20_gram142_run0Rows.map Grid.ofRows
private theorem box12112_20_gram142_run0_eq : (box12112_20_gram141_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130)) = box12112_20_gram142_run0 := by decide +kernel

private theorem box12112_20_gram142_run : box12112_20_gram141_left.bind (run row12112Orientation.signs 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130) = box12112_20_gram142_run0 :=
  box12112_20_gram142_run0_eq

def box12112_20_gram142 : Tree 12 := .close 13 0x51baa1b8a187a8b5a7b5b873b832b5327532b132813251322130
private theorem box12112_20_gram142_checked : box12112_20_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram142_run (by decide +kernel)

private def box12112_20_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram141_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182b3726532b132813251322130))).map Grid.toRows)
private def box12112_20_gram143_run0 : Option (Grid 12) := box12112_20_gram143_run0Rows.map Grid.ofRows
private theorem box12112_20_gram143_run0_eq : (box12112_20_gram141_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182b3726532b132813251322130)) = box12112_20_gram143_run0 := by decide +kernel

private theorem box12112_20_gram143_run : box12112_20_gram141_right.bind (run row12112Orientation.signs 11 0xb1a5a194b56353829182b3726532b132813251322130) = box12112_20_gram143_run0 :=
  box12112_20_gram143_run0_eq

def box12112_20_gram143 : Tree 12 := .close 11 0xb1a5a194b56353829182b3726532b132813251322130
private theorem box12112_20_gram143_checked : box12112_20_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram143_run (by decide +kernel)

def box12112_20_gram141 : Tree 12 := .split 5 0xb3729286728353828632 2 3 (31078125070838) box12112_20_gram142 box12112_20_gram143
private theorem box12112_20_gram141_checked : box12112_20_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram141_run box12112_20_gram141_left_eq box12112_20_gram141_right_eq box12112_20_gram142_checked box12112_20_gram143_checked

private def box12112_20_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram140_right.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3877283b87351635382b372b8328132))).map Grid.toRows)
private def box12112_20_gram144_run0 : Option (Grid 12) := box12112_20_gram144_run0Rows.map Grid.ofRows
private theorem box12112_20_gram144_run0_eq : (box12112_20_gram140_right.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3877283b87351635382b372b8328132)) = box12112_20_gram144_run0 := by decide +kernel

private theorem box12112_20_gram144_run : box12112_20_gram140_right.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3877283b87351635382b372b8328132) = box12112_20_gram144_run0 :=
  box12112_20_gram144_run0_eq

def box12112_20_gram144 : Tree 12 := .close 21 0x51baa1b8a187a8b5a7b5b873b563b832b53275326532b1325132b3877283b87351635382b372b8328132
private theorem box12112_20_gram144_checked : box12112_20_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram144_run (by decide +kernel)

def box12112_20_gram140 : Tree 12 := .split 8 0xb263b372b263b372b263b372b263b372 2 8 (-127490167093845) box12112_20_gram141 box12112_20_gram144
private theorem box12112_20_gram140_checked : box12112_20_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram140_run box12112_20_gram140_left_eq box12112_20_gram140_right_eq box12112_20_gram141_checked box12112_20_gram144_checked

def box12112_20_gram136 : Tree 12 := .split 12 0xb276b1657683863272838163516351628652653261322130 3 6 (-41812760623445) box12112_20_gram137 box12112_20_gram140
private theorem box12112_20_gram136_checked : box12112_20_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram136_run box12112_20_gram136_left_eq box12112_20_gram136_right_eq box12112_20_gram137_checked box12112_20_gram140_checked

private def box12112_20_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram135_right.bind (run row12112Orientation.signs 9 0x927191727132728351628652653261322130))).map Grid.toRows)
private def box12112_20_gram145_run0 : Option (Grid 12) := box12112_20_gram145_run0Rows.map Grid.ofRows
private theorem box12112_20_gram145_run0_eq : (box12112_20_gram135_right.bind (run row12112Orientation.signs 9 0x927191727132728351628652653261322130)) = box12112_20_gram145_run0 := by decide +kernel

private theorem box12112_20_gram145_run : box12112_20_gram135_right.bind (run row12112Orientation.signs 9 0x927191727132728351628652653261322130) = box12112_20_gram145_run0 :=
  box12112_20_gram145_run0_eq

private def box12112_20_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram145_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram145_left : Option (Grid 12) := box12112_20_gram145_leftRows.map Grid.ofRows
private theorem box12112_20_gram145_left_eq : splitChild? row12112Orientation.signs box12112_20_gram145_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram145_left := by decide +kernel

private def box12112_20_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram145_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram145_right : Option (Grid 12) := box12112_20_gram145_rightRows.map Grid.ofRows
private theorem box12112_20_gram145_right_eq : splitChild? row12112Orientation.signs box12112_20_gram145_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram145_right := by decide +kernel

private def box12112_20_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram145_left.bind (run row12112Orientation.signs 6 0x956293629286926393628632))).map Grid.toRows)
private def box12112_20_gram146_run0 : Option (Grid 12) := box12112_20_gram146_run0Rows.map Grid.ofRows
private theorem box12112_20_gram146_run0_eq : (box12112_20_gram145_left.bind (run row12112Orientation.signs 6 0x956293629286926393628632)) = box12112_20_gram146_run0 := by decide +kernel

private theorem box12112_20_gram146_run : box12112_20_gram145_left.bind (run row12112Orientation.signs 6 0x956293629286926393628632) = box12112_20_gram146_run0 :=
  box12112_20_gram146_run0_eq

private def box12112_20_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram146_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram146_left : Option (Grid 12) := box12112_20_gram146_leftRows.map Grid.ofRows
private theorem box12112_20_gram146_left_eq : splitChild? row12112Orientation.signs box12112_20_gram146_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram146_left := by decide +kernel

private def box12112_20_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram146_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram146_right : Option (Grid 12) := box12112_20_gram146_rightRows.map Grid.ofRows
private theorem box12112_20_gram146_right_eq : splitChild? row12112Orientation.signs box12112_20_gram146_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram146_right := by decide +kernel

private def box12112_20_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram146_left.bind (run row12112Orientation.signs 5 0x82969285956353828632))).map Grid.toRows)
private def box12112_20_gram147_run0 : Option (Grid 12) := box12112_20_gram147_run0Rows.map Grid.ofRows
private theorem box12112_20_gram147_run0_eq : (box12112_20_gram146_left.bind (run row12112Orientation.signs 5 0x82969285956353828632)) = box12112_20_gram147_run0 := by decide +kernel

private theorem box12112_20_gram147_run : box12112_20_gram146_left.bind (run row12112Orientation.signs 5 0x82969285956353828632) = box12112_20_gram147_run0 :=
  box12112_20_gram147_run0_eq

def box12112_20_gram147 : Tree 12 := .close 5 0x82969285956353828632
private theorem box12112_20_gram147_checked : box12112_20_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram147_run (by decide +kernel)

private def box12112_20_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram146_right.bind (run row12112Orientation.signs 12 0x829692859563936286526598928695636582538286326532))).map Grid.toRows)
private def box12112_20_gram148_run0 : Option (Grid 12) := box12112_20_gram148_run0Rows.map Grid.ofRows
private theorem box12112_20_gram148_run0_eq : (box12112_20_gram146_right.bind (run row12112Orientation.signs 12 0x829692859563936286526598928695636582538286326532)) = box12112_20_gram148_run0 := by decide +kernel

private theorem box12112_20_gram148_run : box12112_20_gram146_right.bind (run row12112Orientation.signs 12 0x829692859563936286526598928695636582538286326532) = box12112_20_gram148_run0 :=
  box12112_20_gram148_run0_eq

def box12112_20_gram148 : Tree 12 := .close 12 0x829692859563936286526598928695636582538286326532
private theorem box12112_20_gram148_checked : box12112_20_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram148_run (by decide +kernel)

def box12112_20_gram146 : Tree 12 := .split 6 0x956293629286926393628632 2 8 (-127490167093845) box12112_20_gram147 box12112_20_gram148
private theorem box12112_20_gram146_checked : box12112_20_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram146_run box12112_20_gram146_left_eq box12112_20_gram146_right_eq box12112_20_gram147_checked box12112_20_gram148_checked

private def box12112_20_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram145_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b165816386526532))).map Grid.toRows)
private def box12112_20_gram149_run0 : Option (Grid 12) := box12112_20_gram149_run0Rows.map Grid.ofRows
private theorem box12112_20_gram149_run0_eq : (box12112_20_gram145_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b165816386526532)) = box12112_20_gram149_run0 := by decide +kernel

private theorem box12112_20_gram149_run : box12112_20_gram145_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b165816386526532) = box12112_20_gram149_run0 :=
  box12112_20_gram149_run0_eq

private def box12112_20_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram149_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram149_left : Option (Grid 12) := box12112_20_gram149_leftRows.map Grid.ofRows
private theorem box12112_20_gram149_left_eq : splitChild? row12112Orientation.signs box12112_20_gram149_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram149_left := by decide +kernel

private def box12112_20_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram149_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram149_right : Option (Grid 12) := box12112_20_gram149_rightRows.map Grid.ofRows
private theorem box12112_20_gram149_right_eq : splitChild? row12112Orientation.signs box12112_20_gram149_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram149_right := by decide +kernel

private def box12112_20_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram149_left.bind (run row12112Orientation.signs 31 0xb1a5b563b372a152b132a2b172b151bab1a5b563b263b372b13251bab1a5a194b563b263b372b17291726532713251329286a2857283b2635382b3728632))).map Grid.toRows)
private def box12112_20_gram150_run0 : Option (Grid 12) := box12112_20_gram150_run0Rows.map Grid.ofRows
private theorem box12112_20_gram150_run0_eq : (box12112_20_gram149_left.bind (run row12112Orientation.signs 31 0xb1a5b563b372a152b132a2b172b151bab1a5b563b263b372b13251bab1a5a194b563b263b372b17291726532713251329286a2857283b2635382b3728632)) = box12112_20_gram150_run0 := by decide +kernel

private theorem box12112_20_gram150_run : box12112_20_gram149_left.bind (run row12112Orientation.signs 31 0xb1a5b563b372a152b132a2b172b151bab1a5b563b263b372b13251bab1a5a194b563b263b372b17291726532713251329286a2857283b2635382b3728632) = box12112_20_gram150_run0 :=
  box12112_20_gram150_run0_eq

def box12112_20_gram150 : Tree 12 := .close 31 0xb1a5b563b372a152b132a2b172b151bab1a5b563b263b372b13251bab1a5a194b563b263b372b17291726532713251329286a2857283b2635382b3728632
private theorem box12112_20_gram150_checked : box12112_20_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram150_run (by decide +kernel)

private def box12112_20_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram149_right.bind (run row12112Orientation.signs 26 0xb1a5b563a182b372b13272b1a251b321a8b5b1a5a194b563b2639182b372b17265327132513292867283b8735382b83286328132))).map Grid.toRows)
private def box12112_20_gram151_run0 : Option (Grid 12) := box12112_20_gram151_run0Rows.map Grid.ofRows
private theorem box12112_20_gram151_run0_eq : (box12112_20_gram149_right.bind (run row12112Orientation.signs 26 0xb1a5b563a182b372b13272b1a251b321a8b5b1a5a194b563b2639182b372b17265327132513292867283b8735382b83286328132)) = box12112_20_gram151_run0 := by decide +kernel

private theorem box12112_20_gram151_run : box12112_20_gram149_right.bind (run row12112Orientation.signs 26 0xb1a5b563a182b372b13272b1a251b321a8b5b1a5a194b563b2639182b372b17265327132513292867283b8735382b83286328132) = box12112_20_gram151_run0 :=
  box12112_20_gram151_run0_eq

def box12112_20_gram151 : Tree 12 := .close 26 0xb1a5b563a182b372b13272b1a251b321a8b5b1a5a194b563b2639182b372b17265327132513292867283b8735382b83286328132
private theorem box12112_20_gram151_checked : box12112_20_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram149_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram151_run (by decide +kernel)

def box12112_20_gram149 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b165816386526532 2 8 (-127490167093845) box12112_20_gram150 box12112_20_gram151
private theorem box12112_20_gram149_checked : box12112_20_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram145_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram149_run box12112_20_gram149_left_eq box12112_20_gram149_right_eq box12112_20_gram150_checked box12112_20_gram151_checked

def box12112_20_gram145 : Tree 12 := .split 9 0x927191727132728351628652653261322130 3 6 (-41812760623445) box12112_20_gram146 box12112_20_gram149
private theorem box12112_20_gram145_checked : box12112_20_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram145_run box12112_20_gram145_left_eq box12112_20_gram145_right_eq box12112_20_gram146_checked box12112_20_gram149_checked

def box12112_20_gram135 : Tree 12 := .split 0 0x0 2 3 (37750531277426) box12112_20_gram136 box12112_20_gram145
private theorem box12112_20_gram135_checked : box12112_20_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram135_run box12112_20_gram135_left_eq box12112_20_gram135_right_eq box12112_20_gram136_checked box12112_20_gram145_checked

def box12112_20_gram113 : Tree 12 := .split 2 0x72636130 2 8 (-138943994674911) box12112_20_gram114 box12112_20_gram135
private theorem box12112_20_gram113_checked : box12112_20_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram95_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram113_run box12112_20_gram113_left_eq box12112_20_gram113_right_eq box12112_20_gram114_checked box12112_20_gram135_checked

def box12112_20_gram95 : Tree 12 := .split 1 0x6032 3 6 (-53692747327481) box12112_20_gram96 box12112_20_gram113
private theorem box12112_20_gram95_checked : box12112_20_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram94_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram95_run box12112_20_gram95_left_eq box12112_20_gram95_right_eq box12112_20_gram96_checked box12112_20_gram113_checked

private def box12112_20_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram94_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_20_gram152_run0 : Option (Grid 12) := box12112_20_gram152_run0Rows.map Grid.ofRows
private theorem box12112_20_gram152_run0_eq : (box12112_20_gram94_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_20_gram152_run0 := by decide +kernel

private theorem box12112_20_gram152_run : box12112_20_gram94_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_20_gram152_run0 :=
  box12112_20_gram152_run0_eq

private def box12112_20_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram152_run0 0 0 3 6 (-53692747327481) false).map Grid.toRows)
private def box12112_20_gram152_left : Option (Grid 12) := box12112_20_gram152_leftRows.map Grid.ofRows
private theorem box12112_20_gram152_left_eq : splitChild? row12112Orientation.signs box12112_20_gram152_run0 0 0 3 6 (-53692747327481) false = box12112_20_gram152_left := by decide +kernel

private def box12112_20_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram152_run0 0 0 3 6 (-53692747327481) true).map Grid.toRows)
private def box12112_20_gram152_right : Option (Grid 12) := box12112_20_gram152_rightRows.map Grid.ofRows
private theorem box12112_20_gram152_right_eq : splitChild? row12112Orientation.signs box12112_20_gram152_run0 0 0 3 6 (-53692747327481) true = box12112_20_gram152_right := by decide +kernel

private def box12112_20_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram152_left.bind (run row12112Orientation.signs 23 0x92859582956292716598829672969286768372839172956286329271829672838632713282968673726386326532))).map Grid.toRows)
private def box12112_20_gram153_run0 : Option (Grid 12) := box12112_20_gram153_run0Rows.map Grid.ofRows
private theorem box12112_20_gram153_run0_eq : (box12112_20_gram152_left.bind (run row12112Orientation.signs 23 0x92859582956292716598829672969286768372839172956286329271829672838632713282968673726386326532)) = box12112_20_gram153_run0 := by decide +kernel

private theorem box12112_20_gram153_run : box12112_20_gram152_left.bind (run row12112Orientation.signs 23 0x92859582956292716598829672969286768372839172956286329271829672838632713282968673726386326532) = box12112_20_gram153_run0 :=
  box12112_20_gram153_run0_eq

def box12112_20_gram153 : Tree 12 := .close 23 0x92859582956292716598829672969286768372839172956286329271829672838632713282968673726386326532
private theorem box12112_20_gram153_checked : box12112_20_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram152_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram153_run (by decide +kernel)

private def box12112_20_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram152_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_20_gram154_run0 : Option (Grid 12) := box12112_20_gram154_run0Rows.map Grid.ofRows
private theorem box12112_20_gram154_run0_eq : (box12112_20_gram152_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_20_gram154_run0 := by decide +kernel

private theorem box12112_20_gram154_run : box12112_20_gram152_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_20_gram154_run0 :=
  box12112_20_gram154_run0_eq

private def box12112_20_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram154_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram154_left : Option (Grid 12) := box12112_20_gram154_leftRows.map Grid.ofRows
private theorem box12112_20_gram154_left_eq : splitChild? row12112Orientation.signs box12112_20_gram154_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram154_left := by decide +kernel

private def box12112_20_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram154_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram154_right : Option (Grid 12) := box12112_20_gram154_rightRows.map Grid.ofRows
private theorem box12112_20_gram154_right_eq : splitChild? row12112Orientation.signs box12112_20_gram154_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram154_right := by decide +kernel

private def box12112_20_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram154_left.bind (run row12112Orientation.signs 8 0x98628632927182967296928676838632))).map Grid.toRows)
private def box12112_20_gram155_run0 : Option (Grid 12) := box12112_20_gram155_run0Rows.map Grid.ofRows
private theorem box12112_20_gram155_run0_eq : (box12112_20_gram154_left.bind (run row12112Orientation.signs 8 0x98628632927182967296928676838632)) = box12112_20_gram155_run0 := by decide +kernel

private theorem box12112_20_gram155_run : box12112_20_gram154_left.bind (run row12112Orientation.signs 8 0x98628632927182967296928676838632) = box12112_20_gram155_run0 :=
  box12112_20_gram155_run0_eq

def box12112_20_gram155 : Tree 12 := .close 8 0x98628632927182967296928676838632
private theorem box12112_20_gram155_checked : box12112_20_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram155_run (by decide +kernel)

private theorem box12112_20_gram156_run : box12112_20_gram154_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram154_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram154_right

private def box12112_20_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram154_right 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram156_left : Option (Grid 12) := box12112_20_gram156_leftRows.map Grid.ofRows
private theorem box12112_20_gram156_left_eq : splitChild? row12112Orientation.signs box12112_20_gram154_right 0 0 2 3 (64440156103779) false = box12112_20_gram156_left := by decide +kernel

private def box12112_20_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram154_right 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram156_right : Option (Grid 12) := box12112_20_gram156_rightRows.map Grid.ofRows
private theorem box12112_20_gram156_right_eq : splitChild? row12112Orientation.signs box12112_20_gram154_right 0 0 2 3 (64440156103779) true = box12112_20_gram156_right := by decide +kernel

private def box12112_20_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram156_left.bind (run row12112Orientation.signs 3 0x728381322130))).map Grid.toRows)
private def box12112_20_gram157_run0 : Option (Grid 12) := box12112_20_gram157_run0Rows.map Grid.ofRows
private theorem box12112_20_gram157_run0_eq : (box12112_20_gram156_left.bind (run row12112Orientation.signs 3 0x728381322130)) = box12112_20_gram157_run0 := by decide +kernel

private theorem box12112_20_gram157_run : box12112_20_gram156_left.bind (run row12112Orientation.signs 3 0x728381322130) = box12112_20_gram157_run0 :=
  box12112_20_gram157_run0_eq

private def box12112_20_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram157_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram157_left : Option (Grid 12) := box12112_20_gram157_leftRows.map Grid.ofRows
private theorem box12112_20_gram157_left_eq : splitChild? row12112Orientation.signs box12112_20_gram157_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram157_left := by decide +kernel

private def box12112_20_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram157_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram157_right : Option (Grid 12) := box12112_20_gram157_rightRows.map Grid.ofRows
private theorem box12112_20_gram157_right_eq : splitChild? row12112Orientation.signs box12112_20_gram157_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram157_right := by decide +kernel

private def box12112_20_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram157_left.bind (run row12112Orientation.signs 7 0x8296928686328296926393628632))).map Grid.toRows)
private def box12112_20_gram158_run0 : Option (Grid 12) := box12112_20_gram158_run0Rows.map Grid.ofRows
private theorem box12112_20_gram158_run0_eq : (box12112_20_gram157_left.bind (run row12112Orientation.signs 7 0x8296928686328296926393628632)) = box12112_20_gram158_run0 := by decide +kernel

private theorem box12112_20_gram158_run : box12112_20_gram157_left.bind (run row12112Orientation.signs 7 0x8296928686328296926393628632) = box12112_20_gram158_run0 :=
  box12112_20_gram158_run0_eq

def box12112_20_gram158 : Tree 12 := .close 7 0x8296928686328296926393628632
private theorem box12112_20_gram158_checked : box12112_20_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram158_run (by decide +kernel)

private def box12112_20_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram157_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032))).map Grid.toRows)
private def box12112_20_gram159_run0 : Option (Grid 12) := box12112_20_gram159_run0Rows.map Grid.ofRows
private theorem box12112_20_gram159_run0_eq : (box12112_20_gram157_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032)) = box12112_20_gram159_run0 := by decide +kernel

private theorem box12112_20_gram159_run : box12112_20_gram157_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032) = box12112_20_gram159_run0 :=
  box12112_20_gram159_run0_eq

private def box12112_20_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram159_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram159_left : Option (Grid 12) := box12112_20_gram159_leftRows.map Grid.ofRows
private theorem box12112_20_gram159_left_eq : splitChild? row12112Orientation.signs box12112_20_gram159_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram159_left := by decide +kernel

private def box12112_20_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram159_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram159_right : Option (Grid 12) := box12112_20_gram159_rightRows.map Grid.ofRows
private theorem box12112_20_gram159_right_eq : splitChild? row12112Orientation.signs box12112_20_gram159_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram159_right := by decide +kernel

private def box12112_20_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram159_left.bind (run row12112Orientation.signs 12 0x928692858692956286329271829672969286768372838632))).map Grid.toRows)
private def box12112_20_gram160_run0 : Option (Grid 12) := box12112_20_gram160_run0Rows.map Grid.ofRows
private theorem box12112_20_gram160_run0_eq : (box12112_20_gram159_left.bind (run row12112Orientation.signs 12 0x928692858692956286329271829672969286768372838632)) = box12112_20_gram160_run0 := by decide +kernel

private theorem box12112_20_gram160_run : box12112_20_gram159_left.bind (run row12112Orientation.signs 12 0x928692858692956286329271829672969286768372838632) = box12112_20_gram160_run0 :=
  box12112_20_gram160_run0_eq

def box12112_20_gram160 : Tree 12 := .close 12 0x928692858692956286329271829672969286768372838632
private theorem box12112_20_gram160_checked : box12112_20_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram160_run (by decide +kernel)

private def box12112_20_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram159_right.bind (run row12112Orientation.signs 28 0x8641869084908196908680638692849192719071619892869783918386929362905281327132703292719586928672837183816386328132))).map Grid.toRows)
private def box12112_20_gram161_run0 : Option (Grid 12) := box12112_20_gram161_run0Rows.map Grid.ofRows
private theorem box12112_20_gram161_run0_eq : (box12112_20_gram159_right.bind (run row12112Orientation.signs 28 0x8641869084908196908680638692849192719071619892869783918386929362905281327132703292719586928672837183816386328132)) = box12112_20_gram161_run0 := by decide +kernel

private theorem box12112_20_gram161_run : box12112_20_gram159_right.bind (run row12112Orientation.signs 28 0x8641869084908196908680638692849192719071619892869783918386929362905281327132703292719586928672837183816386328132) = box12112_20_gram161_run0 :=
  box12112_20_gram161_run0_eq

def box12112_20_gram161 : Tree 12 := .close 28 0x8641869084908196908680638692849192719071619892869783918386929362905281327132703292719586928672837183816386328132
private theorem box12112_20_gram161_checked : box12112_20_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram161_run (by decide +kernel)

def box12112_20_gram159 : Tree 12 := .split 9 0x927171329183867372639362653261326032 2 8 (-127490167093845) box12112_20_gram160 box12112_20_gram161
private theorem box12112_20_gram159_checked : box12112_20_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram159_run box12112_20_gram159_left_eq box12112_20_gram159_right_eq box12112_20_gram160_checked box12112_20_gram161_checked

def box12112_20_gram157 : Tree 12 := .split 3 0x728381322130 3 6 (-41812760623445) box12112_20_gram158 box12112_20_gram159
private theorem box12112_20_gram157_checked : box12112_20_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram157_run box12112_20_gram157_left_eq box12112_20_gram157_right_eq box12112_20_gram158_checked box12112_20_gram159_checked

private def box12112_20_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram156_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_20_gram162_run0 : Option (Grid 12) := box12112_20_gram162_run0Rows.map Grid.ofRows
private theorem box12112_20_gram162_run0_eq : (box12112_20_gram156_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_20_gram162_run0 := by decide +kernel

private theorem box12112_20_gram162_run : box12112_20_gram156_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_20_gram162_run0 :=
  box12112_20_gram162_run0_eq

def box12112_20_gram162 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_20_gram162_checked : box12112_20_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram162_run (by decide +kernel)

def box12112_20_gram156 : Tree 12 := .split 0 0x0 2 3 (64440156103779) box12112_20_gram157 box12112_20_gram162
private theorem box12112_20_gram156_checked : box12112_20_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram156_run box12112_20_gram156_left_eq box12112_20_gram156_right_eq box12112_20_gram157_checked box12112_20_gram162_checked

def box12112_20_gram154 : Tree 12 := .split 2 0x86736130 2 8 (-138943994674911) box12112_20_gram155 box12112_20_gram156
private theorem box12112_20_gram154_checked : box12112_20_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram154_run box12112_20_gram154_left_eq box12112_20_gram154_right_eq box12112_20_gram155_checked box12112_20_gram156_checked

def box12112_20_gram152 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-53692747327481) box12112_20_gram153 box12112_20_gram154
private theorem box12112_20_gram152_checked : box12112_20_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram152_run box12112_20_gram152_left_eq box12112_20_gram152_right_eq box12112_20_gram153_checked box12112_20_gram154_checked

def box12112_20_gram94 : Tree 12 := .split 0 0x0 2 3 (51095343690603) box12112_20_gram95 box12112_20_gram152
theorem box12112_20_gram94_checked : box12112_20_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram94_run box12112_20_gram94_left_eq box12112_20_gram94_right_eq box12112_20_gram95_checked box12112_20_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
