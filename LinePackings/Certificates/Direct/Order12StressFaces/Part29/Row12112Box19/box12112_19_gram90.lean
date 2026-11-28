module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_19_gram90_run : box12112_19_gram72_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram72_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram72_right

private def box12112_19_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram72_right 0 0 2 3 (50819758165927) false).map Grid.toRows)
private def box12112_19_gram90_left : Option (Grid 12) := box12112_19_gram90_leftRows.map Grid.ofRows
private theorem box12112_19_gram90_left_eq : splitChild? row12112Orientation.signs box12112_19_gram72_right 0 0 2 3 (50819758165927) false = box12112_19_gram90_left := by decide +kernel

private def box12112_19_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram72_right 0 0 2 3 (50819758165927) true).map Grid.toRows)
private def box12112_19_gram90_right : Option (Grid 12) := box12112_19_gram90_rightRows.map Grid.ofRows
private theorem box12112_19_gram90_right_eq : splitChild? row12112Orientation.signs box12112_19_gram72_right 0 0 2 3 (50819758165927) true = box12112_19_gram90_right := by decide +kernel

private def box12112_19_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram90_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_19_gram91_run0 : Option (Grid 12) := box12112_19_gram91_run0Rows.map Grid.ofRows
private theorem box12112_19_gram91_run0_eq : (box12112_19_gram90_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_19_gram91_run0 := by decide +kernel

private theorem box12112_19_gram91_run : box12112_19_gram90_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_19_gram91_run0 :=
  box12112_19_gram91_run0_eq

private def box12112_19_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram91_run0 0 0 3 6 (-54195792629854) false).map Grid.toRows)
private def box12112_19_gram91_left : Option (Grid 12) := box12112_19_gram91_leftRows.map Grid.ofRows
private theorem box12112_19_gram91_left_eq : splitChild? row12112Orientation.signs box12112_19_gram91_run0 0 0 3 6 (-54195792629854) false = box12112_19_gram91_left := by decide +kernel

private def box12112_19_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram91_run0 0 0 3 6 (-54195792629854) true).map Grid.toRows)
private def box12112_19_gram91_right : Option (Grid 12) := box12112_19_gram91_rightRows.map Grid.ofRows
private theorem box12112_19_gram91_right_eq : splitChild? row12112Orientation.signs box12112_19_gram91_run0 0 0 3 6 (-54195792629854) true = box12112_19_gram91_right := by decide +kernel

private def box12112_19_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram91_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_19_gram92_run0 : Option (Grid 12) := box12112_19_gram92_run0Rows.map Grid.ofRows
private theorem box12112_19_gram92_run0_eq : (box12112_19_gram91_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_19_gram92_run0 := by decide +kernel

private theorem box12112_19_gram92_run : box12112_19_gram91_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_19_gram92_run0 :=
  box12112_19_gram92_run0_eq

private def box12112_19_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram92_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram92_left : Option (Grid 12) := box12112_19_gram92_leftRows.map Grid.ofRows
private theorem box12112_19_gram92_left_eq : splitChild? row12112Orientation.signs box12112_19_gram92_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram92_left := by decide +kernel

private def box12112_19_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram92_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram92_right : Option (Grid 12) := box12112_19_gram92_rightRows.map Grid.ofRows
private theorem box12112_19_gram92_right_eq : splitChild? row12112Orientation.signs box12112_19_gram92_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram92_right := by decide +kernel

private def box12112_19_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram92_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram93_run0 : Option (Grid 12) := box12112_19_gram93_run0Rows.map Grid.ofRows
private theorem box12112_19_gram93_run0_eq : (box12112_19_gram92_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram93_run0 := by decide +kernel

private theorem box12112_19_gram93_run : box12112_19_gram92_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram93_run0 :=
  box12112_19_gram93_run0_eq

private def box12112_19_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram93_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram93_left : Option (Grid 12) := box12112_19_gram93_leftRows.map Grid.ofRows
private theorem box12112_19_gram93_left_eq : splitChild? row12112Orientation.signs box12112_19_gram93_run0 0 0 2 3 (37340539293347) false = box12112_19_gram93_left := by decide +kernel

private def box12112_19_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram93_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram93_right : Option (Grid 12) := box12112_19_gram93_rightRows.map Grid.ofRows
private theorem box12112_19_gram93_right_eq : splitChild? row12112Orientation.signs box12112_19_gram93_run0 0 0 2 3 (37340539293347) true = box12112_19_gram93_right := by decide +kernel

private def box12112_19_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram93_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_19_gram94_run0 : Option (Grid 12) := box12112_19_gram94_run0Rows.map Grid.ofRows
private theorem box12112_19_gram94_run0_eq : (box12112_19_gram93_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_19_gram94_run0 := by decide +kernel

private theorem box12112_19_gram94_run : box12112_19_gram93_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_19_gram94_run0 :=
  box12112_19_gram94_run0_eq

private def box12112_19_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram94_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram94_left : Option (Grid 12) := box12112_19_gram94_leftRows.map Grid.ofRows
private theorem box12112_19_gram94_left_eq : splitChild? row12112Orientation.signs box12112_19_gram94_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram94_left := by decide +kernel

private def box12112_19_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram94_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram94_right : Option (Grid 12) := box12112_19_gram94_rightRows.map Grid.ofRows
private theorem box12112_19_gram94_right_eq : splitChild? row12112Orientation.signs box12112_19_gram94_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram94_right := by decide +kernel

private def box12112_19_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram94_left.bind (run row12112Orientation.signs 10 0x5396958292719276928676838673726386326532))).map Grid.toRows)
private def box12112_19_gram95_run0 : Option (Grid 12) := box12112_19_gram95_run0Rows.map Grid.ofRows
private theorem box12112_19_gram95_run0_eq : (box12112_19_gram94_left.bind (run row12112Orientation.signs 10 0x5396958292719276928676838673726386326532)) = box12112_19_gram95_run0 := by decide +kernel

private theorem box12112_19_gram95_run : box12112_19_gram94_left.bind (run row12112Orientation.signs 10 0x5396958292719276928676838673726386326532) = box12112_19_gram95_run0 :=
  box12112_19_gram95_run0_eq

def box12112_19_gram95 : Tree 12 := .close 10 0x5396958292719276928676838673726386326532
private theorem box12112_19_gram95_checked : box12112_19_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram95_run (by decide +kernel)

private def box12112_19_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram94_right.bind (run row12112Orientation.signs 3 0x927186736532))).map Grid.toRows)
private def box12112_19_gram96_run0 : Option (Grid 12) := box12112_19_gram96_run0Rows.map Grid.ofRows
private theorem box12112_19_gram96_run0_eq : (box12112_19_gram94_right.bind (run row12112Orientation.signs 3 0x927186736532)) = box12112_19_gram96_run0 := by decide +kernel

private theorem box12112_19_gram96_run : box12112_19_gram94_right.bind (run row12112Orientation.signs 3 0x927186736532) = box12112_19_gram96_run0 :=
  box12112_19_gram96_run0_eq

private def box12112_19_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram96_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram96_left : Option (Grid 12) := box12112_19_gram96_leftRows.map Grid.ofRows
private theorem box12112_19_gram96_left_eq : splitChild? row12112Orientation.signs box12112_19_gram96_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram96_left := by decide +kernel

private def box12112_19_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram96_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram96_right : Option (Grid 12) := box12112_19_gram96_rightRows.map Grid.ofRows
private theorem box12112_19_gram96_right_eq : splitChild? row12112Orientation.signs box12112_19_gram96_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram96_right := by decide +kernel

private def box12112_19_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram96_left.bind (run row12112Orientation.signs 10 0x6395659395635396936595829271928672838632))).map Grid.toRows)
private def box12112_19_gram97_run0 : Option (Grid 12) := box12112_19_gram97_run0Rows.map Grid.ofRows
private theorem box12112_19_gram97_run0_eq : (box12112_19_gram96_left.bind (run row12112Orientation.signs 10 0x6395659395635396936595829271928672838632)) = box12112_19_gram97_run0 := by decide +kernel

private theorem box12112_19_gram97_run : box12112_19_gram96_left.bind (run row12112Orientation.signs 10 0x6395659395635396936595829271928672838632) = box12112_19_gram97_run0 :=
  box12112_19_gram97_run0_eq

def box12112_19_gram97 : Tree 12 := .close 10 0x6395659395635396936595829271928672838632
private theorem box12112_19_gram97_checked : box12112_19_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram96_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram97_run (by decide +kernel)

private def box12112_19_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram96_right.bind (run row12112Orientation.signs 9 0x928595636532938692869365958253828632))).map Grid.toRows)
private def box12112_19_gram98_run0 : Option (Grid 12) := box12112_19_gram98_run0Rows.map Grid.ofRows
private theorem box12112_19_gram98_run0_eq : (box12112_19_gram96_right.bind (run row12112Orientation.signs 9 0x928595636532938692869365958253828632)) = box12112_19_gram98_run0 := by decide +kernel

private theorem box12112_19_gram98_run : box12112_19_gram96_right.bind (run row12112Orientation.signs 9 0x928595636532938692869365958253828632) = box12112_19_gram98_run0 :=
  box12112_19_gram98_run0_eq

def box12112_19_gram98 : Tree 12 := .close 9 0x928595636532938692869365958253828632
private theorem box12112_19_gram98_checked : box12112_19_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram96_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram98_run (by decide +kernel)

def box12112_19_gram96 : Tree 12 := .split 3 0x927186736532 2 8 (-150100704149381) box12112_19_gram97 box12112_19_gram98
private theorem box12112_19_gram96_checked : box12112_19_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram96_run box12112_19_gram96_left_eq box12112_19_gram96_right_eq box12112_19_gram97_checked box12112_19_gram98_checked

def box12112_19_gram94 : Tree 12 := .split 1 0x2130 3 6 (-66090248758840) box12112_19_gram95 box12112_19_gram96
private theorem box12112_19_gram94_checked : box12112_19_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram94_run box12112_19_gram94_left_eq box12112_19_gram94_right_eq box12112_19_gram95_checked box12112_19_gram96_checked

private def box12112_19_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram93_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_19_gram99_run0 : Option (Grid 12) := box12112_19_gram99_run0Rows.map Grid.ofRows
private theorem box12112_19_gram99_run0_eq : (box12112_19_gram93_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_19_gram99_run0 := by decide +kernel

private theorem box12112_19_gram99_run : box12112_19_gram93_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_19_gram99_run0 :=
  box12112_19_gram99_run0_eq

def box12112_19_gram99 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_19_gram99_checked : box12112_19_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram93_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram99_run (by decide +kernel)

def box12112_19_gram93 : Tree 12 := .split 1 0x7283 2 3 (37340539293347) box12112_19_gram94 box12112_19_gram99
private theorem box12112_19_gram93_checked : box12112_19_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram93_run box12112_19_gram93_left_eq box12112_19_gram93_right_eq box12112_19_gram94_checked box12112_19_gram99_checked

private theorem box12112_19_gram100_run : box12112_19_gram92_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram92_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram92_right

private def box12112_19_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram92_right 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram100_left : Option (Grid 12) := box12112_19_gram100_leftRows.map Grid.ofRows
private theorem box12112_19_gram100_left_eq : splitChild? row12112Orientation.signs box12112_19_gram92_right 0 0 2 3 (37340539293347) false = box12112_19_gram100_left := by decide +kernel

private def box12112_19_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram92_right 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram100_right : Option (Grid 12) := box12112_19_gram100_rightRows.map Grid.ofRows
private theorem box12112_19_gram100_right_eq : splitChild? row12112Orientation.signs box12112_19_gram92_right 0 0 2 3 (37340539293347) true = box12112_19_gram100_right := by decide +kernel

private def box12112_19_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram100_left.bind (run row12112Orientation.signs 4 0x9271728353822130))).map Grid.toRows)
private def box12112_19_gram101_run0 : Option (Grid 12) := box12112_19_gram101_run0Rows.map Grid.ofRows
private theorem box12112_19_gram101_run0_eq : (box12112_19_gram100_left.bind (run row12112Orientation.signs 4 0x9271728353822130)) = box12112_19_gram101_run0 := by decide +kernel

private theorem box12112_19_gram101_run : box12112_19_gram100_left.bind (run row12112Orientation.signs 4 0x9271728353822130) = box12112_19_gram101_run0 :=
  box12112_19_gram101_run0_eq

private def box12112_19_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram101_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram101_left : Option (Grid 12) := box12112_19_gram101_leftRows.map Grid.ofRows
private theorem box12112_19_gram101_left_eq : splitChild? row12112Orientation.signs box12112_19_gram101_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram101_left := by decide +kernel

private def box12112_19_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram101_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram101_right : Option (Grid 12) := box12112_19_gram101_rightRows.map Grid.ofRows
private theorem box12112_19_gram101_right_eq : splitChild? row12112Orientation.signs box12112_19_gram101_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram101_right := by decide +kernel

private def box12112_19_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram101_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_19_gram102_run0 : Option (Grid 12) := box12112_19_gram102_run0Rows.map Grid.ofRows
private theorem box12112_19_gram102_run0_eq : (box12112_19_gram101_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_19_gram102_run0 := by decide +kernel

private theorem box12112_19_gram102_run : box12112_19_gram101_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_19_gram102_run0 :=
  box12112_19_gram102_run0_eq

def box12112_19_gram102 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_19_gram102_checked : box12112_19_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram101_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram102_run (by decide +kernel)

private def box12112_19_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram101_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37293629586b276768386326532))).map Grid.toRows)
private def box12112_19_gram103_run0 : Option (Grid 12) := box12112_19_gram103_run0Rows.map Grid.ofRows
private theorem box12112_19_gram103_run0_eq : (box12112_19_gram101_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37293629586b276768386326532)) = box12112_19_gram103_run0 := by decide +kernel

private theorem box12112_19_gram103_run : box12112_19_gram101_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37293629586b276768386326532) = box12112_19_gram103_run0 :=
  box12112_19_gram103_run0_eq

private def box12112_19_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram103_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram103_left : Option (Grid 12) := box12112_19_gram103_leftRows.map Grid.ofRows
private theorem box12112_19_gram103_left_eq : splitChild? row12112Orientation.signs box12112_19_gram103_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram103_left := by decide +kernel

private def box12112_19_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram103_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram103_right : Option (Grid 12) := box12112_19_gram103_rightRows.map Grid.ofRows
private theorem box12112_19_gram103_right_eq : splitChild? row12112Orientation.signs box12112_19_gram103_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram103_right := by decide +kernel

private def box12112_19_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram103_left.bind (run row12112Orientation.signs 7 0x9286927692857683956353828632))).map Grid.toRows)
private def box12112_19_gram104_run0 : Option (Grid 12) := box12112_19_gram104_run0Rows.map Grid.ofRows
private theorem box12112_19_gram104_run0_eq : (box12112_19_gram103_left.bind (run row12112Orientation.signs 7 0x9286927692857683956353828632)) = box12112_19_gram104_run0 := by decide +kernel

private theorem box12112_19_gram104_run : box12112_19_gram103_left.bind (run row12112Orientation.signs 7 0x9286927692857683956353828632) = box12112_19_gram104_run0 :=
  box12112_19_gram104_run0_eq

def box12112_19_gram104 : Tree 12 := .close 7 0x9286927692857683956353828632
private theorem box12112_19_gram104_checked : box12112_19_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram103_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram104_run (by decide +kernel)

private def box12112_19_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram103_right.bind (run row12112Orientation.signs 11 0x829692869276928576b37683728395635382b3728632))).map Grid.toRows)
private def box12112_19_gram105_run0 : Option (Grid 12) := box12112_19_gram105_run0Rows.map Grid.ofRows
private theorem box12112_19_gram105_run0_eq : (box12112_19_gram103_right.bind (run row12112Orientation.signs 11 0x829692869276928576b37683728395635382b3728632)) = box12112_19_gram105_run0 := by decide +kernel

private theorem box12112_19_gram105_run : box12112_19_gram103_right.bind (run row12112Orientation.signs 11 0x829692869276928576b37683728395635382b3728632) = box12112_19_gram105_run0 :=
  box12112_19_gram105_run0_eq

def box12112_19_gram105 : Tree 12 := .close 11 0x829692869276928576b37683728395635382b3728632
private theorem box12112_19_gram105_checked : box12112_19_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram105_run (by decide +kernel)

def box12112_19_gram103 : Tree 12 := .split 10 0xb263b372b263b37293629586b276768386326532 2 8 (-127148088925997) box12112_19_gram104 box12112_19_gram105
private theorem box12112_19_gram103_checked : box12112_19_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram103_run box12112_19_gram103_left_eq box12112_19_gram103_right_eq box12112_19_gram104_checked box12112_19_gram105_checked

def box12112_19_gram101 : Tree 12 := .split 4 0x9271728353822130 3 6 (-66090248758840) box12112_19_gram102 box12112_19_gram103
private theorem box12112_19_gram101_checked : box12112_19_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram100_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram101_run box12112_19_gram101_left_eq box12112_19_gram101_right_eq box12112_19_gram102_checked box12112_19_gram103_checked

private def box12112_19_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram100_right.bind (run row12112Orientation.signs 4 0x9271728386322130))).map Grid.toRows)
private def box12112_19_gram106_run0 : Option (Grid 12) := box12112_19_gram106_run0Rows.map Grid.ofRows
private theorem box12112_19_gram106_run0_eq : (box12112_19_gram100_right.bind (run row12112Orientation.signs 4 0x9271728386322130)) = box12112_19_gram106_run0 := by decide +kernel

private theorem box12112_19_gram106_run : box12112_19_gram100_right.bind (run row12112Orientation.signs 4 0x9271728386322130) = box12112_19_gram106_run0 :=
  box12112_19_gram106_run0_eq

private def box12112_19_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram106_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram106_left : Option (Grid 12) := box12112_19_gram106_leftRows.map Grid.ofRows
private theorem box12112_19_gram106_left_eq : splitChild? row12112Orientation.signs box12112_19_gram106_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram106_left := by decide +kernel

private def box12112_19_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram106_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram106_right : Option (Grid 12) := box12112_19_gram106_rightRows.map Grid.ofRows
private theorem box12112_19_gram106_right_eq : splitChild? row12112Orientation.signs box12112_19_gram106_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram106_right := by decide +kernel

private def box12112_19_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram106_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632))).map Grid.toRows)
private def box12112_19_gram107_run0 : Option (Grid 12) := box12112_19_gram107_run0Rows.map Grid.ofRows
private theorem box12112_19_gram107_run0_eq : (box12112_19_gram106_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632)) = box12112_19_gram107_run0 := by decide +kernel

private theorem box12112_19_gram107_run : box12112_19_gram106_left.bind (run row12112Orientation.signs 6 0x928692767683926393628632) = box12112_19_gram107_run0 :=
  box12112_19_gram107_run0_eq

def box12112_19_gram107 : Tree 12 := .close 6 0x928692767683926393628632
private theorem box12112_19_gram107_checked : box12112_19_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram107_run (by decide +kernel)

private def box12112_19_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram106_right.bind (run row12112Orientation.signs 13 0x9286927692857683956395826582538293628632829692639362))).map Grid.toRows)
private def box12112_19_gram108_run0 : Option (Grid 12) := box12112_19_gram108_run0Rows.map Grid.ofRows
private theorem box12112_19_gram108_run0_eq : (box12112_19_gram106_right.bind (run row12112Orientation.signs 13 0x9286927692857683956395826582538293628632829692639362)) = box12112_19_gram108_run0 := by decide +kernel

private theorem box12112_19_gram108_run : box12112_19_gram106_right.bind (run row12112Orientation.signs 13 0x9286927692857683956395826582538293628632829692639362) = box12112_19_gram108_run0 :=
  box12112_19_gram108_run0_eq

def box12112_19_gram108 : Tree 12 := .close 13 0x9286927692857683956395826582538293628632829692639362
private theorem box12112_19_gram108_checked : box12112_19_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram108_run (by decide +kernel)

def box12112_19_gram106 : Tree 12 := .split 4 0x9271728386322130 3 6 (-66090248758840) box12112_19_gram107 box12112_19_gram108
private theorem box12112_19_gram106_checked : box12112_19_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram106_run box12112_19_gram106_left_eq box12112_19_gram106_right_eq box12112_19_gram107_checked box12112_19_gram108_checked

def box12112_19_gram100 : Tree 12 := .split 0 0x0 2 3 (37340539293347) box12112_19_gram101 box12112_19_gram106
private theorem box12112_19_gram100_checked : box12112_19_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram100_run box12112_19_gram100_left_eq box12112_19_gram100_right_eq box12112_19_gram101_checked box12112_19_gram106_checked

def box12112_19_gram92 : Tree 12 := .split 2 0x86737263 2 8 (-138624396537689) box12112_19_gram93 box12112_19_gram100
private theorem box12112_19_gram92_checked : box12112_19_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram91_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram92_run box12112_19_gram92_left_eq box12112_19_gram92_right_eq box12112_19_gram93_checked box12112_19_gram100_checked

private def box12112_19_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram91_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_19_gram109_run0 : Option (Grid 12) := box12112_19_gram109_run0Rows.map Grid.ofRows
private theorem box12112_19_gram109_run0_eq : (box12112_19_gram91_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_19_gram109_run0 := by decide +kernel

private theorem box12112_19_gram109_run : box12112_19_gram91_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_19_gram109_run0 :=
  box12112_19_gram109_run0_eq

private def box12112_19_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram109_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram109_left : Option (Grid 12) := box12112_19_gram109_leftRows.map Grid.ofRows
private theorem box12112_19_gram109_left_eq : splitChild? row12112Orientation.signs box12112_19_gram109_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram109_left := by decide +kernel

private def box12112_19_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram109_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram109_right : Option (Grid 12) := box12112_19_gram109_rightRows.map Grid.ofRows
private theorem box12112_19_gram109_right_eq : splitChild? row12112Orientation.signs box12112_19_gram109_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram109_right := by decide +kernel

private theorem box12112_19_gram110_run : box12112_19_gram109_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram109_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram109_left

private def box12112_19_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram109_left 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram110_left : Option (Grid 12) := box12112_19_gram110_leftRows.map Grid.ofRows
private theorem box12112_19_gram110_left_eq : splitChild? row12112Orientation.signs box12112_19_gram109_left 0 0 2 3 (37340539293347) false = box12112_19_gram110_left := by decide +kernel

private def box12112_19_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram109_left 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram110_right : Option (Grid 12) := box12112_19_gram110_rightRows.map Grid.ofRows
private theorem box12112_19_gram110_right_eq : splitChild? row12112Orientation.signs box12112_19_gram109_left 0 0 2 3 (37340539293347) true = box12112_19_gram110_right := by decide +kernel

private def box12112_19_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram110_left.bind (run row12112Orientation.signs 4 0x7683516286522130))).map Grid.toRows)
private def box12112_19_gram111_run0 : Option (Grid 12) := box12112_19_gram111_run0Rows.map Grid.ofRows
private theorem box12112_19_gram111_run0_eq : (box12112_19_gram110_left.bind (run row12112Orientation.signs 4 0x7683516286522130)) = box12112_19_gram111_run0 := by decide +kernel

private theorem box12112_19_gram111_run : box12112_19_gram110_left.bind (run row12112Orientation.signs 4 0x7683516286522130) = box12112_19_gram111_run0 :=
  box12112_19_gram111_run0_eq

private def box12112_19_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram111_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram111_left : Option (Grid 12) := box12112_19_gram111_leftRows.map Grid.ofRows
private theorem box12112_19_gram111_left_eq : splitChild? row12112Orientation.signs box12112_19_gram111_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram111_left := by decide +kernel

private def box12112_19_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram111_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram111_right : Option (Grid 12) := box12112_19_gram111_rightRows.map Grid.ofRows
private theorem box12112_19_gram111_right_eq : splitChild? row12112Orientation.signs box12112_19_gram111_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram111_right := by decide +kernel

private def box12112_19_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram111_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_19_gram112_run0 : Option (Grid 12) := box12112_19_gram112_run0Rows.map Grid.ofRows
private theorem box12112_19_gram112_run0_eq : (box12112_19_gram111_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_19_gram112_run0 := by decide +kernel

private theorem box12112_19_gram112_run : box12112_19_gram111_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_19_gram112_run0 :=
  box12112_19_gram112_run0_eq

private def box12112_19_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram112_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram112_left : Option (Grid 12) := box12112_19_gram112_leftRows.map Grid.ofRows
private theorem box12112_19_gram112_left_eq : splitChild? row12112Orientation.signs box12112_19_gram112_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram112_left := by decide +kernel

private def box12112_19_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram112_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram112_right : Option (Grid 12) := box12112_19_gram112_rightRows.map Grid.ofRows
private theorem box12112_19_gram112_right_eq : splitChild? row12112Orientation.signs box12112_19_gram112_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram112_right := by decide +kernel

private def box12112_19_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram112_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_19_gram113_run0 : Option (Grid 12) := box12112_19_gram113_run0Rows.map Grid.ofRows
private theorem box12112_19_gram113_run0_eq : (box12112_19_gram112_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_19_gram113_run0 := by decide +kernel

private theorem box12112_19_gram113_run : box12112_19_gram112_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_19_gram113_run0 :=
  box12112_19_gram113_run0_eq

private def box12112_19_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram113_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram113_left : Option (Grid 12) := box12112_19_gram113_leftRows.map Grid.ofRows
private theorem box12112_19_gram113_left_eq : splitChild? row12112Orientation.signs box12112_19_gram113_run0 0 0 2 3 (30600929857057) false = box12112_19_gram113_left := by decide +kernel

private def box12112_19_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram113_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram113_right : Option (Grid 12) := box12112_19_gram113_rightRows.map Grid.ofRows
private theorem box12112_19_gram113_right_eq : splitChild? row12112Orientation.signs box12112_19_gram113_run0 0 0 2 3 (30600929857057) true = box12112_19_gram113_right := by decide +kernel

private def box12112_19_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram113_left.bind (run row12112Orientation.signs 13 0x3296928686939362928393629271927676837283917286322130))).map Grid.toRows)
private def box12112_19_gram114_run0 : Option (Grid 12) := box12112_19_gram114_run0Rows.map Grid.ofRows
private theorem box12112_19_gram114_run0_eq : (box12112_19_gram113_left.bind (run row12112Orientation.signs 13 0x3296928686939362928393629271927676837283917286322130)) = box12112_19_gram114_run0 := by decide +kernel

private theorem box12112_19_gram114_run : box12112_19_gram113_left.bind (run row12112Orientation.signs 13 0x3296928686939362928393629271927676837283917286322130) = box12112_19_gram114_run0 :=
  box12112_19_gram114_run0_eq

def box12112_19_gram114 : Tree 12 := .close 13 0x3296928686939362928393629271927676837283917286322130
private theorem box12112_19_gram114_checked : box12112_19_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram113_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram114_run (by decide +kernel)

private def box12112_19_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram113_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_19_gram115_run0 : Option (Grid 12) := box12112_19_gram115_run0Rows.map Grid.ofRows
private theorem box12112_19_gram115_run0_eq : (box12112_19_gram113_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_19_gram115_run0 := by decide +kernel

private theorem box12112_19_gram115_run : box12112_19_gram113_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_19_gram115_run0 :=
  box12112_19_gram115_run0_eq

def box12112_19_gram115 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_19_gram115_checked : box12112_19_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram113_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram115_run (by decide +kernel)

def box12112_19_gram113 : Tree 12 := .split 3 0x928672838632 2 3 (30600929857057) box12112_19_gram114 box12112_19_gram115
private theorem box12112_19_gram113_checked : box12112_19_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram113_run box12112_19_gram113_left_eq box12112_19_gram113_right_eq box12112_19_gram114_checked box12112_19_gram115_checked

private def box12112_19_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram112_right.bind (run row12112Orientation.signs 13 0x9862863282969263928392719365958291729286728365828632))).map Grid.toRows)
private def box12112_19_gram116_run0 : Option (Grid 12) := box12112_19_gram116_run0Rows.map Grid.ofRows
private theorem box12112_19_gram116_run0_eq : (box12112_19_gram112_right.bind (run row12112Orientation.signs 13 0x9862863282969263928392719365958291729286728365828632)) = box12112_19_gram116_run0 := by decide +kernel

private theorem box12112_19_gram116_run : box12112_19_gram112_right.bind (run row12112Orientation.signs 13 0x9862863282969263928392719365958291729286728365828632) = box12112_19_gram116_run0 :=
  box12112_19_gram116_run0_eq

def box12112_19_gram116 : Tree 12 := .close 13 0x9862863282969263928392719365958291729286728365828632
private theorem box12112_19_gram116_checked : box12112_19_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram116_run (by decide +kernel)

def box12112_19_gram112 : Tree 12 := .split 1 0x8673 2 8 (-150100704149381) box12112_19_gram113 box12112_19_gram116
private theorem box12112_19_gram112_checked : box12112_19_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram112_run box12112_19_gram112_left_eq box12112_19_gram112_right_eq box12112_19_gram113_checked box12112_19_gram116_checked

private def box12112_19_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram111_right.bind (run row12112Orientation.signs 4 0x7563865265326132))).map Grid.toRows)
private def box12112_19_gram117_run0 : Option (Grid 12) := box12112_19_gram117_run0Rows.map Grid.ofRows
private theorem box12112_19_gram117_run0_eq : (box12112_19_gram111_right.bind (run row12112Orientation.signs 4 0x7563865265326132)) = box12112_19_gram117_run0 := by decide +kernel

private theorem box12112_19_gram117_run : box12112_19_gram111_right.bind (run row12112Orientation.signs 4 0x7563865265326132) = box12112_19_gram117_run0 :=
  box12112_19_gram117_run0_eq

private def box12112_19_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram117_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram117_left : Option (Grid 12) := box12112_19_gram117_leftRows.map Grid.ofRows
private theorem box12112_19_gram117_left_eq : splitChild? row12112Orientation.signs box12112_19_gram117_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram117_left := by decide +kernel

private def box12112_19_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram117_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram117_right : Option (Grid 12) := box12112_19_gram117_rightRows.map Grid.ofRows
private theorem box12112_19_gram117_right_eq : splitChild? row12112Orientation.signs box12112_19_gram117_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram117_right := by decide +kernel

private def box12112_19_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram117_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram118_run0 : Option (Grid 12) := box12112_19_gram118_run0Rows.map Grid.ofRows
private theorem box12112_19_gram118_run0_eq : (box12112_19_gram117_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram118_run0 := by decide +kernel

private theorem box12112_19_gram118_run : box12112_19_gram117_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram118_run0 :=
  box12112_19_gram118_run0_eq

private def box12112_19_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram118_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram118_left : Option (Grid 12) := box12112_19_gram118_leftRows.map Grid.ofRows
private theorem box12112_19_gram118_left_eq : splitChild? row12112Orientation.signs box12112_19_gram118_run0 0 0 2 3 (30600929857057) false = box12112_19_gram118_left := by decide +kernel

private def box12112_19_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram118_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram118_right : Option (Grid 12) := box12112_19_gram118_rightRows.map Grid.ofRows
private theorem box12112_19_gram118_right_eq : splitChild? row12112Orientation.signs box12112_19_gram118_run0 0 0 2 3 (30600929857057) true = box12112_19_gram118_right := by decide +kernel

private def box12112_19_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram118_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5a194b263b3729172b532b132b263b163b372b263b372b263b3728132713251329286b27676837283816351635382863261322130))).map Grid.toRows)
private def box12112_19_gram119_run0 : Option (Grid 12) := box12112_19_gram119_run0Rows.map Grid.ofRows
private theorem box12112_19_gram119_run0_eq : (box12112_19_gram118_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5a194b263b3729172b532b132b263b163b372b263b372b263b3728132713251329286b27676837283816351635382863261322130)) = box12112_19_gram119_run0 := by decide +kernel

private def box12112_19_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram119_run0.bind (run row12112Orientation.signs 2 0x51baa1b8))).map Grid.toRows)
private def box12112_19_gram119_run32 : Option (Grid 12) := box12112_19_gram119_run32Rows.map Grid.ofRows
private theorem box12112_19_gram119_run32_eq : (box12112_19_gram119_run0.bind (run row12112Orientation.signs 2 0x51baa1b8)) = box12112_19_gram119_run32 := by decide +kernel

private theorem box12112_19_gram119_run : box12112_19_gram118_left.bind (run row12112Orientation.signs 34 0x51baa1b8a8b5b1a5b832b53251bab1a5a194b263b3729172b532b132b263b163b372b263b372b263b3728132713251329286b27676837283816351635382863261322130) = box12112_19_gram119_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1b8a8b5b1a5b832b53251bab1a5a194b263b3729172b532b132b263b163b372b263b372b263b3728132713251329286b27676837283816351635382863261322130 box12112_19_gram119_run0_eq (box12112_19_gram119_run32_eq)

def box12112_19_gram119 : Tree 12 := .close 34 0x51baa1b8a8b5b1a5b832b53251bab1a5a194b263b3729172b532b132b263b163b372b263b372b263b3728132713251329286b27676837283816351635382863261322130
private theorem box12112_19_gram119_checked : box12112_19_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram119_run (by decide +kernel)

private def box12112_19_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram118_right.bind (run row12112Orientation.signs 12 0x829692639362927192867285728391728632753271322130))).map Grid.toRows)
private def box12112_19_gram120_run0 : Option (Grid 12) := box12112_19_gram120_run0Rows.map Grid.ofRows
private theorem box12112_19_gram120_run0_eq : (box12112_19_gram118_right.bind (run row12112Orientation.signs 12 0x829692639362927192867285728391728632753271322130)) = box12112_19_gram120_run0 := by decide +kernel

private theorem box12112_19_gram120_run : box12112_19_gram118_right.bind (run row12112Orientation.signs 12 0x829692639362927192867285728391728632753271322130) = box12112_19_gram120_run0 :=
  box12112_19_gram120_run0_eq

def box12112_19_gram120 : Tree 12 := .close 12 0x829692639362927192867285728391728632753271322130
private theorem box12112_19_gram120_checked : box12112_19_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram120_run (by decide +kernel)

def box12112_19_gram118 : Tree 12 := .split 1 0x7283 2 3 (30600929857057) box12112_19_gram119 box12112_19_gram120
private theorem box12112_19_gram118_checked : box12112_19_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram118_run box12112_19_gram118_left_eq box12112_19_gram118_right_eq box12112_19_gram119_checked box12112_19_gram120_checked

private def box12112_19_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram117_right.bind (run row12112Orientation.signs 13 0xb263b372b263b1635163b37291729286b2767683728353828632))).map Grid.toRows)
private def box12112_19_gram121_run0 : Option (Grid 12) := box12112_19_gram121_run0Rows.map Grid.ofRows
private theorem box12112_19_gram121_run0_eq : (box12112_19_gram117_right.bind (run row12112Orientation.signs 13 0xb263b372b263b1635163b37291729286b2767683728353828632)) = box12112_19_gram121_run0 := by decide +kernel

private theorem box12112_19_gram121_run : box12112_19_gram117_right.bind (run row12112Orientation.signs 13 0xb263b372b263b1635163b37291729286b2767683728353828632) = box12112_19_gram121_run0 :=
  box12112_19_gram121_run0_eq

private def box12112_19_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram121_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram121_left : Option (Grid 12) := box12112_19_gram121_leftRows.map Grid.ofRows
private theorem box12112_19_gram121_left_eq : splitChild? row12112Orientation.signs box12112_19_gram121_run0 0 0 2 3 (30600929857057) false = box12112_19_gram121_left := by decide +kernel

private def box12112_19_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram121_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram121_right : Option (Grid 12) := box12112_19_gram121_rightRows.map Grid.ofRows
private theorem box12112_19_gram121_right_eq : splitChild? row12112Orientation.signs box12112_19_gram121_run0 0 0 2 3 (30600929857057) true = box12112_19_gram121_right := by decide +kernel

private def box12112_19_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram121_left.bind (run row12112Orientation.signs 24 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b832b53275326532b132713251327283b26381635382b37261322130))).map Grid.toRows)
private def box12112_19_gram122_run0 : Option (Grid 12) := box12112_19_gram122_run0Rows.map Grid.ofRows
private theorem box12112_19_gram122_run0_eq : (box12112_19_gram121_left.bind (run row12112Orientation.signs 24 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b832b53275326532b132713251327283b26381635382b37261322130)) = box12112_19_gram122_run0 := by decide +kernel

private theorem box12112_19_gram122_run : box12112_19_gram121_left.bind (run row12112Orientation.signs 24 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b832b53275326532b132713251327283b26381635382b37261322130) = box12112_19_gram122_run0 :=
  box12112_19_gram122_run0_eq

def box12112_19_gram122 : Tree 12 := .close 24 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372b832b53275326532b132713251327283b26381635382b37261322130
private theorem box12112_19_gram122_checked : box12112_19_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram121_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram122_run (by decide +kernel)

private def box12112_19_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram121_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_19_gram123_run0 : Option (Grid 12) := box12112_19_gram123_run0Rows.map Grid.ofRows
private theorem box12112_19_gram123_run0_eq : (box12112_19_gram121_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_19_gram123_run0 := by decide +kernel

private theorem box12112_19_gram123_run : box12112_19_gram121_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_19_gram123_run0 :=
  box12112_19_gram123_run0_eq

def box12112_19_gram123 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_19_gram123_checked : box12112_19_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram121_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram123_run (by decide +kernel)

def box12112_19_gram121 : Tree 12 := .split 13 0xb263b372b263b1635163b37291729286b2767683728353828632 2 3 (30600929857057) box12112_19_gram122 box12112_19_gram123
private theorem box12112_19_gram121_checked : box12112_19_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram117_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram121_run box12112_19_gram121_left_eq box12112_19_gram121_right_eq box12112_19_gram122_checked box12112_19_gram123_checked

def box12112_19_gram117 : Tree 12 := .split 4 0x7563865265326132 2 8 (-150100704149381) box12112_19_gram118 box12112_19_gram121
private theorem box12112_19_gram117_checked : box12112_19_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram117_run box12112_19_gram117_left_eq box12112_19_gram117_right_eq box12112_19_gram118_checked box12112_19_gram121_checked

def box12112_19_gram111 : Tree 12 := .split 4 0x7683516286522130 3 6 (-42301336500868) box12112_19_gram112 box12112_19_gram117
private theorem box12112_19_gram111_checked : box12112_19_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram111_run box12112_19_gram111_left_eq box12112_19_gram111_right_eq box12112_19_gram112_checked box12112_19_gram117_checked

private def box12112_19_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram110_right.bind (run row12112Orientation.signs 14 0x71329271728575327285753275217283516286328132613251322130))).map Grid.toRows)
private def box12112_19_gram124_run0 : Option (Grid 12) := box12112_19_gram124_run0Rows.map Grid.ofRows
private theorem box12112_19_gram124_run0_eq : (box12112_19_gram110_right.bind (run row12112Orientation.signs 14 0x71329271728575327285753275217283516286328132613251322130)) = box12112_19_gram124_run0 := by decide +kernel

private theorem box12112_19_gram124_run : box12112_19_gram110_right.bind (run row12112Orientation.signs 14 0x71329271728575327285753275217283516286328132613251322130) = box12112_19_gram124_run0 :=
  box12112_19_gram124_run0_eq

private def box12112_19_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram124_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram124_left : Option (Grid 12) := box12112_19_gram124_leftRows.map Grid.ofRows
private theorem box12112_19_gram124_left_eq : splitChild? row12112Orientation.signs box12112_19_gram124_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram124_left := by decide +kernel

private def box12112_19_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram124_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram124_right : Option (Grid 12) := box12112_19_gram124_rightRows.map Grid.ofRows
private theorem box12112_19_gram124_right_eq : splitChild? row12112Orientation.signs box12112_19_gram124_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram124_right := by decide +kernel

private def box12112_19_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram124_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_19_gram125_run0 : Option (Grid 12) := box12112_19_gram125_run0Rows.map Grid.ofRows
private theorem box12112_19_gram125_run0_eq : (box12112_19_gram124_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_19_gram125_run0 := by decide +kernel

private theorem box12112_19_gram125_run : box12112_19_gram124_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_19_gram125_run0 :=
  box12112_19_gram125_run0_eq

def box12112_19_gram125 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_19_gram125_checked : box12112_19_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram125_run (by decide +kernel)

private def box12112_19_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram124_right.bind (run row12112Orientation.signs 10 0x9263936292719286918386739362653261326032))).map Grid.toRows)
private def box12112_19_gram126_run0 : Option (Grid 12) := box12112_19_gram126_run0Rows.map Grid.ofRows
private theorem box12112_19_gram126_run0_eq : (box12112_19_gram124_right.bind (run row12112Orientation.signs 10 0x9263936292719286918386739362653261326032)) = box12112_19_gram126_run0 := by decide +kernel

private theorem box12112_19_gram126_run : box12112_19_gram124_right.bind (run row12112Orientation.signs 10 0x9263936292719286918386739362653261326032) = box12112_19_gram126_run0 :=
  box12112_19_gram126_run0_eq

private def box12112_19_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram126_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram126_left : Option (Grid 12) := box12112_19_gram126_leftRows.map Grid.ofRows
private theorem box12112_19_gram126_left_eq : splitChild? row12112Orientation.signs box12112_19_gram126_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram126_left := by decide +kernel

private def box12112_19_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram126_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram126_right : Option (Grid 12) := box12112_19_gram126_rightRows.map Grid.ofRows
private theorem box12112_19_gram126_right_eq : splitChild? row12112Orientation.signs box12112_19_gram126_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram126_right := by decide +kernel

private def box12112_19_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram126_left.bind (run row12112Orientation.signs 4 0x7196917676838632))).map Grid.toRows)
private def box12112_19_gram127_run0 : Option (Grid 12) := box12112_19_gram127_run0Rows.map Grid.ofRows
private theorem box12112_19_gram127_run0_eq : (box12112_19_gram126_left.bind (run row12112Orientation.signs 4 0x7196917676838632)) = box12112_19_gram127_run0 := by decide +kernel

private theorem box12112_19_gram127_run : box12112_19_gram126_left.bind (run row12112Orientation.signs 4 0x7196917676838632) = box12112_19_gram127_run0 :=
  box12112_19_gram127_run0_eq

def box12112_19_gram127 : Tree 12 := .close 4 0x7196917676838632
private theorem box12112_19_gram127_checked : box12112_19_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram127_run (by decide +kernel)

private def box12112_19_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram126_right.bind (run row12112Orientation.signs 32 0x8641869084906480619881969086408186906198819690869065918380638692958293628491907181969286819391838692936290627132703292867285508286528132))).map Grid.toRows)
private def box12112_19_gram128_run0 : Option (Grid 12) := box12112_19_gram128_run0Rows.map Grid.ofRows
private theorem box12112_19_gram128_run0_eq : (box12112_19_gram126_right.bind (run row12112Orientation.signs 32 0x8641869084906480619881969086408186906198819690869065918380638692958293628491907181969286819391838692936290627132703292867285508286528132)) = box12112_19_gram128_run0 := by decide +kernel

private def box12112_19_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram128_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_19_gram128_run32 : Option (Grid 12) := box12112_19_gram128_run32Rows.map Grid.ofRows
private theorem box12112_19_gram128_run32_eq : (box12112_19_gram128_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_19_gram128_run32 := by decide +kernel

private theorem box12112_19_gram128_run : box12112_19_gram126_right.bind (run row12112Orientation.signs 34 0x8641869084906480619881969086408186906198819690869065918380638692958293628491907181969286819391838692936290627132703292867285508286528132) = box12112_19_gram128_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869084906480619881969086408186906198819690869065918380638692958293628491907181969286819391838692936290627132703292867285508286528132 box12112_19_gram128_run0_eq (box12112_19_gram128_run32_eq)

def box12112_19_gram128 : Tree 12 := .close 34 0x8641869084906480619881969086408186906198819690869065918380638692958293628491907181969286819391838692936290627132703292867285508286528132
private theorem box12112_19_gram128_checked : box12112_19_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram128_run (by decide +kernel)

def box12112_19_gram126 : Tree 12 := .split 10 0x9263936292719286918386739362653261326032 2 8 (-150100704149381) box12112_19_gram127 box12112_19_gram128
private theorem box12112_19_gram126_checked : box12112_19_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram126_run box12112_19_gram126_left_eq box12112_19_gram126_right_eq box12112_19_gram127_checked box12112_19_gram128_checked

def box12112_19_gram124 : Tree 12 := .split 14 0x71329271728575327285753275217283516286328132613251322130 3 6 (-42301336500868) box12112_19_gram125 box12112_19_gram126
private theorem box12112_19_gram124_checked : box12112_19_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram124_run box12112_19_gram124_left_eq box12112_19_gram124_right_eq box12112_19_gram125_checked box12112_19_gram126_checked

def box12112_19_gram110 : Tree 12 := .split 0 0x0 2 3 (37340539293347) box12112_19_gram111 box12112_19_gram124
private theorem box12112_19_gram110_checked : box12112_19_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram110_run box12112_19_gram110_left_eq box12112_19_gram110_right_eq box12112_19_gram111_checked box12112_19_gram124_checked

private def box12112_19_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram109_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_19_gram129_run0 : Option (Grid 12) := box12112_19_gram129_run0Rows.map Grid.ofRows
private theorem box12112_19_gram129_run0_eq : (box12112_19_gram109_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_19_gram129_run0 := by decide +kernel

private theorem box12112_19_gram129_run : box12112_19_gram109_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_19_gram129_run0 :=
  box12112_19_gram129_run0_eq

private def box12112_19_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram129_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram129_left : Option (Grid 12) := box12112_19_gram129_leftRows.map Grid.ofRows
private theorem box12112_19_gram129_left_eq : splitChild? row12112Orientation.signs box12112_19_gram129_run0 0 0 2 3 (37340539293347) false = box12112_19_gram129_left := by decide +kernel

private def box12112_19_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram129_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram129_right : Option (Grid 12) := box12112_19_gram129_rightRows.map Grid.ofRows
private theorem box12112_19_gram129_right_eq : splitChild? row12112Orientation.signs box12112_19_gram129_run0 0 0 2 3 (37340539293347) true = box12112_19_gram129_right := by decide +kernel

private def box12112_19_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram129_left.bind (run row12112Orientation.signs 10 0xb276b16576837283816351635162863261322130))).map Grid.toRows)
private def box12112_19_gram130_run0 : Option (Grid 12) := box12112_19_gram130_run0Rows.map Grid.ofRows
private theorem box12112_19_gram130_run0_eq : (box12112_19_gram129_left.bind (run row12112Orientation.signs 10 0xb276b16576837283816351635162863261322130)) = box12112_19_gram130_run0 := by decide +kernel

private theorem box12112_19_gram130_run : box12112_19_gram129_left.bind (run row12112Orientation.signs 10 0xb276b16576837283816351635162863261322130) = box12112_19_gram130_run0 :=
  box12112_19_gram130_run0_eq

private def box12112_19_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram130_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram130_left : Option (Grid 12) := box12112_19_gram130_leftRows.map Grid.ofRows
private theorem box12112_19_gram130_left_eq : splitChild? row12112Orientation.signs box12112_19_gram130_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram130_left := by decide +kernel

private def box12112_19_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram130_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram130_right : Option (Grid 12) := box12112_19_gram130_rightRows.map Grid.ofRows
private theorem box12112_19_gram130_right_eq : splitChild? row12112Orientation.signs box12112_19_gram130_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram130_right := by decide +kernel

private def box12112_19_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram130_left.bind (run row12112Orientation.signs 12 0xb873b372b263b372b263b372b263b37293629286b263b372))).map Grid.toRows)
private def box12112_19_gram131_run0 : Option (Grid 12) := box12112_19_gram131_run0Rows.map Grid.ofRows
private theorem box12112_19_gram131_run0_eq : (box12112_19_gram130_left.bind (run row12112Orientation.signs 12 0xb873b372b263b372b263b372b263b37293629286b263b372)) = box12112_19_gram131_run0 := by decide +kernel

private theorem box12112_19_gram131_run : box12112_19_gram130_left.bind (run row12112Orientation.signs 12 0xb873b372b263b372b263b372b263b37293629286b263b372) = box12112_19_gram131_run0 :=
  box12112_19_gram131_run0_eq

private def box12112_19_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram131_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram131_left : Option (Grid 12) := box12112_19_gram131_leftRows.map Grid.ofRows
private theorem box12112_19_gram131_left_eq : splitChild? row12112Orientation.signs box12112_19_gram131_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram131_left := by decide +kernel

private def box12112_19_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram131_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram131_right : Option (Grid 12) := box12112_19_gram131_rightRows.map Grid.ofRows
private theorem box12112_19_gram131_right_eq : splitChild? row12112Orientation.signs box12112_19_gram131_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram131_right := by decide +kernel

private def box12112_19_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram131_left.bind (run row12112Orientation.signs 13 0x976276327296928576b39563b372936265329286728353828632))).map Grid.toRows)
private def box12112_19_gram132_run0 : Option (Grid 12) := box12112_19_gram132_run0Rows.map Grid.ofRows
private theorem box12112_19_gram132_run0_eq : (box12112_19_gram131_left.bind (run row12112Orientation.signs 13 0x976276327296928576b39563b372936265329286728353828632)) = box12112_19_gram132_run0 := by decide +kernel

private theorem box12112_19_gram132_run : box12112_19_gram131_left.bind (run row12112Orientation.signs 13 0x976276327296928576b39563b372936265329286728353828632) = box12112_19_gram132_run0 :=
  box12112_19_gram132_run0_eq

def box12112_19_gram132 : Tree 12 := .close 13 0x976276327296928576b39563b372936265329286728353828632
private theorem box12112_19_gram132_checked : box12112_19_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram131_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram132_run (by decide +kernel)

private def box12112_19_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram131_right.bind (run row12112Orientation.signs 13 0x328782967296927676b39263b3879286768392837283b8328632))).map Grid.toRows)
private def box12112_19_gram133_run0 : Option (Grid 12) := box12112_19_gram133_run0Rows.map Grid.ofRows
private theorem box12112_19_gram133_run0_eq : (box12112_19_gram131_right.bind (run row12112Orientation.signs 13 0x328782967296927676b39263b3879286768392837283b8328632)) = box12112_19_gram133_run0 := by decide +kernel

private theorem box12112_19_gram133_run : box12112_19_gram131_right.bind (run row12112Orientation.signs 13 0x328782967296927676b39263b3879286768392837283b8328632) = box12112_19_gram133_run0 :=
  box12112_19_gram133_run0_eq

def box12112_19_gram133 : Tree 12 := .close 13 0x328782967296927676b39263b3879286768392837283b8328632
private theorem box12112_19_gram133_checked : box12112_19_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram131_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram133_run (by decide +kernel)

def box12112_19_gram131 : Tree 12 := .split 12 0xb873b372b263b372b263b372b263b37293629286b263b372 2 8 (-127148088925997) box12112_19_gram132 box12112_19_gram133
private theorem box12112_19_gram131_checked : box12112_19_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram130_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram131_run box12112_19_gram131_left_eq box12112_19_gram131_right_eq box12112_19_gram132_checked box12112_19_gram133_checked

private def box12112_19_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram130_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372))).map Grid.toRows)
private def box12112_19_gram134_run0 : Option (Grid 12) := box12112_19_gram134_run0Rows.map Grid.ofRows
private theorem box12112_19_gram134_run0_eq : (box12112_19_gram130_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372)) = box12112_19_gram134_run0 := by decide +kernel

private theorem box12112_19_gram134_run : box12112_19_gram130_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372) = box12112_19_gram134_run0 :=
  box12112_19_gram134_run0_eq

private def box12112_19_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram134_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram134_left : Option (Grid 12) := box12112_19_gram134_leftRows.map Grid.ofRows
private theorem box12112_19_gram134_left_eq : splitChild? row12112Orientation.signs box12112_19_gram134_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram134_left := by decide +kernel

private def box12112_19_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram134_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram134_right : Option (Grid 12) := box12112_19_gram134_rightRows.map Grid.ofRows
private theorem box12112_19_gram134_right_eq : splitChild? row12112Orientation.signs box12112_19_gram134_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram134_right := by decide +kernel

private def box12112_19_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram134_left.bind (run row12112Orientation.signs 5 0xb3729286728353828632))).map Grid.toRows)
private def box12112_19_gram135_run0 : Option (Grid 12) := box12112_19_gram135_run0Rows.map Grid.ofRows
private theorem box12112_19_gram135_run0_eq : (box12112_19_gram134_left.bind (run row12112Orientation.signs 5 0xb3729286728353828632)) = box12112_19_gram135_run0 := by decide +kernel

private theorem box12112_19_gram135_run : box12112_19_gram134_left.bind (run row12112Orientation.signs 5 0xb3729286728353828632) = box12112_19_gram135_run0 :=
  box12112_19_gram135_run0_eq

private def box12112_19_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram135_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram135_left : Option (Grid 12) := box12112_19_gram135_leftRows.map Grid.ofRows
private theorem box12112_19_gram135_left_eq : splitChild? row12112Orientation.signs box12112_19_gram135_run0 0 0 2 3 (30600929857057) false = box12112_19_gram135_left := by decide +kernel

private def box12112_19_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram135_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram135_right : Option (Grid 12) := box12112_19_gram135_rightRows.map Grid.ofRows
private theorem box12112_19_gram135_right_eq : splitChild? row12112Orientation.signs box12112_19_gram135_run0 0 0 2 3 (30600929857057) true = box12112_19_gram135_right := by decide +kernel

private def box12112_19_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram135_left.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5a7b5b1a5b873b56351635382b53275326532b132813261322130))).map Grid.toRows)
private def box12112_19_gram136_run0 : Option (Grid 12) := box12112_19_gram136_run0Rows.map Grid.ofRows
private theorem box12112_19_gram136_run0_eq : (box12112_19_gram135_left.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5a7b5b1a5b873b56351635382b53275326532b132813261322130)) = box12112_19_gram136_run0 := by decide +kernel

private theorem box12112_19_gram136_run : box12112_19_gram135_left.bind (run row12112Orientation.signs 17 0x51baa1b8a187a8b5a7b5b1a5b873b56351635382b53275326532b132813261322130) = box12112_19_gram136_run0 :=
  box12112_19_gram136_run0_eq

def box12112_19_gram136 : Tree 12 := .close 17 0x51baa1b8a187a8b5a7b5b1a5b873b56351635382b53275326532b132813261322130
private theorem box12112_19_gram136_checked : box12112_19_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram135_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram136_run (by decide +kernel)

private def box12112_19_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram135_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391826532b132813251322130))).map Grid.toRows)
private def box12112_19_gram137_run0 : Option (Grid 12) := box12112_19_gram137_run0Rows.map Grid.ofRows
private theorem box12112_19_gram137_run0_eq : (box12112_19_gram135_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391826532b132813251322130)) = box12112_19_gram137_run0 := by decide +kernel

private theorem box12112_19_gram137_run : box12112_19_gram135_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391826532b132813251322130) = box12112_19_gram137_run0 :=
  box12112_19_gram137_run0_eq

def box12112_19_gram137 : Tree 12 := .close 9 0xb1a5a194b56391826532b132813251322130
private theorem box12112_19_gram137_checked : box12112_19_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram135_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram137_run (by decide +kernel)

def box12112_19_gram135 : Tree 12 := .split 5 0xb3729286728353828632 2 3 (30600929857057) box12112_19_gram136 box12112_19_gram137
private theorem box12112_19_gram135_checked : box12112_19_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram134_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram135_run box12112_19_gram135_left_eq box12112_19_gram135_right_eq box12112_19_gram136_checked box12112_19_gram137_checked

private def box12112_19_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram134_right.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563516375326532b1325132b3877283b8735382b372b8328132))).map Grid.toRows)
private def box12112_19_gram138_run0 : Option (Grid 12) := box12112_19_gram138_run0Rows.map Grid.ofRows
private theorem box12112_19_gram138_run0_eq : (box12112_19_gram134_right.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563516375326532b1325132b3877283b8735382b372b8328132)) = box12112_19_gram138_run0 := by decide +kernel

private theorem box12112_19_gram138_run : box12112_19_gram134_right.bind (run row12112Orientation.signs 19 0x51baa1b8a187a8b5a7b5b873b563516375326532b1325132b3877283b8735382b372b8328132) = box12112_19_gram138_run0 :=
  box12112_19_gram138_run0_eq

def box12112_19_gram138 : Tree 12 := .close 19 0x51baa1b8a187a8b5a7b5b873b563516375326532b1325132b3877283b8735382b372b8328132
private theorem box12112_19_gram138_checked : box12112_19_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram138_run (by decide +kernel)

def box12112_19_gram134 : Tree 12 := .split 6 0xb263b372b263b372b263b372 2 8 (-127148088925997) box12112_19_gram135 box12112_19_gram138
private theorem box12112_19_gram134_checked : box12112_19_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram130_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram134_run box12112_19_gram134_left_eq box12112_19_gram134_right_eq box12112_19_gram135_checked box12112_19_gram138_checked

def box12112_19_gram130 : Tree 12 := .split 10 0xb276b16576837283816351635162863261322130 3 6 (-42301336500868) box12112_19_gram131 box12112_19_gram134
private theorem box12112_19_gram130_checked : box12112_19_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram129_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram130_run box12112_19_gram130_left_eq box12112_19_gram130_right_eq box12112_19_gram131_checked box12112_19_gram134_checked

private def box12112_19_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram129_right.bind (run row12112Orientation.signs 10 0x9271918393629271713272835162813261322130))).map Grid.toRows)
private def box12112_19_gram139_run0 : Option (Grid 12) := box12112_19_gram139_run0Rows.map Grid.ofRows
private theorem box12112_19_gram139_run0_eq : (box12112_19_gram129_right.bind (run row12112Orientation.signs 10 0x9271918393629271713272835162813261322130)) = box12112_19_gram139_run0 := by decide +kernel

private theorem box12112_19_gram139_run : box12112_19_gram129_right.bind (run row12112Orientation.signs 10 0x9271918393629271713272835162813261322130) = box12112_19_gram139_run0 :=
  box12112_19_gram139_run0_eq

private def box12112_19_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram139_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram139_left : Option (Grid 12) := box12112_19_gram139_leftRows.map Grid.ofRows
private theorem box12112_19_gram139_left_eq : splitChild? row12112Orientation.signs box12112_19_gram139_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram139_left := by decide +kernel

private def box12112_19_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram139_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram139_right : Option (Grid 12) := box12112_19_gram139_rightRows.map Grid.ofRows
private theorem box12112_19_gram139_right_eq : splitChild? row12112Orientation.signs box12112_19_gram139_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram139_right := by decide +kernel

private def box12112_19_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram139_left.bind (run row12112Orientation.signs 32 0x92869285869295628652659882969286928595638652659895636598539895639582653265985398928595636532539895639582956293629286926386326532))).map Grid.toRows)
private def box12112_19_gram140_run0 : Option (Grid 12) := box12112_19_gram140_run0Rows.map Grid.ofRows
private theorem box12112_19_gram140_run0_eq : (box12112_19_gram139_left.bind (run row12112Orientation.signs 32 0x92869285869295628652659882969286928595638652659895636598539895639582653265985398928595636532539895639582956293629286926386326532)) = box12112_19_gram140_run0 := by decide +kernel

private theorem box12112_19_gram140_run : box12112_19_gram139_left.bind (run row12112Orientation.signs 32 0x92869285869295628652659882969286928595638652659895636598539895639582653265985398928595636532539895639582956293629286926386326532) = box12112_19_gram140_run0 :=
  box12112_19_gram140_run0_eq

def box12112_19_gram140 : Tree 12 := .close 32 0x92869285869295628652659882969286928595638652659895636598539895639582653265985398928595636532539895639582956293629286926386326532
private theorem box12112_19_gram140_checked : box12112_19_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram140_run (by decide +kernel)

private def box12112_19_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram139_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676838632b165816386526532))).map Grid.toRows)
private def box12112_19_gram141_run0 : Option (Grid 12) := box12112_19_gram141_run0Rows.map Grid.ofRows
private theorem box12112_19_gram141_run0_eq : (box12112_19_gram139_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676838632b165816386526532)) = box12112_19_gram141_run0 := by decide +kernel

private theorem box12112_19_gram141_run : box12112_19_gram139_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676838632b165816386526532) = box12112_19_gram141_run0 :=
  box12112_19_gram141_run0_eq

private def box12112_19_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram141_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram141_left : Option (Grid 12) := box12112_19_gram141_leftRows.map Grid.ofRows
private theorem box12112_19_gram141_left_eq : splitChild? row12112Orientation.signs box12112_19_gram141_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram141_left := by decide +kernel

private def box12112_19_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram141_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram141_right : Option (Grid 12) := box12112_19_gram141_rightRows.map Grid.ofRows
private theorem box12112_19_gram141_right_eq : splitChild? row12112Orientation.signs box12112_19_gram141_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram141_right := by decide +kernel

private def box12112_19_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram141_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b13272b1b32151bab1a5a194b563b263b372b172917265327132513292867283b2635382b3728632))).map Grid.toRows)
private def box12112_19_gram142_run0 : Option (Grid 12) := box12112_19_gram142_run0Rows.map Grid.ofRows
private theorem box12112_19_gram142_run0_eq : (box12112_19_gram141_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b13272b1b32151bab1a5a194b563b263b372b172917265327132513292867283b2635382b3728632)) = box12112_19_gram142_run0 := by decide +kernel

private theorem box12112_19_gram142_run : box12112_19_gram141_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372b13272b1b32151bab1a5a194b563b263b372b172917265327132513292867283b2635382b3728632) = box12112_19_gram142_run0 :=
  box12112_19_gram142_run0_eq

def box12112_19_gram142 : Tree 12 := .close 23 0xb1a5b563b372b13272b1b32151bab1a5a194b563b263b372b172917265327132513292867283b2635382b3728632
private theorem box12112_19_gram142_checked : box12112_19_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram142_run (by decide +kernel)

private def box12112_19_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram141_right.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a194b563b2639182b372b17265327132513292867283b2635382b37286328132))).map Grid.toRows)
private def box12112_19_gram143_run0 : Option (Grid 12) := box12112_19_gram143_run0Rows.map Grid.ofRows
private theorem box12112_19_gram143_run0_eq : (box12112_19_gram141_right.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a194b563b2639182b372b17265327132513292867283b2635382b37286328132)) = box12112_19_gram143_run0 := by decide +kernel

private theorem box12112_19_gram143_run : box12112_19_gram141_right.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a194b563b2639182b372b17265327132513292867283b2635382b37286328132) = box12112_19_gram143_run0 :=
  box12112_19_gram143_run0_eq

def box12112_19_gram143 : Tree 12 := .close 21 0x217371b272b1b271b1a5a194b563b2639182b372b17265327132513292867283b2635382b37286328132
private theorem box12112_19_gram143_checked : box12112_19_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram143_run (by decide +kernel)

def box12112_19_gram141 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b27676838632b165816386526532 2 8 (-127148088925997) box12112_19_gram142 box12112_19_gram143
private theorem box12112_19_gram141_checked : box12112_19_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram141_run box12112_19_gram141_left_eq box12112_19_gram141_right_eq box12112_19_gram142_checked box12112_19_gram143_checked

def box12112_19_gram139 : Tree 12 := .split 10 0x9271918393629271713272835162813261322130 3 6 (-42301336500868) box12112_19_gram140 box12112_19_gram141
private theorem box12112_19_gram139_checked : box12112_19_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram129_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram139_run box12112_19_gram139_left_eq box12112_19_gram139_right_eq box12112_19_gram140_checked box12112_19_gram141_checked

def box12112_19_gram129 : Tree 12 := .split 1 0x8652 2 3 (37340539293347) box12112_19_gram130 box12112_19_gram139
private theorem box12112_19_gram129_checked : box12112_19_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram129_run box12112_19_gram129_left_eq box12112_19_gram129_right_eq box12112_19_gram130_checked box12112_19_gram139_checked

def box12112_19_gram109 : Tree 12 := .split 3 0x726365326130 2 8 (-138624396537689) box12112_19_gram110 box12112_19_gram129
private theorem box12112_19_gram109_checked : box12112_19_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram109_run box12112_19_gram109_left_eq box12112_19_gram109_right_eq box12112_19_gram110_checked box12112_19_gram129_checked

def box12112_19_gram91 : Tree 12 := .split 1 0x6032 3 6 (-54195792629854) box12112_19_gram92 box12112_19_gram109
private theorem box12112_19_gram91_checked : box12112_19_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram91_run box12112_19_gram91_left_eq box12112_19_gram91_right_eq box12112_19_gram92_checked box12112_19_gram109_checked

private def box12112_19_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_19_gram144_run0 : Option (Grid 12) := box12112_19_gram144_run0Rows.map Grid.ofRows
private theorem box12112_19_gram144_run0_eq : (box12112_19_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_19_gram144_run0 := by decide +kernel

private theorem box12112_19_gram144_run : box12112_19_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_19_gram144_run0 :=
  box12112_19_gram144_run0_eq

private def box12112_19_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram144_run0 0 0 3 6 (-54195792629854) false).map Grid.toRows)
private def box12112_19_gram144_left : Option (Grid 12) := box12112_19_gram144_leftRows.map Grid.ofRows
private theorem box12112_19_gram144_left_eq : splitChild? row12112Orientation.signs box12112_19_gram144_run0 0 0 3 6 (-54195792629854) false = box12112_19_gram144_left := by decide +kernel

private def box12112_19_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram144_run0 0 0 3 6 (-54195792629854) true).map Grid.toRows)
private def box12112_19_gram144_right : Option (Grid 12) := box12112_19_gram144_rightRows.map Grid.ofRows
private theorem box12112_19_gram144_right_eq : splitChild? row12112Orientation.signs box12112_19_gram144_run0 0 0 3 6 (-54195792629854) true = box12112_19_gram144_right := by decide +kernel

private def box12112_19_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram144_left.bind (run row12112Orientation.signs 21 0x928595629271659882967296928676837283958295628632927182968632713282968673726386326532))).map Grid.toRows)
private def box12112_19_gram145_run0 : Option (Grid 12) := box12112_19_gram145_run0Rows.map Grid.ofRows
private theorem box12112_19_gram145_run0_eq : (box12112_19_gram144_left.bind (run row12112Orientation.signs 21 0x928595629271659882967296928676837283958295628632927182968632713282968673726386326532)) = box12112_19_gram145_run0 := by decide +kernel

private theorem box12112_19_gram145_run : box12112_19_gram144_left.bind (run row12112Orientation.signs 21 0x928595629271659882967296928676837283958295628632927182968632713282968673726386326532) = box12112_19_gram145_run0 :=
  box12112_19_gram145_run0_eq

def box12112_19_gram145 : Tree 12 := .close 21 0x928595629271659882967296928676837283958295628632927182968632713282968673726386326532
private theorem box12112_19_gram145_checked : box12112_19_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram145_run (by decide +kernel)

private def box12112_19_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram144_right.bind (run row12112Orientation.signs 5 0x51208673506365326130))).map Grid.toRows)
private def box12112_19_gram146_run0 : Option (Grid 12) := box12112_19_gram146_run0Rows.map Grid.ofRows
private theorem box12112_19_gram146_run0_eq : (box12112_19_gram144_right.bind (run row12112Orientation.signs 5 0x51208673506365326130)) = box12112_19_gram146_run0 := by decide +kernel

private theorem box12112_19_gram146_run : box12112_19_gram144_right.bind (run row12112Orientation.signs 5 0x51208673506365326130) = box12112_19_gram146_run0 :=
  box12112_19_gram146_run0_eq

private def box12112_19_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram146_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram146_left : Option (Grid 12) := box12112_19_gram146_leftRows.map Grid.ofRows
private theorem box12112_19_gram146_left_eq : splitChild? row12112Orientation.signs box12112_19_gram146_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram146_left := by decide +kernel

private def box12112_19_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram146_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram146_right : Option (Grid 12) := box12112_19_gram146_rightRows.map Grid.ofRows
private theorem box12112_19_gram146_right_eq : splitChild? row12112Orientation.signs box12112_19_gram146_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram146_right := by decide +kernel

private def box12112_19_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram146_left.bind (run row12112Orientation.signs 8 0x98628632927182967296928676838632))).map Grid.toRows)
private def box12112_19_gram147_run0 : Option (Grid 12) := box12112_19_gram147_run0Rows.map Grid.ofRows
private theorem box12112_19_gram147_run0_eq : (box12112_19_gram146_left.bind (run row12112Orientation.signs 8 0x98628632927182967296928676838632)) = box12112_19_gram147_run0 := by decide +kernel

private theorem box12112_19_gram147_run : box12112_19_gram146_left.bind (run row12112Orientation.signs 8 0x98628632927182967296928676838632) = box12112_19_gram147_run0 :=
  box12112_19_gram147_run0_eq

def box12112_19_gram147 : Tree 12 := .close 8 0x98628632927182967296928676838632
private theorem box12112_19_gram147_checked : box12112_19_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram147_run (by decide +kernel)

private theorem box12112_19_gram148_run : box12112_19_gram146_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram146_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram146_right

private def box12112_19_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram146_right 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram148_left : Option (Grid 12) := box12112_19_gram148_leftRows.map Grid.ofRows
private theorem box12112_19_gram148_left_eq : splitChild? row12112Orientation.signs box12112_19_gram146_right 0 0 2 3 (64298977038506) false = box12112_19_gram148_left := by decide +kernel

private def box12112_19_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram146_right 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram148_right : Option (Grid 12) := box12112_19_gram148_rightRows.map Grid.ofRows
private theorem box12112_19_gram148_right_eq : splitChild? row12112Orientation.signs box12112_19_gram146_right 0 0 2 3 (64298977038506) true = box12112_19_gram148_right := by decide +kernel

private def box12112_19_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram148_left.bind (run row12112Orientation.signs 6 0x728381528132513292712130))).map Grid.toRows)
private def box12112_19_gram149_run0 : Option (Grid 12) := box12112_19_gram149_run0Rows.map Grid.ofRows
private theorem box12112_19_gram149_run0_eq : (box12112_19_gram148_left.bind (run row12112Orientation.signs 6 0x728381528132513292712130)) = box12112_19_gram149_run0 := by decide +kernel

private theorem box12112_19_gram149_run : box12112_19_gram148_left.bind (run row12112Orientation.signs 6 0x728381528132513292712130) = box12112_19_gram149_run0 :=
  box12112_19_gram149_run0_eq

private def box12112_19_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram149_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram149_left : Option (Grid 12) := box12112_19_gram149_leftRows.map Grid.ofRows
private theorem box12112_19_gram149_left_eq : splitChild? row12112Orientation.signs box12112_19_gram149_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram149_left := by decide +kernel

private def box12112_19_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram149_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram149_right : Option (Grid 12) := box12112_19_gram149_rightRows.map Grid.ofRows
private theorem box12112_19_gram149_right_eq : splitChild? row12112Orientation.signs box12112_19_gram149_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram149_right := by decide +kernel

private def box12112_19_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram149_left.bind (run row12112Orientation.signs 7 0x8296928686328296926393628632))).map Grid.toRows)
private def box12112_19_gram150_run0 : Option (Grid 12) := box12112_19_gram150_run0Rows.map Grid.ofRows
private theorem box12112_19_gram150_run0_eq : (box12112_19_gram149_left.bind (run row12112Orientation.signs 7 0x8296928686328296926393628632)) = box12112_19_gram150_run0 := by decide +kernel

private theorem box12112_19_gram150_run : box12112_19_gram149_left.bind (run row12112Orientation.signs 7 0x8296928686328296926393628632) = box12112_19_gram150_run0 :=
  box12112_19_gram150_run0_eq

def box12112_19_gram150 : Tree 12 := .close 7 0x8296928686328296926393628632
private theorem box12112_19_gram150_checked : box12112_19_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram150_run (by decide +kernel)

private def box12112_19_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram149_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032))).map Grid.toRows)
private def box12112_19_gram151_run0 : Option (Grid 12) := box12112_19_gram151_run0Rows.map Grid.ofRows
private theorem box12112_19_gram151_run0_eq : (box12112_19_gram149_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032)) = box12112_19_gram151_run0 := by decide +kernel

private theorem box12112_19_gram151_run : box12112_19_gram149_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032) = box12112_19_gram151_run0 :=
  box12112_19_gram151_run0_eq

private def box12112_19_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram151_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram151_left : Option (Grid 12) := box12112_19_gram151_leftRows.map Grid.ofRows
private theorem box12112_19_gram151_left_eq : splitChild? row12112Orientation.signs box12112_19_gram151_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram151_left := by decide +kernel

private def box12112_19_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram151_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram151_right : Option (Grid 12) := box12112_19_gram151_rightRows.map Grid.ofRows
private theorem box12112_19_gram151_right_eq : splitChild? row12112Orientation.signs box12112_19_gram151_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram151_right := by decide +kernel

private def box12112_19_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram151_left.bind (run row12112Orientation.signs 14 0x92869285869295628632927182967296928676837283918386328132))).map Grid.toRows)
private def box12112_19_gram152_run0 : Option (Grid 12) := box12112_19_gram152_run0Rows.map Grid.ofRows
private theorem box12112_19_gram152_run0_eq : (box12112_19_gram151_left.bind (run row12112Orientation.signs 14 0x92869285869295628632927182967296928676837283918386328132)) = box12112_19_gram152_run0 := by decide +kernel

private theorem box12112_19_gram152_run : box12112_19_gram151_left.bind (run row12112Orientation.signs 14 0x92869285869295628632927182967296928676837283918386328132) = box12112_19_gram152_run0 :=
  box12112_19_gram152_run0_eq

def box12112_19_gram152 : Tree 12 := .close 14 0x92869285869295628632927182967296928676837283918386328132
private theorem box12112_19_gram152_checked : box12112_19_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram152_run (by decide +kernel)

private def box12112_19_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram151_right.bind (run row12112Orientation.signs 32 0x8421849042974296819692869186908640866194978374836483869293628032849143919271907181969286918380638692936290527132703292716198928672839183718386328132))).map Grid.toRows)
private def box12112_19_gram153_run0 : Option (Grid 12) := box12112_19_gram153_run0Rows.map Grid.ofRows
private theorem box12112_19_gram153_run0_eq : (box12112_19_gram151_right.bind (run row12112Orientation.signs 32 0x8421849042974296819692869186908640866194978374836483869293628032849143919271907181969286918380638692936290527132703292716198928672839183718386328132)) = box12112_19_gram153_run0 := by decide +kernel

private def box12112_19_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram153_run0.bind (run row12112Orientation.signs 5 0x84218490429742968196))).map Grid.toRows)
private def box12112_19_gram153_run32 : Option (Grid 12) := box12112_19_gram153_run32Rows.map Grid.ofRows
private theorem box12112_19_gram153_run32_eq : (box12112_19_gram153_run0.bind (run row12112Orientation.signs 5 0x84218490429742968196)) = box12112_19_gram153_run32 := by decide +kernel

private theorem box12112_19_gram153_run : box12112_19_gram151_right.bind (run row12112Orientation.signs 37 0x8421849042974296819692869186908640866194978374836483869293628032849143919271907181969286918380638692936290527132703292716198928672839183718386328132) = box12112_19_gram153_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8421849042974296819692869186908640866194978374836483869293628032849143919271907181969286918380638692936290527132703292716198928672839183718386328132 box12112_19_gram153_run0_eq (box12112_19_gram153_run32_eq)

def box12112_19_gram153 : Tree 12 := .close 37 0x8421849042974296819692869186908640866194978374836483869293628032849143919271907181969286918380638692936290527132703292716198928672839183718386328132
private theorem box12112_19_gram153_checked : box12112_19_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram153_run (by decide +kernel)

def box12112_19_gram151 : Tree 12 := .split 9 0x927171329183867372639362653261326032 2 8 (-127148088925997) box12112_19_gram152 box12112_19_gram153
private theorem box12112_19_gram151_checked : box12112_19_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram151_run box12112_19_gram151_left_eq box12112_19_gram151_right_eq box12112_19_gram152_checked box12112_19_gram153_checked

def box12112_19_gram149 : Tree 12 := .split 6 0x728381528132513292712130 3 6 (-42301336500868) box12112_19_gram150 box12112_19_gram151
private theorem box12112_19_gram149_checked : box12112_19_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram148_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram149_run box12112_19_gram149_left_eq box12112_19_gram149_right_eq box12112_19_gram150_checked box12112_19_gram151_checked

private def box12112_19_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram148_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_19_gram154_run0 : Option (Grid 12) := box12112_19_gram154_run0Rows.map Grid.ofRows
private theorem box12112_19_gram154_run0_eq : (box12112_19_gram148_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_19_gram154_run0 := by decide +kernel

private theorem box12112_19_gram154_run : box12112_19_gram148_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_19_gram154_run0 :=
  box12112_19_gram154_run0_eq

def box12112_19_gram154 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_19_gram154_checked : box12112_19_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram154_run (by decide +kernel)

def box12112_19_gram148 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram149 box12112_19_gram154
private theorem box12112_19_gram148_checked : box12112_19_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram148_run box12112_19_gram148_left_eq box12112_19_gram148_right_eq box12112_19_gram149_checked box12112_19_gram154_checked

def box12112_19_gram146 : Tree 12 := .split 5 0x51208673506365326130 2 8 (-138624396537689) box12112_19_gram147 box12112_19_gram148
private theorem box12112_19_gram146_checked : box12112_19_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram146_run box12112_19_gram146_left_eq box12112_19_gram146_right_eq box12112_19_gram147_checked box12112_19_gram148_checked

def box12112_19_gram144 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-54195792629854) box12112_19_gram145 box12112_19_gram146
private theorem box12112_19_gram144_checked : box12112_19_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram144_run box12112_19_gram144_left_eq box12112_19_gram144_right_eq box12112_19_gram145_checked box12112_19_gram146_checked

def box12112_19_gram90 : Tree 12 := .split 0 0x0 2 3 (50819758165927) box12112_19_gram91 box12112_19_gram144
theorem box12112_19_gram90_checked : box12112_19_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram72_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram90_run box12112_19_gram90_left_eq box12112_19_gram90_right_eq box12112_19_gram91_checked box12112_19_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
