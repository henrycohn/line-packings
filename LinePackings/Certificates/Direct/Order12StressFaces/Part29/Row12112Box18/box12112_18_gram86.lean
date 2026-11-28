module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_18_gram86_run : box12112_18_gram70_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram70_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram70_right

private def box12112_18_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram70_right 0 0 2 3 (50543171645467) false).map Grid.toRows)
private def box12112_18_gram86_left : Option (Grid 12) := box12112_18_gram86_leftRows.map Grid.ofRows
private theorem box12112_18_gram86_left_eq : splitChild? row12112Orientation.signs box12112_18_gram70_right 0 0 2 3 (50543171645467) false = box12112_18_gram86_left := by decide +kernel

private def box12112_18_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram70_right 0 0 2 3 (50543171645467) true).map Grid.toRows)
private def box12112_18_gram86_right : Option (Grid 12) := box12112_18_gram86_rightRows.map Grid.ofRows
private theorem box12112_18_gram86_right_eq : splitChild? row12112Orientation.signs box12112_18_gram70_right 0 0 2 3 (50543171645467) true = box12112_18_gram86_right := by decide +kernel

private def box12112_18_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram86_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_18_gram87_run0 : Option (Grid 12) := box12112_18_gram87_run0Rows.map Grid.ofRows
private theorem box12112_18_gram87_run0_eq : (box12112_18_gram86_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_18_gram87_run0 := by decide +kernel

private theorem box12112_18_gram87_run : box12112_18_gram86_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_18_gram87_run0 :=
  box12112_18_gram87_run0_eq

private def box12112_18_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram87_run0 0 0 3 6 (-54697365799326) false).map Grid.toRows)
private def box12112_18_gram87_left : Option (Grid 12) := box12112_18_gram87_leftRows.map Grid.ofRows
private theorem box12112_18_gram87_left_eq : splitChild? row12112Orientation.signs box12112_18_gram87_run0 0 0 3 6 (-54697365799326) false = box12112_18_gram87_left := by decide +kernel

private def box12112_18_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram87_run0 0 0 3 6 (-54697365799326) true).map Grid.toRows)
private def box12112_18_gram87_right : Option (Grid 12) := box12112_18_gram87_rightRows.map Grid.ofRows
private theorem box12112_18_gram87_right_eq : splitChild? row12112Orientation.signs box12112_18_gram87_run0 0 0 3 6 (-54697365799326) true = box12112_18_gram87_right := by decide +kernel

private def box12112_18_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram87_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_18_gram88_run0 : Option (Grid 12) := box12112_18_gram88_run0Rows.map Grid.ofRows
private theorem box12112_18_gram88_run0_eq : (box12112_18_gram87_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_18_gram88_run0 := by decide +kernel

private theorem box12112_18_gram88_run : box12112_18_gram87_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_18_gram88_run0 :=
  box12112_18_gram88_run0_eq

private def box12112_18_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram88_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram88_left : Option (Grid 12) := box12112_18_gram88_leftRows.map Grid.ofRows
private theorem box12112_18_gram88_left_eq : splitChild? row12112Orientation.signs box12112_18_gram88_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram88_left := by decide +kernel

private def box12112_18_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram88_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram88_right : Option (Grid 12) := box12112_18_gram88_rightRows.map Grid.ofRows
private theorem box12112_18_gram88_right_eq : splitChild? row12112Orientation.signs box12112_18_gram88_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram88_right := by decide +kernel

private def box12112_18_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram88_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_18_gram89_run0 : Option (Grid 12) := box12112_18_gram89_run0Rows.map Grid.ofRows
private theorem box12112_18_gram89_run0_eq : (box12112_18_gram88_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_18_gram89_run0 := by decide +kernel

private theorem box12112_18_gram89_run : box12112_18_gram88_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_18_gram89_run0 :=
  box12112_18_gram89_run0_eq

private def box12112_18_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram89_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram89_left : Option (Grid 12) := box12112_18_gram89_leftRows.map Grid.ofRows
private theorem box12112_18_gram89_left_eq : splitChild? row12112Orientation.signs box12112_18_gram89_run0 0 0 2 3 (36930289253690) false = box12112_18_gram89_left := by decide +kernel

private def box12112_18_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram89_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram89_right : Option (Grid 12) := box12112_18_gram89_rightRows.map Grid.ofRows
private theorem box12112_18_gram89_right_eq : splitChild? row12112Orientation.signs box12112_18_gram89_run0 0 0 2 3 (36930289253690) true = box12112_18_gram89_right := by decide +kernel

private def box12112_18_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram89_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_18_gram90_run0 : Option (Grid 12) := box12112_18_gram90_run0Rows.map Grid.ofRows
private theorem box12112_18_gram90_run0_eq : (box12112_18_gram89_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_18_gram90_run0 := by decide +kernel

private theorem box12112_18_gram90_run : box12112_18_gram89_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_18_gram90_run0 :=
  box12112_18_gram90_run0_eq

private def box12112_18_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram90_run0 0 0 3 6 (-66606224438131) false).map Grid.toRows)
private def box12112_18_gram90_left : Option (Grid 12) := box12112_18_gram90_leftRows.map Grid.ofRows
private theorem box12112_18_gram90_left_eq : splitChild? row12112Orientation.signs box12112_18_gram90_run0 0 0 3 6 (-66606224438131) false = box12112_18_gram90_left := by decide +kernel

private def box12112_18_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram90_run0 0 0 3 6 (-66606224438131) true).map Grid.toRows)
private def box12112_18_gram90_right : Option (Grid 12) := box12112_18_gram90_rightRows.map Grid.ofRows
private theorem box12112_18_gram90_right_eq : splitChild? row12112Orientation.signs box12112_18_gram90_run0 0 0 3 6 (-66606224438131) true = box12112_18_gram90_right := by decide +kernel

private def box12112_18_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram90_left.bind (run row12112Orientation.signs 12 0x659395639582936292719276928676838673726386326532))).map Grid.toRows)
private def box12112_18_gram91_run0 : Option (Grid 12) := box12112_18_gram91_run0Rows.map Grid.ofRows
private theorem box12112_18_gram91_run0_eq : (box12112_18_gram90_left.bind (run row12112Orientation.signs 12 0x659395639582936292719276928676838673726386326532)) = box12112_18_gram91_run0 := by decide +kernel

private theorem box12112_18_gram91_run : box12112_18_gram90_left.bind (run row12112Orientation.signs 12 0x659395639582936292719276928676838673726386326532) = box12112_18_gram91_run0 :=
  box12112_18_gram91_run0_eq

def box12112_18_gram91 : Tree 12 := .close 12 0x659395639582936292719276928676838673726386326532
private theorem box12112_18_gram91_checked : box12112_18_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram90_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram91_run (by decide +kernel)

private def box12112_18_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram90_right.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_18_gram92_run0 : Option (Grid 12) := box12112_18_gram92_run0Rows.map Grid.ofRows
private theorem box12112_18_gram92_run0_eq : (box12112_18_gram90_right.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_18_gram92_run0 := by decide +kernel

private theorem box12112_18_gram92_run : box12112_18_gram90_right.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_18_gram92_run0 :=
  box12112_18_gram92_run0_eq

private def box12112_18_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram92_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram92_left : Option (Grid 12) := box12112_18_gram92_leftRows.map Grid.ofRows
private theorem box12112_18_gram92_left_eq : splitChild? row12112Orientation.signs box12112_18_gram92_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram92_left := by decide +kernel

private def box12112_18_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram92_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram92_right : Option (Grid 12) := box12112_18_gram92_rightRows.map Grid.ofRows
private theorem box12112_18_gram92_right_eq : splitChild? row12112Orientation.signs box12112_18_gram92_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram92_right := by decide +kernel

private def box12112_18_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram92_left.bind (run row12112Orientation.signs 14 0x92859563927153967285936595829172753271329271928672838632))).map Grid.toRows)
private def box12112_18_gram93_run0 : Option (Grid 12) := box12112_18_gram93_run0Rows.map Grid.ofRows
private theorem box12112_18_gram93_run0_eq : (box12112_18_gram92_left.bind (run row12112Orientation.signs 14 0x92859563927153967285936595829172753271329271928672838632)) = box12112_18_gram93_run0 := by decide +kernel

private theorem box12112_18_gram93_run : box12112_18_gram92_left.bind (run row12112Orientation.signs 14 0x92859563927153967285936595829172753271329271928672838632) = box12112_18_gram93_run0 :=
  box12112_18_gram93_run0_eq

def box12112_18_gram93 : Tree 12 := .close 14 0x92859563927153967285936595829172753271329271928672838632
private theorem box12112_18_gram93_checked : box12112_18_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram92_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram93_run (by decide +kernel)

private def box12112_18_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram92_right.bind (run row12112Orientation.signs 8 0x92859563928693659582658253828632))).map Grid.toRows)
private def box12112_18_gram94_run0 : Option (Grid 12) := box12112_18_gram94_run0Rows.map Grid.ofRows
private theorem box12112_18_gram94_run0_eq : (box12112_18_gram92_right.bind (run row12112Orientation.signs 8 0x92859563928693659582658253828632)) = box12112_18_gram94_run0 := by decide +kernel

private theorem box12112_18_gram94_run : box12112_18_gram92_right.bind (run row12112Orientation.signs 8 0x92859563928693659582658253828632) = box12112_18_gram94_run0 :=
  box12112_18_gram94_run0_eq

def box12112_18_gram94 : Tree 12 := .close 8 0x92859563928693659582658253828632
private theorem box12112_18_gram94_checked : box12112_18_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram92_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram94_run (by decide +kernel)

def box12112_18_gram92 : Tree 12 := .split 3 0x867372636532 2 8 (-149803737569231) box12112_18_gram93 box12112_18_gram94
private theorem box12112_18_gram92_checked : box12112_18_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram92_run box12112_18_gram92_left_eq box12112_18_gram92_right_eq box12112_18_gram93_checked box12112_18_gram94_checked

def box12112_18_gram90 : Tree 12 := .split 1 0x2130 3 6 (-66606224438131) box12112_18_gram91 box12112_18_gram92
private theorem box12112_18_gram90_checked : box12112_18_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram89_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram90_run box12112_18_gram90_left_eq box12112_18_gram90_right_eq box12112_18_gram91_checked box12112_18_gram92_checked

private def box12112_18_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_18_gram95_run0 : Option (Grid 12) := box12112_18_gram95_run0Rows.map Grid.ofRows
private theorem box12112_18_gram95_run0_eq : (box12112_18_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_18_gram95_run0 := by decide +kernel

private theorem box12112_18_gram95_run : box12112_18_gram89_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_18_gram95_run0 :=
  box12112_18_gram95_run0_eq

def box12112_18_gram95 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_18_gram95_checked : box12112_18_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram95_run (by decide +kernel)

def box12112_18_gram89 : Tree 12 := .split 1 0x7283 2 3 (36930289253690) box12112_18_gram90 box12112_18_gram95
private theorem box12112_18_gram89_checked : box12112_18_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram89_run box12112_18_gram89_left_eq box12112_18_gram89_right_eq box12112_18_gram90_checked box12112_18_gram95_checked

private theorem box12112_18_gram96_run : box12112_18_gram88_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram88_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram88_right

private def box12112_18_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram88_right 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram96_left : Option (Grid 12) := box12112_18_gram96_leftRows.map Grid.ofRows
private theorem box12112_18_gram96_left_eq : splitChild? row12112Orientation.signs box12112_18_gram88_right 0 0 2 3 (36930289253690) false = box12112_18_gram96_left := by decide +kernel

private def box12112_18_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram88_right 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram96_right : Option (Grid 12) := box12112_18_gram96_rightRows.map Grid.ofRows
private theorem box12112_18_gram96_right_eq : splitChild? row12112Orientation.signs box12112_18_gram88_right 0 0 2 3 (36930289253690) true = box12112_18_gram96_right := by decide +kernel

private def box12112_18_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram96_left.bind (run row12112Orientation.signs 4 0x9271728353822130))).map Grid.toRows)
private def box12112_18_gram97_run0 : Option (Grid 12) := box12112_18_gram97_run0Rows.map Grid.ofRows
private theorem box12112_18_gram97_run0_eq : (box12112_18_gram96_left.bind (run row12112Orientation.signs 4 0x9271728353822130)) = box12112_18_gram97_run0 := by decide +kernel

private theorem box12112_18_gram97_run : box12112_18_gram96_left.bind (run row12112Orientation.signs 4 0x9271728353822130) = box12112_18_gram97_run0 :=
  box12112_18_gram97_run0_eq

private def box12112_18_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram97_run0 0 0 3 6 (-66606224438131) false).map Grid.toRows)
private def box12112_18_gram97_left : Option (Grid 12) := box12112_18_gram97_leftRows.map Grid.ofRows
private theorem box12112_18_gram97_left_eq : splitChild? row12112Orientation.signs box12112_18_gram97_run0 0 0 3 6 (-66606224438131) false = box12112_18_gram97_left := by decide +kernel

private def box12112_18_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram97_run0 0 0 3 6 (-66606224438131) true).map Grid.toRows)
private def box12112_18_gram97_right : Option (Grid 12) := box12112_18_gram97_rightRows.map Grid.ofRows
private theorem box12112_18_gram97_right_eq : splitChild? row12112Orientation.signs box12112_18_gram97_run0 0 0 3 6 (-66606224438131) true = box12112_18_gram97_right := by decide +kernel

private def box12112_18_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_18_gram98_run0 : Option (Grid 12) := box12112_18_gram98_run0Rows.map Grid.ofRows
private theorem box12112_18_gram98_run0_eq : (box12112_18_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_18_gram98_run0 := by decide +kernel

private theorem box12112_18_gram98_run : box12112_18_gram97_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_18_gram98_run0 :=
  box12112_18_gram98_run0_eq

def box12112_18_gram98 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_18_gram98_checked : box12112_18_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram97_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram98_run (by decide +kernel)

private def box12112_18_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram97_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b276768393628632))).map Grid.toRows)
private def box12112_18_gram99_run0 : Option (Grid 12) := box12112_18_gram99_run0Rows.map Grid.ofRows
private theorem box12112_18_gram99_run0_eq : (box12112_18_gram97_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b276768393628632)) = box12112_18_gram99_run0 := by decide +kernel

private theorem box12112_18_gram99_run : box12112_18_gram97_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b276768393628632) = box12112_18_gram99_run0 :=
  box12112_18_gram99_run0_eq

private def box12112_18_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram99_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram99_left : Option (Grid 12) := box12112_18_gram99_leftRows.map Grid.ofRows
private theorem box12112_18_gram99_left_eq : splitChild? row12112Orientation.signs box12112_18_gram99_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram99_left := by decide +kernel

private def box12112_18_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram99_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram99_right : Option (Grid 12) := box12112_18_gram99_rightRows.map Grid.ofRows
private theorem box12112_18_gram99_right_eq : splitChild? row12112Orientation.signs box12112_18_gram99_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram99_right := by decide +kernel

private def box12112_18_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram99_left.bind (run row12112Orientation.signs 7 0x9286927692857683956365828632))).map Grid.toRows)
private def box12112_18_gram100_run0 : Option (Grid 12) := box12112_18_gram100_run0Rows.map Grid.ofRows
private theorem box12112_18_gram100_run0_eq : (box12112_18_gram99_left.bind (run row12112Orientation.signs 7 0x9286927692857683956365828632)) = box12112_18_gram100_run0 := by decide +kernel

private theorem box12112_18_gram100_run : box12112_18_gram99_left.bind (run row12112Orientation.signs 7 0x9286927692857683956365828632) = box12112_18_gram100_run0 :=
  box12112_18_gram100_run0_eq

def box12112_18_gram100 : Tree 12 := .close 7 0x9286927692857683956365828632
private theorem box12112_18_gram100_checked : box12112_18_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram100_run (by decide +kernel)

private def box12112_18_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram99_right.bind (run row12112Orientation.signs 10 0x72969286928576b37683728395636582b3728632))).map Grid.toRows)
private def box12112_18_gram101_run0 : Option (Grid 12) := box12112_18_gram101_run0Rows.map Grid.ofRows
private theorem box12112_18_gram101_run0_eq : (box12112_18_gram99_right.bind (run row12112Orientation.signs 10 0x72969286928576b37683728395636582b3728632)) = box12112_18_gram101_run0 := by decide +kernel

private theorem box12112_18_gram101_run : box12112_18_gram99_right.bind (run row12112Orientation.signs 10 0x72969286928576b37683728395636582b3728632) = box12112_18_gram101_run0 :=
  box12112_18_gram101_run0_eq

def box12112_18_gram101 : Tree 12 := .close 10 0x72969286928576b37683728395636582b3728632
private theorem box12112_18_gram101_checked : box12112_18_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram101_run (by decide +kernel)

def box12112_18_gram99 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b372b276768393628632 2 8 (-126806222895173) box12112_18_gram100 box12112_18_gram101
private theorem box12112_18_gram99_checked : box12112_18_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram99_run box12112_18_gram99_left_eq box12112_18_gram99_right_eq box12112_18_gram100_checked box12112_18_gram101_checked

def box12112_18_gram97 : Tree 12 := .split 4 0x9271728353822130 3 6 (-66606224438131) box12112_18_gram98 box12112_18_gram99
private theorem box12112_18_gram97_checked : box12112_18_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram97_run box12112_18_gram97_left_eq box12112_18_gram97_right_eq box12112_18_gram98_checked box12112_18_gram99_checked

private def box12112_18_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram96_right.bind (run row12112Orientation.signs 17 0x98628652863265988296928595639562926393629271917271327283863265322130))).map Grid.toRows)
private def box12112_18_gram102_run0 : Option (Grid 12) := box12112_18_gram102_run0Rows.map Grid.ofRows
private theorem box12112_18_gram102_run0_eq : (box12112_18_gram96_right.bind (run row12112Orientation.signs 17 0x98628652863265988296928595639562926393629271917271327283863265322130)) = box12112_18_gram102_run0 := by decide +kernel

private theorem box12112_18_gram102_run : box12112_18_gram96_right.bind (run row12112Orientation.signs 17 0x98628652863265988296928595639562926393629271917271327283863265322130) = box12112_18_gram102_run0 :=
  box12112_18_gram102_run0_eq

def box12112_18_gram102 : Tree 12 := .close 17 0x98628652863265988296928595639562926393629271917271327283863265322130
private theorem box12112_18_gram102_checked : box12112_18_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram96_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram102_run (by decide +kernel)

def box12112_18_gram96 : Tree 12 := .split 0 0x0 2 3 (36930289253690) box12112_18_gram97 box12112_18_gram102
private theorem box12112_18_gram96_checked : box12112_18_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram96_run box12112_18_gram96_left_eq box12112_18_gram96_right_eq box12112_18_gram97_checked box12112_18_gram102_checked

def box12112_18_gram88 : Tree 12 := .split 2 0x86737263 2 8 (-138304980232202) box12112_18_gram89 box12112_18_gram96
private theorem box12112_18_gram88_checked : box12112_18_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram87_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram88_run box12112_18_gram88_left_eq box12112_18_gram88_right_eq box12112_18_gram89_checked box12112_18_gram96_checked

private def box12112_18_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_18_gram103_run0 : Option (Grid 12) := box12112_18_gram103_run0Rows.map Grid.ofRows
private theorem box12112_18_gram103_run0_eq : (box12112_18_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_18_gram103_run0 := by decide +kernel

private theorem box12112_18_gram103_run : box12112_18_gram87_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_18_gram103_run0 :=
  box12112_18_gram103_run0_eq

private def box12112_18_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram103_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram103_left : Option (Grid 12) := box12112_18_gram103_leftRows.map Grid.ofRows
private theorem box12112_18_gram103_left_eq : splitChild? row12112Orientation.signs box12112_18_gram103_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram103_left := by decide +kernel

private def box12112_18_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram103_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram103_right : Option (Grid 12) := box12112_18_gram103_rightRows.map Grid.ofRows
private theorem box12112_18_gram103_right_eq : splitChild? row12112Orientation.signs box12112_18_gram103_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram103_right := by decide +kernel

private theorem box12112_18_gram104_run : box12112_18_gram103_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram103_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram103_left

private def box12112_18_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram103_left 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram104_left : Option (Grid 12) := box12112_18_gram104_leftRows.map Grid.ofRows
private theorem box12112_18_gram104_left_eq : splitChild? row12112Orientation.signs box12112_18_gram103_left 0 0 2 3 (36930289253690) false = box12112_18_gram104_left := by decide +kernel

private def box12112_18_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram103_left 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram104_right : Option (Grid 12) := box12112_18_gram104_rightRows.map Grid.ofRows
private theorem box12112_18_gram104_right_eq : splitChild? row12112Orientation.signs box12112_18_gram103_left 0 0 2 3 (36930289253690) true = box12112_18_gram104_right := by decide +kernel

private def box12112_18_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram104_left.bind (run row12112Orientation.signs 5 0x76835162865265322130))).map Grid.toRows)
private def box12112_18_gram105_run0 : Option (Grid 12) := box12112_18_gram105_run0Rows.map Grid.ofRows
private theorem box12112_18_gram105_run0_eq : (box12112_18_gram104_left.bind (run row12112Orientation.signs 5 0x76835162865265322130)) = box12112_18_gram105_run0 := by decide +kernel

private theorem box12112_18_gram105_run : box12112_18_gram104_left.bind (run row12112Orientation.signs 5 0x76835162865265322130) = box12112_18_gram105_run0 :=
  box12112_18_gram105_run0_eq

private def box12112_18_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram105_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram105_left : Option (Grid 12) := box12112_18_gram105_leftRows.map Grid.ofRows
private theorem box12112_18_gram105_left_eq : splitChild? row12112Orientation.signs box12112_18_gram105_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram105_left := by decide +kernel

private def box12112_18_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram105_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram105_right : Option (Grid 12) := box12112_18_gram105_rightRows.map Grid.ofRows
private theorem box12112_18_gram105_right_eq : splitChild? row12112Orientation.signs box12112_18_gram105_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram105_right := by decide +kernel

private def box12112_18_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram105_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_18_gram106_run0 : Option (Grid 12) := box12112_18_gram106_run0Rows.map Grid.ofRows
private theorem box12112_18_gram106_run0_eq : (box12112_18_gram105_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_18_gram106_run0 := by decide +kernel

private theorem box12112_18_gram106_run : box12112_18_gram105_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_18_gram106_run0 :=
  box12112_18_gram106_run0_eq

private def box12112_18_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram106_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram106_left : Option (Grid 12) := box12112_18_gram106_leftRows.map Grid.ofRows
private theorem box12112_18_gram106_left_eq : splitChild? row12112Orientation.signs box12112_18_gram106_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram106_left := by decide +kernel

private def box12112_18_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram106_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram106_right : Option (Grid 12) := box12112_18_gram106_rightRows.map Grid.ofRows
private theorem box12112_18_gram106_right_eq : splitChild? row12112Orientation.signs box12112_18_gram106_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram106_right := by decide +kernel

private def box12112_18_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram106_left.bind (run row12112Orientation.signs 9 0x917271329276728575329286768372838632))).map Grid.toRows)
private def box12112_18_gram107_run0 : Option (Grid 12) := box12112_18_gram107_run0Rows.map Grid.ofRows
private theorem box12112_18_gram107_run0_eq : (box12112_18_gram106_left.bind (run row12112Orientation.signs 9 0x917271329276728575329286768372838632)) = box12112_18_gram107_run0 := by decide +kernel

private theorem box12112_18_gram107_run : box12112_18_gram106_left.bind (run row12112Orientation.signs 9 0x917271329276728575329286768372838632) = box12112_18_gram107_run0 :=
  box12112_18_gram107_run0_eq

private def box12112_18_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram107_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram107_left : Option (Grid 12) := box12112_18_gram107_leftRows.map Grid.ofRows
private theorem box12112_18_gram107_left_eq : splitChild? row12112Orientation.signs box12112_18_gram107_run0 0 0 2 3 (30123848057802) false = box12112_18_gram107_left := by decide +kernel

private def box12112_18_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram107_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram107_right : Option (Grid 12) := box12112_18_gram107_rightRows.map Grid.ofRows
private theorem box12112_18_gram107_right_eq : splitChild? row12112Orientation.signs box12112_18_gram107_run0 0 0 2 3 (30123848057802) true = box12112_18_gram107_right := by decide +kernel

private def box12112_18_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram107_left.bind (run row12112Orientation.signs 18 0x956395629362653253969276928395829362763265329271927691767283538261322130))).map Grid.toRows)
private def box12112_18_gram108_run0 : Option (Grid 12) := box12112_18_gram108_run0Rows.map Grid.ofRows
private theorem box12112_18_gram108_run0_eq : (box12112_18_gram107_left.bind (run row12112Orientation.signs 18 0x956395629362653253969276928395829362763265329271927691767283538261322130)) = box12112_18_gram108_run0 := by decide +kernel

private theorem box12112_18_gram108_run : box12112_18_gram107_left.bind (run row12112Orientation.signs 18 0x956395629362653253969276928395829362763265329271927691767283538261322130) = box12112_18_gram108_run0 :=
  box12112_18_gram108_run0_eq

def box12112_18_gram108 : Tree 12 := .close 18 0x956395629362653253969276928395829362763265329271927691767283538261322130
private theorem box12112_18_gram108_checked : box12112_18_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram108_run (by decide +kernel)

private def box12112_18_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram107_right.bind (run row12112Orientation.signs 8 0x32969286869392639362863292712130))).map Grid.toRows)
private def box12112_18_gram109_run0 : Option (Grid 12) := box12112_18_gram109_run0Rows.map Grid.ofRows
private theorem box12112_18_gram109_run0_eq : (box12112_18_gram107_right.bind (run row12112Orientation.signs 8 0x32969286869392639362863292712130)) = box12112_18_gram109_run0 := by decide +kernel

private theorem box12112_18_gram109_run : box12112_18_gram107_right.bind (run row12112Orientation.signs 8 0x32969286869392639362863292712130) = box12112_18_gram109_run0 :=
  box12112_18_gram109_run0_eq

def box12112_18_gram109 : Tree 12 := .close 8 0x32969286869392639362863292712130
private theorem box12112_18_gram109_checked : box12112_18_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram109_run (by decide +kernel)

def box12112_18_gram107 : Tree 12 := .split 9 0x917271329276728575329286768372838632 2 3 (30123848057802) box12112_18_gram108 box12112_18_gram109
private theorem box12112_18_gram107_checked : box12112_18_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram107_run box12112_18_gram107_left_eq box12112_18_gram107_right_eq box12112_18_gram108_checked box12112_18_gram109_checked

private def box12112_18_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram106_right.bind (run row12112Orientation.signs 11 0x98628632829692639283927193659582928672838632))).map Grid.toRows)
private def box12112_18_gram110_run0 : Option (Grid 12) := box12112_18_gram110_run0Rows.map Grid.ofRows
private theorem box12112_18_gram110_run0_eq : (box12112_18_gram106_right.bind (run row12112Orientation.signs 11 0x98628632829692639283927193659582928672838632)) = box12112_18_gram110_run0 := by decide +kernel

private theorem box12112_18_gram110_run : box12112_18_gram106_right.bind (run row12112Orientation.signs 11 0x98628632829692639283927193659582928672838632) = box12112_18_gram110_run0 :=
  box12112_18_gram110_run0_eq

def box12112_18_gram110 : Tree 12 := .close 11 0x98628632829692639283927193659582928672838632
private theorem box12112_18_gram110_checked : box12112_18_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram110_run (by decide +kernel)

def box12112_18_gram106 : Tree 12 := .split 1 0x7263 2 8 (-149803737569231) box12112_18_gram107 box12112_18_gram110
private theorem box12112_18_gram106_checked : box12112_18_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram105_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram106_run box12112_18_gram106_left_eq box12112_18_gram106_right_eq box12112_18_gram107_checked box12112_18_gram110_checked

private def box12112_18_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram105_right.bind (run row12112Orientation.signs 4 0x7563865265326132))).map Grid.toRows)
private def box12112_18_gram111_run0 : Option (Grid 12) := box12112_18_gram111_run0Rows.map Grid.ofRows
private theorem box12112_18_gram111_run0_eq : (box12112_18_gram105_right.bind (run row12112Orientation.signs 4 0x7563865265326132)) = box12112_18_gram111_run0 := by decide +kernel

private theorem box12112_18_gram111_run : box12112_18_gram105_right.bind (run row12112Orientation.signs 4 0x7563865265326132) = box12112_18_gram111_run0 :=
  box12112_18_gram111_run0_eq

private def box12112_18_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram111_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram111_left : Option (Grid 12) := box12112_18_gram111_leftRows.map Grid.ofRows
private theorem box12112_18_gram111_left_eq : splitChild? row12112Orientation.signs box12112_18_gram111_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram111_left := by decide +kernel

private def box12112_18_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram111_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram111_right : Option (Grid 12) := box12112_18_gram111_rightRows.map Grid.ofRows
private theorem box12112_18_gram111_right_eq : splitChild? row12112Orientation.signs box12112_18_gram111_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram111_right := by decide +kernel

private def box12112_18_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram111_left.bind (run row12112Orientation.signs 3 0x728575327283))).map Grid.toRows)
private def box12112_18_gram112_run0 : Option (Grid 12) := box12112_18_gram112_run0Rows.map Grid.ofRows
private theorem box12112_18_gram112_run0_eq : (box12112_18_gram111_left.bind (run row12112Orientation.signs 3 0x728575327283)) = box12112_18_gram112_run0 := by decide +kernel

private theorem box12112_18_gram112_run : box12112_18_gram111_left.bind (run row12112Orientation.signs 3 0x728575327283) = box12112_18_gram112_run0 :=
  box12112_18_gram112_run0_eq

private def box12112_18_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram112_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram112_left : Option (Grid 12) := box12112_18_gram112_leftRows.map Grid.ofRows
private theorem box12112_18_gram112_left_eq : splitChild? row12112Orientation.signs box12112_18_gram112_run0 0 0 2 3 (30123848057802) false = box12112_18_gram112_left := by decide +kernel

private def box12112_18_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram112_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram112_right : Option (Grid 12) := box12112_18_gram112_rightRows.map Grid.ofRows
private theorem box12112_18_gram112_right_eq : splitChild? row12112Orientation.signs box12112_18_gram112_run0 0 0 2 3 (30123848057802) true = box12112_18_gram112_right := by decide +kernel

private def box12112_18_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram112_left.bind (run row12112Orientation.signs 32 0xb1a5b532b13251bab1a5a194b563b263b3729172b532b1329783b263b163b37293629283b2635163b372936265327132513292719286b276768372835163538291728632713261322130))).map Grid.toRows)
private def box12112_18_gram113_run0 : Option (Grid 12) := box12112_18_gram113_run0Rows.map Grid.ofRows
private theorem box12112_18_gram113_run0_eq : (box12112_18_gram112_left.bind (run row12112Orientation.signs 32 0xb1a5b532b13251bab1a5a194b563b263b3729172b532b1329783b263b163b37293629283b2635163b372936265327132513292719286b276768372835163538291728632713261322130)) = box12112_18_gram113_run0 := by decide +kernel

private def box12112_18_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram113_run0.bind (run row12112Orientation.signs 5 0xb1a5b532b13251bab1a5))).map Grid.toRows)
private def box12112_18_gram113_run32 : Option (Grid 12) := box12112_18_gram113_run32Rows.map Grid.ofRows
private theorem box12112_18_gram113_run32_eq : (box12112_18_gram113_run0.bind (run row12112Orientation.signs 5 0xb1a5b532b13251bab1a5)) = box12112_18_gram113_run32 := by decide +kernel

private theorem box12112_18_gram113_run : box12112_18_gram112_left.bind (run row12112Orientation.signs 37 0xb1a5b532b13251bab1a5a194b563b263b3729172b532b1329783b263b163b37293629283b2635163b372936265327132513292719286b276768372835163538291728632713261322130) = box12112_18_gram113_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5b532b13251bab1a5a194b563b263b3729172b532b1329783b263b163b37293629283b2635163b372936265327132513292719286b276768372835163538291728632713261322130 box12112_18_gram113_run0_eq (box12112_18_gram113_run32_eq)

def box12112_18_gram113 : Tree 12 := .close 37 0xb1a5b532b13251bab1a5a194b563b263b3729172b532b1329783b263b163b37293629283b2635163b372936265327132513292719286b276768372835163538291728632713261322130
private theorem box12112_18_gram113_checked : box12112_18_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram113_run (by decide +kernel)

private def box12112_18_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram112_right.bind (run row12112Orientation.signs 10 0x8296928692639362927172839172863271322130))).map Grid.toRows)
private def box12112_18_gram114_run0 : Option (Grid 12) := box12112_18_gram114_run0Rows.map Grid.ofRows
private theorem box12112_18_gram114_run0_eq : (box12112_18_gram112_right.bind (run row12112Orientation.signs 10 0x8296928692639362927172839172863271322130)) = box12112_18_gram114_run0 := by decide +kernel

private theorem box12112_18_gram114_run : box12112_18_gram112_right.bind (run row12112Orientation.signs 10 0x8296928692639362927172839172863271322130) = box12112_18_gram114_run0 :=
  box12112_18_gram114_run0_eq

def box12112_18_gram114 : Tree 12 := .close 10 0x8296928692639362927172839172863271322130
private theorem box12112_18_gram114_checked : box12112_18_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram114_run (by decide +kernel)

def box12112_18_gram112 : Tree 12 := .split 3 0x728575327283 2 3 (30123848057802) box12112_18_gram113 box12112_18_gram114
private theorem box12112_18_gram112_checked : box12112_18_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram112_run box12112_18_gram112_left_eq box12112_18_gram112_right_eq box12112_18_gram113_checked box12112_18_gram114_checked

private def box12112_18_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram111_right.bind (run row12112Orientation.signs 12 0xb263b372b263b1635163b3729286b2767683728353828632))).map Grid.toRows)
private def box12112_18_gram115_run0 : Option (Grid 12) := box12112_18_gram115_run0Rows.map Grid.ofRows
private theorem box12112_18_gram115_run0_eq : (box12112_18_gram111_right.bind (run row12112Orientation.signs 12 0xb263b372b263b1635163b3729286b2767683728353828632)) = box12112_18_gram115_run0 := by decide +kernel

private theorem box12112_18_gram115_run : box12112_18_gram111_right.bind (run row12112Orientation.signs 12 0xb263b372b263b1635163b3729286b2767683728353828632) = box12112_18_gram115_run0 :=
  box12112_18_gram115_run0_eq

private def box12112_18_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram115_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram115_left : Option (Grid 12) := box12112_18_gram115_leftRows.map Grid.ofRows
private theorem box12112_18_gram115_left_eq : splitChild? row12112Orientation.signs box12112_18_gram115_run0 0 0 2 3 (30123848057802) false = box12112_18_gram115_left := by decide +kernel

private def box12112_18_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram115_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram115_right : Option (Grid 12) := box12112_18_gram115_rightRows.map Grid.ofRows
private theorem box12112_18_gram115_right_eq : splitChild? row12112Orientation.signs box12112_18_gram115_run0 0 0 2 3 (30123848057802) true = box12112_18_gram115_right := by decide +kernel

private def box12112_18_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram115_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b1327132513292867283b26381635382b3728632))).map Grid.toRows)
private def box12112_18_gram116_run0 : Option (Grid 12) := box12112_18_gram116_run0Rows.map Grid.ofRows
private theorem box12112_18_gram116_run0_eq : (box12112_18_gram115_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b1327132513292867283b26381635382b3728632)) = box12112_18_gram116_run0 := by decide +kernel

private theorem box12112_18_gram116_run : box12112_18_gram115_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b1327132513292867283b26381635382b3728632) = box12112_18_gram116_run0 :=
  box12112_18_gram116_run0_eq

def box12112_18_gram116 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b1327132513292867283b26381635382b3728632
private theorem box12112_18_gram116_checked : box12112_18_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram116_run (by decide +kernel)

private def box12112_18_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram115_right.bind (run row12112Orientation.signs 8 0xb1a5a1949172b532b132713251322130))).map Grid.toRows)
private def box12112_18_gram117_run0 : Option (Grid 12) := box12112_18_gram117_run0Rows.map Grid.ofRows
private theorem box12112_18_gram117_run0_eq : (box12112_18_gram115_right.bind (run row12112Orientation.signs 8 0xb1a5a1949172b532b132713251322130)) = box12112_18_gram117_run0 := by decide +kernel

private theorem box12112_18_gram117_run : box12112_18_gram115_right.bind (run row12112Orientation.signs 8 0xb1a5a1949172b532b132713251322130) = box12112_18_gram117_run0 :=
  box12112_18_gram117_run0_eq

def box12112_18_gram117 : Tree 12 := .close 8 0xb1a5a1949172b532b132713251322130
private theorem box12112_18_gram117_checked : box12112_18_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram117_run (by decide +kernel)

def box12112_18_gram115 : Tree 12 := .split 12 0xb263b372b263b1635163b3729286b2767683728353828632 2 3 (30123848057802) box12112_18_gram116 box12112_18_gram117
private theorem box12112_18_gram115_checked : box12112_18_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram115_run box12112_18_gram115_left_eq box12112_18_gram115_right_eq box12112_18_gram116_checked box12112_18_gram117_checked

def box12112_18_gram111 : Tree 12 := .split 4 0x7563865265326132 2 8 (-149803737569231) box12112_18_gram112 box12112_18_gram115
private theorem box12112_18_gram111_checked : box12112_18_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram111_run box12112_18_gram111_left_eq box12112_18_gram111_right_eq box12112_18_gram112_checked box12112_18_gram115_checked

def box12112_18_gram105 : Tree 12 := .split 5 0x76835162865265322130 3 6 (-42788507160522) box12112_18_gram106 box12112_18_gram111
private theorem box12112_18_gram105_checked : box12112_18_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram105_run box12112_18_gram105_left_eq box12112_18_gram105_right_eq box12112_18_gram106_checked box12112_18_gram111_checked

private def box12112_18_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram104_right.bind (run row12112Orientation.signs 15 0x927171327285918393627532927175217283516286328132613251322130))).map Grid.toRows)
private def box12112_18_gram118_run0 : Option (Grid 12) := box12112_18_gram118_run0Rows.map Grid.ofRows
private theorem box12112_18_gram118_run0_eq : (box12112_18_gram104_right.bind (run row12112Orientation.signs 15 0x927171327285918393627532927175217283516286328132613251322130)) = box12112_18_gram118_run0 := by decide +kernel

private theorem box12112_18_gram118_run : box12112_18_gram104_right.bind (run row12112Orientation.signs 15 0x927171327285918393627532927175217283516286328132613251322130) = box12112_18_gram118_run0 :=
  box12112_18_gram118_run0_eq

private def box12112_18_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram118_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram118_left : Option (Grid 12) := box12112_18_gram118_leftRows.map Grid.ofRows
private theorem box12112_18_gram118_left_eq : splitChild? row12112Orientation.signs box12112_18_gram118_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram118_left := by decide +kernel

private def box12112_18_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram118_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram118_right : Option (Grid 12) := box12112_18_gram118_rightRows.map Grid.ofRows
private theorem box12112_18_gram118_right_eq : splitChild? row12112Orientation.signs box12112_18_gram118_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram118_right := by decide +kernel

private def box12112_18_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram118_left.bind (run row12112Orientation.signs 5 0x82969286867392638632))).map Grid.toRows)
private def box12112_18_gram119_run0 : Option (Grid 12) := box12112_18_gram119_run0Rows.map Grid.ofRows
private theorem box12112_18_gram119_run0_eq : (box12112_18_gram118_left.bind (run row12112Orientation.signs 5 0x82969286867392638632)) = box12112_18_gram119_run0 := by decide +kernel

private theorem box12112_18_gram119_run : box12112_18_gram118_left.bind (run row12112Orientation.signs 5 0x82969286867392638632) = box12112_18_gram119_run0 :=
  box12112_18_gram119_run0_eq

def box12112_18_gram119 : Tree 12 := .close 5 0x82969286867392638632
private theorem box12112_18_gram119_checked : box12112_18_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram119_run (by decide +kernel)

private def box12112_18_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram118_right.bind (run row12112Orientation.signs 5 0x92639362653261326032))).map Grid.toRows)
private def box12112_18_gram120_run0 : Option (Grid 12) := box12112_18_gram120_run0Rows.map Grid.ofRows
private theorem box12112_18_gram120_run0_eq : (box12112_18_gram118_right.bind (run row12112Orientation.signs 5 0x92639362653261326032)) = box12112_18_gram120_run0 := by decide +kernel

private theorem box12112_18_gram120_run : box12112_18_gram118_right.bind (run row12112Orientation.signs 5 0x92639362653261326032) = box12112_18_gram120_run0 :=
  box12112_18_gram120_run0_eq

private def box12112_18_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram120_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram120_left : Option (Grid 12) := box12112_18_gram120_leftRows.map Grid.ofRows
private theorem box12112_18_gram120_left_eq : splitChild? row12112Orientation.signs box12112_18_gram120_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram120_left := by decide +kernel

private def box12112_18_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram120_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram120_right : Option (Grid 12) := box12112_18_gram120_rightRows.map Grid.ofRows
private theorem box12112_18_gram120_right_eq : splitChild? row12112Orientation.signs box12112_18_gram120_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram120_right := by decide +kernel

private def box12112_18_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram120_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_18_gram121_run0 : Option (Grid 12) := box12112_18_gram121_run0Rows.map Grid.ofRows
private theorem box12112_18_gram121_run0_eq : (box12112_18_gram120_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_18_gram121_run0 := by decide +kernel

private theorem box12112_18_gram121_run : box12112_18_gram120_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_18_gram121_run0 :=
  box12112_18_gram121_run0_eq

def box12112_18_gram121 : Tree 12 := .close 3 0x829692868632
private theorem box12112_18_gram121_checked : box12112_18_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram121_run (by decide +kernel)

private def box12112_18_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram120_right.bind (run row12112Orientation.signs 26 0x86418490648061988196908686928491408140316198819692868063869284914391928681939183869293629062928686528132))).map Grid.toRows)
private def box12112_18_gram122_run0 : Option (Grid 12) := box12112_18_gram122_run0Rows.map Grid.ofRows
private theorem box12112_18_gram122_run0_eq : (box12112_18_gram120_right.bind (run row12112Orientation.signs 26 0x86418490648061988196908686928491408140316198819692868063869284914391928681939183869293629062928686528132)) = box12112_18_gram122_run0 := by decide +kernel

private theorem box12112_18_gram122_run : box12112_18_gram120_right.bind (run row12112Orientation.signs 26 0x86418490648061988196908686928491408140316198819692868063869284914391928681939183869293629062928686528132) = box12112_18_gram122_run0 :=
  box12112_18_gram122_run0_eq

def box12112_18_gram122 : Tree 12 := .close 26 0x86418490648061988196908686928491408140316198819692868063869284914391928681939183869293629062928686528132
private theorem box12112_18_gram122_checked : box12112_18_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram122_run (by decide +kernel)

def box12112_18_gram120 : Tree 12 := .split 5 0x92639362653261326032 2 8 (-149803737569231) box12112_18_gram121 box12112_18_gram122
private theorem box12112_18_gram120_checked : box12112_18_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram120_run box12112_18_gram120_left_eq box12112_18_gram120_right_eq box12112_18_gram121_checked box12112_18_gram122_checked

def box12112_18_gram118 : Tree 12 := .split 15 0x927171327285918393627532927175217283516286328132613251322130 3 6 (-42788507160522) box12112_18_gram119 box12112_18_gram120
private theorem box12112_18_gram118_checked : box12112_18_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram104_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram118_run box12112_18_gram118_left_eq box12112_18_gram118_right_eq box12112_18_gram119_checked box12112_18_gram120_checked

def box12112_18_gram104 : Tree 12 := .split 0 0x0 2 3 (36930289253690) box12112_18_gram105 box12112_18_gram118
private theorem box12112_18_gram104_checked : box12112_18_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram104_run box12112_18_gram104_left_eq box12112_18_gram104_right_eq box12112_18_gram105_checked box12112_18_gram118_checked

private def box12112_18_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram103_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_18_gram123_run0 : Option (Grid 12) := box12112_18_gram123_run0Rows.map Grid.ofRows
private theorem box12112_18_gram123_run0_eq : (box12112_18_gram103_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_18_gram123_run0 := by decide +kernel

private theorem box12112_18_gram123_run : box12112_18_gram103_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_18_gram123_run0 :=
  box12112_18_gram123_run0_eq

private def box12112_18_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram123_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram123_left : Option (Grid 12) := box12112_18_gram123_leftRows.map Grid.ofRows
private theorem box12112_18_gram123_left_eq : splitChild? row12112Orientation.signs box12112_18_gram123_run0 0 0 2 3 (36930289253690) false = box12112_18_gram123_left := by decide +kernel

private def box12112_18_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram123_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram123_right : Option (Grid 12) := box12112_18_gram123_rightRows.map Grid.ofRows
private theorem box12112_18_gram123_right_eq : splitChild? row12112Orientation.signs box12112_18_gram123_run0 0 0 2 3 (36930289253690) true = box12112_18_gram123_right := by decide +kernel

private def box12112_18_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram123_left.bind (run row12112Orientation.signs 12 0xb263b372b276b16576837283816351635162863261322130))).map Grid.toRows)
private def box12112_18_gram124_run0 : Option (Grid 12) := box12112_18_gram124_run0Rows.map Grid.ofRows
private theorem box12112_18_gram124_run0_eq : (box12112_18_gram123_left.bind (run row12112Orientation.signs 12 0xb263b372b276b16576837283816351635162863261322130)) = box12112_18_gram124_run0 := by decide +kernel

private theorem box12112_18_gram124_run : box12112_18_gram123_left.bind (run row12112Orientation.signs 12 0xb263b372b276b16576837283816351635162863261322130) = box12112_18_gram124_run0 :=
  box12112_18_gram124_run0_eq

private def box12112_18_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram124_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram124_left : Option (Grid 12) := box12112_18_gram124_leftRows.map Grid.ofRows
private theorem box12112_18_gram124_left_eq : splitChild? row12112Orientation.signs box12112_18_gram124_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram124_left := by decide +kernel

private def box12112_18_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram124_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram124_right : Option (Grid 12) := box12112_18_gram124_rightRows.map Grid.ofRows
private theorem box12112_18_gram124_right_eq : splitChild? row12112Orientation.signs box12112_18_gram124_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram124_right := by decide +kernel

private def box12112_18_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram124_left.bind (run row12112Orientation.signs 10 0xb873b263b372b263b372b263b372936292867683))).map Grid.toRows)
private def box12112_18_gram125_run0 : Option (Grid 12) := box12112_18_gram125_run0Rows.map Grid.ofRows
private theorem box12112_18_gram125_run0_eq : (box12112_18_gram124_left.bind (run row12112Orientation.signs 10 0xb873b263b372b263b372b263b372936292867683)) = box12112_18_gram125_run0 := by decide +kernel

private theorem box12112_18_gram125_run : box12112_18_gram124_left.bind (run row12112Orientation.signs 10 0xb873b263b372b263b372b263b372936292867683) = box12112_18_gram125_run0 :=
  box12112_18_gram125_run0_eq

private def box12112_18_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram125_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram125_left : Option (Grid 12) := box12112_18_gram125_leftRows.map Grid.ofRows
private theorem box12112_18_gram125_left_eq : splitChild? row12112Orientation.signs box12112_18_gram125_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram125_left := by decide +kernel

private def box12112_18_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram125_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram125_right : Option (Grid 12) := box12112_18_gram125_rightRows.map Grid.ofRows
private theorem box12112_18_gram125_right_eq : splitChild? row12112Orientation.signs box12112_18_gram125_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram125_right := by decide +kernel

private def box12112_18_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram125_left.bind (run row12112Orientation.signs 12 0x9276928576b395639382b372936265329286728353828632))).map Grid.toRows)
private def box12112_18_gram126_run0 : Option (Grid 12) := box12112_18_gram126_run0Rows.map Grid.ofRows
private theorem box12112_18_gram126_run0_eq : (box12112_18_gram125_left.bind (run row12112Orientation.signs 12 0x9276928576b395639382b372936265329286728353828632)) = box12112_18_gram126_run0 := by decide +kernel

private theorem box12112_18_gram126_run : box12112_18_gram125_left.bind (run row12112Orientation.signs 12 0x9276928576b395639382b372936265329286728353828632) = box12112_18_gram126_run0 :=
  box12112_18_gram126_run0_eq

def box12112_18_gram126 : Tree 12 := .close 12 0x9276928576b395639382b372936265329286728353828632
private theorem box12112_18_gram126_checked : box12112_18_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram126_run (by decide +kernel)

private def box12112_18_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram125_right.bind (run row12112Orientation.signs 12 0x8296927686b376b3b8739263b387768392837283b8328632))).map Grid.toRows)
private def box12112_18_gram127_run0 : Option (Grid 12) := box12112_18_gram127_run0Rows.map Grid.ofRows
private theorem box12112_18_gram127_run0_eq : (box12112_18_gram125_right.bind (run row12112Orientation.signs 12 0x8296927686b376b3b8739263b387768392837283b8328632)) = box12112_18_gram127_run0 := by decide +kernel

private theorem box12112_18_gram127_run : box12112_18_gram125_right.bind (run row12112Orientation.signs 12 0x8296927686b376b3b8739263b387768392837283b8328632) = box12112_18_gram127_run0 :=
  box12112_18_gram127_run0_eq

def box12112_18_gram127 : Tree 12 := .close 12 0x8296927686b376b3b8739263b387768392837283b8328632
private theorem box12112_18_gram127_checked : box12112_18_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram127_run (by decide +kernel)

def box12112_18_gram125 : Tree 12 := .split 10 0xb873b263b372b263b372b263b372936292867683 2 8 (-126806222895173) box12112_18_gram126 box12112_18_gram127
private theorem box12112_18_gram125_checked : box12112_18_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram125_run box12112_18_gram125_left_eq box12112_18_gram125_right_eq box12112_18_gram126_checked box12112_18_gram127_checked

private def box12112_18_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram124_right.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3b2637263b372a38576b3b2637263b3725386a8b576b3b873b2637263b372b832b5326532538676b38673b2637263b37276b3b263b372b263b372863265326132))).map Grid.toRows)
private def box12112_18_gram128_run0 : Option (Grid 12) := box12112_18_gram128_run0Rows.map Grid.ofRows
private theorem box12112_18_gram128_run0_eq : (box12112_18_gram124_right.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3b2637263b372a38576b3b2637263b3725386a8b576b3b873b2637263b372b832b5326532538676b38673b2637263b37276b3b263b372b263b372863265326132)) = box12112_18_gram128_run0 := by decide +kernel

private def box12112_18_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram128_run0.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3))).map Grid.toRows)
private def box12112_18_gram128_run32 : Option (Grid 12) := box12112_18_gram128_run32Rows.map Grid.ofRows
private theorem box12112_18_gram128_run32_eq : (box12112_18_gram128_run0.bind (run row12112Orientation.signs 32 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3)) = box12112_18_gram128_run32 := by decide +kernel

private def box12112_18_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram128_run32.bind (run row12112Orientation.signs 10 0x5386a8b5a265a6b3b8738673b263a253b372b832))).map Grid.toRows)
private def box12112_18_gram128_run64 : Option (Grid 12) := box12112_18_gram128_run64Rows.map Grid.ofRows
private theorem box12112_18_gram128_run64_eq : (box12112_18_gram128_run32.bind (run row12112Orientation.signs 10 0x5386a8b5a265a6b3b8738673b263a253b372b832)) = box12112_18_gram128_run64 := by decide +kernel

private theorem box12112_18_gram128_run : box12112_18_gram124_right.bind (run row12112Orientation.signs 74 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3b2637263b372a38576b3b2637263b3725386a8b576b3b873b2637263b372b832b5326532538676b38673b2637263b37276b3b263b372b263b372863265326132) = box12112_18_gram128_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3b2637263b372a38576b3b2637263b3725386a8b576b3b873b2637263b372b832b5326532538676b38673b2637263b37276b3b263b372b263b372863265326132 box12112_18_gram128_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3 box12112_18_gram128_run32_eq (box12112_18_gram128_run64_eq))

private def box12112_18_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram128_run64 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram128_left : Option (Grid 12) := box12112_18_gram128_leftRows.map Grid.ofRows
private theorem box12112_18_gram128_left_eq : splitChild? row12112Orientation.signs box12112_18_gram128_run64 0 0 2 8 (-126806222895173) false = box12112_18_gram128_left := by decide +kernel

private def box12112_18_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram128_run64 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram128_right : Option (Grid 12) := box12112_18_gram128_rightRows.map Grid.ofRows
private theorem box12112_18_gram128_right_eq : splitChild? row12112Orientation.signs box12112_18_gram128_run64 0 0 2 8 (-126806222895173) true = box12112_18_gram128_right := by decide +kernel

private theorem box12112_18_gram129_run : box12112_18_gram128_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram128_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram128_left

private def box12112_18_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram128_left 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram129_left : Option (Grid 12) := box12112_18_gram129_leftRows.map Grid.ofRows
private theorem box12112_18_gram129_left_eq : splitChild? row12112Orientation.signs box12112_18_gram128_left 0 0 2 3 (30123848057802) false = box12112_18_gram129_left := by decide +kernel

private def box12112_18_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram128_left 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram129_right : Option (Grid 12) := box12112_18_gram129_rightRows.map Grid.ofRows
private theorem box12112_18_gram129_right_eq : splitChild? row12112Orientation.signs box12112_18_gram128_left 0 0 2 3 (30123848057802) true = box12112_18_gram129_right := by decide +kernel

private def box12112_18_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram129_left.bind (run row12112Orientation.signs 7 0x51baa1b8a182b132813251322130))).map Grid.toRows)
private def box12112_18_gram130_run0 : Option (Grid 12) := box12112_18_gram130_run0Rows.map Grid.ofRows
private theorem box12112_18_gram130_run0_eq : (box12112_18_gram129_left.bind (run row12112Orientation.signs 7 0x51baa1b8a182b132813251322130)) = box12112_18_gram130_run0 := by decide +kernel

private theorem box12112_18_gram130_run : box12112_18_gram129_left.bind (run row12112Orientation.signs 7 0x51baa1b8a182b132813251322130) = box12112_18_gram130_run0 :=
  box12112_18_gram130_run0_eq

def box12112_18_gram130 : Tree 12 := .close 7 0x51baa1b8a182b132813251322130
private theorem box12112_18_gram130_checked : box12112_18_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram130_run (by decide +kernel)

private def box12112_18_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram129_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130))).map Grid.toRows)
private def box12112_18_gram131_run0 : Option (Grid 12) := box12112_18_gram131_run0Rows.map Grid.ofRows
private theorem box12112_18_gram131_run0_eq : (box12112_18_gram129_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130)) = box12112_18_gram131_run0 := by decide +kernel

private theorem box12112_18_gram131_run : box12112_18_gram129_right.bind (run row12112Orientation.signs 5 0xb1a5a152b13251322130) = box12112_18_gram131_run0 :=
  box12112_18_gram131_run0_eq

def box12112_18_gram131 : Tree 12 := .close 5 0xb1a5a152b13251322130
private theorem box12112_18_gram131_checked : box12112_18_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram131_run (by decide +kernel)

def box12112_18_gram129 : Tree 12 := .split 0 0x0 2 3 (30123848057802) box12112_18_gram130 box12112_18_gram131
private theorem box12112_18_gram129_checked : box12112_18_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram128_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram129_run box12112_18_gram129_left_eq box12112_18_gram129_right_eq box12112_18_gram130_checked box12112_18_gram131_checked

private def box12112_18_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram128_right.bind (run row12112Orientation.signs 16 0x2051503151baa1b8a8b5b1a5b87351635382a182b372b832b532b13281325132))).map Grid.toRows)
private def box12112_18_gram132_run0 : Option (Grid 12) := box12112_18_gram132_run0Rows.map Grid.ofRows
private theorem box12112_18_gram132_run0_eq : (box12112_18_gram128_right.bind (run row12112Orientation.signs 16 0x2051503151baa1b8a8b5b1a5b87351635382a182b372b832b532b13281325132)) = box12112_18_gram132_run0 := by decide +kernel

private theorem box12112_18_gram132_run : box12112_18_gram128_right.bind (run row12112Orientation.signs 16 0x2051503151baa1b8a8b5b1a5b87351635382a182b372b832b532b13281325132) = box12112_18_gram132_run0 :=
  box12112_18_gram132_run0_eq

def box12112_18_gram132 : Tree 12 := .close 16 0x2051503151baa1b8a8b5b1a5b87351635382a182b372b832b532b13281325132
private theorem box12112_18_gram132_checked : box12112_18_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram132_run (by decide +kernel)

def box12112_18_gram128 : Tree 12 := .split 74 0x5386a8b5a265a6b3b8738673b263a253b372b832b53265325386a3b576b38673b2637263b372b5326532538676b38673b2637263b37276b3b2637263b3726532538676b37263b37276b38673b2637263b37276b3b2637263b372a38576b3b2637263b3725386a8b576b3b873b2637263b372b832b5326532538676b38673b2637263b37276b3b263b372b263b372863265326132 2 8 (-126806222895173) box12112_18_gram129 box12112_18_gram132
private theorem box12112_18_gram128_checked : box12112_18_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram128_run box12112_18_gram128_left_eq box12112_18_gram128_right_eq box12112_18_gram129_checked box12112_18_gram132_checked

def box12112_18_gram124 : Tree 12 := .split 12 0xb263b372b276b16576837283816351635162863261322130 3 6 (-42788507160522) box12112_18_gram125 box12112_18_gram128
private theorem box12112_18_gram124_checked : box12112_18_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram124_run box12112_18_gram124_left_eq box12112_18_gram124_right_eq box12112_18_gram125_checked box12112_18_gram128_checked

private def box12112_18_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130))).map Grid.toRows)
private def box12112_18_gram133_run0 : Option (Grid 12) := box12112_18_gram133_run0Rows.map Grid.ofRows
private theorem box12112_18_gram133_run0_eq : (box12112_18_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130)) = box12112_18_gram133_run0 := by decide +kernel

private theorem box12112_18_gram133_run : box12112_18_gram123_right.bind (run row12112Orientation.signs 8 0x92718152713251327283516261322130) = box12112_18_gram133_run0 :=
  box12112_18_gram133_run0_eq

private def box12112_18_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram133_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram133_left : Option (Grid 12) := box12112_18_gram133_leftRows.map Grid.ofRows
private theorem box12112_18_gram133_left_eq : splitChild? row12112Orientation.signs box12112_18_gram133_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram133_left := by decide +kernel

private def box12112_18_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram133_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram133_right : Option (Grid 12) := box12112_18_gram133_rightRows.map Grid.ofRows
private theorem box12112_18_gram133_right_eq : splitChild? row12112Orientation.signs box12112_18_gram133_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram133_right := by decide +kernel

private def box12112_18_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram133_left.bind (run row12112Orientation.signs 20 0x82969286928586526598956386526598956365325398956395829562936292869263936286326532))).map Grid.toRows)
private def box12112_18_gram134_run0 : Option (Grid 12) := box12112_18_gram134_run0Rows.map Grid.ofRows
private theorem box12112_18_gram134_run0_eq : (box12112_18_gram133_left.bind (run row12112Orientation.signs 20 0x82969286928586526598956386526598956365325398956395829562936292869263936286326532)) = box12112_18_gram134_run0 := by decide +kernel

private theorem box12112_18_gram134_run : box12112_18_gram133_left.bind (run row12112Orientation.signs 20 0x82969286928586526598956386526598956365325398956395829562936292869263936286326532) = box12112_18_gram134_run0 :=
  box12112_18_gram134_run0_eq

def box12112_18_gram134 : Tree 12 := .close 20 0x82969286928586526598956386526598956365325398956395829562936292869263936286326532
private theorem box12112_18_gram134_checked : box12112_18_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram134_run (by decide +kernel)

private def box12112_18_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram133_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b27676838632b16586737632))).map Grid.toRows)
private def box12112_18_gram135_run0 : Option (Grid 12) := box12112_18_gram135_run0Rows.map Grid.ofRows
private theorem box12112_18_gram135_run0_eq : (box12112_18_gram133_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b27676838632b16586737632)) = box12112_18_gram135_run0 := by decide +kernel

private theorem box12112_18_gram135_run : box12112_18_gram133_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b27676838632b16586737632) = box12112_18_gram135_run0 :=
  box12112_18_gram135_run0_eq

private def box12112_18_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram135_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram135_left : Option (Grid 12) := box12112_18_gram135_leftRows.map Grid.ofRows
private theorem box12112_18_gram135_left_eq : splitChild? row12112Orientation.signs box12112_18_gram135_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram135_left := by decide +kernel

private def box12112_18_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram135_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram135_right : Option (Grid 12) := box12112_18_gram135_rightRows.map Grid.ofRows
private theorem box12112_18_gram135_right_eq : splitChild? row12112Orientation.signs box12112_18_gram135_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram135_right := by decide +kernel

private def box12112_18_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram135_left.bind (run row12112Orientation.signs 27 0xb194b983b873b172b962b271b321b1a5a194b563b2639263b37291729362653271325132927192867283b26353829182b37286328132))).map Grid.toRows)
private def box12112_18_gram136_run0 : Option (Grid 12) := box12112_18_gram136_run0Rows.map Grid.ofRows
private theorem box12112_18_gram136_run0_eq : (box12112_18_gram135_left.bind (run row12112Orientation.signs 27 0xb194b983b873b172b962b271b321b1a5a194b563b2639263b37291729362653271325132927192867283b26353829182b37286328132)) = box12112_18_gram136_run0 := by decide +kernel

private theorem box12112_18_gram136_run : box12112_18_gram135_left.bind (run row12112Orientation.signs 27 0xb194b983b873b172b962b271b321b1a5a194b563b2639263b37291729362653271325132927192867283b26353829182b37286328132) = box12112_18_gram136_run0 :=
  box12112_18_gram136_run0_eq

def box12112_18_gram136 : Tree 12 := .close 27 0xb194b983b873b172b962b271b321b1a5a194b563b2639263b37291729362653271325132927192867283b26353829182b37286328132
private theorem box12112_18_gram136_checked : box12112_18_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram135_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram136_run (by decide +kernel)

private def box12112_18_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram135_right.bind (run row12112Orientation.signs 21 0xb73272b1b271b32121b7b1a5a194b563b2639182b37265327132513292867283b2635382b37286328132))).map Grid.toRows)
private def box12112_18_gram137_run0 : Option (Grid 12) := box12112_18_gram137_run0Rows.map Grid.ofRows
private theorem box12112_18_gram137_run0_eq : (box12112_18_gram135_right.bind (run row12112Orientation.signs 21 0xb73272b1b271b32121b7b1a5a194b563b2639182b37265327132513292867283b2635382b37286328132)) = box12112_18_gram137_run0 := by decide +kernel

private theorem box12112_18_gram137_run : box12112_18_gram135_right.bind (run row12112Orientation.signs 21 0xb73272b1b271b32121b7b1a5a194b563b2639182b37265327132513292867283b2635382b37286328132) = box12112_18_gram137_run0 :=
  box12112_18_gram137_run0_eq

def box12112_18_gram137 : Tree 12 := .close 21 0xb73272b1b271b32121b7b1a5a194b563b2639182b37265327132513292867283b2635382b37286328132
private theorem box12112_18_gram137_checked : box12112_18_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram135_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram137_run (by decide +kernel)

def box12112_18_gram135 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b27676838632b16586737632 2 8 (-126806222895173) box12112_18_gram136 box12112_18_gram137
private theorem box12112_18_gram135_checked : box12112_18_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram135_run box12112_18_gram135_left_eq box12112_18_gram135_right_eq box12112_18_gram136_checked box12112_18_gram137_checked

def box12112_18_gram133 : Tree 12 := .split 8 0x92718152713251327283516261322130 3 6 (-42788507160522) box12112_18_gram134 box12112_18_gram135
private theorem box12112_18_gram133_checked : box12112_18_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram133_run box12112_18_gram133_left_eq box12112_18_gram133_right_eq box12112_18_gram134_checked box12112_18_gram135_checked

def box12112_18_gram123 : Tree 12 := .split 1 0x8652 2 3 (36930289253690) box12112_18_gram124 box12112_18_gram133
private theorem box12112_18_gram123_checked : box12112_18_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram123_run box12112_18_gram123_left_eq box12112_18_gram123_right_eq box12112_18_gram124_checked box12112_18_gram133_checked

def box12112_18_gram103 : Tree 12 := .split 3 0x726365326130 2 8 (-138304980232202) box12112_18_gram104 box12112_18_gram123
private theorem box12112_18_gram103_checked : box12112_18_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram103_run box12112_18_gram103_left_eq box12112_18_gram103_right_eq box12112_18_gram104_checked box12112_18_gram123_checked

def box12112_18_gram87 : Tree 12 := .split 1 0x6032 3 6 (-54697365799326) box12112_18_gram88 box12112_18_gram103
private theorem box12112_18_gram87_checked : box12112_18_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram87_run box12112_18_gram87_left_eq box12112_18_gram87_right_eq box12112_18_gram88_checked box12112_18_gram103_checked

private def box12112_18_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_18_gram138_run0 : Option (Grid 12) := box12112_18_gram138_run0Rows.map Grid.ofRows
private theorem box12112_18_gram138_run0_eq : (box12112_18_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_18_gram138_run0 := by decide +kernel

private theorem box12112_18_gram138_run : box12112_18_gram86_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_18_gram138_run0 :=
  box12112_18_gram138_run0_eq

private def box12112_18_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram138_run0 0 0 3 6 (-54697365799326) false).map Grid.toRows)
private def box12112_18_gram138_left : Option (Grid 12) := box12112_18_gram138_leftRows.map Grid.ofRows
private theorem box12112_18_gram138_left_eq : splitChild? row12112Orientation.signs box12112_18_gram138_run0 0 0 3 6 (-54697365799326) false = box12112_18_gram138_left := by decide +kernel

private def box12112_18_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram138_run0 0 0 3 6 (-54697365799326) true).map Grid.toRows)
private def box12112_18_gram138_right : Option (Grid 12) := box12112_18_gram138_rightRows.map Grid.ofRows
private theorem box12112_18_gram138_right_eq : splitChild? row12112Orientation.signs box12112_18_gram138_run0 0 0 3 6 (-54697365799326) true = box12112_18_gram138_right := by decide +kernel

private def box12112_18_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram138_left.bind (run row12112Orientation.signs 26 0x98658692659295829562865292716598829672969286768372839172956286329271829672838632713282968673726386326532))).map Grid.toRows)
private def box12112_18_gram139_run0 : Option (Grid 12) := box12112_18_gram139_run0Rows.map Grid.ofRows
private theorem box12112_18_gram139_run0_eq : (box12112_18_gram138_left.bind (run row12112Orientation.signs 26 0x98658692659295829562865292716598829672969286768372839172956286329271829672838632713282968673726386326532)) = box12112_18_gram139_run0 := by decide +kernel

private theorem box12112_18_gram139_run : box12112_18_gram138_left.bind (run row12112Orientation.signs 26 0x98658692659295829562865292716598829672969286768372839172956286329271829672838632713282968673726386326532) = box12112_18_gram139_run0 :=
  box12112_18_gram139_run0_eq

def box12112_18_gram139 : Tree 12 := .close 26 0x98658692659295829562865292716598829672969286768372839172956286329271829672838632713282968673726386326532
private theorem box12112_18_gram139_checked : box12112_18_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram139_run (by decide +kernel)

private def box12112_18_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram138_right.bind (run row12112Orientation.signs 6 0x512086735063936265326130))).map Grid.toRows)
private def box12112_18_gram140_run0 : Option (Grid 12) := box12112_18_gram140_run0Rows.map Grid.ofRows
private theorem box12112_18_gram140_run0_eq : (box12112_18_gram138_right.bind (run row12112Orientation.signs 6 0x512086735063936265326130)) = box12112_18_gram140_run0 := by decide +kernel

private theorem box12112_18_gram140_run : box12112_18_gram138_right.bind (run row12112Orientation.signs 6 0x512086735063936265326130) = box12112_18_gram140_run0 :=
  box12112_18_gram140_run0_eq

private def box12112_18_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram140_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram140_left : Option (Grid 12) := box12112_18_gram140_leftRows.map Grid.ofRows
private theorem box12112_18_gram140_left_eq : splitChild? row12112Orientation.signs box12112_18_gram140_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram140_left := by decide +kernel

private def box12112_18_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram140_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram140_right : Option (Grid 12) := box12112_18_gram140_rightRows.map Grid.ofRows
private theorem box12112_18_gram140_right_eq : splitChild? row12112Orientation.signs box12112_18_gram140_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram140_right := by decide +kernel

private def box12112_18_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram140_left.bind (run row12112Orientation.signs 10 0x9862863292712130329882967296928676838632))).map Grid.toRows)
private def box12112_18_gram141_run0 : Option (Grid 12) := box12112_18_gram141_run0Rows.map Grid.ofRows
private theorem box12112_18_gram141_run0_eq : (box12112_18_gram140_left.bind (run row12112Orientation.signs 10 0x9862863292712130329882967296928676838632)) = box12112_18_gram141_run0 := by decide +kernel

private theorem box12112_18_gram141_run : box12112_18_gram140_left.bind (run row12112Orientation.signs 10 0x9862863292712130329882967296928676838632) = box12112_18_gram141_run0 :=
  box12112_18_gram141_run0_eq

def box12112_18_gram141 : Tree 12 := .close 10 0x9862863292712130329882967296928676838632
private theorem box12112_18_gram141_checked : box12112_18_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram140_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram141_run (by decide +kernel)

private theorem box12112_18_gram142_run : box12112_18_gram140_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram140_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram140_right

private def box12112_18_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram140_right 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram142_left : Option (Grid 12) := box12112_18_gram142_leftRows.map Grid.ofRows
private theorem box12112_18_gram142_left_eq : splitChild? row12112Orientation.signs box12112_18_gram140_right 0 0 2 3 (64156054037244) false = box12112_18_gram142_left := by decide +kernel

private def box12112_18_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram140_right 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram142_right : Option (Grid 12) := box12112_18_gram142_rightRows.map Grid.ofRows
private theorem box12112_18_gram142_right_eq : splitChild? row12112Orientation.signs box12112_18_gram140_right 0 0 2 3 (64156054037244) true = box12112_18_gram142_right := by decide +kernel

private def box12112_18_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram142_left.bind (run row12112Orientation.signs 5 0x72838152813251322130))).map Grid.toRows)
private def box12112_18_gram143_run0 : Option (Grid 12) := box12112_18_gram143_run0Rows.map Grid.ofRows
private theorem box12112_18_gram143_run0_eq : (box12112_18_gram142_left.bind (run row12112Orientation.signs 5 0x72838152813251322130)) = box12112_18_gram143_run0 := by decide +kernel

private theorem box12112_18_gram143_run : box12112_18_gram142_left.bind (run row12112Orientation.signs 5 0x72838152813251322130) = box12112_18_gram143_run0 :=
  box12112_18_gram143_run0_eq

private def box12112_18_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram143_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram143_left : Option (Grid 12) := box12112_18_gram143_leftRows.map Grid.ofRows
private theorem box12112_18_gram143_left_eq : splitChild? row12112Orientation.signs box12112_18_gram143_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram143_left := by decide +kernel

private def box12112_18_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram143_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram143_right : Option (Grid 12) := box12112_18_gram143_rightRows.map Grid.ofRows
private theorem box12112_18_gram143_right_eq : splitChild? row12112Orientation.signs box12112_18_gram143_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram143_right := by decide +kernel

private def box12112_18_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram143_left.bind (run row12112Orientation.signs 8 0x82969285956395629263936286326532))).map Grid.toRows)
private def box12112_18_gram144_run0 : Option (Grid 12) := box12112_18_gram144_run0Rows.map Grid.ofRows
private theorem box12112_18_gram144_run0_eq : (box12112_18_gram143_left.bind (run row12112Orientation.signs 8 0x82969285956395629263936286326532)) = box12112_18_gram144_run0 := by decide +kernel

private theorem box12112_18_gram144_run : box12112_18_gram143_left.bind (run row12112Orientation.signs 8 0x82969285956395629263936286326532) = box12112_18_gram144_run0 :=
  box12112_18_gram144_run0_eq

def box12112_18_gram144 : Tree 12 := .close 8 0x82969285956395629263936286326532
private theorem box12112_18_gram144_checked : box12112_18_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram144_run (by decide +kernel)

private def box12112_18_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram143_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032))).map Grid.toRows)
private def box12112_18_gram145_run0 : Option (Grid 12) := box12112_18_gram145_run0Rows.map Grid.ofRows
private theorem box12112_18_gram145_run0_eq : (box12112_18_gram143_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032)) = box12112_18_gram145_run0 := by decide +kernel

private theorem box12112_18_gram145_run : box12112_18_gram143_right.bind (run row12112Orientation.signs 9 0x927171329183867372639362653261326032) = box12112_18_gram145_run0 :=
  box12112_18_gram145_run0_eq

private def box12112_18_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram145_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram145_left : Option (Grid 12) := box12112_18_gram145_leftRows.map Grid.ofRows
private theorem box12112_18_gram145_left_eq : splitChild? row12112Orientation.signs box12112_18_gram145_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram145_left := by decide +kernel

private def box12112_18_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram145_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram145_right : Option (Grid 12) := box12112_18_gram145_rightRows.map Grid.ofRows
private theorem box12112_18_gram145_right_eq : splitChild? row12112Orientation.signs box12112_18_gram145_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram145_right := by decide +kernel

private def box12112_18_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram145_left.bind (run row12112Orientation.signs 14 0x92869285869295628632927182967296928676837283918386328132))).map Grid.toRows)
private def box12112_18_gram146_run0 : Option (Grid 12) := box12112_18_gram146_run0Rows.map Grid.ofRows
private theorem box12112_18_gram146_run0_eq : (box12112_18_gram145_left.bind (run row12112Orientation.signs 14 0x92869285869295628632927182967296928676837283918386328132)) = box12112_18_gram146_run0 := by decide +kernel

private theorem box12112_18_gram146_run : box12112_18_gram145_left.bind (run row12112Orientation.signs 14 0x92869285869295628632927182967296928676837283918386328132) = box12112_18_gram146_run0 :=
  box12112_18_gram146_run0_eq

def box12112_18_gram146 : Tree 12 := .close 14 0x92869285869295628632927182967296928676837283918386328132
private theorem box12112_18_gram146_checked : box12112_18_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram146_run (by decide +kernel)

private def box12112_18_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram145_right.bind (run row12112Orientation.signs 31 0x8421849042968196928691869086619442936483869293628032849143919271907192869086918380638692936271327032927192867283718386328132))).map Grid.toRows)
private def box12112_18_gram147_run0 : Option (Grid 12) := box12112_18_gram147_run0Rows.map Grid.ofRows
private theorem box12112_18_gram147_run0_eq : (box12112_18_gram145_right.bind (run row12112Orientation.signs 31 0x8421849042968196928691869086619442936483869293628032849143919271907192869086918380638692936271327032927192867283718386328132)) = box12112_18_gram147_run0 := by decide +kernel

private theorem box12112_18_gram147_run : box12112_18_gram145_right.bind (run row12112Orientation.signs 31 0x8421849042968196928691869086619442936483869293628032849143919271907192869086918380638692936271327032927192867283718386328132) = box12112_18_gram147_run0 :=
  box12112_18_gram147_run0_eq

def box12112_18_gram147 : Tree 12 := .close 31 0x8421849042968196928691869086619442936483869293628032849143919271907192869086918380638692936271327032927192867283718386328132
private theorem box12112_18_gram147_checked : box12112_18_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram147_run (by decide +kernel)

def box12112_18_gram145 : Tree 12 := .split 9 0x927171329183867372639362653261326032 2 8 (-126806222895173) box12112_18_gram146 box12112_18_gram147
private theorem box12112_18_gram145_checked : box12112_18_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram145_run box12112_18_gram145_left_eq box12112_18_gram145_right_eq box12112_18_gram146_checked box12112_18_gram147_checked

def box12112_18_gram143 : Tree 12 := .split 5 0x72838152813251322130 3 6 (-42788507160522) box12112_18_gram144 box12112_18_gram145
private theorem box12112_18_gram143_checked : box12112_18_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram142_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram143_run box12112_18_gram143_left_eq box12112_18_gram143_right_eq box12112_18_gram144_checked box12112_18_gram145_checked

private def box12112_18_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram142_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_18_gram148_run0 : Option (Grid 12) := box12112_18_gram148_run0Rows.map Grid.ofRows
private theorem box12112_18_gram148_run0_eq : (box12112_18_gram142_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_18_gram148_run0 := by decide +kernel

private theorem box12112_18_gram148_run : box12112_18_gram142_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_18_gram148_run0 :=
  box12112_18_gram148_run0_eq

def box12112_18_gram148 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_18_gram148_checked : box12112_18_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram148_run (by decide +kernel)

def box12112_18_gram142 : Tree 12 := .split 0 0x0 2 3 (64156054037244) box12112_18_gram143 box12112_18_gram148
private theorem box12112_18_gram142_checked : box12112_18_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram140_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram142_run box12112_18_gram142_left_eq box12112_18_gram142_right_eq box12112_18_gram143_checked box12112_18_gram148_checked

def box12112_18_gram140 : Tree 12 := .split 6 0x512086735063936265326130 2 8 (-138304980232202) box12112_18_gram141 box12112_18_gram142
private theorem box12112_18_gram140_checked : box12112_18_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram140_run box12112_18_gram140_left_eq box12112_18_gram140_right_eq box12112_18_gram141_checked box12112_18_gram142_checked

def box12112_18_gram138 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-54697365799326) box12112_18_gram139 box12112_18_gram140
private theorem box12112_18_gram138_checked : box12112_18_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram86_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram138_run box12112_18_gram138_left_eq box12112_18_gram138_right_eq box12112_18_gram139_checked box12112_18_gram140_checked

def box12112_18_gram86 : Tree 12 := .split 0 0x0 2 3 (50543171645467) box12112_18_gram87 box12112_18_gram138
theorem box12112_18_gram86_checked : box12112_18_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram70_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram86_run box12112_18_gram86_left_eq box12112_18_gram86_right_eq box12112_18_gram87_checked box12112_18_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
