module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram91_right.bind (run row12112Orientation.signs 2 0x72636130))).map Grid.toRows)
private def box12112_23_gram111_run0 : Option (Grid 12) := box12112_23_gram111_run0Rows.map Grid.ofRows
private theorem box12112_23_gram111_run0_eq : (box12112_23_gram91_right.bind (run row12112Orientation.signs 2 0x72636130)) = box12112_23_gram111_run0 := by decide +kernel

private theorem box12112_23_gram111_run : box12112_23_gram91_right.bind (run row12112Orientation.signs 2 0x72636130) = box12112_23_gram111_run0 :=
  box12112_23_gram111_run0_eq

private def box12112_23_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram111_run0 0 0 2 8 (-139582440434176) false).map Grid.toRows)
private def box12112_23_gram111_left : Option (Grid 12) := box12112_23_gram111_leftRows.map Grid.ofRows
private theorem box12112_23_gram111_left_eq : splitChild? row12112Orientation.signs box12112_23_gram111_run0 0 0 2 8 (-139582440434176) false = box12112_23_gram111_left := by decide +kernel

private def box12112_23_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram111_run0 0 0 2 8 (-139582440434176) true).map Grid.toRows)
private def box12112_23_gram111_right : Option (Grid 12) := box12112_23_gram111_rightRows.map Grid.ofRows
private theorem box12112_23_gram111_right_eq : splitChild? row12112Orientation.signs box12112_23_gram111_run0 0 0 2 8 (-139582440434176) true = box12112_23_gram111_right := by decide +kernel

private def box12112_23_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram111_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_23_gram112_run0 : Option (Grid 12) := box12112_23_gram112_run0Rows.map Grid.ofRows
private theorem box12112_23_gram112_run0_eq : (box12112_23_gram111_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_23_gram112_run0 := by decide +kernel

private theorem box12112_23_gram112_run : box12112_23_gram111_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_23_gram112_run0 :=
  box12112_23_gram112_run0_eq

private def box12112_23_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram112_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram112_left : Option (Grid 12) := box12112_23_gram112_leftRows.map Grid.ofRows
private theorem box12112_23_gram112_left_eq : splitChild? row12112Orientation.signs box12112_23_gram112_run0 0 0 2 3 (38978760866757) false = box12112_23_gram112_left := by decide +kernel

private def box12112_23_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram112_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram112_right : Option (Grid 12) := box12112_23_gram112_rightRows.map Grid.ofRows
private theorem box12112_23_gram112_right_eq : splitChild? row12112Orientation.signs box12112_23_gram112_run0 0 0 2 3 (38978760866757) true = box12112_23_gram112_right := by decide +kernel

private def box12112_23_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram112_left.bind (run row12112Orientation.signs 4 0x7563516265322130))).map Grid.toRows)
private def box12112_23_gram113_run0 : Option (Grid 12) := box12112_23_gram113_run0Rows.map Grid.ofRows
private theorem box12112_23_gram113_run0_eq : (box12112_23_gram112_left.bind (run row12112Orientation.signs 4 0x7563516265322130)) = box12112_23_gram113_run0 := by decide +kernel

private theorem box12112_23_gram113_run : box12112_23_gram112_left.bind (run row12112Orientation.signs 4 0x7563516265322130) = box12112_23_gram113_run0 :=
  box12112_23_gram113_run0_eq

private def box12112_23_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram113_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram113_left : Option (Grid 12) := box12112_23_gram113_leftRows.map Grid.ofRows
private theorem box12112_23_gram113_left_eq : splitChild? row12112Orientation.signs box12112_23_gram113_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram113_left := by decide +kernel

private def box12112_23_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram113_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram113_right : Option (Grid 12) := box12112_23_gram113_rightRows.map Grid.ofRows
private theorem box12112_23_gram113_right_eq : splitChild? row12112Orientation.signs box12112_23_gram113_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram113_right := by decide +kernel

private def box12112_23_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram113_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_23_gram114_run0 : Option (Grid 12) := box12112_23_gram114_run0Rows.map Grid.ofRows
private theorem box12112_23_gram114_run0_eq : (box12112_23_gram113_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_23_gram114_run0 := by decide +kernel

private theorem box12112_23_gram114_run : box12112_23_gram113_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_23_gram114_run0 :=
  box12112_23_gram114_run0_eq

private def box12112_23_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram114_run0 0 0 2 8 (-150807926270222) false).map Grid.toRows)
private def box12112_23_gram114_left : Option (Grid 12) := box12112_23_gram114_leftRows.map Grid.ofRows
private theorem box12112_23_gram114_left_eq : splitChild? row12112Orientation.signs box12112_23_gram114_run0 0 0 2 8 (-150807926270222) false = box12112_23_gram114_left := by decide +kernel

private def box12112_23_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram114_run0 0 0 2 8 (-150807926270222) true).map Grid.toRows)
private def box12112_23_gram114_right : Option (Grid 12) := box12112_23_gram114_rightRows.map Grid.ofRows
private theorem box12112_23_gram114_right_eq : splitChild? row12112Orientation.signs box12112_23_gram114_run0 0 0 2 8 (-150807926270222) true = box12112_23_gram114_right := by decide +kernel

private def box12112_23_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram114_left.bind (run row12112Orientation.signs 6 0x728591727532928672838632))).map Grid.toRows)
private def box12112_23_gram115_run0 : Option (Grid 12) := box12112_23_gram115_run0Rows.map Grid.ofRows
private theorem box12112_23_gram115_run0_eq : (box12112_23_gram114_left.bind (run row12112Orientation.signs 6 0x728591727532928672838632)) = box12112_23_gram115_run0 := by decide +kernel

private theorem box12112_23_gram115_run : box12112_23_gram114_left.bind (run row12112Orientation.signs 6 0x728591727532928672838632) = box12112_23_gram115_run0 :=
  box12112_23_gram115_run0_eq

private def box12112_23_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram115_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram115_left : Option (Grid 12) := box12112_23_gram115_leftRows.map Grid.ofRows
private theorem box12112_23_gram115_left_eq : splitChild? row12112Orientation.signs box12112_23_gram115_run0 0 0 2 3 (32510292184609) false = box12112_23_gram115_left := by decide +kernel

private def box12112_23_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram115_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram115_right : Option (Grid 12) := box12112_23_gram115_rightRows.map Grid.ofRows
private theorem box12112_23_gram115_right_eq : splitChild? row12112Orientation.signs box12112_23_gram115_run0 0 0 2 3 (32510292184609) true = box12112_23_gram115_right := by decide +kernel

private def box12112_23_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram115_left.bind (run row12112Orientation.signs 14 0x95829271928693659582863271329271927676837283865265322130))).map Grid.toRows)
private def box12112_23_gram116_run0 : Option (Grid 12) := box12112_23_gram116_run0Rows.map Grid.ofRows
private theorem box12112_23_gram116_run0_eq : (box12112_23_gram115_left.bind (run row12112Orientation.signs 14 0x95829271928693659582863271329271927676837283865265322130)) = box12112_23_gram116_run0 := by decide +kernel

private theorem box12112_23_gram116_run : box12112_23_gram115_left.bind (run row12112Orientation.signs 14 0x95829271928693659582863271329271927676837283865265322130) = box12112_23_gram116_run0 :=
  box12112_23_gram116_run0_eq

private def box12112_23_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram116_run0 0 0 3 6 (-46256677329034) false).map Grid.toRows)
private def box12112_23_gram116_left : Option (Grid 12) := box12112_23_gram116_leftRows.map Grid.ofRows
private theorem box12112_23_gram116_left_eq : splitChild? row12112Orientation.signs box12112_23_gram116_run0 0 0 3 6 (-46256677329034) false = box12112_23_gram116_left := by decide +kernel

private def box12112_23_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram116_run0 0 0 3 6 (-46256677329034) true).map Grid.toRows)
private def box12112_23_gram116_right : Option (Grid 12) := box12112_23_gram116_rightRows.map Grid.ofRows
private theorem box12112_23_gram116_right_eq : splitChild? row12112Orientation.signs box12112_23_gram116_run0 0 0 3 6 (-46256677329034) true = box12112_23_gram116_right := by decide +kernel

private def box12112_23_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram116_left.bind (run row12112Orientation.signs 4 0x3296928686938632))).map Grid.toRows)
private def box12112_23_gram117_run0 : Option (Grid 12) := box12112_23_gram117_run0Rows.map Grid.ofRows
private theorem box12112_23_gram117_run0_eq : (box12112_23_gram116_left.bind (run row12112Orientation.signs 4 0x3296928686938632)) = box12112_23_gram117_run0 := by decide +kernel

private theorem box12112_23_gram117_run : box12112_23_gram116_left.bind (run row12112Orientation.signs 4 0x3296928686938632) = box12112_23_gram117_run0 :=
  box12112_23_gram117_run0_eq

def box12112_23_gram117 : Tree 12 := .close 4 0x3296928686938632
private theorem box12112_23_gram117_checked : box12112_23_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram117_run (by decide +kernel)

private def box12112_23_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram116_right.bind (run row12112Orientation.signs 17 0x97212130729821973296917697837683926392716197928686939176936565326132))).map Grid.toRows)
private def box12112_23_gram118_run0 : Option (Grid 12) := box12112_23_gram118_run0Rows.map Grid.ofRows
private theorem box12112_23_gram118_run0_eq : (box12112_23_gram116_right.bind (run row12112Orientation.signs 17 0x97212130729821973296917697837683926392716197928686939176936565326132)) = box12112_23_gram118_run0 := by decide +kernel

private theorem box12112_23_gram118_run : box12112_23_gram116_right.bind (run row12112Orientation.signs 17 0x97212130729821973296917697837683926392716197928686939176936565326132) = box12112_23_gram118_run0 :=
  box12112_23_gram118_run0_eq

def box12112_23_gram118 : Tree 12 := .close 17 0x97212130729821973296917697837683926392716197928686939176936565326132
private theorem box12112_23_gram118_checked : box12112_23_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram118_run (by decide +kernel)

def box12112_23_gram116 : Tree 12 := .split 14 0x95829271928693659582863271329271927676837283865265322130 3 6 (-46256677329034) box12112_23_gram117 box12112_23_gram118
private theorem box12112_23_gram116_checked : box12112_23_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram116_run box12112_23_gram116_left_eq box12112_23_gram116_right_eq box12112_23_gram117_checked box12112_23_gram118_checked

private def box12112_23_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram115_right.bind (run row12112Orientation.signs 5 0x82969263936292712130))).map Grid.toRows)
private def box12112_23_gram119_run0 : Option (Grid 12) := box12112_23_gram119_run0Rows.map Grid.ofRows
private theorem box12112_23_gram119_run0_eq : (box12112_23_gram115_right.bind (run row12112Orientation.signs 5 0x82969263936292712130)) = box12112_23_gram119_run0 := by decide +kernel

private theorem box12112_23_gram119_run : box12112_23_gram115_right.bind (run row12112Orientation.signs 5 0x82969263936292712130) = box12112_23_gram119_run0 :=
  box12112_23_gram119_run0_eq

def box12112_23_gram119 : Tree 12 := .close 5 0x82969263936292712130
private theorem box12112_23_gram119_checked : box12112_23_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram119_run (by decide +kernel)

def box12112_23_gram115 : Tree 12 := .split 6 0x728591727532928672838632 2 3 (32510292184609) box12112_23_gram116 box12112_23_gram119
private theorem box12112_23_gram115_checked : box12112_23_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram115_run box12112_23_gram115_left_eq box12112_23_gram115_right_eq box12112_23_gram116_checked box12112_23_gram119_checked

private def box12112_23_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram114_right.bind (run row12112Orientation.signs 6 0x936595829172928672838632))).map Grid.toRows)
private def box12112_23_gram120_run0 : Option (Grid 12) := box12112_23_gram120_run0Rows.map Grid.ofRows
private theorem box12112_23_gram120_run0_eq : (box12112_23_gram114_right.bind (run row12112Orientation.signs 6 0x936595829172928672838632)) = box12112_23_gram120_run0 := by decide +kernel

private theorem box12112_23_gram120_run : box12112_23_gram114_right.bind (run row12112Orientation.signs 6 0x936595829172928672838632) = box12112_23_gram120_run0 :=
  box12112_23_gram120_run0_eq

private def box12112_23_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram120_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram120_left : Option (Grid 12) := box12112_23_gram120_leftRows.map Grid.ofRows
private theorem box12112_23_gram120_left_eq : splitChild? row12112Orientation.signs box12112_23_gram120_run0 0 0 2 3 (32510292184609) false = box12112_23_gram120_left := by decide +kernel

private def box12112_23_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram120_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram120_right : Option (Grid 12) := box12112_23_gram120_rightRows.map Grid.ofRows
private theorem box12112_23_gram120_right_eq : splitChild? row12112Orientation.signs box12112_23_gram120_run0 0 0 2 3 (32510292184609) true = box12112_23_gram120_right := by decide +kernel

private def box12112_23_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram120_left.bind (run row12112Orientation.signs 4 0x8296926392839271))).map Grid.toRows)
private def box12112_23_gram121_run0 : Option (Grid 12) := box12112_23_gram121_run0Rows.map Grid.ofRows
private theorem box12112_23_gram121_run0_eq : (box12112_23_gram120_left.bind (run row12112Orientation.signs 4 0x8296926392839271)) = box12112_23_gram121_run0 := by decide +kernel

private theorem box12112_23_gram121_run : box12112_23_gram120_left.bind (run row12112Orientation.signs 4 0x8296926392839271) = box12112_23_gram121_run0 :=
  box12112_23_gram121_run0_eq

def box12112_23_gram121 : Tree 12 := .close 4 0x8296926392839271
private theorem box12112_23_gram121_checked : box12112_23_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram121_run (by decide +kernel)

private def box12112_23_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram120_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_23_gram122_run0 : Option (Grid 12) := box12112_23_gram122_run0Rows.map Grid.ofRows
private theorem box12112_23_gram122_run0_eq : (box12112_23_gram120_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_23_gram122_run0 := by decide +kernel

private theorem box12112_23_gram122_run : box12112_23_gram120_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_23_gram122_run0 :=
  box12112_23_gram122_run0_eq

def box12112_23_gram122 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_23_gram122_checked : box12112_23_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram122_run (by decide +kernel)

def box12112_23_gram120 : Tree 12 := .split 6 0x936595829172928672838632 2 3 (32510292184609) box12112_23_gram121 box12112_23_gram122
private theorem box12112_23_gram120_checked : box12112_23_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram120_run box12112_23_gram120_left_eq box12112_23_gram120_right_eq box12112_23_gram121_checked box12112_23_gram122_checked

def box12112_23_gram114 : Tree 12 := .split 1 0x8673 2 8 (-150807926270222) box12112_23_gram115 box12112_23_gram120
private theorem box12112_23_gram114_checked : box12112_23_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram114_run box12112_23_gram114_left_eq box12112_23_gram114_right_eq box12112_23_gram115_checked box12112_23_gram120_checked

private def box12112_23_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram113_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_23_gram123_run0 : Option (Grid 12) := box12112_23_gram123_run0Rows.map Grid.ofRows
private theorem box12112_23_gram123_run0_eq : (box12112_23_gram113_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_23_gram123_run0 := by decide +kernel

private theorem box12112_23_gram123_run : box12112_23_gram113_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_23_gram123_run0 :=
  box12112_23_gram123_run0_eq

private def box12112_23_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram123_run0 0 0 2 8 (-150807926270222) false).map Grid.toRows)
private def box12112_23_gram123_left : Option (Grid 12) := box12112_23_gram123_leftRows.map Grid.ofRows
private theorem box12112_23_gram123_left_eq : splitChild? row12112Orientation.signs box12112_23_gram123_run0 0 0 2 8 (-150807926270222) false = box12112_23_gram123_left := by decide +kernel

private def box12112_23_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram123_run0 0 0 2 8 (-150807926270222) true).map Grid.toRows)
private def box12112_23_gram123_right : Option (Grid 12) := box12112_23_gram123_rightRows.map Grid.ofRows
private theorem box12112_23_gram123_right_eq : splitChild? row12112Orientation.signs box12112_23_gram123_run0 0 0 2 8 (-150807926270222) true = box12112_23_gram123_right := by decide +kernel

private def box12112_23_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram123_left.bind (run row12112Orientation.signs 5 0x72857532728381635082))).map Grid.toRows)
private def box12112_23_gram124_run0 : Option (Grid 12) := box12112_23_gram124_run0Rows.map Grid.ofRows
private theorem box12112_23_gram124_run0_eq : (box12112_23_gram123_left.bind (run row12112Orientation.signs 5 0x72857532728381635082)) = box12112_23_gram124_run0 := by decide +kernel

private theorem box12112_23_gram124_run : box12112_23_gram123_left.bind (run row12112Orientation.signs 5 0x72857532728381635082) = box12112_23_gram124_run0 :=
  box12112_23_gram124_run0_eq

private def box12112_23_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram124_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram124_left : Option (Grid 12) := box12112_23_gram124_leftRows.map Grid.ofRows
private theorem box12112_23_gram124_left_eq : splitChild? row12112Orientation.signs box12112_23_gram124_run0 0 0 2 3 (32510292184609) false = box12112_23_gram124_left := by decide +kernel

private def box12112_23_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram124_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram124_right : Option (Grid 12) := box12112_23_gram124_rightRows.map Grid.ofRows
private theorem box12112_23_gram124_right_eq : splitChild? row12112Orientation.signs box12112_23_gram124_run0 0 0 2 3 (32510292184609) true = box12112_23_gram124_right := by decide +kernel

private def box12112_23_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram124_left.bind (run row12112Orientation.signs 5 0x71327283865265322130))).map Grid.toRows)
private def box12112_23_gram125_run0 : Option (Grid 12) := box12112_23_gram125_run0Rows.map Grid.ofRows
private theorem box12112_23_gram125_run0_eq : (box12112_23_gram124_left.bind (run row12112Orientation.signs 5 0x71327283865265322130)) = box12112_23_gram125_run0 := by decide +kernel

private theorem box12112_23_gram125_run : box12112_23_gram124_left.bind (run row12112Orientation.signs 5 0x71327283865265322130) = box12112_23_gram125_run0 :=
  box12112_23_gram125_run0_eq

private def box12112_23_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram125_run0 0 0 3 6 (-34420500987139) false).map Grid.toRows)
private def box12112_23_gram125_left : Option (Grid 12) := box12112_23_gram125_leftRows.map Grid.ofRows
private theorem box12112_23_gram125_left_eq : splitChild? row12112Orientation.signs box12112_23_gram125_run0 0 0 3 6 (-34420500987139) false = box12112_23_gram125_left := by decide +kernel

private def box12112_23_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram125_run0 0 0 3 6 (-34420500987139) true).map Grid.toRows)
private def box12112_23_gram125_right : Option (Grid 12) := box12112_23_gram125_rightRows.map Grid.ofRows
private theorem box12112_23_gram125_right_eq : splitChild? row12112Orientation.signs box12112_23_gram125_run0 0 0 3 6 (-34420500987139) true = box12112_23_gram125_right := by decide +kernel

private def box12112_23_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram125_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b163b372a051b2635163b37261979783b263b3729365b2639582b372a194b2639172a05292719286b376768350628632653261326032))).map Grid.toRows)
private def box12112_23_gram126_run0 : Option (Grid 12) := box12112_23_gram126_run0Rows.map Grid.ofRows
private theorem box12112_23_gram126_run0_eq : (box12112_23_gram125_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b163b372a051b2635163b37261979783b263b3729365b2639582b372a194b2639172a05292719286b376768350628632653261326032)) = box12112_23_gram126_run0 := by decide +kernel

private def box12112_23_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram126_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372))).map Grid.toRows)
private def box12112_23_gram126_run32 : Option (Grid 12) := box12112_23_gram126_run32Rows.map Grid.ofRows
private theorem box12112_23_gram126_run32_eq : (box12112_23_gram126_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372)) = box12112_23_gram126_run32 := by decide +kernel

private theorem box12112_23_gram126_run : box12112_23_gram125_left.bind (run row12112Orientation.signs 38 0xb263b372b263b372b263b372b263b372b263b372b263b163b372a051b2635163b37261979783b263b3729365b2639582b372a194b2639172a05292719286b376768350628632653261326032) = box12112_23_gram126_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b263b372b263b372b263b372b263b372b263b163b372a051b2635163b37261979783b263b3729365b2639582b372a194b2639172a05292719286b376768350628632653261326032 box12112_23_gram126_run0_eq (box12112_23_gram126_run32_eq)

private def box12112_23_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram126_run32 0 0 2 8 (-156420669188245) false).map Grid.toRows)
private def box12112_23_gram126_left : Option (Grid 12) := box12112_23_gram126_leftRows.map Grid.ofRows
private theorem box12112_23_gram126_left_eq : splitChild? row12112Orientation.signs box12112_23_gram126_run32 0 0 2 8 (-156420669188245) false = box12112_23_gram126_left := by decide +kernel

private def box12112_23_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram126_run32 0 0 2 8 (-156420669188245) true).map Grid.toRows)
private def box12112_23_gram126_right : Option (Grid 12) := box12112_23_gram126_rightRows.map Grid.ofRows
private theorem box12112_23_gram126_right_eq : splitChild? row12112Orientation.signs box12112_23_gram126_run32 0 0 2 8 (-156420669188245) true = box12112_23_gram126_right := by decide +kernel

private def box12112_23_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram126_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b263926381635163b063b872b3729172b5326532b132a051a941a150a0b8619792869176a8b5936576837283b2635163b063958253825082b372b8328632b532b0328032))).map Grid.toRows)
private def box12112_23_gram127_run0 : Option (Grid 12) := box12112_23_gram127_run0Rows.map Grid.ofRows
private theorem box12112_23_gram127_run0_eq : (box12112_23_gram126_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b263926381635163b063b872b3729172b5326532b132a051a941a150a0b8619792869176a8b5936576837283b2635163b063958253825082b372b8328632b532b0328032)) = box12112_23_gram127_run0 := by decide +kernel

private def box12112_23_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram127_run0.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b2639263))).map Grid.toRows)
private def box12112_23_gram127_run32 : Option (Grid 12) := box12112_23_gram127_run32Rows.map Grid.ofRows
private theorem box12112_23_gram127_run32_eq : (box12112_23_gram127_run0.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b2639263)) = box12112_23_gram127_run32 := by decide +kernel

private theorem box12112_23_gram127_run : box12112_23_gram126_left.bind (run row12112Orientation.signs 47 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b263926381635163b063b872b3729172b5326532b132a051a941a150a0b8619792869176a8b5936576837283b2635163b063958253825082b372b8328632b532b0328032) = box12112_23_gram127_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b263926381635163b063b872b3729172b5326532b132a051a941a150a0b8619792869176a8b5936576837283b2635163b063958253825082b372b8328632b532b0328032 box12112_23_gram127_run0_eq (box12112_23_gram127_run32_eq)

def box12112_23_gram127 : Tree 12 := .close 47 0xb1a2a152a2b1a251a15051baa1b8a0b82197a8b5b1a5a1949783b263926381635163b063b872b3729172b5326532b132a051a941a150a0b8619792869176a8b5936576837283b2635163b063958253825082b372b8328632b532b0328032
private theorem box12112_23_gram127_checked : box12112_23_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram127_run (by decide +kernel)

private def box12112_23_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram126_right.bind (run row12112Orientation.signs 7 0x3296928686939362928692838632))).map Grid.toRows)
private def box12112_23_gram128_run0 : Option (Grid 12) := box12112_23_gram128_run0Rows.map Grid.ofRows
private theorem box12112_23_gram128_run0_eq : (box12112_23_gram126_right.bind (run row12112Orientation.signs 7 0x3296928686939362928692838632)) = box12112_23_gram128_run0 := by decide +kernel

private theorem box12112_23_gram128_run : box12112_23_gram126_right.bind (run row12112Orientation.signs 7 0x3296928686939362928692838632) = box12112_23_gram128_run0 :=
  box12112_23_gram128_run0_eq

def box12112_23_gram128 : Tree 12 := .close 7 0x3296928686939362928692838632
private theorem box12112_23_gram128_checked : box12112_23_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram128_run (by decide +kernel)

def box12112_23_gram126 : Tree 12 := .split 38 0xb263b372b263b372b263b372b263b372b263b372b263b163b372a051b2635163b37261979783b263b3729365b2639582b372a194b2639172a05292719286b376768350628632653261326032 2 8 (-156420669188245) box12112_23_gram127 box12112_23_gram128
private theorem box12112_23_gram126_checked : box12112_23_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram126_run box12112_23_gram126_left_eq box12112_23_gram126_right_eq box12112_23_gram127_checked box12112_23_gram128_checked

private def box12112_23_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram125_right.bind (run row12112Orientation.signs 29 0xa8b5b263b372b832b532b263b372b263b372b263b372a194b263b163b3729172b263b372b263a0529286b3765163506286327632653261326032))).map Grid.toRows)
private def box12112_23_gram129_run0 : Option (Grid 12) := box12112_23_gram129_run0Rows.map Grid.ofRows
private theorem box12112_23_gram129_run0_eq : (box12112_23_gram125_right.bind (run row12112Orientation.signs 29 0xa8b5b263b372b832b532b263b372b263b372b263b372a194b263b163b3729172b263b372b263a0529286b3765163506286327632653261326032)) = box12112_23_gram129_run0 := by decide +kernel

private theorem box12112_23_gram129_run : box12112_23_gram125_right.bind (run row12112Orientation.signs 29 0xa8b5b263b372b832b532b263b372b263b372b263b372a194b263b163b3729172b263b372b263a0529286b3765163506286327632653261326032) = box12112_23_gram129_run0 :=
  box12112_23_gram129_run0_eq

private def box12112_23_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram129_run0 0 0 2 8 (-156420669188245) false).map Grid.toRows)
private def box12112_23_gram129_left : Option (Grid 12) := box12112_23_gram129_leftRows.map Grid.ofRows
private theorem box12112_23_gram129_left_eq : splitChild? row12112Orientation.signs box12112_23_gram129_run0 0 0 2 8 (-156420669188245) false = box12112_23_gram129_left := by decide +kernel

private def box12112_23_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram129_run0 0 0 2 8 (-156420669188245) true).map Grid.toRows)
private def box12112_23_gram129_right : Option (Grid 12) := box12112_23_gram129_rightRows.map Grid.ofRows
private theorem box12112_23_gram129_right_eq : splitChild? row12112Orientation.signs box12112_23_gram129_run0 0 0 2 8 (-156420669188245) true = box12112_23_gram129_right := by decide +kernel

private def box12112_23_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram129_left.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5a1945163b53265327132a941a721a15051baa0b861979176a8b5b1a5a285768372835163b06353825082b372b8328632b532b1328032a051))).map Grid.toRows)
private def box12112_23_gram130_run0 : Option (Grid 12) := box12112_23_gram130_run0Rows.map Grid.ofRows
private theorem box12112_23_gram130_run0_eq : (box12112_23_gram129_left.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5a1945163b53265327132a941a721a15051baa0b861979176a8b5b1a5a285768372835163b06353825082b372b8328632b532b1328032a051)) = box12112_23_gram130_run0 := by decide +kernel

private theorem box12112_23_gram130_run : box12112_23_gram129_left.bind (run row12112Orientation.signs 31 0x51baa1b7b1a5a1945163b53265327132a941a721a15051baa0b861979176a8b5b1a5a285768372835163b06353825082b372b8328632b532b1328032a051) = box12112_23_gram130_run0 :=
  box12112_23_gram130_run0_eq

def box12112_23_gram130 : Tree 12 := .close 31 0x51baa1b7b1a5a1945163b53265327132a941a721a15051baa0b861979176a8b5b1a5a285768372835163b06353825082b372b8328632b532b1328032a051
private theorem box12112_23_gram130_checked : box12112_23_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram129_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram130_run (by decide +kernel)

private def box12112_23_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram129_right.bind (run row12112Orientation.signs 12 0xb1a5b563b37251bab1a57283b5635163658253828632b132))).map Grid.toRows)
private def box12112_23_gram131_run0 : Option (Grid 12) := box12112_23_gram131_run0Rows.map Grid.ofRows
private theorem box12112_23_gram131_run0_eq : (box12112_23_gram129_right.bind (run row12112Orientation.signs 12 0xb1a5b563b37251bab1a57283b5635163658253828632b132)) = box12112_23_gram131_run0 := by decide +kernel

private theorem box12112_23_gram131_run : box12112_23_gram129_right.bind (run row12112Orientation.signs 12 0xb1a5b563b37251bab1a57283b5635163658253828632b132) = box12112_23_gram131_run0 :=
  box12112_23_gram131_run0_eq

def box12112_23_gram131 : Tree 12 := .close 12 0xb1a5b563b37251bab1a57283b5635163658253828632b132
private theorem box12112_23_gram131_checked : box12112_23_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram129_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram131_run (by decide +kernel)

def box12112_23_gram129 : Tree 12 := .split 29 0xa8b5b263b372b832b532b263b372b263b372b263b372a194b263b163b3729172b263b372b263a0529286b3765163506286327632653261326032 2 8 (-156420669188245) box12112_23_gram130 box12112_23_gram131
private theorem box12112_23_gram129_checked : box12112_23_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram129_run box12112_23_gram129_left_eq box12112_23_gram129_right_eq box12112_23_gram130_checked box12112_23_gram131_checked

def box12112_23_gram125 : Tree 12 := .split 5 0x71327283865265322130 3 6 (-34420500987139) box12112_23_gram126 box12112_23_gram129
private theorem box12112_23_gram125_checked : box12112_23_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram125_run box12112_23_gram125_left_eq box12112_23_gram125_right_eq box12112_23_gram126_checked box12112_23_gram129_checked

private def box12112_23_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram124_right.bind (run row12112Orientation.signs 32 0x618484636132869164814381436186216321619781969783918386929362763284914391927161978196928691767683728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_23_gram132_run0 : Option (Grid 12) := box12112_23_gram132_run0Rows.map Grid.ofRows
private theorem box12112_23_gram132_run0_eq : (box12112_23_gram124_right.bind (run row12112Orientation.signs 32 0x618484636132869164814381436186216321619781969783918386929362763284914391927161978196928691767683728391839362863281327132613292712130)) = box12112_23_gram132_run0 := by decide +kernel

private def box12112_23_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram132_run0.bind (run row12112Orientation.signs 1 0x6184))).map Grid.toRows)
private def box12112_23_gram132_run32 : Option (Grid 12) := box12112_23_gram132_run32Rows.map Grid.ofRows
private theorem box12112_23_gram132_run32_eq : (box12112_23_gram132_run0.bind (run row12112Orientation.signs 1 0x6184)) = box12112_23_gram132_run32 := by decide +kernel

private theorem box12112_23_gram132_run : box12112_23_gram124_right.bind (run row12112Orientation.signs 33 0x618484636132869164814381436186216321619781969783918386929362763284914391927161978196928691767683728391839362863281327132613292712130) = box12112_23_gram132_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x618484636132869164814381436186216321619781969783918386929362763284914391927161978196928691767683728391839362863281327132613292712130 box12112_23_gram132_run0_eq (box12112_23_gram132_run32_eq)

def box12112_23_gram132 : Tree 12 := .close 33 0x618484636132869164814381436186216321619781969783918386929362763284914391927161978196928691767683728391839362863281327132613292712130
private theorem box12112_23_gram132_checked : box12112_23_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram132_run (by decide +kernel)

def box12112_23_gram124 : Tree 12 := .split 5 0x72857532728381635082 2 3 (32510292184609) box12112_23_gram125 box12112_23_gram132
private theorem box12112_23_gram124_checked : box12112_23_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram124_run box12112_23_gram124_left_eq box12112_23_gram124_right_eq box12112_23_gram125_checked box12112_23_gram132_checked

private def box12112_23_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram123_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b163b372917271329286b27676837283516353828632))).map Grid.toRows)
private def box12112_23_gram133_run0 : Option (Grid 12) := box12112_23_gram133_run0Rows.map Grid.ofRows
private theorem box12112_23_gram133_run0_eq : (box12112_23_gram123_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b163b372917271329286b27676837283516353828632)) = box12112_23_gram133_run0 := by decide +kernel

private theorem box12112_23_gram133_run : box12112_23_gram123_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b163b372917271329286b27676837283516353828632) = box12112_23_gram133_run0 :=
  box12112_23_gram133_run0_eq

private def box12112_23_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram133_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram133_left : Option (Grid 12) := box12112_23_gram133_leftRows.map Grid.ofRows
private theorem box12112_23_gram133_left_eq : splitChild? row12112Orientation.signs box12112_23_gram133_run0 0 0 2 3 (32510292184609) false = box12112_23_gram133_left := by decide +kernel

private def box12112_23_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram133_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram133_right : Option (Grid 12) := box12112_23_gram133_rightRows.map Grid.ofRows
private theorem box12112_23_gram133_right_eq : splitChild? row12112Orientation.signs box12112_23_gram133_run0 0 0 2 3 (32510292184609) true = box12112_23_gram133_right := by decide +kernel

private def box12112_23_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram133_left.bind (run row12112Orientation.signs 26 0x51baa1b8a187a8b5a7b5b1a5a194b873b3729172b832b532b132b2635163b3727532653292867283816353828632713261322130))).map Grid.toRows)
private def box12112_23_gram134_run0 : Option (Grid 12) := box12112_23_gram134_run0Rows.map Grid.ofRows
private theorem box12112_23_gram134_run0_eq : (box12112_23_gram133_left.bind (run row12112Orientation.signs 26 0x51baa1b8a187a8b5a7b5b1a5a194b873b3729172b832b532b132b2635163b3727532653292867283816353828632713261322130)) = box12112_23_gram134_run0 := by decide +kernel

private theorem box12112_23_gram134_run : box12112_23_gram133_left.bind (run row12112Orientation.signs 26 0x51baa1b8a187a8b5a7b5b1a5a194b873b3729172b832b532b132b2635163b3727532653292867283816353828632713261322130) = box12112_23_gram134_run0 :=
  box12112_23_gram134_run0_eq

def box12112_23_gram134 : Tree 12 := .close 26 0x51baa1b8a187a8b5a7b5b1a5a194b873b3729172b832b532b132b2635163b3727532653292867283816353828632713261322130
private theorem box12112_23_gram134_checked : box12112_23_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram133_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram134_run (by decide +kernel)

private def box12112_23_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram133_right.bind (run row12112Orientation.signs 15 0xb172713272b1b1a5a194728391839362b532b13281327132513292712130))).map Grid.toRows)
private def box12112_23_gram135_run0 : Option (Grid 12) := box12112_23_gram135_run0Rows.map Grid.ofRows
private theorem box12112_23_gram135_run0_eq : (box12112_23_gram133_right.bind (run row12112Orientation.signs 15 0xb172713272b1b1a5a194728391839362b532b13281327132513292712130)) = box12112_23_gram135_run0 := by decide +kernel

private theorem box12112_23_gram135_run : box12112_23_gram133_right.bind (run row12112Orientation.signs 15 0xb172713272b1b1a5a194728391839362b532b13281327132513292712130) = box12112_23_gram135_run0 :=
  box12112_23_gram135_run0_eq

def box12112_23_gram135 : Tree 12 := .close 15 0xb172713272b1b1a5a194728391839362b532b13281327132513292712130
private theorem box12112_23_gram135_checked : box12112_23_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram135_run (by decide +kernel)

def box12112_23_gram133 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b163b372917271329286b27676837283516353828632 2 3 (32510292184609) box12112_23_gram134 box12112_23_gram135
private theorem box12112_23_gram133_checked : box12112_23_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram133_run box12112_23_gram133_left_eq box12112_23_gram133_right_eq box12112_23_gram134_checked box12112_23_gram135_checked

def box12112_23_gram123 : Tree 12 := .split 3 0x865265326132 2 8 (-150807926270222) box12112_23_gram124 box12112_23_gram133
private theorem box12112_23_gram123_checked : box12112_23_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram123_run box12112_23_gram123_left_eq box12112_23_gram123_right_eq box12112_23_gram124_checked box12112_23_gram133_checked

def box12112_23_gram113 : Tree 12 := .split 4 0x7563516265322130 3 6 (-40338589158086) box12112_23_gram114 box12112_23_gram123
private theorem box12112_23_gram113_checked : box12112_23_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram113_run box12112_23_gram113_left_eq box12112_23_gram113_right_eq box12112_23_gram114_checked box12112_23_gram123_checked

private def box12112_23_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram112_right.bind (run row12112Orientation.signs 17 0x71329271728575327285753271327521728372635163516286326532813261322130))).map Grid.toRows)
private def box12112_23_gram136_run0 : Option (Grid 12) := box12112_23_gram136_run0Rows.map Grid.ofRows
private theorem box12112_23_gram136_run0_eq : (box12112_23_gram112_right.bind (run row12112Orientation.signs 17 0x71329271728575327285753271327521728372635163516286326532813261322130)) = box12112_23_gram136_run0 := by decide +kernel

private theorem box12112_23_gram136_run : box12112_23_gram112_right.bind (run row12112Orientation.signs 17 0x71329271728575327285753271327521728372635163516286326532813261322130) = box12112_23_gram136_run0 :=
  box12112_23_gram136_run0_eq

private def box12112_23_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram136_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram136_left : Option (Grid 12) := box12112_23_gram136_leftRows.map Grid.ofRows
private theorem box12112_23_gram136_left_eq : splitChild? row12112Orientation.signs box12112_23_gram136_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram136_left := by decide +kernel

private def box12112_23_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram136_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram136_right : Option (Grid 12) := box12112_23_gram136_rightRows.map Grid.ofRows
private theorem box12112_23_gram136_right_eq : splitChild? row12112Orientation.signs box12112_23_gram136_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram136_right := by decide +kernel

private def box12112_23_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram136_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_23_gram137_run0 : Option (Grid 12) := box12112_23_gram137_run0Rows.map Grid.ofRows
private theorem box12112_23_gram137_run0_eq : (box12112_23_gram136_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_23_gram137_run0 := by decide +kernel

private theorem box12112_23_gram137_run : box12112_23_gram136_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_23_gram137_run0 :=
  box12112_23_gram137_run0_eq

def box12112_23_gram137 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_23_gram137_checked : box12112_23_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram137_run (by decide +kernel)

private def box12112_23_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram136_right.bind (run row12112Orientation.signs 7 0x9362927191839362928686736132))).map Grid.toRows)
private def box12112_23_gram138_run0 : Option (Grid 12) := box12112_23_gram138_run0Rows.map Grid.ofRows
private theorem box12112_23_gram138_run0_eq : (box12112_23_gram136_right.bind (run row12112Orientation.signs 7 0x9362927191839362928686736132)) = box12112_23_gram138_run0 := by decide +kernel

private theorem box12112_23_gram138_run : box12112_23_gram136_right.bind (run row12112Orientation.signs 7 0x9362927191839362928686736132) = box12112_23_gram138_run0 :=
  box12112_23_gram138_run0_eq

private def box12112_23_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram138_run0 0 0 2 8 (-150807926270222) false).map Grid.toRows)
private def box12112_23_gram138_left : Option (Grid 12) := box12112_23_gram138_leftRows.map Grid.ofRows
private theorem box12112_23_gram138_left_eq : splitChild? row12112Orientation.signs box12112_23_gram138_run0 0 0 2 8 (-150807926270222) false = box12112_23_gram138_left := by decide +kernel

private def box12112_23_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram138_run0 0 0 2 8 (-150807926270222) true).map Grid.toRows)
private def box12112_23_gram138_right : Option (Grid 12) := box12112_23_gram138_rightRows.map Grid.ofRows
private theorem box12112_23_gram138_right_eq : splitChild? row12112Orientation.signs box12112_23_gram138_run0 0 0 2 8 (-150807926270222) true = box12112_23_gram138_right := by decide +kernel

private def box12112_23_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram138_left.bind (run row12112Orientation.signs 3 0x719676838632))).map Grid.toRows)
private def box12112_23_gram139_run0 : Option (Grid 12) := box12112_23_gram139_run0Rows.map Grid.ofRows
private theorem box12112_23_gram139_run0_eq : (box12112_23_gram138_left.bind (run row12112Orientation.signs 3 0x719676838632)) = box12112_23_gram139_run0 := by decide +kernel

private theorem box12112_23_gram139_run : box12112_23_gram138_left.bind (run row12112Orientation.signs 3 0x719676838632) = box12112_23_gram139_run0 :=
  box12112_23_gram139_run0_eq

def box12112_23_gram139 : Tree 12 := .close 3 0x719676838632
private theorem box12112_23_gram139_checked : box12112_23_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram139_run (by decide +kernel)

private def box12112_23_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram138_right.bind (run row12112Orientation.signs 28 0x6194648386928491927143616198819692867183869243919271619881969286728581939183869293627532713292719286728591838132))).map Grid.toRows)
private def box12112_23_gram140_run0 : Option (Grid 12) := box12112_23_gram140_run0Rows.map Grid.ofRows
private theorem box12112_23_gram140_run0_eq : (box12112_23_gram138_right.bind (run row12112Orientation.signs 28 0x6194648386928491927143616198819692867183869243919271619881969286728581939183869293627532713292719286728591838132)) = box12112_23_gram140_run0 := by decide +kernel

private theorem box12112_23_gram140_run : box12112_23_gram138_right.bind (run row12112Orientation.signs 28 0x6194648386928491927143616198819692867183869243919271619881969286728581939183869293627532713292719286728591838132) = box12112_23_gram140_run0 :=
  box12112_23_gram140_run0_eq

def box12112_23_gram140 : Tree 12 := .close 28 0x6194648386928491927143616198819692867183869243919271619881969286728581939183869293627532713292719286728591838132
private theorem box12112_23_gram140_checked : box12112_23_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram140_run (by decide +kernel)

def box12112_23_gram138 : Tree 12 := .split 7 0x9362927191839362928686736132 2 8 (-150807926270222) box12112_23_gram139 box12112_23_gram140
private theorem box12112_23_gram138_checked : box12112_23_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram138_run box12112_23_gram138_left_eq box12112_23_gram138_right_eq box12112_23_gram139_checked box12112_23_gram140_checked

def box12112_23_gram136 : Tree 12 := .split 17 0x71329271728575327285753271327521728372635163516286326532813261322130 3 6 (-40338589158086) box12112_23_gram137 box12112_23_gram138
private theorem box12112_23_gram136_checked : box12112_23_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram112_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram136_run box12112_23_gram136_left_eq box12112_23_gram136_right_eq box12112_23_gram137_checked box12112_23_gram138_checked

def box12112_23_gram112 : Tree 12 := .split 2 0x76838632 2 3 (38978760866757) box12112_23_gram113 box12112_23_gram136
private theorem box12112_23_gram112_checked : box12112_23_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram112_run box12112_23_gram112_left_eq box12112_23_gram112_right_eq box12112_23_gram113_checked box12112_23_gram136_checked

private theorem box12112_23_gram141_run : box12112_23_gram111_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram111_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram111_right

private def box12112_23_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram111_right 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram141_left : Option (Grid 12) := box12112_23_gram141_leftRows.map Grid.ofRows
private theorem box12112_23_gram141_left_eq : splitChild? row12112Orientation.signs box12112_23_gram111_right 0 0 2 3 (38978760866757) false = box12112_23_gram141_left := by decide +kernel

private def box12112_23_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram111_right 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram141_right : Option (Grid 12) := box12112_23_gram141_rightRows.map Grid.ofRows
private theorem box12112_23_gram141_right_eq : splitChild? row12112Orientation.signs box12112_23_gram111_right 0 0 2 3 (38978760866757) true = box12112_23_gram141_right := by decide +kernel

private def box12112_23_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram141_left.bind (run row12112Orientation.signs 7 0x7283816351628652653261322130))).map Grid.toRows)
private def box12112_23_gram142_run0 : Option (Grid 12) := box12112_23_gram142_run0Rows.map Grid.ofRows
private theorem box12112_23_gram142_run0_eq : (box12112_23_gram141_left.bind (run row12112Orientation.signs 7 0x7283816351628652653261322130)) = box12112_23_gram142_run0 := by decide +kernel

private theorem box12112_23_gram142_run : box12112_23_gram141_left.bind (run row12112Orientation.signs 7 0x7283816351628652653261322130) = box12112_23_gram142_run0 :=
  box12112_23_gram142_run0_eq

private def box12112_23_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram142_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram142_left : Option (Grid 12) := box12112_23_gram142_leftRows.map Grid.ofRows
private theorem box12112_23_gram142_left_eq : splitChild? row12112Orientation.signs box12112_23_gram142_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram142_left := by decide +kernel

private def box12112_23_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram142_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram142_right : Option (Grid 12) := box12112_23_gram142_rightRows.map Grid.ofRows
private theorem box12112_23_gram142_right_eq : splitChild? row12112Orientation.signs box12112_23_gram142_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram142_right := by decide +kernel

private def box12112_23_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram142_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b276b165768351638632))).map Grid.toRows)
private def box12112_23_gram143_run0 : Option (Grid 12) := box12112_23_gram143_run0Rows.map Grid.ofRows
private theorem box12112_23_gram143_run0_eq : (box12112_23_gram142_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b276b165768351638632)) = box12112_23_gram143_run0 := by decide +kernel

private theorem box12112_23_gram143_run : box12112_23_gram142_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b276b165768351638632) = box12112_23_gram143_run0 :=
  box12112_23_gram143_run0_eq

private def box12112_23_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram143_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram143_left : Option (Grid 12) := box12112_23_gram143_leftRows.map Grid.ofRows
private theorem box12112_23_gram143_left_eq : splitChild? row12112Orientation.signs box12112_23_gram143_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram143_left := by decide +kernel

private def box12112_23_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram143_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram143_right : Option (Grid 12) := box12112_23_gram143_rightRows.map Grid.ofRows
private theorem box12112_23_gram143_right_eq : splitChild? row12112Orientation.signs box12112_23_gram143_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram143_right := by decide +kernel

private def box12112_23_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram143_left.bind (run row12112Orientation.signs 17 0x83968693936292869285869395638692958293629263928393626532928653828632))).map Grid.toRows)
private def box12112_23_gram144_run0 : Option (Grid 12) := box12112_23_gram144_run0Rows.map Grid.ofRows
private theorem box12112_23_gram144_run0_eq : (box12112_23_gram143_left.bind (run row12112Orientation.signs 17 0x83968693936292869285869395638692958293629263928393626532928653828632)) = box12112_23_gram144_run0 := by decide +kernel

private theorem box12112_23_gram144_run : box12112_23_gram143_left.bind (run row12112Orientation.signs 17 0x83968693936292869285869395638692958293629263928393626532928653828632) = box12112_23_gram144_run0 :=
  box12112_23_gram144_run0_eq

def box12112_23_gram144 : Tree 12 := .close 17 0x83968693936292869285869395638692958293629263928393626532928653828632
private theorem box12112_23_gram144_checked : box12112_23_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram144_run (by decide +kernel)

private def box12112_23_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram143_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b8739563b2639582a182b3729362b832b5324031a3b7a8b5a7b5a2859283b873b563b2635163b3729362b832753265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_23_gram145_run0 : Option (Grid 12) := box12112_23_gram145_run0Rows.map Grid.ofRows
private theorem box12112_23_gram145_run0_eq : (box12112_23_gram143_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b8739563b2639582a182b3729362b832b5324031a3b7a8b5a7b5a2859283b873b563b2635163b3729362b832753265325132438192867283b2635382b37286328132)) = box12112_23_gram145_run0 := by decide +kernel

private def box12112_23_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram145_run0.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b873))).map Grid.toRows)
private def box12112_23_gram145_run32 : Option (Grid 12) := box12112_23_gram145_run32Rows.map Grid.ofRows
private theorem box12112_23_gram145_run32_eq : (box12112_23_gram145_run0.bind (run row12112Orientation.signs 27 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b873)) = box12112_23_gram145_run32 := by decide +kernel

private theorem box12112_23_gram145_run : box12112_23_gram143_right.bind (run row12112Orientation.signs 59 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b8739563b2639582a182b3729362b832b5324031a3b7a8b5a7b5a2859283b873b563b2635163b3729362b832753265325132438192867283b2635382b37286328132) = box12112_23_gram145_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b8739563b2639582a182b3729362b832b5324031a3b7a8b5a7b5a2859283b873b563b2635163b3729362b832753265325132438192867283b2635382b37286328132 box12112_23_gram145_run0_eq (box12112_23_gram145_run32_eq)

def box12112_23_gram145 : Tree 12 := .close 59 0x51baa1b8a8b5b1a4b873b453a182b832b532b1324310b3875496a8b5a2b3b2636453a253b832b532a34140314310b3875496a3b5b8739563b2639582a182b3729362b832b5324031a3b7a8b5a7b5a2859283b873b563b2635163b3729362b832753265325132438192867283b2635382b37286328132
private theorem box12112_23_gram145_checked : box12112_23_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram145_run (by decide +kernel)

def box12112_23_gram143 : Tree 12 := .split 11 0xb263b372b263b372b263b372b276b165768351638632 2 8 (-128356954598131) box12112_23_gram144 box12112_23_gram145
private theorem box12112_23_gram143_checked : box12112_23_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram142_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram143_run box12112_23_gram143_left_eq box12112_23_gram143_right_eq box12112_23_gram144_checked box12112_23_gram145_checked

private def box12112_23_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram142_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b163b372b263b372b2767632))).map Grid.toRows)
private def box12112_23_gram146_run0 : Option (Grid 12) := box12112_23_gram146_run0Rows.map Grid.ofRows
private theorem box12112_23_gram146_run0_eq : (box12112_23_gram142_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b163b372b263b372b2767632)) = box12112_23_gram146_run0 := by decide +kernel

private theorem box12112_23_gram146_run : box12112_23_gram142_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b163b372b263b372b2767632) = box12112_23_gram146_run0 :=
  box12112_23_gram146_run0_eq

private def box12112_23_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram146_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram146_left : Option (Grid 12) := box12112_23_gram146_leftRows.map Grid.ofRows
private theorem box12112_23_gram146_left_eq : splitChild? row12112Orientation.signs box12112_23_gram146_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram146_left := by decide +kernel

private def box12112_23_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram146_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram146_right : Option (Grid 12) := box12112_23_gram146_rightRows.map Grid.ofRows
private theorem box12112_23_gram146_right_eq : splitChild? row12112Orientation.signs box12112_23_gram146_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram146_right := by decide +kernel

private def box12112_23_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram146_left.bind (run row12112Orientation.signs 17 0xa8b5b873b263b372b832b532a285b263b372a8b57283b873b2635382b372b832b532))).map Grid.toRows)
private def box12112_23_gram147_run0 : Option (Grid 12) := box12112_23_gram147_run0Rows.map Grid.ofRows
private theorem box12112_23_gram147_run0_eq : (box12112_23_gram146_left.bind (run row12112Orientation.signs 17 0xa8b5b873b263b372b832b532a285b263b372a8b57283b873b2635382b372b832b532)) = box12112_23_gram147_run0 := by decide +kernel

private theorem box12112_23_gram147_run : box12112_23_gram146_left.bind (run row12112Orientation.signs 17 0xa8b5b873b263b372b832b532a285b263b372a8b57283b873b2635382b372b832b532) = box12112_23_gram147_run0 :=
  box12112_23_gram147_run0_eq

private def box12112_23_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram147_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram147_left : Option (Grid 12) := box12112_23_gram147_leftRows.map Grid.ofRows
private theorem box12112_23_gram147_left_eq : splitChild? row12112Orientation.signs box12112_23_gram147_run0 0 0 2 3 (32510292184609) false = box12112_23_gram147_left := by decide +kernel

private def box12112_23_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram147_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram147_right : Option (Grid 12) := box12112_23_gram147_rightRows.map Grid.ofRows
private theorem box12112_23_gram147_right_eq : splitChild? row12112Orientation.signs box12112_23_gram147_run0 0 0 2 3 (32510292184609) true = box12112_23_gram147_right := by decide +kernel

private def box12112_23_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram147_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b563a1826532b132813251322130))).map Grid.toRows)
private def box12112_23_gram148_run0 : Option (Grid 12) := box12112_23_gram148_run0Rows.map Grid.ofRows
private theorem box12112_23_gram148_run0_eq : (box12112_23_gram147_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b563a1826532b132813251322130)) = box12112_23_gram148_run0 := by decide +kernel

private theorem box12112_23_gram148_run : box12112_23_gram147_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b563a1826532b132813251322130) = box12112_23_gram148_run0 :=
  box12112_23_gram148_run0_eq

def box12112_23_gram148 : Tree 12 := .close 10 0x51baa1b8a8b5b563a1826532b132813251322130
private theorem box12112_23_gram148_checked : box12112_23_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram147_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram148_run (by decide +kernel)

private def box12112_23_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram147_right.bind (run row12112Orientation.signs 11 0xb1a5b5635382a182b372b5326532b132813251322130))).map Grid.toRows)
private def box12112_23_gram149_run0 : Option (Grid 12) := box12112_23_gram149_run0Rows.map Grid.ofRows
private theorem box12112_23_gram149_run0_eq : (box12112_23_gram147_right.bind (run row12112Orientation.signs 11 0xb1a5b5635382a182b372b5326532b132813251322130)) = box12112_23_gram149_run0 := by decide +kernel

private theorem box12112_23_gram149_run : box12112_23_gram147_right.bind (run row12112Orientation.signs 11 0xb1a5b5635382a182b372b5326532b132813251322130) = box12112_23_gram149_run0 :=
  box12112_23_gram149_run0_eq

def box12112_23_gram149 : Tree 12 := .close 11 0xb1a5b5635382a182b372b5326532b132813251322130
private theorem box12112_23_gram149_checked : box12112_23_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram149_run (by decide +kernel)

def box12112_23_gram147 : Tree 12 := .split 17 0xa8b5b873b263b372b832b532a285b263b372a8b57283b873b2635382b372b832b532 2 3 (32510292184609) box12112_23_gram148 box12112_23_gram149
private theorem box12112_23_gram147_checked : box12112_23_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram147_run box12112_23_gram147_left_eq box12112_23_gram147_right_eq box12112_23_gram148_checked box12112_23_gram149_checked

private def box12112_23_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram146_right.bind (run row12112Orientation.signs 30 0x2051503151baa1b8a187a8b5a7b5b873b832b5327532b1325132b387538686b3b873b2635163b8326532b3877283b873b2635382b372b83286328132))).map Grid.toRows)
private def box12112_23_gram150_run0 : Option (Grid 12) := box12112_23_gram150_run0Rows.map Grid.ofRows
private theorem box12112_23_gram150_run0_eq : (box12112_23_gram146_right.bind (run row12112Orientation.signs 30 0x2051503151baa1b8a187a8b5a7b5b873b832b5327532b1325132b387538686b3b873b2635163b8326532b3877283b873b2635382b372b83286328132)) = box12112_23_gram150_run0 := by decide +kernel

private theorem box12112_23_gram150_run : box12112_23_gram146_right.bind (run row12112Orientation.signs 30 0x2051503151baa1b8a187a8b5a7b5b873b832b5327532b1325132b387538686b3b873b2635163b8326532b3877283b873b2635382b372b83286328132) = box12112_23_gram150_run0 :=
  box12112_23_gram150_run0_eq

def box12112_23_gram150 : Tree 12 := .close 30 0x2051503151baa1b8a187a8b5a7b5b873b832b5327532b1325132b387538686b3b873b2635163b8326532b3877283b873b2635382b372b83286328132
private theorem box12112_23_gram150_checked : box12112_23_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram150_run (by decide +kernel)

def box12112_23_gram146 : Tree 12 := .split 11 0xb263b372b263b372b263b163b372b263b372b2767632 2 8 (-128356954598131) box12112_23_gram147 box12112_23_gram150
private theorem box12112_23_gram146_checked : box12112_23_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram142_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram146_run box12112_23_gram146_left_eq box12112_23_gram146_right_eq box12112_23_gram147_checked box12112_23_gram150_checked

def box12112_23_gram142 : Tree 12 := .split 7 0x7283816351628652653261322130 3 6 (-40338589158086) box12112_23_gram143 box12112_23_gram146
private theorem box12112_23_gram142_checked : box12112_23_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram141_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram142_run box12112_23_gram142_left_eq box12112_23_gram142_right_eq box12112_23_gram143_checked box12112_23_gram146_checked

private def box12112_23_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram141_right.bind (run row12112Orientation.signs 6 0x7283b2635162653261322130))).map Grid.toRows)
private def box12112_23_gram151_run0 : Option (Grid 12) := box12112_23_gram151_run0Rows.map Grid.ofRows
private theorem box12112_23_gram151_run0_eq : (box12112_23_gram141_right.bind (run row12112Orientation.signs 6 0x7283b2635162653261322130)) = box12112_23_gram151_run0 := by decide +kernel

private theorem box12112_23_gram151_run : box12112_23_gram141_right.bind (run row12112Orientation.signs 6 0x7283b2635162653261322130) = box12112_23_gram151_run0 :=
  box12112_23_gram151_run0_eq

private def box12112_23_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram151_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram151_left : Option (Grid 12) := box12112_23_gram151_leftRows.map Grid.ofRows
private theorem box12112_23_gram151_left_eq : splitChild? row12112Orientation.signs box12112_23_gram151_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram151_left := by decide +kernel

private def box12112_23_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram151_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram151_right : Option (Grid 12) := box12112_23_gram151_rightRows.map Grid.ofRows
private theorem box12112_23_gram151_right_eq : splitChild? row12112Orientation.signs box12112_23_gram151_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram151_right := by decide +kernel

private def box12112_23_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram151_left.bind (run row12112Orientation.signs 3 0x936292718673))).map Grid.toRows)
private def box12112_23_gram152_run0 : Option (Grid 12) := box12112_23_gram152_run0Rows.map Grid.ofRows
private theorem box12112_23_gram152_run0_eq : (box12112_23_gram151_left.bind (run row12112Orientation.signs 3 0x936292718673)) = box12112_23_gram152_run0 := by decide +kernel

private theorem box12112_23_gram152_run : box12112_23_gram151_left.bind (run row12112Orientation.signs 3 0x936292718673) = box12112_23_gram152_run0 :=
  box12112_23_gram152_run0_eq

private def box12112_23_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram152_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram152_left : Option (Grid 12) := box12112_23_gram152_leftRows.map Grid.ofRows
private theorem box12112_23_gram152_left_eq : splitChild? row12112Orientation.signs box12112_23_gram152_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram152_left := by decide +kernel

private def box12112_23_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram152_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram152_right : Option (Grid 12) := box12112_23_gram152_rightRows.map Grid.ofRows
private theorem box12112_23_gram152_right_eq : splitChild? row12112Orientation.signs box12112_23_gram152_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram152_right := by decide +kernel

private def box12112_23_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram152_left.bind (run row12112Orientation.signs 16 0x9865659395638692958265825382936286328296926393629271928672838632))).map Grid.toRows)
private def box12112_23_gram153_run0 : Option (Grid 12) := box12112_23_gram153_run0Rows.map Grid.ofRows
private theorem box12112_23_gram153_run0_eq : (box12112_23_gram152_left.bind (run row12112Orientation.signs 16 0x9865659395638692958265825382936286328296926393629271928672838632)) = box12112_23_gram153_run0 := by decide +kernel

private theorem box12112_23_gram153_run : box12112_23_gram152_left.bind (run row12112Orientation.signs 16 0x9865659395638692958265825382936286328296926393629271928672838632) = box12112_23_gram153_run0 :=
  box12112_23_gram153_run0_eq

def box12112_23_gram153 : Tree 12 := .close 16 0x9865659395638692958265825382936286328296926393629271928672838632
private theorem box12112_23_gram153_checked : box12112_23_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram152_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram153_run (by decide +kernel)

private def box12112_23_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram152_right.bind (run row12112Orientation.signs 16 0x8396938686929286928595638692958293629263936265329286928353828632))).map Grid.toRows)
private def box12112_23_gram154_run0 : Option (Grid 12) := box12112_23_gram154_run0Rows.map Grid.ofRows
private theorem box12112_23_gram154_run0_eq : (box12112_23_gram152_right.bind (run row12112Orientation.signs 16 0x8396938686929286928595638692958293629263936265329286928353828632)) = box12112_23_gram154_run0 := by decide +kernel

private theorem box12112_23_gram154_run : box12112_23_gram152_right.bind (run row12112Orientation.signs 16 0x8396938686929286928595638692958293629263936265329286928353828632) = box12112_23_gram154_run0 :=
  box12112_23_gram154_run0_eq

def box12112_23_gram154 : Tree 12 := .close 16 0x8396938686929286928595638692958293629263936265329286928353828632
private theorem box12112_23_gram154_checked : box12112_23_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram152_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram154_run (by decide +kernel)

def box12112_23_gram152 : Tree 12 := .split 3 0x936292718673 2 8 (-128356954598131) box12112_23_gram153 box12112_23_gram154
private theorem box12112_23_gram152_checked : box12112_23_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram152_run box12112_23_gram152_left_eq box12112_23_gram152_right_eq box12112_23_gram153_checked box12112_23_gram154_checked

private def box12112_23_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram151_right.bind (run row12112Orientation.signs 5 0x8163b165865265326032))).map Grid.toRows)
private def box12112_23_gram155_run0 : Option (Grid 12) := box12112_23_gram155_run0Rows.map Grid.ofRows
private theorem box12112_23_gram155_run0_eq : (box12112_23_gram151_right.bind (run row12112Orientation.signs 5 0x8163b165865265326032)) = box12112_23_gram155_run0 := by decide +kernel

private theorem box12112_23_gram155_run : box12112_23_gram151_right.bind (run row12112Orientation.signs 5 0x8163b165865265326032) = box12112_23_gram155_run0 :=
  box12112_23_gram155_run0_eq

private def box12112_23_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram155_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram155_left : Option (Grid 12) := box12112_23_gram155_leftRows.map Grid.ofRows
private theorem box12112_23_gram155_left_eq : splitChild? row12112Orientation.signs box12112_23_gram155_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram155_left := by decide +kernel

private def box12112_23_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram155_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram155_right : Option (Grid 12) := box12112_23_gram155_rightRows.map Grid.ofRows
private theorem box12112_23_gram155_right_eq : splitChild? row12112Orientation.signs box12112_23_gram155_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram155_right := by decide +kernel

private def box12112_23_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram155_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37290719031a194b263b3729172713270329286b276768372838632))).map Grid.toRows)
private def box12112_23_gram156_run0 : Option (Grid 12) := box12112_23_gram156_run0Rows.map Grid.ofRows
private theorem box12112_23_gram156_run0_eq : (box12112_23_gram155_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37290719031a194b263b3729172713270329286b276768372838632)) = box12112_23_gram156_run0 := by decide +kernel

private theorem box12112_23_gram156_run : box12112_23_gram155_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37290719031a194b263b3729172713270329286b276768372838632) = box12112_23_gram156_run0 :=
  box12112_23_gram156_run0_eq

private def box12112_23_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram156_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram156_left : Option (Grid 12) := box12112_23_gram156_leftRows.map Grid.ofRows
private theorem box12112_23_gram156_left_eq : splitChild? row12112Orientation.signs box12112_23_gram156_run0 0 0 2 3 (45447229548904) false = box12112_23_gram156_left := by decide +kernel

private def box12112_23_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram156_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram156_right : Option (Grid 12) := box12112_23_gram156_rightRows.map Grid.ofRows
private theorem box12112_23_gram156_right_eq : splitChild? row12112Orientation.signs box12112_23_gram156_run0 0 0 2 3 (45447229548904) true = box12112_23_gram156_right := by decide +kernel

private def box12112_23_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram156_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b263658253825182b3728632813251322130))).map Grid.toRows)
private def box12112_23_gram157_run0 : Option (Grid 12) := box12112_23_gram157_run0Rows.map Grid.ofRows
private theorem box12112_23_gram157_run0_eq : (box12112_23_gram156_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b263658253825182b3728632813251322130)) = box12112_23_gram157_run0 := by decide +kernel

private theorem box12112_23_gram157_run : box12112_23_gram156_left.bind (run row12112Orientation.signs 13 0x21b7b1a57283b563b263658253825182b3728632813251322130) = box12112_23_gram157_run0 :=
  box12112_23_gram157_run0_eq

def box12112_23_gram157 : Tree 12 := .close 13 0x21b7b1a57283b563b263658253825182b3728632813251322130
private theorem box12112_23_gram157_checked : box12112_23_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram157_run (by decide +kernel)

private def box12112_23_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram156_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130))).map Grid.toRows)
private def box12112_23_gram158_run0 : Option (Grid 12) := box12112_23_gram158_run0Rows.map Grid.ofRows
private theorem box12112_23_gram158_run0_eq : (box12112_23_gram156_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130)) = box12112_23_gram158_run0 := by decide +kernel

private theorem box12112_23_gram158_run : box12112_23_gram156_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130) = box12112_23_gram158_run0 :=
  box12112_23_gram158_run0_eq

def box12112_23_gram158 : Tree 12 := .close 17 0x84918461869061988196908690659183958293628632813261326032503292712130
private theorem box12112_23_gram158_checked : box12112_23_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram158_run (by decide +kernel)

def box12112_23_gram156 : Tree 12 := .split 17 0xb263b372b263b37290719031a194b263b3729172713270329286b276768372838632 2 3 (45447229548904) box12112_23_gram157 box12112_23_gram158
private theorem box12112_23_gram156_checked : box12112_23_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram156_run box12112_23_gram156_left_eq box12112_23_gram156_right_eq box12112_23_gram157_checked box12112_23_gram158_checked

private def box12112_23_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram155_right.bind (run row12112Orientation.signs 32 0xb172713272b1b27121b7b1a5b563b263a182b372b132a251a150a0b8a8b5b873b863b563b263b063b372a1948073b2639182b372a052653271325132703250329286b276768372835063538286328132))).map Grid.toRows)
private def box12112_23_gram159_run0 : Option (Grid 12) := box12112_23_gram159_run0Rows.map Grid.ofRows
private theorem box12112_23_gram159_run0_eq : (box12112_23_gram155_right.bind (run row12112Orientation.signs 32 0xb172713272b1b27121b7b1a5b563b263a182b372b132a251a150a0b8a8b5b873b863b563b263b063b372a1948073b2639182b372a052653271325132703250329286b276768372835063538286328132)) = box12112_23_gram159_run0 := by decide +kernel

private def box12112_23_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram159_run0.bind (run row12112Orientation.signs 8 0xb172713272b1b27121b7b1a5b563b263))).map Grid.toRows)
private def box12112_23_gram159_run32 : Option (Grid 12) := box12112_23_gram159_run32Rows.map Grid.ofRows
private theorem box12112_23_gram159_run32_eq : (box12112_23_gram159_run0.bind (run row12112Orientation.signs 8 0xb172713272b1b27121b7b1a5b563b263)) = box12112_23_gram159_run32 := by decide +kernel

private theorem box12112_23_gram159_run : box12112_23_gram155_right.bind (run row12112Orientation.signs 40 0xb172713272b1b27121b7b1a5b563b263a182b372b132a251a150a0b8a8b5b873b863b563b263b063b372a1948073b2639182b372a052653271325132703250329286b276768372835063538286328132) = box12112_23_gram159_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172713272b1b27121b7b1a5b563b263a182b372b132a251a150a0b8a8b5b873b863b563b263b063b372a1948073b2639182b372a052653271325132703250329286b276768372835063538286328132 box12112_23_gram159_run0_eq (box12112_23_gram159_run32_eq)

def box12112_23_gram159 : Tree 12 := .close 40 0xb172713272b1b27121b7b1a5b563b263a182b372b132a251a150a0b8a8b5b873b863b563b263b063b372a1948073b2639182b372a052653271325132703250329286b276768372835063538286328132
private theorem box12112_23_gram159_checked : box12112_23_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram159_run (by decide +kernel)

def box12112_23_gram155 : Tree 12 := .split 5 0x8163b165865265326032 2 8 (-128356954598131) box12112_23_gram156 box12112_23_gram159
private theorem box12112_23_gram155_checked : box12112_23_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram155_run box12112_23_gram155_left_eq box12112_23_gram155_right_eq box12112_23_gram156_checked box12112_23_gram159_checked

def box12112_23_gram151 : Tree 12 := .split 6 0x7283b2635162653261322130 3 6 (-40338589158086) box12112_23_gram152 box12112_23_gram155
private theorem box12112_23_gram151_checked : box12112_23_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram151_run box12112_23_gram151_left_eq box12112_23_gram151_right_eq box12112_23_gram152_checked box12112_23_gram155_checked

def box12112_23_gram141 : Tree 12 := .split 0 0x0 2 3 (38978760866757) box12112_23_gram142 box12112_23_gram151
private theorem box12112_23_gram141_checked : box12112_23_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram141_run box12112_23_gram141_left_eq box12112_23_gram141_right_eq box12112_23_gram142_checked box12112_23_gram151_checked

def box12112_23_gram111 : Tree 12 := .split 2 0x72636130 2 8 (-139582440434176) box12112_23_gram112 box12112_23_gram141
theorem box12112_23_gram111_checked : box12112_23_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram111_run box12112_23_gram111_left_eq box12112_23_gram111_right_eq box12112_23_gram112_checked box12112_23_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
