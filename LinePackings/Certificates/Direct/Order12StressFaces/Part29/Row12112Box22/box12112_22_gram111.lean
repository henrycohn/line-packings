module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram91_right.bind (run row12112Orientation.signs 2 0x72636130))).map Grid.toRows)
private def box12112_22_gram111_run0 : Option (Grid 12) := box12112_22_gram111_run0Rows.map Grid.ofRows
private theorem box12112_22_gram111_run0_eq : (box12112_22_gram91_right.bind (run row12112Orientation.signs 2 0x72636130)) = box12112_22_gram111_run0 := by decide +kernel

private theorem box12112_22_gram111_run : box12112_22_gram91_right.bind (run row12112Orientation.signs 2 0x72636130) = box12112_22_gram111_run0 :=
  box12112_22_gram111_run0_eq

private def box12112_22_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram111_run0 0 0 2 8 (-139570562953560) false).map Grid.toRows)
private def box12112_22_gram111_left : Option (Grid 12) := box12112_22_gram111_leftRows.map Grid.ofRows
private theorem box12112_22_gram111_left_eq : splitChild? row12112Orientation.signs box12112_22_gram111_run0 0 0 2 8 (-139570562953560) false = box12112_22_gram111_left := by decide +kernel

private def box12112_22_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram111_run0 0 0 2 8 (-139570562953560) true).map Grid.toRows)
private def box12112_22_gram111_right : Option (Grid 12) := box12112_22_gram111_rightRows.map Grid.ofRows
private theorem box12112_22_gram111_right_eq : splitChild? row12112Orientation.signs box12112_22_gram111_run0 0 0 2 8 (-139570562953560) true = box12112_22_gram111_right := by decide +kernel

private theorem box12112_22_gram112_run : box12112_22_gram111_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram111_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram111_left

private def box12112_22_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram111_left 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram112_left : Option (Grid 12) := box12112_22_gram112_leftRows.map Grid.ofRows
private theorem box12112_22_gram112_left_eq : splitChild? row12112Orientation.signs box12112_22_gram111_left 0 0 2 3 (38569662837059) false = box12112_22_gram112_left := by decide +kernel

private def box12112_22_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram111_left 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram112_right : Option (Grid 12) := box12112_22_gram112_rightRows.map Grid.ofRows
private theorem box12112_22_gram112_right_eq : splitChild? row12112Orientation.signs box12112_22_gram111_left 0 0 2 3 (38569662837059) true = box12112_22_gram112_right := by decide +kernel

private def box12112_22_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram112_left.bind (run row12112Orientation.signs 6 0x756376835162863265322130))).map Grid.toRows)
private def box12112_22_gram113_run0 : Option (Grid 12) := box12112_22_gram113_run0Rows.map Grid.ofRows
private theorem box12112_22_gram113_run0_eq : (box12112_22_gram112_left.bind (run row12112Orientation.signs 6 0x756376835162863265322130)) = box12112_22_gram113_run0 := by decide +kernel

private theorem box12112_22_gram113_run : box12112_22_gram112_left.bind (run row12112Orientation.signs 6 0x756376835162863265322130) = box12112_22_gram113_run0 :=
  box12112_22_gram113_run0_eq

private def box12112_22_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram113_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram113_left : Option (Grid 12) := box12112_22_gram113_leftRows.map Grid.ofRows
private theorem box12112_22_gram113_left_eq : splitChild? row12112Orientation.signs box12112_22_gram113_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram113_left := by decide +kernel

private def box12112_22_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram113_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram113_right : Option (Grid 12) := box12112_22_gram113_rightRows.map Grid.ofRows
private theorem box12112_22_gram113_right_eq : splitChild? row12112Orientation.signs box12112_22_gram113_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram113_right := by decide +kernel

private def box12112_22_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram113_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_22_gram114_run0 : Option (Grid 12) := box12112_22_gram114_run0Rows.map Grid.ofRows
private theorem box12112_22_gram114_run0_eq : (box12112_22_gram113_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_22_gram114_run0 := by decide +kernel

private theorem box12112_22_gram114_run : box12112_22_gram113_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_22_gram114_run0 :=
  box12112_22_gram114_run0_eq

private def box12112_22_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram114_run0 0 0 2 8 (-150972752812005) false).map Grid.toRows)
private def box12112_22_gram114_left : Option (Grid 12) := box12112_22_gram114_leftRows.map Grid.ofRows
private theorem box12112_22_gram114_left_eq : splitChild? row12112Orientation.signs box12112_22_gram114_run0 0 0 2 8 (-150972752812005) false = box12112_22_gram114_left := by decide +kernel

private def box12112_22_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram114_run0 0 0 2 8 (-150972752812005) true).map Grid.toRows)
private def box12112_22_gram114_right : Option (Grid 12) := box12112_22_gram114_rightRows.map Grid.ofRows
private theorem box12112_22_gram114_right_eq : splitChild? row12112Orientation.signs box12112_22_gram114_run0 0 0 2 8 (-150972752812005) true = box12112_22_gram114_right := by decide +kernel

private def box12112_22_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram114_left.bind (run row12112Orientation.signs 4 0x9172728575327283))).map Grid.toRows)
private def box12112_22_gram115_run0 : Option (Grid 12) := box12112_22_gram115_run0Rows.map Grid.ofRows
private theorem box12112_22_gram115_run0_eq : (box12112_22_gram114_left.bind (run row12112Orientation.signs 4 0x9172728575327283)) = box12112_22_gram115_run0 := by decide +kernel

private theorem box12112_22_gram115_run : box12112_22_gram114_left.bind (run row12112Orientation.signs 4 0x9172728575327283) = box12112_22_gram115_run0 :=
  box12112_22_gram115_run0_eq

private def box12112_22_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram115_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram115_left : Option (Grid 12) := box12112_22_gram115_leftRows.map Grid.ofRows
private theorem box12112_22_gram115_left_eq : splitChild? row12112Orientation.signs box12112_22_gram115_run0 0 0 2 3 (32032816621078) false = box12112_22_gram115_left := by decide +kernel

private def box12112_22_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram115_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram115_right : Option (Grid 12) := box12112_22_gram115_rightRows.map Grid.ofRows
private theorem box12112_22_gram115_right_eq : splitChild? row12112Orientation.signs box12112_22_gram115_run0 0 0 2 3 (32032816621078) true = box12112_22_gram115_right := by decide +kernel

private def box12112_22_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram115_left.bind (run row12112Orientation.signs 11 0x93659582927191729286863271327283865265322130))).map Grid.toRows)
private def box12112_22_gram116_run0 : Option (Grid 12) := box12112_22_gram116_run0Rows.map Grid.ofRows
private theorem box12112_22_gram116_run0_eq : (box12112_22_gram115_left.bind (run row12112Orientation.signs 11 0x93659582927191729286863271327283865265322130)) = box12112_22_gram116_run0 := by decide +kernel

private theorem box12112_22_gram116_run : box12112_22_gram115_left.bind (run row12112Orientation.signs 11 0x93659582927191729286863271327283865265322130) = box12112_22_gram116_run0 :=
  box12112_22_gram116_run0_eq

private def box12112_22_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram116_run0 0 0 3 6 (-46756811639767) false).map Grid.toRows)
private def box12112_22_gram116_left : Option (Grid 12) := box12112_22_gram116_leftRows.map Grid.ofRows
private theorem box12112_22_gram116_left_eq : splitChild? row12112Orientation.signs box12112_22_gram116_run0 0 0 3 6 (-46756811639767) false = box12112_22_gram116_left := by decide +kernel

private def box12112_22_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram116_run0 0 0 3 6 (-46756811639767) true).map Grid.toRows)
private def box12112_22_gram116_right : Option (Grid 12) := box12112_22_gram116_rightRows.map Grid.ofRows
private theorem box12112_22_gram116_right_eq : splitChild? row12112Orientation.signs box12112_22_gram116_run0 0 0 3 6 (-46756811639767) true = box12112_22_gram116_right := by decide +kernel

private def box12112_22_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram116_left.bind (run row12112Orientation.signs 3 0x329692868693))).map Grid.toRows)
private def box12112_22_gram117_run0 : Option (Grid 12) := box12112_22_gram117_run0Rows.map Grid.ofRows
private theorem box12112_22_gram117_run0_eq : (box12112_22_gram116_left.bind (run row12112Orientation.signs 3 0x329692868693)) = box12112_22_gram117_run0 := by decide +kernel

private theorem box12112_22_gram117_run : box12112_22_gram116_left.bind (run row12112Orientation.signs 3 0x329692868693) = box12112_22_gram117_run0 :=
  box12112_22_gram117_run0_eq

def box12112_22_gram117 : Tree 12 := .close 3 0x329692868693
private theorem box12112_22_gram117_checked : box12112_22_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram117_run (by decide +kernel)

private def box12112_22_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram116_right.bind (run row12112Orientation.signs 8 0x98638632329692869365869386326532))).map Grid.toRows)
private def box12112_22_gram118_run0 : Option (Grid 12) := box12112_22_gram118_run0Rows.map Grid.ofRows
private theorem box12112_22_gram118_run0_eq : (box12112_22_gram116_right.bind (run row12112Orientation.signs 8 0x98638632329692869365869386326532)) = box12112_22_gram118_run0 := by decide +kernel

private theorem box12112_22_gram118_run : box12112_22_gram116_right.bind (run row12112Orientation.signs 8 0x98638632329692869365869386326532) = box12112_22_gram118_run0 :=
  box12112_22_gram118_run0_eq

def box12112_22_gram118 : Tree 12 := .close 8 0x98638632329692869365869386326532
private theorem box12112_22_gram118_checked : box12112_22_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram118_run (by decide +kernel)

def box12112_22_gram116 : Tree 12 := .split 11 0x93659582927191729286863271327283865265322130 3 6 (-46756811639767) box12112_22_gram117 box12112_22_gram118
private theorem box12112_22_gram116_checked : box12112_22_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram116_run box12112_22_gram116_left_eq box12112_22_gram116_right_eq box12112_22_gram117_checked box12112_22_gram118_checked

private def box12112_22_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram115_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_22_gram119_run0 : Option (Grid 12) := box12112_22_gram119_run0Rows.map Grid.ofRows
private theorem box12112_22_gram119_run0_eq : (box12112_22_gram115_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_22_gram119_run0 := by decide +kernel

private theorem box12112_22_gram119_run : box12112_22_gram115_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_22_gram119_run0 :=
  box12112_22_gram119_run0_eq

def box12112_22_gram119 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_22_gram119_checked : box12112_22_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram119_run (by decide +kernel)

def box12112_22_gram115 : Tree 12 := .split 4 0x9172728575327283 2 3 (32032816621078) box12112_22_gram116 box12112_22_gram119
private theorem box12112_22_gram115_checked : box12112_22_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram114_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram115_run box12112_22_gram115_left_eq box12112_22_gram115_right_eq box12112_22_gram116_checked box12112_22_gram119_checked

private def box12112_22_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram114_right.bind (run row12112Orientation.signs 7 0x9172936595829271928672838632))).map Grid.toRows)
private def box12112_22_gram120_run0 : Option (Grid 12) := box12112_22_gram120_run0Rows.map Grid.ofRows
private theorem box12112_22_gram120_run0_eq : (box12112_22_gram114_right.bind (run row12112Orientation.signs 7 0x9172936595829271928672838632)) = box12112_22_gram120_run0 := by decide +kernel

private theorem box12112_22_gram120_run : box12112_22_gram114_right.bind (run row12112Orientation.signs 7 0x9172936595829271928672838632) = box12112_22_gram120_run0 :=
  box12112_22_gram120_run0_eq

private def box12112_22_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram120_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram120_left : Option (Grid 12) := box12112_22_gram120_leftRows.map Grid.ofRows
private theorem box12112_22_gram120_left_eq : splitChild? row12112Orientation.signs box12112_22_gram120_run0 0 0 2 3 (32032816621078) false = box12112_22_gram120_left := by decide +kernel

private def box12112_22_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram120_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram120_right : Option (Grid 12) := box12112_22_gram120_rightRows.map Grid.ofRows
private theorem box12112_22_gram120_right_eq : splitChild? row12112Orientation.signs box12112_22_gram120_run0 0 0 2 3 (32032816621078) true = box12112_22_gram120_right := by decide +kernel

private def box12112_22_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram120_left.bind (run row12112Orientation.signs 3 0x829692639283))).map Grid.toRows)
private def box12112_22_gram121_run0 : Option (Grid 12) := box12112_22_gram121_run0Rows.map Grid.ofRows
private theorem box12112_22_gram121_run0_eq : (box12112_22_gram120_left.bind (run row12112Orientation.signs 3 0x829692639283)) = box12112_22_gram121_run0 := by decide +kernel

private theorem box12112_22_gram121_run : box12112_22_gram120_left.bind (run row12112Orientation.signs 3 0x829692639283) = box12112_22_gram121_run0 :=
  box12112_22_gram121_run0_eq

def box12112_22_gram121 : Tree 12 := .close 3 0x829692639283
private theorem box12112_22_gram121_checked : box12112_22_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram121_run (by decide +kernel)

private def box12112_22_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram120_right.bind (run row12112Orientation.signs 5 0x82969263863292712130))).map Grid.toRows)
private def box12112_22_gram122_run0 : Option (Grid 12) := box12112_22_gram122_run0Rows.map Grid.ofRows
private theorem box12112_22_gram122_run0_eq : (box12112_22_gram120_right.bind (run row12112Orientation.signs 5 0x82969263863292712130)) = box12112_22_gram122_run0 := by decide +kernel

private theorem box12112_22_gram122_run : box12112_22_gram120_right.bind (run row12112Orientation.signs 5 0x82969263863292712130) = box12112_22_gram122_run0 :=
  box12112_22_gram122_run0_eq

def box12112_22_gram122 : Tree 12 := .close 5 0x82969263863292712130
private theorem box12112_22_gram122_checked : box12112_22_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram122_run (by decide +kernel)

def box12112_22_gram120 : Tree 12 := .split 7 0x9172936595829271928672838632 2 3 (32032816621078) box12112_22_gram121 box12112_22_gram122
private theorem box12112_22_gram120_checked : box12112_22_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram114_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram120_run box12112_22_gram120_left_eq box12112_22_gram120_right_eq box12112_22_gram121_checked box12112_22_gram122_checked

def box12112_22_gram114 : Tree 12 := .split 1 0x8673 2 8 (-150972752812005) box12112_22_gram115 box12112_22_gram120
private theorem box12112_22_gram114_checked : box12112_22_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram113_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram114_run box12112_22_gram114_left_eq box12112_22_gram114_right_eq box12112_22_gram115_checked box12112_22_gram120_checked

private def box12112_22_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram113_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_22_gram123_run0 : Option (Grid 12) := box12112_22_gram123_run0Rows.map Grid.ofRows
private theorem box12112_22_gram123_run0_eq : (box12112_22_gram113_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_22_gram123_run0 := by decide +kernel

private theorem box12112_22_gram123_run : box12112_22_gram113_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_22_gram123_run0 :=
  box12112_22_gram123_run0_eq

private def box12112_22_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram123_run0 0 0 2 8 (-150972752812005) false).map Grid.toRows)
private def box12112_22_gram123_left : Option (Grid 12) := box12112_22_gram123_leftRows.map Grid.ofRows
private theorem box12112_22_gram123_left_eq : splitChild? row12112Orientation.signs box12112_22_gram123_run0 0 0 2 8 (-150972752812005) false = box12112_22_gram123_left := by decide +kernel

private def box12112_22_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram123_run0 0 0 2 8 (-150972752812005) true).map Grid.toRows)
private def box12112_22_gram123_right : Option (Grid 12) := box12112_22_gram123_rightRows.map Grid.ofRows
private theorem box12112_22_gram123_right_eq : splitChild? row12112Orientation.signs box12112_22_gram123_run0 0 0 2 8 (-150972752812005) true = box12112_22_gram123_right := by decide +kernel

private def box12112_22_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram123_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_22_gram124_run0 : Option (Grid 12) := box12112_22_gram124_run0Rows.map Grid.ofRows
private theorem box12112_22_gram124_run0_eq : (box12112_22_gram123_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_22_gram124_run0 := by decide +kernel

private theorem box12112_22_gram124_run : box12112_22_gram123_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_22_gram124_run0 :=
  box12112_22_gram124_run0_eq

private def box12112_22_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram124_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram124_left : Option (Grid 12) := box12112_22_gram124_leftRows.map Grid.ofRows
private theorem box12112_22_gram124_left_eq : splitChild? row12112Orientation.signs box12112_22_gram124_run0 0 0 2 3 (32032816621078) false = box12112_22_gram124_left := by decide +kernel

private def box12112_22_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram124_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram124_right : Option (Grid 12) := box12112_22_gram124_rightRows.map Grid.ofRows
private theorem box12112_22_gram124_right_eq : splitChild? row12112Orientation.signs box12112_22_gram124_run0 0 0 2 3 (32032816621078) true = box12112_22_gram124_right := by decide +kernel

private def box12112_22_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram124_left.bind (run row12112Orientation.signs 9 0xb37676327132703272838652653280322130))).map Grid.toRows)
private def box12112_22_gram125_run0 : Option (Grid 12) := box12112_22_gram125_run0Rows.map Grid.ofRows
private theorem box12112_22_gram125_run0_eq : (box12112_22_gram124_left.bind (run row12112Orientation.signs 9 0xb37676327132703272838652653280322130)) = box12112_22_gram125_run0 := by decide +kernel

private theorem box12112_22_gram125_run : box12112_22_gram124_left.bind (run row12112Orientation.signs 9 0xb37676327132703272838652653280322130) = box12112_22_gram125_run0 :=
  box12112_22_gram125_run0_eq

private def box12112_22_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram125_run0 0 0 3 6 (-34905964769627) false).map Grid.toRows)
private def box12112_22_gram125_left : Option (Grid 12) := box12112_22_gram125_leftRows.map Grid.ofRows
private theorem box12112_22_gram125_left_eq : splitChild? row12112Orientation.signs box12112_22_gram125_run0 0 0 3 6 (-34905964769627) false = box12112_22_gram125_left := by decide +kernel

private def box12112_22_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram125_run0 0 0 3 6 (-34905964769627) true).map Grid.toRows)
private def box12112_22_gram125_right : Option (Grid 12) := box12112_22_gram125_rightRows.map Grid.ofRows
private theorem box12112_22_gram125_right_eq : splitChild? row12112Orientation.signs box12112_22_gram125_run0 0 0 3 6 (-34905964769627) true = box12112_22_gram125_right := by decide +kernel

private def box12112_22_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram125_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b163b372a05161979783b2635163b372b263b3729365a194b26395829172a05292719286b376768350628632653261326032))).map Grid.toRows)
private def box12112_22_gram126_run0 : Option (Grid 12) := box12112_22_gram126_run0Rows.map Grid.ofRows
private theorem box12112_22_gram126_run0_eq : (box12112_22_gram125_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b163b372a05161979783b2635163b372b263b3729365a194b26395829172a05292719286b376768350628632653261326032)) = box12112_22_gram126_run0 := by decide +kernel

private theorem box12112_22_gram126_run : box12112_22_gram125_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b163b372a05161979783b2635163b372b263b3729365a194b26395829172a05292719286b376768350628632653261326032) = box12112_22_gram126_run0 :=
  box12112_22_gram126_run0_eq

private def box12112_22_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram126_run0 0 0 2 8 (-156673847741228) false).map Grid.toRows)
private def box12112_22_gram126_left : Option (Grid 12) := box12112_22_gram126_leftRows.map Grid.ofRows
private theorem box12112_22_gram126_left_eq : splitChild? row12112Orientation.signs box12112_22_gram126_run0 0 0 2 8 (-156673847741228) false = box12112_22_gram126_left := by decide +kernel

private def box12112_22_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram126_run0 0 0 2 8 (-156673847741228) true).map Grid.toRows)
private def box12112_22_gram126_right : Option (Grid 12) := box12112_22_gram126_rightRows.map Grid.ofRows
private theorem box12112_22_gram126_right_eq : splitChild? row12112Orientation.signs box12112_22_gram126_run0 0 0 2 8 (-156673847741228) true = box12112_22_gram126_right := by decide +kernel

private def box12112_22_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram126_left.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5a1945163b1327132a941a721a150a0b861979176a8b5a285768372835163b06353825082b372b8328632b5328032))).map Grid.toRows)
private def box12112_22_gram127_run0 : Option (Grid 12) := box12112_22_gram127_run0Rows.map Grid.ofRows
private theorem box12112_22_gram127_run0_eq : (box12112_22_gram126_left.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5a1945163b1327132a941a721a150a0b861979176a8b5a285768372835163b06353825082b372b8328632b5328032)) = box12112_22_gram127_run0 := by decide +kernel

private theorem box12112_22_gram127_run : box12112_22_gram126_left.bind (run row12112Orientation.signs 26 0x51baa1b7b1a5a1945163b1327132a941a721a150a0b861979176a8b5a285768372835163b06353825082b372b8328632b5328032) = box12112_22_gram127_run0 :=
  box12112_22_gram127_run0_eq

def box12112_22_gram127 : Tree 12 := .close 26 0x51baa1b7b1a5a1945163b1327132a941a721a150a0b861979176a8b5a285768372835163b06353825082b372b8328632b5328032
private theorem box12112_22_gram127_checked : box12112_22_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram126_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram127_run (by decide +kernel)

private def box12112_22_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram126_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b5638163516365825382b372b8328632b132))).map Grid.toRows)
private def box12112_22_gram128_run0 : Option (Grid 12) := box12112_22_gram128_run0Rows.map Grid.ofRows
private theorem box12112_22_gram128_run0_eq : (box12112_22_gram126_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b5638163516365825382b372b8328632b132)) = box12112_22_gram128_run0 := by decide +kernel

private theorem box12112_22_gram128_run : box12112_22_gram126_right.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5b5638163516365825382b372b8328632b132) = box12112_22_gram128_run0 :=
  box12112_22_gram128_run0_eq

def box12112_22_gram128 : Tree 12 := .close 13 0x51baa1b8a8b5b1a5b5638163516365825382b372b8328632b132
private theorem box12112_22_gram128_checked : box12112_22_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram128_run (by decide +kernel)

def box12112_22_gram126 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b163b372a05161979783b2635163b372b263b3729365a194b26395829172a05292719286b376768350628632653261326032 2 8 (-156673847741228) box12112_22_gram127 box12112_22_gram128
private theorem box12112_22_gram126_checked : box12112_22_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram126_run box12112_22_gram126_left_eq box12112_22_gram126_right_eq box12112_22_gram127_checked box12112_22_gram128_checked

private def box12112_22_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram125_right.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194b563b263b3729172b532b132a2859783b263b372a8b59365b863b563b263b1639582b3729271b263b372b263b37291729286b263516350628632653261326032))).map Grid.toRows)
private def box12112_22_gram129_run0 : Option (Grid 12) := box12112_22_gram129_run0Rows.map Grid.ofRows
private theorem box12112_22_gram129_run0_eq : (box12112_22_gram125_right.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194b563b263b3729172b532b132a2859783b263b372a8b59365b863b563b263b1639582b3729271b263b372b263b37291729286b263516350628632653261326032)) = box12112_22_gram129_run0 := by decide +kernel

private def box12112_22_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram129_run0.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194))).map Grid.toRows)
private def box12112_22_gram129_run32 : Option (Grid 12) := box12112_22_gram129_run32Rows.map Grid.ofRows
private theorem box12112_22_gram129_run32_eq : (box12112_22_gram129_run0.bind (run row12112Orientation.signs 32 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194)) = box12112_22_gram129_run32 := by decide +kernel

private def box12112_22_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram129_run32.bind (run row12112Orientation.signs 8 0xa16561a4a6b3a653a152a2b1a251a321))).map Grid.toRows)
private def box12112_22_gram129_run64 : Option (Grid 12) := box12112_22_gram129_run64Rows.map Grid.ofRows
private theorem box12112_22_gram129_run64_eq : (box12112_22_gram129_run32.bind (run row12112Orientation.signs 8 0xa16561a4a6b3a653a152a2b1a251a321)) = box12112_22_gram129_run64 := by decide +kernel

private theorem box12112_22_gram129_run : box12112_22_gram125_right.bind (run row12112Orientation.signs 72 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194b563b263b3729172b532b132a2859783b263b372a8b59365b863b563b263b1639582b3729271b263b372b263b37291729286b263516350628632653261326032) = box12112_22_gram129_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194b563b263b3729172b532b132a2859783b263b372a8b59365b863b563b263b1639582b3729271b263b372b263b37291729286b263516350628632653261326032 box12112_22_gram129_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194 box12112_22_gram129_run32_eq (box12112_22_gram129_run64_eq))

def box12112_22_gram129 : Tree 12 := .close 72 0xa16561a4a6b3a653a152a2b1a251a321a150a31051baa0b8a3b7a8b5b1a5b263b063b372b832b532b132a051a15051baa0b8a0b7a8b5b1a5b863b263b063b372b532b132b032a051a72151bab1a5a194b563b263b3729172b532b132a2859783b263b372a8b59365b863b563b263b1639582b3729271b263b372b263b37291729286b263516350628632653261326032
private theorem box12112_22_gram129_checked : box12112_22_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram129_run (by decide +kernel)

def box12112_22_gram125 : Tree 12 := .split 9 0xb37676327132703272838652653280322130 3 6 (-34905964769627) box12112_22_gram126 box12112_22_gram129
private theorem box12112_22_gram125_checked : box12112_22_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram125_run box12112_22_gram125_left_eq box12112_22_gram125_right_eq box12112_22_gram126_checked box12112_22_gram129_checked

private def box12112_22_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram124_right.bind (run row12112Orientation.signs 32 0x43818461436186216197819671969783869293627632769143919271976161979286917672857683728391839362865286327532653281327132613292712130))).map Grid.toRows)
private def box12112_22_gram130_run0 : Option (Grid 12) := box12112_22_gram130_run0Rows.map Grid.ofRows
private theorem box12112_22_gram130_run0_eq : (box12112_22_gram124_right.bind (run row12112Orientation.signs 32 0x43818461436186216197819671969783869293627632769143919271976161979286917672857683728391839362865286327532653281327132613292712130)) = box12112_22_gram130_run0 := by decide +kernel

private theorem box12112_22_gram130_run : box12112_22_gram124_right.bind (run row12112Orientation.signs 32 0x43818461436186216197819671969783869293627632769143919271976161979286917672857683728391839362865286327532653281327132613292712130) = box12112_22_gram130_run0 :=
  box12112_22_gram130_run0_eq

def box12112_22_gram130 : Tree 12 := .close 32 0x43818461436186216197819671969783869293627632769143919271976161979286917672857683728391839362865286327532653281327132613292712130
private theorem box12112_22_gram130_checked : box12112_22_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram130_run (by decide +kernel)

def box12112_22_gram124 : Tree 12 := .split 4 0x7285753272835082 2 3 (32032816621078) box12112_22_gram125 box12112_22_gram130
private theorem box12112_22_gram124_checked : box12112_22_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram123_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram124_run box12112_22_gram124_left_eq box12112_22_gram124_right_eq box12112_22_gram125_checked box12112_22_gram130_checked

private def box12112_22_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram123_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b163b372b2635163b372917271329286b27676837283816353828632))).map Grid.toRows)
private def box12112_22_gram131_run0 : Option (Grid 12) := box12112_22_gram131_run0Rows.map Grid.ofRows
private theorem box12112_22_gram131_run0_eq : (box12112_22_gram123_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b163b372b2635163b372917271329286b27676837283816353828632)) = box12112_22_gram131_run0 := by decide +kernel

private theorem box12112_22_gram131_run : box12112_22_gram123_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b163b372b2635163b372917271329286b27676837283816353828632) = box12112_22_gram131_run0 :=
  box12112_22_gram131_run0_eq

private def box12112_22_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram131_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram131_left : Option (Grid 12) := box12112_22_gram131_leftRows.map Grid.ofRows
private theorem box12112_22_gram131_left_eq : splitChild? row12112Orientation.signs box12112_22_gram131_run0 0 0 2 3 (32032816621078) false = box12112_22_gram131_left := by decide +kernel

private def box12112_22_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram131_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram131_right : Option (Grid 12) := box12112_22_gram131_rightRows.map Grid.ofRows
private theorem box12112_22_gram131_right_eq : splitChild? row12112Orientation.signs box12112_22_gram131_run0 0 0 2 3 (32032816621078) true = box12112_22_gram131_right := by decide +kernel

private def box12112_22_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram131_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b13271325132928672835382b372863281322130))).map Grid.toRows)
private def box12112_22_gram132_run0 : Option (Grid 12) := box12112_22_gram132_run0Rows.map Grid.ofRows
private theorem box12112_22_gram132_run0_eq : (box12112_22_gram131_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b13271325132928672835382b372863281322130)) = box12112_22_gram132_run0 := by decide +kernel

private theorem box12112_22_gram132_run : box12112_22_gram131_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b13271325132928672835382b372863281322130) = box12112_22_gram132_run0 :=
  box12112_22_gram132_run0_eq

def box12112_22_gram132 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b563b3729172b832b53275326532b13271325132928672835382b372863281322130
private theorem box12112_22_gram132_checked : box12112_22_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram131_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram132_run (by decide +kernel)

private def box12112_22_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram131_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram133_run0 : Option (Grid 12) := box12112_22_gram133_run0Rows.map Grid.ofRows
private theorem box12112_22_gram133_run0_eq : (box12112_22_gram131_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_22_gram133_run0 := by decide +kernel

private theorem box12112_22_gram133_run : box12112_22_gram131_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_22_gram133_run0 :=
  box12112_22_gram133_run0_eq

def box12112_22_gram133 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_22_gram133_checked : box12112_22_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram131_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram133_run (by decide +kernel)

def box12112_22_gram131 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b163b372b2635163b372917271329286b27676837283816353828632 2 3 (32032816621078) box12112_22_gram132 box12112_22_gram133
private theorem box12112_22_gram131_checked : box12112_22_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram131_run box12112_22_gram131_left_eq box12112_22_gram131_right_eq box12112_22_gram132_checked box12112_22_gram133_checked

def box12112_22_gram123 : Tree 12 := .split 3 0x865265326132 2 8 (-150972752812005) box12112_22_gram124 box12112_22_gram131
private theorem box12112_22_gram123_checked : box12112_22_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram123_run box12112_22_gram123_left_eq box12112_22_gram123_right_eq box12112_22_gram124_checked box12112_22_gram131_checked

def box12112_22_gram113 : Tree 12 := .split 6 0x756376835162863265322130 3 6 (-40831388204697) box12112_22_gram114 box12112_22_gram123
private theorem box12112_22_gram113_checked : box12112_22_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram112_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram113_run box12112_22_gram113_left_eq box12112_22_gram113_right_eq box12112_22_gram114_checked box12112_22_gram123_checked

private def box12112_22_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram112_right.bind (run row12112Orientation.signs 12 0x753271329271752172837263516351628632653261322130))).map Grid.toRows)
private def box12112_22_gram134_run0 : Option (Grid 12) := box12112_22_gram134_run0Rows.map Grid.ofRows
private theorem box12112_22_gram134_run0_eq : (box12112_22_gram112_right.bind (run row12112Orientation.signs 12 0x753271329271752172837263516351628632653261322130)) = box12112_22_gram134_run0 := by decide +kernel

private theorem box12112_22_gram134_run : box12112_22_gram112_right.bind (run row12112Orientation.signs 12 0x753271329271752172837263516351628632653261322130) = box12112_22_gram134_run0 :=
  box12112_22_gram134_run0_eq

private def box12112_22_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram134_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram134_left : Option (Grid 12) := box12112_22_gram134_leftRows.map Grid.ofRows
private theorem box12112_22_gram134_left_eq : splitChild? row12112Orientation.signs box12112_22_gram134_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram134_left := by decide +kernel

private def box12112_22_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram134_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram134_right : Option (Grid 12) := box12112_22_gram134_rightRows.map Grid.ofRows
private theorem box12112_22_gram134_right_eq : splitChild? row12112Orientation.signs box12112_22_gram134_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram134_right := by decide +kernel

private def box12112_22_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram134_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632))).map Grid.toRows)
private def box12112_22_gram135_run0 : Option (Grid 12) := box12112_22_gram135_run0Rows.map Grid.ofRows
private theorem box12112_22_gram135_run0_eq : (box12112_22_gram134_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632)) = box12112_22_gram135_run0 := by decide +kernel

private theorem box12112_22_gram135_run : box12112_22_gram134_left.bind (run row12112Orientation.signs 6 0x829692868673926393628632) = box12112_22_gram135_run0 :=
  box12112_22_gram135_run0_eq

def box12112_22_gram135 : Tree 12 := .close 6 0x829692868673926393628632
private theorem box12112_22_gram135_checked : box12112_22_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram135_run (by decide +kernel)

private def box12112_22_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram134_right.bind (run row12112Orientation.signs 4 0x8673936261326032))).map Grid.toRows)
private def box12112_22_gram136_run0 : Option (Grid 12) := box12112_22_gram136_run0Rows.map Grid.ofRows
private theorem box12112_22_gram136_run0_eq : (box12112_22_gram134_right.bind (run row12112Orientation.signs 4 0x8673936261326032)) = box12112_22_gram136_run0 := by decide +kernel

private theorem box12112_22_gram136_run : box12112_22_gram134_right.bind (run row12112Orientation.signs 4 0x8673936261326032) = box12112_22_gram136_run0 :=
  box12112_22_gram136_run0_eq

private def box12112_22_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram136_run0 0 0 2 8 (-150972752812005) false).map Grid.toRows)
private def box12112_22_gram136_left : Option (Grid 12) := box12112_22_gram136_leftRows.map Grid.ofRows
private theorem box12112_22_gram136_left_eq : splitChild? row12112Orientation.signs box12112_22_gram136_run0 0 0 2 8 (-150972752812005) false = box12112_22_gram136_left := by decide +kernel

private def box12112_22_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram136_run0 0 0 2 8 (-150972752812005) true).map Grid.toRows)
private def box12112_22_gram136_right : Option (Grid 12) := box12112_22_gram136_rightRows.map Grid.ofRows
private theorem box12112_22_gram136_right_eq : splitChild? row12112Orientation.signs box12112_22_gram136_run0 0 0 2 8 (-150972752812005) true = box12112_22_gram136_right := by decide +kernel

private def box12112_22_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram136_left.bind (run row12112Orientation.signs 5 0x71967683918386328132))).map Grid.toRows)
private def box12112_22_gram137_run0 : Option (Grid 12) := box12112_22_gram137_run0Rows.map Grid.ofRows
private theorem box12112_22_gram137_run0_eq : (box12112_22_gram136_left.bind (run row12112Orientation.signs 5 0x71967683918386328132)) = box12112_22_gram137_run0 := by decide +kernel

private theorem box12112_22_gram137_run : box12112_22_gram136_left.bind (run row12112Orientation.signs 5 0x71967683918386328132) = box12112_22_gram137_run0 :=
  box12112_22_gram137_run0_eq

def box12112_22_gram137 : Tree 12 := .close 5 0x71967683918386328132
private theorem box12112_22_gram137_checked : box12112_22_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram137_run (by decide +kernel)

private def box12112_22_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram136_right.bind (run row12112Orientation.signs 32 0x864186908490649064808196908680628491408190718690819690869065918371838063869295829362849192719071819692868193918386929362906271327032927192867285918350828132))).map Grid.toRows)
private def box12112_22_gram138_run0 : Option (Grid 12) := box12112_22_gram138_run0Rows.map Grid.ofRows
private theorem box12112_22_gram138_run0_eq : (box12112_22_gram136_right.bind (run row12112Orientation.signs 32 0x864186908490649064808196908680628491408190718690819690869065918371838063869295829362849192719071819692868193918386929362906271327032927192867285918350828132)) = box12112_22_gram138_run0 := by decide +kernel

private def box12112_22_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram138_run0.bind (run row12112Orientation.signs 7 0x8641869084906490648081969086))).map Grid.toRows)
private def box12112_22_gram138_run32 : Option (Grid 12) := box12112_22_gram138_run32Rows.map Grid.ofRows
private theorem box12112_22_gram138_run32_eq : (box12112_22_gram138_run0.bind (run row12112Orientation.signs 7 0x8641869084906490648081969086)) = box12112_22_gram138_run32 := by decide +kernel

private theorem box12112_22_gram138_run : box12112_22_gram136_right.bind (run row12112Orientation.signs 39 0x864186908490649064808196908680628491408190718690819690869065918371838063869295829362849192719071819692868193918386929362906271327032927192867285918350828132) = box12112_22_gram138_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490649064808196908680628491408190718690819690869065918371838063869295829362849192719071819692868193918386929362906271327032927192867285918350828132 box12112_22_gram138_run0_eq (box12112_22_gram138_run32_eq)

def box12112_22_gram138 : Tree 12 := .close 39 0x864186908490649064808196908680628491408190718690819690869065918371838063869295829362849192719071819692868193918386929362906271327032927192867285918350828132
private theorem box12112_22_gram138_checked : box12112_22_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram136_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram138_run (by decide +kernel)

def box12112_22_gram136 : Tree 12 := .split 4 0x8673936261326032 2 8 (-150972752812005) box12112_22_gram137 box12112_22_gram138
private theorem box12112_22_gram136_checked : box12112_22_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram136_run box12112_22_gram136_left_eq box12112_22_gram136_right_eq box12112_22_gram137_checked box12112_22_gram138_checked

def box12112_22_gram134 : Tree 12 := .split 12 0x753271329271752172837263516351628632653261322130 3 6 (-40831388204697) box12112_22_gram135 box12112_22_gram136
private theorem box12112_22_gram134_checked : box12112_22_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram112_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram134_run box12112_22_gram134_left_eq box12112_22_gram134_right_eq box12112_22_gram135_checked box12112_22_gram136_checked

def box12112_22_gram112 : Tree 12 := .split 0 0x0 2 3 (38569662837059) box12112_22_gram113 box12112_22_gram134
private theorem box12112_22_gram112_checked : box12112_22_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram112_run box12112_22_gram112_left_eq box12112_22_gram112_right_eq box12112_22_gram113_checked box12112_22_gram134_checked

private theorem box12112_22_gram139_run : box12112_22_gram111_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram111_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram111_right

private def box12112_22_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram111_right 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram139_left : Option (Grid 12) := box12112_22_gram139_leftRows.map Grid.ofRows
private theorem box12112_22_gram139_left_eq : splitChild? row12112Orientation.signs box12112_22_gram111_right 0 0 2 3 (38569662837059) false = box12112_22_gram139_left := by decide +kernel

private def box12112_22_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram111_right 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram139_right : Option (Grid 12) := box12112_22_gram139_rightRows.map Grid.ofRows
private theorem box12112_22_gram139_right_eq : splitChild? row12112Orientation.signs box12112_22_gram111_right 0 0 2 3 (38569662837059) true = box12112_22_gram139_right := by decide +kernel

private def box12112_22_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram139_left.bind (run row12112Orientation.signs 13 0xb276b16576838163516386324210728351628652653261322130))).map Grid.toRows)
private def box12112_22_gram140_run0 : Option (Grid 12) := box12112_22_gram140_run0Rows.map Grid.ofRows
private theorem box12112_22_gram140_run0_eq : (box12112_22_gram139_left.bind (run row12112Orientation.signs 13 0xb276b16576838163516386324210728351628652653261322130)) = box12112_22_gram140_run0 := by decide +kernel

private theorem box12112_22_gram140_run : box12112_22_gram139_left.bind (run row12112Orientation.signs 13 0xb276b16576838163516386324210728351628652653261322130) = box12112_22_gram140_run0 :=
  box12112_22_gram140_run0_eq

private def box12112_22_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram140_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram140_left : Option (Grid 12) := box12112_22_gram140_leftRows.map Grid.ofRows
private theorem box12112_22_gram140_left_eq : splitChild? row12112Orientation.signs box12112_22_gram140_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram140_left := by decide +kernel

private def box12112_22_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram140_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram140_right : Option (Grid 12) := box12112_22_gram140_rightRows.map Grid.ofRows
private theorem box12112_22_gram140_right_eq : splitChild? row12112Orientation.signs box12112_22_gram140_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram140_right := by decide +kernel

private def box12112_22_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram140_left.bind (run row12112Orientation.signs 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b3727683b263b3726132))).map Grid.toRows)
private def box12112_22_gram141_run0 : Option (Grid 12) := box12112_22_gram141_run0Rows.map Grid.ofRows
private theorem box12112_22_gram141_run0_eq : (box12112_22_gram140_left.bind (run row12112Orientation.signs 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b3727683b263b3726132)) = box12112_22_gram141_run0 := by decide +kernel

private theorem box12112_22_gram141_run : box12112_22_gram140_left.bind (run row12112Orientation.signs 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b3727683b263b3726132) = box12112_22_gram141_run0 :=
  box12112_22_gram141_run0_eq

private def box12112_22_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram141_run0 0 0 2 8 (-128168373095115) false).map Grid.toRows)
private def box12112_22_gram141_left : Option (Grid 12) := box12112_22_gram141_leftRows.map Grid.ofRows
private theorem box12112_22_gram141_left_eq : splitChild? row12112Orientation.signs box12112_22_gram141_run0 0 0 2 8 (-128168373095115) false = box12112_22_gram141_left := by decide +kernel

private def box12112_22_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram141_run0 0 0 2 8 (-128168373095115) true).map Grid.toRows)
private def box12112_22_gram141_right : Option (Grid 12) := box12112_22_gram141_rightRows.map Grid.ofRows
private theorem box12112_22_gram141_right_eq : splitChild? row12112Orientation.signs box12112_22_gram141_run0 0 0 2 8 (-128168373095115) true = box12112_22_gram141_right := by decide +kernel

private def box12112_22_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram141_left.bind (run row12112Orientation.signs 25 0xb29772969276928576b3b96395639582b372b9629362729676b3b2639263b3729283b263b372936265329286728353828632))).map Grid.toRows)
private def box12112_22_gram142_run0 : Option (Grid 12) := box12112_22_gram142_run0Rows.map Grid.ofRows
private theorem box12112_22_gram142_run0_eq : (box12112_22_gram141_left.bind (run row12112Orientation.signs 25 0xb29772969276928576b3b96395639582b372b9629362729676b3b2639263b3729283b263b372936265329286728353828632)) = box12112_22_gram142_run0 := by decide +kernel

private theorem box12112_22_gram142_run : box12112_22_gram141_left.bind (run row12112Orientation.signs 25 0xb29772969276928576b3b96395639582b372b9629362729676b3b2639263b3729283b263b372936265329286728353828632) = box12112_22_gram142_run0 :=
  box12112_22_gram142_run0_eq

def box12112_22_gram142 : Tree 12 := .close 25 0xb29772969276928576b3b96395639582b372b9629362729676b3b2639263b3729283b263b372936265329286728353828632
private theorem box12112_22_gram142_checked : box12112_22_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram142_run (by decide +kernel)

private def box12112_22_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram141_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3b8739563b2639582b3729362b832b5324031a3b8a3b7a8b5a7b59283b873b563b2635163b3729362b8327532653251324381b387928672835382b83286328132))).map Grid.toRows)
private def box12112_22_gram143_run0 : Option (Grid 12) := box12112_22_gram143_run0Rows.map Grid.ofRows
private theorem box12112_22_gram143_run0_eq : (box12112_22_gram141_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3b8739563b2639582b3729362b832b5324031a3b8a3b7a8b5a7b59283b873b563b2635163b3729362b8327532653251324381b387928672835382b83286328132)) = box12112_22_gram143_run0 := by decide +kernel

private def box12112_22_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram143_run0.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3))).map Grid.toRows)
private def box12112_22_gram143_run32 : Option (Grid 12) := box12112_22_gram143_run32Rows.map Grid.ofRows
private theorem box12112_22_gram143_run32_eq : (box12112_22_gram143_run0.bind (run row12112Orientation.signs 17 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3)) = box12112_22_gram143_run32 := by decide +kernel

private theorem box12112_22_gram143_run : box12112_22_gram141_right.bind (run row12112Orientation.signs 49 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3b8739563b2639582b3729362b832b5324031a3b8a3b7a8b5a7b59283b873b563b2635163b3729362b8327532653251324381b387928672835382b83286328132) = box12112_22_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3b8739563b2639582b3729362b832b5324031a3b8a3b7a8b5a7b59283b873b563b2635163b3729362b8327532653251324381b387928672835382b83286328132 box12112_22_gram143_run0_eq (box12112_22_gram143_run32_eq)

def box12112_22_gram143 : Tree 12 := .close 49 0x51baa1b8a8b5b1a4b873a182b832b532b432b13242514310b3875496a8b5a285a2b3b8739563b2639582b3729362b832b5324031a3b8a3b7a8b5a7b59283b873b563b2635163b3729362b8327532653251324381b387928672835382b83286328132
private theorem box12112_22_gram143_checked : box12112_22_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram143_run (by decide +kernel)

def box12112_22_gram141 : Tree 12 := .split 17 0xb873b263b372b263b372b263b372b263b372b263b372b263b3727683b263b3726132 2 8 (-128168373095115) box12112_22_gram142 box12112_22_gram143
private theorem box12112_22_gram141_checked : box12112_22_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram141_run box12112_22_gram141_left_eq box12112_22_gram141_right_eq box12112_22_gram142_checked box12112_22_gram143_checked

private def box12112_22_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram140_right.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_22_gram144_run0 : Option (Grid 12) := box12112_22_gram144_run0Rows.map Grid.ofRows
private theorem box12112_22_gram144_run0_eq : (box12112_22_gram140_right.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b263b372b263b372)) = box12112_22_gram144_run0 := by decide +kernel

private theorem box12112_22_gram144_run : box12112_22_gram140_right.bind (run row12112Orientation.signs 9 0xb873b263b372b263b372b263b372b263b372) = box12112_22_gram144_run0 :=
  box12112_22_gram144_run0_eq

private def box12112_22_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram144_run0 0 0 2 8 (-128168373095115) false).map Grid.toRows)
private def box12112_22_gram144_left : Option (Grid 12) := box12112_22_gram144_leftRows.map Grid.ofRows
private theorem box12112_22_gram144_left_eq : splitChild? row12112Orientation.signs box12112_22_gram144_run0 0 0 2 8 (-128168373095115) false = box12112_22_gram144_left := by decide +kernel

private def box12112_22_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram144_run0 0 0 2 8 (-128168373095115) true).map Grid.toRows)
private def box12112_22_gram144_right : Option (Grid 12) := box12112_22_gram144_rightRows.map Grid.ofRows
private theorem box12112_22_gram144_right_eq : splitChild? row12112Orientation.signs box12112_22_gram144_run0 0 0 2 8 (-128168373095115) true = box12112_22_gram144_right := by decide +kernel

private def box12112_22_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram144_left.bind (run row12112Orientation.signs 11 0xa8b5a285b873b263b372b832b5329286728353828632))).map Grid.toRows)
private def box12112_22_gram145_run0 : Option (Grid 12) := box12112_22_gram145_run0Rows.map Grid.ofRows
private theorem box12112_22_gram145_run0_eq : (box12112_22_gram144_left.bind (run row12112Orientation.signs 11 0xa8b5a285b873b263b372b832b5329286728353828632)) = box12112_22_gram145_run0 := by decide +kernel

private theorem box12112_22_gram145_run : box12112_22_gram144_left.bind (run row12112Orientation.signs 11 0xa8b5a285b873b263b372b832b5329286728353828632) = box12112_22_gram145_run0 :=
  box12112_22_gram145_run0_eq

private def box12112_22_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram145_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram145_left : Option (Grid 12) := box12112_22_gram145_leftRows.map Grid.ofRows
private theorem box12112_22_gram145_left_eq : splitChild? row12112Orientation.signs box12112_22_gram145_run0 0 0 2 3 (32032816621078) false = box12112_22_gram145_left := by decide +kernel

private def box12112_22_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram145_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram145_right : Option (Grid 12) := box12112_22_gram145_rightRows.map Grid.ofRows
private theorem box12112_22_gram145_right_eq : splitChild? row12112Orientation.signs box12112_22_gram145_run0 0 0 2 3 (32032816621078) true = box12112_22_gram145_right := by decide +kernel

private def box12112_22_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram145_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130))).map Grid.toRows)
private def box12112_22_gram146_run0 : Option (Grid 12) := box12112_22_gram146_run0Rows.map Grid.ofRows
private theorem box12112_22_gram146_run0_eq : (box12112_22_gram145_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130)) = box12112_22_gram146_run0 := by decide +kernel

private theorem box12112_22_gram146_run : box12112_22_gram145_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130) = box12112_22_gram146_run0 :=
  box12112_22_gram146_run0_eq

def box12112_22_gram146 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b132813261322130
private theorem box12112_22_gram146_checked : box12112_22_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram146_run (by decide +kernel)

private def box12112_22_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram145_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382a18291826532b132813251322130))).map Grid.toRows)
private def box12112_22_gram147_run0 : Option (Grid 12) := box12112_22_gram147_run0Rows.map Grid.ofRows
private theorem box12112_22_gram147_run0_eq : (box12112_22_gram145_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382a18291826532b132813251322130)) = box12112_22_gram147_run0 := by decide +kernel

private theorem box12112_22_gram147_run : box12112_22_gram145_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382a18291826532b132813251322130) = box12112_22_gram147_run0 :=
  box12112_22_gram147_run0_eq

def box12112_22_gram147 : Tree 12 := .close 11 0xb1a5a194b5635382a18291826532b132813251322130
private theorem box12112_22_gram147_checked : box12112_22_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram147_run (by decide +kernel)

def box12112_22_gram145 : Tree 12 := .split 11 0xa8b5a285b873b263b372b832b5329286728353828632 2 3 (32032816621078) box12112_22_gram146 box12112_22_gram147
private theorem box12112_22_gram145_checked : box12112_22_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram144_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram145_run box12112_22_gram145_left_eq box12112_22_gram145_right_eq box12112_22_gram146_checked box12112_22_gram147_checked

private def box12112_22_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram144_right.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5b8735163b832b532b1325132a7b8b3875386a8b586b3b873b563b263b8326532b3875382b83286328132))).map Grid.toRows)
private def box12112_22_gram148_run0 : Option (Grid 12) := box12112_22_gram148_run0Rows.map Grid.ofRows
private theorem box12112_22_gram148_run0_eq : (box12112_22_gram144_right.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5b8735163b832b532b1325132a7b8b3875386a8b586b3b873b563b263b8326532b3875382b83286328132)) = box12112_22_gram148_run0 := by decide +kernel

private theorem box12112_22_gram148_run : box12112_22_gram144_right.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5b8735163b832b532b1325132a7b8b3875386a8b586b3b873b563b263b8326532b3875382b83286328132) = box12112_22_gram148_run0 :=
  box12112_22_gram148_run0_eq

def box12112_22_gram148 : Tree 12 := .close 25 0x51baa1b8a187a8b5b8735163b832b532b1325132a7b8b3875386a8b586b3b873b563b263b8326532b3875382b83286328132
private theorem box12112_22_gram148_checked : box12112_22_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram144_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram148_run (by decide +kernel)

def box12112_22_gram144 : Tree 12 := .split 9 0xb873b263b372b263b372b263b372b263b372 2 8 (-128168373095115) box12112_22_gram145 box12112_22_gram148
private theorem box12112_22_gram144_checked : box12112_22_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram140_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram144_run box12112_22_gram144_left_eq box12112_22_gram144_right_eq box12112_22_gram145_checked box12112_22_gram148_checked

def box12112_22_gram140 : Tree 12 := .split 13 0xb276b16576838163516386324210728351628652653261322130 3 6 (-40831388204697) box12112_22_gram141 box12112_22_gram144
private theorem box12112_22_gram140_checked : box12112_22_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram139_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram140_run box12112_22_gram140_left_eq box12112_22_gram140_right_eq box12112_22_gram141_checked box12112_22_gram144_checked

private def box12112_22_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram139_right.bind (run row12112Orientation.signs 5 0x72835162653261322130))).map Grid.toRows)
private def box12112_22_gram149_run0 : Option (Grid 12) := box12112_22_gram149_run0Rows.map Grid.ofRows
private theorem box12112_22_gram149_run0_eq : (box12112_22_gram139_right.bind (run row12112Orientation.signs 5 0x72835162653261322130)) = box12112_22_gram149_run0 := by decide +kernel

private theorem box12112_22_gram149_run : box12112_22_gram139_right.bind (run row12112Orientation.signs 5 0x72835162653261322130) = box12112_22_gram149_run0 :=
  box12112_22_gram149_run0_eq

private def box12112_22_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram149_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram149_left : Option (Grid 12) := box12112_22_gram149_leftRows.map Grid.ofRows
private theorem box12112_22_gram149_left_eq : splitChild? row12112Orientation.signs box12112_22_gram149_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram149_left := by decide +kernel

private def box12112_22_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram149_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram149_right : Option (Grid 12) := box12112_22_gram149_rightRows.map Grid.ofRows
private theorem box12112_22_gram149_right_eq : splitChild? row12112Orientation.signs box12112_22_gram149_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram149_right := by decide +kernel

private def box12112_22_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram149_left.bind (run row12112Orientation.signs 4 0x93629271b1658673))).map Grid.toRows)
private def box12112_22_gram150_run0 : Option (Grid 12) := box12112_22_gram150_run0Rows.map Grid.ofRows
private theorem box12112_22_gram150_run0_eq : (box12112_22_gram149_left.bind (run row12112Orientation.signs 4 0x93629271b1658673)) = box12112_22_gram150_run0 := by decide +kernel

private theorem box12112_22_gram150_run : box12112_22_gram149_left.bind (run row12112Orientation.signs 4 0x93629271b1658673) = box12112_22_gram150_run0 :=
  box12112_22_gram150_run0_eq

private def box12112_22_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram150_run0 0 0 2 8 (-128168373095115) false).map Grid.toRows)
private def box12112_22_gram150_left : Option (Grid 12) := box12112_22_gram150_leftRows.map Grid.ofRows
private theorem box12112_22_gram150_left_eq : splitChild? row12112Orientation.signs box12112_22_gram150_run0 0 0 2 8 (-128168373095115) false = box12112_22_gram150_left := by decide +kernel

private def box12112_22_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram150_run0 0 0 2 8 (-128168373095115) true).map Grid.toRows)
private def box12112_22_gram150_right : Option (Grid 12) := box12112_22_gram150_rightRows.map Grid.ofRows
private theorem box12112_22_gram150_right_eq : splitChild? row12112Orientation.signs box12112_22_gram150_run0 0 0 2 8 (-128168373095115) true = box12112_22_gram150_right := by decide +kernel

private def box12112_22_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram150_left.bind (run row12112Orientation.signs 9 0x986286328296926393629271928672838632))).map Grid.toRows)
private def box12112_22_gram151_run0 : Option (Grid 12) := box12112_22_gram151_run0Rows.map Grid.ofRows
private theorem box12112_22_gram151_run0_eq : (box12112_22_gram150_left.bind (run row12112Orientation.signs 9 0x986286328296926393629271928672838632)) = box12112_22_gram151_run0 := by decide +kernel

private theorem box12112_22_gram151_run : box12112_22_gram150_left.bind (run row12112Orientation.signs 9 0x986286328296926393629271928672838632) = box12112_22_gram151_run0 :=
  box12112_22_gram151_run0_eq

def box12112_22_gram151 : Tree 12 := .close 9 0x986286328296926393629271928672838632
private theorem box12112_22_gram151_checked : box12112_22_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram150_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram151_run (by decide +kernel)

private def box12112_22_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram150_right.bind (run row12112Orientation.signs 32 0xb1a5a194b5636582b3729172a9528652b132713251326598539882969286928586939563b26386929582b3729362b2639263b372936265329286b27676839283728353828632))).map Grid.toRows)
private def box12112_22_gram152_run0 : Option (Grid 12) := box12112_22_gram152_run0Rows.map Grid.ofRows
private theorem box12112_22_gram152_run0_eq : (box12112_22_gram150_right.bind (run row12112Orientation.signs 32 0xb1a5a194b5636582b3729172a9528652b132713251326598539882969286928586939563b26386929582b3729362b2639263b372936265329286b27676839283728353828632)) = box12112_22_gram152_run0 := by decide +kernel

private def box12112_22_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram152_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563))).map Grid.toRows)
private def box12112_22_gram152_run32 : Option (Grid 12) := box12112_22_gram152_run32Rows.map Grid.ofRows
private theorem box12112_22_gram152_run32_eq : (box12112_22_gram152_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563)) = box12112_22_gram152_run32 := by decide +kernel

private theorem box12112_22_gram152_run : box12112_22_gram150_right.bind (run row12112Orientation.signs 35 0xb1a5a194b5636582b3729172a9528652b132713251326598539882969286928586939563b26386929582b3729362b2639263b372936265329286b27676839283728353828632) = box12112_22_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a194b5636582b3729172a9528652b132713251326598539882969286928586939563b26386929582b3729362b2639263b372936265329286b27676839283728353828632 box12112_22_gram152_run0_eq (box12112_22_gram152_run32_eq)

def box12112_22_gram152 : Tree 12 := .close 35 0xb1a5a194b5636582b3729172a9528652b132713251326598539882969286928586939563b26386929582b3729362b2639263b372936265329286b27676839283728353828632
private theorem box12112_22_gram152_checked : box12112_22_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram152_run (by decide +kernel)

def box12112_22_gram150 : Tree 12 := .split 4 0x93629271b1658673 2 8 (-128168373095115) box12112_22_gram151 box12112_22_gram152
private theorem box12112_22_gram150_checked : box12112_22_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram150_run box12112_22_gram150_left_eq box12112_22_gram150_right_eq box12112_22_gram151_checked box12112_22_gram152_checked

private def box12112_22_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram149_right.bind (run row12112Orientation.signs 4 0x8163b16586526532))).map Grid.toRows)
private def box12112_22_gram153_run0 : Option (Grid 12) := box12112_22_gram153_run0Rows.map Grid.ofRows
private theorem box12112_22_gram153_run0_eq : (box12112_22_gram149_right.bind (run row12112Orientation.signs 4 0x8163b16586526532)) = box12112_22_gram153_run0 := by decide +kernel

private theorem box12112_22_gram153_run : box12112_22_gram149_right.bind (run row12112Orientation.signs 4 0x8163b16586526532) = box12112_22_gram153_run0 :=
  box12112_22_gram153_run0_eq

private def box12112_22_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram153_run0 0 0 2 8 (-128168373095115) false).map Grid.toRows)
private def box12112_22_gram153_left : Option (Grid 12) := box12112_22_gram153_leftRows.map Grid.ofRows
private theorem box12112_22_gram153_left_eq : splitChild? row12112Orientation.signs box12112_22_gram153_run0 0 0 2 8 (-128168373095115) false = box12112_22_gram153_left := by decide +kernel

private def box12112_22_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram153_run0 0 0 2 8 (-128168373095115) true).map Grid.toRows)
private def box12112_22_gram153_right : Option (Grid 12) := box12112_22_gram153_rightRows.map Grid.ofRows
private theorem box12112_22_gram153_right_eq : splitChild? row12112Orientation.signs box12112_22_gram153_run0 0 0 2 8 (-128168373095115) true = box12112_22_gram153_right := by decide +kernel

private def box12112_22_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram153_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b37290719031a194b263b3729172713270329286b2767683728353828632))).map Grid.toRows)
private def box12112_22_gram154_run0 : Option (Grid 12) := box12112_22_gram154_run0Rows.map Grid.ofRows
private theorem box12112_22_gram154_run0_eq : (box12112_22_gram153_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b37290719031a194b263b3729172713270329286b2767683728353828632)) = box12112_22_gram154_run0 := by decide +kernel

private theorem box12112_22_gram154_run : box12112_22_gram153_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b37290719031a194b263b3729172713270329286b2767683728353828632) = box12112_22_gram154_run0 :=
  box12112_22_gram154_run0_eq

private def box12112_22_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram154_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram154_left : Option (Grid 12) := box12112_22_gram154_leftRows.map Grid.ofRows
private theorem box12112_22_gram154_left_eq : splitChild? row12112Orientation.signs box12112_22_gram154_run0 0 0 2 3 (45106509053039) false = box12112_22_gram154_left := by decide +kernel

private def box12112_22_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram154_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram154_right : Option (Grid 12) := box12112_22_gram154_rightRows.map Grid.ofRows
private theorem box12112_22_gram154_right_eq : splitChild? row12112Orientation.signs box12112_22_gram154_run0 0 0 2 3 (45106509053039) true = box12112_22_gram154_right := by decide +kernel

private def box12112_22_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram154_left.bind (run row12112Orientation.signs 11 0xb1a5b563658253825182b3728632b132813251322130))).map Grid.toRows)
private def box12112_22_gram155_run0 : Option (Grid 12) := box12112_22_gram155_run0Rows.map Grid.ofRows
private theorem box12112_22_gram155_run0_eq : (box12112_22_gram154_left.bind (run row12112Orientation.signs 11 0xb1a5b563658253825182b3728632b132813251322130)) = box12112_22_gram155_run0 := by decide +kernel

private theorem box12112_22_gram155_run : box12112_22_gram154_left.bind (run row12112Orientation.signs 11 0xb1a5b563658253825182b3728632b132813251322130) = box12112_22_gram155_run0 :=
  box12112_22_gram155_run0_eq

def box12112_22_gram155 : Tree 12 := .close 11 0xb1a5b563658253825182b3728632b132813251322130
private theorem box12112_22_gram155_checked : box12112_22_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram155_run (by decide +kernel)

private def box12112_22_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram154_right.bind (run row12112Orientation.signs 22 0x84918461869061b781969086b1a590659183958293628632b532b13281327132613251326032503292712130))).map Grid.toRows)
private def box12112_22_gram156_run0 : Option (Grid 12) := box12112_22_gram156_run0Rows.map Grid.ofRows
private theorem box12112_22_gram156_run0_eq : (box12112_22_gram154_right.bind (run row12112Orientation.signs 22 0x84918461869061b781969086b1a590659183958293628632b532b13281327132613251326032503292712130)) = box12112_22_gram156_run0 := by decide +kernel

private theorem box12112_22_gram156_run : box12112_22_gram154_right.bind (run row12112Orientation.signs 22 0x84918461869061b781969086b1a590659183958293628632b532b13281327132613251326032503292712130) = box12112_22_gram156_run0 :=
  box12112_22_gram156_run0_eq

def box12112_22_gram156 : Tree 12 := .close 22 0x84918461869061b781969086b1a590659183958293628632b532b13281327132613251326032503292712130
private theorem box12112_22_gram156_checked : box12112_22_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram156_run (by decide +kernel)

def box12112_22_gram154 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b37290719031a194b263b3729172713270329286b2767683728353828632 2 3 (45106509053039) box12112_22_gram155 box12112_22_gram156
private theorem box12112_22_gram154_checked : box12112_22_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram153_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram154_run box12112_22_gram154_left_eq box12112_22_gram154_right_eq box12112_22_gram155_checked box12112_22_gram156_checked

private def box12112_22_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram153_right.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5b873b563a182b372a251a8b5b873b863b563b263b372b172a194b2639182b372653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_22_gram157_run0 : Option (Grid 12) := box12112_22_gram157_run0Rows.map Grid.ofRows
private theorem box12112_22_gram157_run0_eq : (box12112_22_gram153_right.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5b873b563a182b372a251a8b5b873b863b563b263b372b172a194b2639182b372653251329286b27676837283538286328132)) = box12112_22_gram157_run0 := by decide +kernel

private theorem box12112_22_gram157_run : box12112_22_gram153_right.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5b873b563a182b372a251a8b5b873b863b563b263b372b172a194b2639182b372653251329286b27676837283538286328132) = box12112_22_gram157_run0 :=
  box12112_22_gram157_run0_eq

def box12112_22_gram157 : Tree 12 := .close 29 0x51baa1b8a8b5b1a5b873b563a182b372a251a8b5b873b863b563b263b372b172a194b2639182b372653251329286b27676837283538286328132
private theorem box12112_22_gram157_checked : box12112_22_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram157_run (by decide +kernel)

def box12112_22_gram153 : Tree 12 := .split 4 0x8163b16586526532 2 8 (-128168373095115) box12112_22_gram154 box12112_22_gram157
private theorem box12112_22_gram153_checked : box12112_22_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram153_run box12112_22_gram153_left_eq box12112_22_gram153_right_eq box12112_22_gram154_checked box12112_22_gram157_checked

def box12112_22_gram149 : Tree 12 := .split 5 0x72835162653261322130 3 6 (-40831388204697) box12112_22_gram150 box12112_22_gram153
private theorem box12112_22_gram149_checked : box12112_22_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram149_run box12112_22_gram149_left_eq box12112_22_gram149_right_eq box12112_22_gram150_checked box12112_22_gram153_checked

def box12112_22_gram139 : Tree 12 := .split 0 0x0 2 3 (38569662837059) box12112_22_gram140 box12112_22_gram149
private theorem box12112_22_gram139_checked : box12112_22_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram139_run box12112_22_gram139_left_eq box12112_22_gram139_right_eq box12112_22_gram140_checked box12112_22_gram149_checked

def box12112_22_gram111 : Tree 12 := .split 2 0x72636130 2 8 (-139570562953560) box12112_22_gram112 box12112_22_gram139
theorem box12112_22_gram111_checked : box12112_22_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram91_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram111_run box12112_22_gram111_left_eq box12112_22_gram111_right_eq box12112_22_gram112_checked box12112_22_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
