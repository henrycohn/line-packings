module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram256_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_14_gram257_run0 : Option (Grid 12) := box12112_14_gram257_run0Rows.map Grid.ofRows
private theorem box12112_14_gram257_run0_eq : (box12112_14_gram256_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_14_gram257_run0 := by decide +kernel

private theorem box12112_14_gram257_run : box12112_14_gram256_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_14_gram257_run0 :=
  box12112_14_gram257_run0_eq

private def box12112_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram257_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram257_left : Option (Grid 12) := box12112_14_gram257_leftRows.map Grid.ofRows
private theorem box12112_14_gram257_left_eq : splitChild? row12112Orientation.signs box12112_14_gram257_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram257_left := by decide +kernel

private def box12112_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram257_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram257_right : Option (Grid 12) := box12112_14_gram257_rightRows.map Grid.ofRows
private theorem box12112_14_gram257_right_eq : splitChild? row12112Orientation.signs box12112_14_gram257_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram257_right := by decide +kernel

private theorem box12112_14_gram258_run : box12112_14_gram257_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram257_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram257_left

private def box12112_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram257_left 0 0 2 3 (53721488969402) false).map Grid.toRows)
private def box12112_14_gram258_left : Option (Grid 12) := box12112_14_gram258_leftRows.map Grid.ofRows
private theorem box12112_14_gram258_left_eq : splitChild? row12112Orientation.signs box12112_14_gram257_left 0 0 2 3 (53721488969402) false = box12112_14_gram258_left := by decide +kernel

private def box12112_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram257_left 0 0 2 3 (53721488969402) true).map Grid.toRows)
private def box12112_14_gram258_right : Option (Grid 12) := box12112_14_gram258_rightRows.map Grid.ofRows
private theorem box12112_14_gram258_right_eq : splitChild? row12112Orientation.signs box12112_14_gram257_left 0 0 2 3 (53721488969402) true = box12112_14_gram258_right := by decide +kernel

private def box12112_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram258_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_14_gram259_run0 : Option (Grid 12) := box12112_14_gram259_run0Rows.map Grid.ofRows
private theorem box12112_14_gram259_run0_eq : (box12112_14_gram258_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_14_gram259_run0 := by decide +kernel

private theorem box12112_14_gram259_run : box12112_14_gram258_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_14_gram259_run0 :=
  box12112_14_gram259_run0_eq

private def box12112_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram259_run0 0 0 3 6 (-56688963394325) false).map Grid.toRows)
private def box12112_14_gram259_left : Option (Grid 12) := box12112_14_gram259_leftRows.map Grid.ofRows
private theorem box12112_14_gram259_left_eq : splitChild? row12112Orientation.signs box12112_14_gram259_run0 0 0 3 6 (-56688963394325) false = box12112_14_gram259_left := by decide +kernel

private def box12112_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram259_run0 0 0 3 6 (-56688963394325) true).map Grid.toRows)
private def box12112_14_gram259_right : Option (Grid 12) := box12112_14_gram259_rightRows.map Grid.ofRows
private theorem box12112_14_gram259_right_eq : splitChild? row12112Orientation.signs box12112_14_gram259_run0 0 0 3 6 (-56688963394325) true = box12112_14_gram259_right := by decide +kernel

private def box12112_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram259_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_14_gram260_run0 : Option (Grid 12) := box12112_14_gram260_run0Rows.map Grid.ofRows
private theorem box12112_14_gram260_run0_eq : (box12112_14_gram259_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_14_gram260_run0 := by decide +kernel

private theorem box12112_14_gram260_run : box12112_14_gram259_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_14_gram260_run0 :=
  box12112_14_gram260_run0_eq

private def box12112_14_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram260_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram260_left : Option (Grid 12) := box12112_14_gram260_leftRows.map Grid.ofRows
private theorem box12112_14_gram260_left_eq : splitChild? row12112Orientation.signs box12112_14_gram260_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram260_left := by decide +kernel

private def box12112_14_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram260_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram260_right : Option (Grid 12) := box12112_14_gram260_rightRows.map Grid.ofRows
private theorem box12112_14_gram260_right_eq : splitChild? row12112Orientation.signs box12112_14_gram260_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram260_right := by decide +kernel

private def box12112_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram260_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram261_run0 : Option (Grid 12) := box12112_14_gram261_run0Rows.map Grid.ofRows
private theorem box12112_14_gram261_run0_eq : (box12112_14_gram260_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram261_run0 := by decide +kernel

private theorem box12112_14_gram261_run : box12112_14_gram260_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram261_run0 :=
  box12112_14_gram261_run0_eq

private def box12112_14_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram261_run0 0 0 2 3 (37434045221091) false).map Grid.toRows)
private def box12112_14_gram261_left : Option (Grid 12) := box12112_14_gram261_leftRows.map Grid.ofRows
private theorem box12112_14_gram261_left_eq : splitChild? row12112Orientation.signs box12112_14_gram261_run0 0 0 2 3 (37434045221091) false = box12112_14_gram261_left := by decide +kernel

private def box12112_14_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram261_run0 0 0 2 3 (37434045221091) true).map Grid.toRows)
private def box12112_14_gram261_right : Option (Grid 12) := box12112_14_gram261_rightRows.map Grid.ofRows
private theorem box12112_14_gram261_right_eq : splitChild? row12112Orientation.signs box12112_14_gram261_run0 0 0 2 3 (37434045221091) true = box12112_14_gram261_right := by decide +kernel

private def box12112_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram261_left.bind (run row12112Orientation.signs 31 0x8164648384638643438284314321426364818431423164804310429661944031648043104031918393624381928393628132928681638632613260322130))).map Grid.toRows)
private def box12112_14_gram262_run0 : Option (Grid 12) := box12112_14_gram262_run0Rows.map Grid.ofRows
private theorem box12112_14_gram262_run0_eq : (box12112_14_gram261_left.bind (run row12112Orientation.signs 31 0x8164648384638643438284314321426364818431423164804310429661944031648043104031918393624381928393628132928681638632613260322130)) = box12112_14_gram262_run0 := by decide +kernel

private theorem box12112_14_gram262_run : box12112_14_gram261_left.bind (run row12112Orientation.signs 31 0x8164648384638643438284314321426364818431423164804310429661944031648043104031918393624381928393628132928681638632613260322130) = box12112_14_gram262_run0 :=
  box12112_14_gram262_run0_eq

def box12112_14_gram262 : Tree 12 := .close 31 0x8164648384638643438284314321426364818431423164804310429661944031648043104031918393624381928393628132928681638632613260322130
private theorem box12112_14_gram262_checked : box12112_14_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram262_run (by decide +kernel)

private def box12112_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram261_right.bind (run row12112Orientation.signs 12 0x438181328152513292837283936251626132803292712130))).map Grid.toRows)
private def box12112_14_gram263_run0 : Option (Grid 12) := box12112_14_gram263_run0Rows.map Grid.ofRows
private theorem box12112_14_gram263_run0_eq : (box12112_14_gram261_right.bind (run row12112Orientation.signs 12 0x438181328152513292837283936251626132803292712130)) = box12112_14_gram263_run0 := by decide +kernel

private theorem box12112_14_gram263_run : box12112_14_gram261_right.bind (run row12112Orientation.signs 12 0x438181328152513292837283936251626132803292712130) = box12112_14_gram263_run0 :=
  box12112_14_gram263_run0_eq

private def box12112_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram263_run0 0 0 3 6 (-68654764114090) false).map Grid.toRows)
private def box12112_14_gram263_left : Option (Grid 12) := box12112_14_gram263_leftRows.map Grid.ofRows
private theorem box12112_14_gram263_left_eq : splitChild? row12112Orientation.signs box12112_14_gram263_run0 0 0 3 6 (-68654764114090) false = box12112_14_gram263_left := by decide +kernel

private def box12112_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram263_run0 0 0 3 6 (-68654764114090) true).map Grid.toRows)
private def box12112_14_gram263_right : Option (Grid 12) := box12112_14_gram263_rightRows.map Grid.ofRows
private theorem box12112_14_gram263_right_eq : splitChild? row12112Orientation.signs box12112_14_gram263_run0 0 0 3 6 (-68654764114090) true = box12112_14_gram263_right := by decide +kernel

private def box12112_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram263_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632))).map Grid.toRows)
private def box12112_14_gram264_run0 : Option (Grid 12) := box12112_14_gram264_run0Rows.map Grid.ofRows
private theorem box12112_14_gram264_run0_eq : (box12112_14_gram263_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632)) = box12112_14_gram264_run0 := by decide +kernel

private theorem box12112_14_gram264_run : box12112_14_gram263_left.bind (run row12112Orientation.signs 6 0x829692869276768392638632) = box12112_14_gram264_run0 :=
  box12112_14_gram264_run0_eq

def box12112_14_gram264 : Tree 12 := .close 6 0x829692869276768392638632
private theorem box12112_14_gram264_checked : box12112_14_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram263_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram264_run (by decide +kernel)

private def box12112_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram263_right.bind (run row12112Orientation.signs 11 0x64804031431040314310403143108632653260324031))).map Grid.toRows)
private def box12112_14_gram265_run0 : Option (Grid 12) := box12112_14_gram265_run0Rows.map Grid.ofRows
private theorem box12112_14_gram265_run0_eq : (box12112_14_gram263_right.bind (run row12112Orientation.signs 11 0x64804031431040314310403143108632653260324031)) = box12112_14_gram265_run0 := by decide +kernel

private theorem box12112_14_gram265_run : box12112_14_gram263_right.bind (run row12112Orientation.signs 11 0x64804031431040314310403143108632653260324031) = box12112_14_gram265_run0 :=
  box12112_14_gram265_run0_eq

private def box12112_14_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram265_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram265_left : Option (Grid 12) := box12112_14_gram265_leftRows.map Grid.ofRows
private theorem box12112_14_gram265_left_eq : splitChild? row12112Orientation.signs box12112_14_gram265_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram265_left := by decide +kernel

private def box12112_14_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram265_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram265_right : Option (Grid 12) := box12112_14_gram265_rightRows.map Grid.ofRows
private theorem box12112_14_gram265_right_eq : splitChild? row12112Orientation.signs box12112_14_gram265_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram265_right := by decide +kernel

private def box12112_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram265_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632))).map Grid.toRows)
private def box12112_14_gram266_run0 : Option (Grid 12) := box12112_14_gram266_run0Rows.map Grid.ofRows
private theorem box12112_14_gram266_run0_eq : (box12112_14_gram265_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632)) = box12112_14_gram266_run0 := by decide +kernel

private theorem box12112_14_gram266_run : box12112_14_gram265_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632) = box12112_14_gram266_run0 :=
  box12112_14_gram266_run0_eq

def box12112_14_gram266 : Tree 12 := .close 7 0x8296928595639582658253828632
private theorem box12112_14_gram266_checked : box12112_14_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram266_run (by decide +kernel)

private def box12112_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram265_right.bind (run row12112Orientation.signs 12 0x843184214321429692869285956395826582538286328132))).map Grid.toRows)
private def box12112_14_gram267_run0 : Option (Grid 12) := box12112_14_gram267_run0Rows.map Grid.ofRows
private theorem box12112_14_gram267_run0_eq : (box12112_14_gram265_right.bind (run row12112Orientation.signs 12 0x843184214321429692869285956395826582538286328132)) = box12112_14_gram267_run0 := by decide +kernel

private theorem box12112_14_gram267_run : box12112_14_gram265_right.bind (run row12112Orientation.signs 12 0x843184214321429692869285956395826582538286328132) = box12112_14_gram267_run0 :=
  box12112_14_gram267_run0_eq

def box12112_14_gram267 : Tree 12 := .close 12 0x843184214321429692869285956395826582538286328132
private theorem box12112_14_gram267_checked : box12112_14_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram267_run (by decide +kernel)

def box12112_14_gram265 : Tree 12 := .split 11 0x64804031431040314310403143108632653260324031 2 8 (-102264373771162) box12112_14_gram266 box12112_14_gram267
private theorem box12112_14_gram265_checked : box12112_14_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram265_run box12112_14_gram265_left_eq box12112_14_gram265_right_eq box12112_14_gram266_checked box12112_14_gram267_checked

def box12112_14_gram263 : Tree 12 := .split 12 0x438181328152513292837283936251626132803292712130 3 6 (-68654764114090) box12112_14_gram264 box12112_14_gram265
private theorem box12112_14_gram263_checked : box12112_14_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram261_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram263_run box12112_14_gram263_left_eq box12112_14_gram263_right_eq box12112_14_gram264_checked box12112_14_gram265_checked

def box12112_14_gram261 : Tree 12 := .split 1 0x7283 2 3 (37434045221091) box12112_14_gram262 box12112_14_gram263
private theorem box12112_14_gram261_checked : box12112_14_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram261_run box12112_14_gram261_left_eq box12112_14_gram261_right_eq box12112_14_gram262_checked box12112_14_gram263_checked

private def box12112_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram260_right.bind (run row12112Orientation.signs 2 0x42858632))).map Grid.toRows)
private def box12112_14_gram268_run0 : Option (Grid 12) := box12112_14_gram268_run0Rows.map Grid.ofRows
private theorem box12112_14_gram268_run0_eq : (box12112_14_gram260_right.bind (run row12112Orientation.signs 2 0x42858632)) = box12112_14_gram268_run0 := by decide +kernel

private theorem box12112_14_gram268_run : box12112_14_gram260_right.bind (run row12112Orientation.signs 2 0x42858632) = box12112_14_gram268_run0 :=
  box12112_14_gram268_run0_eq

private def box12112_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram268_run0 0 0 2 3 (37434045221091) false).map Grid.toRows)
private def box12112_14_gram268_left : Option (Grid 12) := box12112_14_gram268_leftRows.map Grid.ofRows
private theorem box12112_14_gram268_left_eq : splitChild? row12112Orientation.signs box12112_14_gram268_run0 0 0 2 3 (37434045221091) false = box12112_14_gram268_left := by decide +kernel

private def box12112_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram268_run0 0 0 2 3 (37434045221091) true).map Grid.toRows)
private def box12112_14_gram268_right : Option (Grid 12) := box12112_14_gram268_rightRows.map Grid.ofRows
private theorem box12112_14_gram268_right_eq : splitChild? row12112Orientation.signs box12112_14_gram268_run0 0 0 2 3 (37434045221091) true = box12112_14_gram268_right := by decide +kernel

private def box12112_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram268_left.bind (run row12112Orientation.signs 15 0xb273b263b36263b7b3877683b273b372b83263b7b376b276768372838632))).map Grid.toRows)
private def box12112_14_gram269_run0 : Option (Grid 12) := box12112_14_gram269_run0Rows.map Grid.ofRows
private theorem box12112_14_gram269_run0_eq : (box12112_14_gram268_left.bind (run row12112Orientation.signs 15 0xb273b263b36263b7b3877683b273b372b83263b7b376b276768372838632)) = box12112_14_gram269_run0 := by decide +kernel

private theorem box12112_14_gram269_run : box12112_14_gram268_left.bind (run row12112Orientation.signs 15 0xb273b263b36263b7b3877683b273b372b83263b7b376b276768372838632) = box12112_14_gram269_run0 :=
  box12112_14_gram269_run0_eq

def box12112_14_gram269 : Tree 12 := .close 15 0xb273b263b36263b7b3877683b273b372b83263b7b376b276768372838632
private theorem box12112_14_gram269_checked : box12112_14_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram269_run (by decide +kernel)

private def box12112_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram268_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_14_gram270_run0 : Option (Grid 12) := box12112_14_gram270_run0Rows.map Grid.ofRows
private theorem box12112_14_gram270_run0_eq : (box12112_14_gram268_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130)) = box12112_14_gram270_run0 := by decide +kernel

private theorem box12112_14_gram270_run : box12112_14_gram268_right.bind (run row12112Orientation.signs 10 0x8642428184314321431042104031438181322130) = box12112_14_gram270_run0 :=
  box12112_14_gram270_run0_eq

def box12112_14_gram270 : Tree 12 := .close 10 0x8642428184314321431042104031438181322130
private theorem box12112_14_gram270_checked : box12112_14_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram270_run (by decide +kernel)

def box12112_14_gram268 : Tree 12 := .split 2 0x42858632 2 3 (37434045221091) box12112_14_gram269 box12112_14_gram270
private theorem box12112_14_gram268_checked : box12112_14_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram268_run box12112_14_gram268_left_eq box12112_14_gram268_right_eq box12112_14_gram269_checked box12112_14_gram270_checked

def box12112_14_gram260 : Tree 12 := .split 2 0x61306032 2 8 (-90676120585679) box12112_14_gram261 box12112_14_gram268
private theorem box12112_14_gram260_checked : box12112_14_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram260_run box12112_14_gram260_left_eq box12112_14_gram260_right_eq box12112_14_gram261_checked box12112_14_gram268_checked

private def box12112_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram259_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_14_gram271_run0 : Option (Grid 12) := box12112_14_gram271_run0Rows.map Grid.ofRows
private theorem box12112_14_gram271_run0_eq : (box12112_14_gram259_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_14_gram271_run0 := by decide +kernel

private theorem box12112_14_gram271_run : box12112_14_gram259_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_14_gram271_run0 :=
  box12112_14_gram271_run0_eq

private def box12112_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram271_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram271_left : Option (Grid 12) := box12112_14_gram271_leftRows.map Grid.ofRows
private theorem box12112_14_gram271_left_eq : splitChild? row12112Orientation.signs box12112_14_gram271_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram271_left := by decide +kernel

private def box12112_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram271_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram271_right : Option (Grid 12) := box12112_14_gram271_rightRows.map Grid.ofRows
private theorem box12112_14_gram271_right_eq : splitChild? row12112Orientation.signs box12112_14_gram271_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram271_right := by decide +kernel

private def box12112_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram271_left.bind (run row12112Orientation.signs 3 0x928676838632))).map Grid.toRows)
private def box12112_14_gram272_run0 : Option (Grid 12) := box12112_14_gram272_run0Rows.map Grid.ofRows
private theorem box12112_14_gram272_run0_eq : (box12112_14_gram271_left.bind (run row12112Orientation.signs 3 0x928676838632)) = box12112_14_gram272_run0 := by decide +kernel

private theorem box12112_14_gram272_run : box12112_14_gram271_left.bind (run row12112Orientation.signs 3 0x928676838632) = box12112_14_gram272_run0 :=
  box12112_14_gram272_run0_eq

private def box12112_14_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram272_run0 0 0 2 3 (37434045221091) false).map Grid.toRows)
private def box12112_14_gram272_left : Option (Grid 12) := box12112_14_gram272_leftRows.map Grid.ofRows
private theorem box12112_14_gram272_left_eq : splitChild? row12112Orientation.signs box12112_14_gram272_run0 0 0 2 3 (37434045221091) false = box12112_14_gram272_left := by decide +kernel

private def box12112_14_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram272_run0 0 0 2 3 (37434045221091) true).map Grid.toRows)
private def box12112_14_gram272_right : Option (Grid 12) := box12112_14_gram272_rightRows.map Grid.ofRows
private theorem box12112_14_gram272_right_eq : splitChild? row12112Orientation.signs box12112_14_gram272_run0 0 0 2 3 (37434045221091) true = box12112_14_gram272_right := by decide +kernel

private def box12112_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram272_left.bind (run row12112Orientation.signs 21 0x2087829672969286927686b376b3b873b387b873b863b387b873b863b372b27676839283728393628632))).map Grid.toRows)
private def box12112_14_gram273_run0 : Option (Grid 12) := box12112_14_gram273_run0Rows.map Grid.ofRows
private theorem box12112_14_gram273_run0_eq : (box12112_14_gram272_left.bind (run row12112Orientation.signs 21 0x2087829672969286927686b376b3b873b387b873b863b387b873b863b372b27676839283728393628632)) = box12112_14_gram273_run0 := by decide +kernel

private theorem box12112_14_gram273_run : box12112_14_gram272_left.bind (run row12112Orientation.signs 21 0x2087829672969286927686b376b3b873b387b873b863b387b873b863b372b27676839283728393628632) = box12112_14_gram273_run0 :=
  box12112_14_gram273_run0_eq

def box12112_14_gram273 : Tree 12 := .close 21 0x2087829672969286927686b376b3b873b387b873b863b387b873b863b372b27676839283728393628632
private theorem box12112_14_gram273_checked : box12112_14_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram272_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram273_run (by decide +kernel)

private def box12112_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram272_right.bind (run row12112Orientation.signs 32 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387b873b263b83240314310b387b873b263b372b8324031b263b37243817081b2639182b3728132b263b37281525132b27692837283b26393625162613260322130))).map Grid.toRows)
private def box12112_14_gram274_run0 : Option (Grid 12) := box12112_14_gram274_run0Rows.map Grid.ofRows
private theorem box12112_14_gram274_run0_eq : (box12112_14_gram272_right.bind (run row12112Orientation.signs 32 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387b873b263b83240314310b387b873b263b372b8324031b263b37243817081b2639182b3728132b263b37281525132b27692837283b26393625162613260322130)) = box12112_14_gram274_run0 := by decide +kernel

private def box12112_14_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram274_run0.bind (run row12112Orientation.signs 26 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387))).map Grid.toRows)
private def box12112_14_gram274_run32 : Option (Grid 12) := box12112_14_gram274_run32Rows.map Grid.ofRows
private theorem box12112_14_gram274_run32_eq : (box12112_14_gram274_run0.bind (run row12112Orientation.signs 26 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387)) = box12112_14_gram274_run32 := by decide +kernel

private theorem box12112_14_gram274_run : box12112_14_gram272_right.bind (run row12112Orientation.signs 58 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387b873b263b83240314310b387b873b263b372b8324031b263b37243817081b2639182b3728132b263b37281525132b27692837283b26393625162613260322130) = box12112_14_gram274_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387b873b263b83240314310b387b873b263b372b8324031b263b37243817081b2639182b3728132b263b37281525132b27692837283b26393625162613260322130 box12112_14_gram274_run0_eq (box12112_14_gram274_run32_eq)

private def box12112_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram274_run32 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram274_left : Option (Grid 12) := box12112_14_gram274_leftRows.map Grid.ofRows
private theorem box12112_14_gram274_left_eq : splitChild? row12112Orientation.signs box12112_14_gram274_run32 0 0 3 6 (-44723162674560) false = box12112_14_gram274_left := by decide +kernel

private def box12112_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram274_run32 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram274_right : Option (Grid 12) := box12112_14_gram274_rightRows.map Grid.ofRows
private theorem box12112_14_gram274_right_eq : splitChild? row12112Orientation.signs box12112_14_gram274_run32 0 0 3 6 (-44723162674560) true = box12112_14_gram274_right := by decide +kernel

private def box12112_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram274_left.bind (run row12112Orientation.signs 8 0x82969286927686b376b37683b8739263))).map Grid.toRows)
private def box12112_14_gram275_run0 : Option (Grid 12) := box12112_14_gram275_run0Rows.map Grid.ofRows
private theorem box12112_14_gram275_run0_eq : (box12112_14_gram274_left.bind (run row12112Orientation.signs 8 0x82969286927686b376b37683b8739263)) = box12112_14_gram275_run0 := by decide +kernel

private theorem box12112_14_gram275_run : box12112_14_gram274_left.bind (run row12112Orientation.signs 8 0x82969286927686b376b37683b8739263) = box12112_14_gram275_run0 :=
  box12112_14_gram275_run0_eq

def box12112_14_gram275 : Tree 12 := .close 8 0x82969286927686b376b37683b8739263
private theorem box12112_14_gram275_checked : box12112_14_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram275_run (by decide +kernel)

private def box12112_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram274_right.bind (run row12112Orientation.signs 14 0x86418431432164804210429692866194867392639362863261326480))).map Grid.toRows)
private def box12112_14_gram276_run0 : Option (Grid 12) := box12112_14_gram276_run0Rows.map Grid.ofRows
private theorem box12112_14_gram276_run0_eq : (box12112_14_gram274_right.bind (run row12112Orientation.signs 14 0x86418431432164804210429692866194867392639362863261326480)) = box12112_14_gram276_run0 := by decide +kernel

private theorem box12112_14_gram276_run : box12112_14_gram274_right.bind (run row12112Orientation.signs 14 0x86418431432164804210429692866194867392639362863261326480) = box12112_14_gram276_run0 :=
  box12112_14_gram276_run0_eq

def box12112_14_gram276 : Tree 12 := .close 14 0x86418431432164804210429692866194867392639362863261326480
private theorem box12112_14_gram276_checked : box12112_14_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram276_run (by decide +kernel)

def box12112_14_gram274 : Tree 12 := .split 58 0xb38776b3b8738073b832b38770b3b873b263b832b032b387b873b263b83240314310b387b873b832b263b387b873b063b832b387b873b263b83240314310b387b873b263b372b8324031b263b37243817081b2639182b3728132b263b37281525132b27692837283b26393625162613260322130 3 6 (-44723162674560) box12112_14_gram275 box12112_14_gram276
private theorem box12112_14_gram274_checked : box12112_14_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram274_run box12112_14_gram274_left_eq box12112_14_gram274_right_eq box12112_14_gram275_checked box12112_14_gram276_checked

def box12112_14_gram272 : Tree 12 := .split 3 0x928676838632 2 3 (37434045221091) box12112_14_gram273 box12112_14_gram274
private theorem box12112_14_gram272_checked : box12112_14_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram271_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram272_run box12112_14_gram272_left_eq box12112_14_gram272_right_eq box12112_14_gram273_checked box12112_14_gram274_checked

private def box12112_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram271_right.bind (run row12112Orientation.signs 8 0x63b77683863263b7768363b776838632))).map Grid.toRows)
private def box12112_14_gram277_run0 : Option (Grid 12) := box12112_14_gram277_run0Rows.map Grid.ofRows
private theorem box12112_14_gram277_run0_eq : (box12112_14_gram271_right.bind (run row12112Orientation.signs 8 0x63b77683863263b7768363b776838632)) = box12112_14_gram277_run0 := by decide +kernel

private theorem box12112_14_gram277_run : box12112_14_gram271_right.bind (run row12112Orientation.signs 8 0x63b77683863263b7768363b776838632) = box12112_14_gram277_run0 :=
  box12112_14_gram277_run0_eq

def box12112_14_gram277 : Tree 12 := .close 8 0x63b77683863263b7768363b776838632
private theorem box12112_14_gram277_checked : box12112_14_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram271_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram277_run (by decide +kernel)

def box12112_14_gram271 : Tree 12 := .split 3 0x865265326130 2 8 (-90676120585679) box12112_14_gram272 box12112_14_gram277
private theorem box12112_14_gram271_checked : box12112_14_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram271_run box12112_14_gram271_left_eq box12112_14_gram271_right_eq box12112_14_gram272_checked box12112_14_gram277_checked

def box12112_14_gram259 : Tree 12 := .split 3 0x865265326032 3 6 (-56688963394325) box12112_14_gram260 box12112_14_gram271
private theorem box12112_14_gram259_checked : box12112_14_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram258_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram259_run box12112_14_gram259_left_eq box12112_14_gram259_right_eq box12112_14_gram260_checked box12112_14_gram271_checked

private theorem box12112_14_gram278_run : box12112_14_gram258_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram258_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram258_right

private def box12112_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram258_right 0 0 3 6 (-56688963394325) false).map Grid.toRows)
private def box12112_14_gram278_left : Option (Grid 12) := box12112_14_gram278_leftRows.map Grid.ofRows
private theorem box12112_14_gram278_left_eq : splitChild? row12112Orientation.signs box12112_14_gram258_right 0 0 3 6 (-56688963394325) false = box12112_14_gram278_left := by decide +kernel

private def box12112_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram258_right 0 0 3 6 (-56688963394325) true).map Grid.toRows)
private def box12112_14_gram278_right : Option (Grid 12) := box12112_14_gram278_rightRows.map Grid.ofRows
private theorem box12112_14_gram278_right_eq : splitChild? row12112Orientation.signs box12112_14_gram258_right 0 0 3 6 (-56688963394325) true = box12112_14_gram278_right := by decide +kernel

private def box12112_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram278_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_14_gram279_run0 : Option (Grid 12) := box12112_14_gram279_run0Rows.map Grid.ofRows
private theorem box12112_14_gram279_run0_eq : (box12112_14_gram278_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_14_gram279_run0 := by decide +kernel

private theorem box12112_14_gram279_run : box12112_14_gram278_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_14_gram279_run0 :=
  box12112_14_gram279_run0_eq

private def box12112_14_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram279_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram279_left : Option (Grid 12) := box12112_14_gram279_leftRows.map Grid.ofRows
private theorem box12112_14_gram279_left_eq : splitChild? row12112Orientation.signs box12112_14_gram279_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram279_left := by decide +kernel

private def box12112_14_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram279_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram279_right : Option (Grid 12) := box12112_14_gram279_rightRows.map Grid.ofRows
private theorem box12112_14_gram279_right_eq : splitChild? row12112Orientation.signs box12112_14_gram279_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram279_right := by decide +kernel

private def box12112_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram279_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_14_gram280_run0 : Option (Grid 12) := box12112_14_gram280_run0Rows.map Grid.ofRows
private theorem box12112_14_gram280_run0_eq : (box12112_14_gram279_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_14_gram280_run0 := by decide +kernel

private theorem box12112_14_gram280_run : box12112_14_gram279_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_14_gram280_run0 :=
  box12112_14_gram280_run0_eq

private def box12112_14_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram280_run0 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram280_left : Option (Grid 12) := box12112_14_gram280_leftRows.map Grid.ofRows
private theorem box12112_14_gram280_left_eq : splitChild? row12112Orientation.signs box12112_14_gram280_run0 0 0 2 3 (70008932717713) false = box12112_14_gram280_left := by decide +kernel

private def box12112_14_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram280_run0 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram280_right : Option (Grid 12) := box12112_14_gram280_rightRows.map Grid.ofRows
private theorem box12112_14_gram280_right_eq : splitChild? row12112Orientation.signs box12112_14_gram280_run0 0 0 2 3 (70008932717713) true = box12112_14_gram280_right := by decide +kernel

private def box12112_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram280_left.bind (run row12112Orientation.signs 26 0x82969285956286526598829692859563956292719182936281329271815265327132513251207283538250628632653260322130))).map Grid.toRows)
private def box12112_14_gram281_run0 : Option (Grid 12) := box12112_14_gram281_run0Rows.map Grid.ofRows
private theorem box12112_14_gram281_run0_eq : (box12112_14_gram280_left.bind (run row12112Orientation.signs 26 0x82969285956286526598829692859563956292719182936281329271815265327132513251207283538250628632653260322130)) = box12112_14_gram281_run0 := by decide +kernel

private theorem box12112_14_gram281_run : box12112_14_gram280_left.bind (run row12112Orientation.signs 26 0x82969285956286526598829692859563956292719182936281329271815265327132513251207283538250628632653260322130) = box12112_14_gram281_run0 :=
  box12112_14_gram281_run0_eq

def box12112_14_gram281 : Tree 12 := .close 26 0x82969285956286526598829692859563956292719182936281329271815265327132513251207283538250628632653260322130
private theorem box12112_14_gram281_checked : box12112_14_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram281_run (by decide +kernel)

private def box12112_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram280_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_14_gram282_run0 : Option (Grid 12) := box12112_14_gram282_run0Rows.map Grid.ofRows
private theorem box12112_14_gram282_run0_eq : (box12112_14_gram280_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_14_gram282_run0 := by decide +kernel

private theorem box12112_14_gram282_run : box12112_14_gram280_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_14_gram282_run0 :=
  box12112_14_gram282_run0_eq

def box12112_14_gram282 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_14_gram282_checked : box12112_14_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram280_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram282_run (by decide +kernel)

def box12112_14_gram280 : Tree 12 := .split 1 0x7283 2 3 (70008932717713) box12112_14_gram281 box12112_14_gram282
private theorem box12112_14_gram280_checked : box12112_14_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram280_run box12112_14_gram280_left_eq box12112_14_gram280_right_eq box12112_14_gram281_checked box12112_14_gram282_checked

private theorem box12112_14_gram283_run : box12112_14_gram279_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram279_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram279_right

private def box12112_14_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram279_right 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram283_left : Option (Grid 12) := box12112_14_gram283_leftRows.map Grid.ofRows
private theorem box12112_14_gram283_left_eq : splitChild? row12112Orientation.signs box12112_14_gram279_right 0 0 2 3 (70008932717713) false = box12112_14_gram283_left := by decide +kernel

private def box12112_14_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram279_right 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram283_right : Option (Grid 12) := box12112_14_gram283_rightRows.map Grid.ofRows
private theorem box12112_14_gram283_right_eq : splitChild? row12112Orientation.signs box12112_14_gram279_right 0 0 2 3 (70008932717713) true = box12112_14_gram283_right := by decide +kernel

private def box12112_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram283_left.bind (run row12112Orientation.signs 18 0x316061946480918240319286807386327032438170816130728386526532813260322130))).map Grid.toRows)
private def box12112_14_gram284_run0 : Option (Grid 12) := box12112_14_gram284_run0Rows.map Grid.ofRows
private theorem box12112_14_gram284_run0_eq : (box12112_14_gram283_left.bind (run row12112Orientation.signs 18 0x316061946480918240319286807386327032438170816130728386526532813260322130)) = box12112_14_gram284_run0 := by decide +kernel

private theorem box12112_14_gram284_run : box12112_14_gram283_left.bind (run row12112Orientation.signs 18 0x316061946480918240319286807386327032438170816130728386526532813260322130) = box12112_14_gram284_run0 :=
  box12112_14_gram284_run0_eq

def box12112_14_gram284 : Tree 12 := .close 18 0x316061946480918240319286807386327032438170816130728386526532813260322130
private theorem box12112_14_gram284_checked : box12112_14_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram284_run (by decide +kernel)

private def box12112_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram283_right.bind (run row12112Orientation.signs 7 0x9562927172835382863265322130))).map Grid.toRows)
private def box12112_14_gram285_run0 : Option (Grid 12) := box12112_14_gram285_run0Rows.map Grid.ofRows
private theorem box12112_14_gram285_run0_eq : (box12112_14_gram283_right.bind (run row12112Orientation.signs 7 0x9562927172835382863265322130)) = box12112_14_gram285_run0 := by decide +kernel

private theorem box12112_14_gram285_run : box12112_14_gram283_right.bind (run row12112Orientation.signs 7 0x9562927172835382863265322130) = box12112_14_gram285_run0 :=
  box12112_14_gram285_run0_eq

private def box12112_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram285_run0 0 0 3 6 (-68654764114090) false).map Grid.toRows)
private def box12112_14_gram285_left : Option (Grid 12) := box12112_14_gram285_leftRows.map Grid.ofRows
private theorem box12112_14_gram285_left_eq : splitChild? row12112Orientation.signs box12112_14_gram285_run0 0 0 3 6 (-68654764114090) false = box12112_14_gram285_left := by decide +kernel

private def box12112_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram285_run0 0 0 3 6 (-68654764114090) true).map Grid.toRows)
private def box12112_14_gram285_right : Option (Grid 12) := box12112_14_gram285_rightRows.map Grid.ofRows
private theorem box12112_14_gram285_right_eq : splitChild? row12112Orientation.signs box12112_14_gram285_run0 0 0 3 6 (-68654764114090) true = box12112_14_gram285_right := by decide +kernel

private def box12112_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram285_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_14_gram286_run0 : Option (Grid 12) := box12112_14_gram286_run0Rows.map Grid.ofRows
private theorem box12112_14_gram286_run0_eq : (box12112_14_gram285_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_14_gram286_run0 := by decide +kernel

private theorem box12112_14_gram286_run : box12112_14_gram285_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_14_gram286_run0 :=
  box12112_14_gram286_run0_eq

def box12112_14_gram286 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_14_gram286_checked : box12112_14_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram286_run (by decide +kernel)

private def box12112_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram285_right.bind (run row12112Orientation.signs 23 0x98628652659882969285956386929582936286326598829692869563926393628632928692858673956393626532))).map Grid.toRows)
private def box12112_14_gram287_run0 : Option (Grid 12) := box12112_14_gram287_run0Rows.map Grid.ofRows
private theorem box12112_14_gram287_run0_eq : (box12112_14_gram285_right.bind (run row12112Orientation.signs 23 0x98628652659882969285956386929582936286326598829692869563926393628632928692858673956393626532)) = box12112_14_gram287_run0 := by decide +kernel

private theorem box12112_14_gram287_run : box12112_14_gram285_right.bind (run row12112Orientation.signs 23 0x98628652659882969285956386929582936286326598829692869563926393628632928692858673956393626532) = box12112_14_gram287_run0 :=
  box12112_14_gram287_run0_eq

def box12112_14_gram287 : Tree 12 := .close 23 0x98628652659882969285956386929582936286326598829692869563926393628632928692858673956393626532
private theorem box12112_14_gram287_checked : box12112_14_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram287_run (by decide +kernel)

def box12112_14_gram285 : Tree 12 := .split 7 0x9562927172835382863265322130 3 6 (-68654764114090) box12112_14_gram286 box12112_14_gram287
private theorem box12112_14_gram285_checked : box12112_14_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram283_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram285_run box12112_14_gram285_left_eq box12112_14_gram285_right_eq box12112_14_gram286_checked box12112_14_gram287_checked

def box12112_14_gram283 : Tree 12 := .split 0 0x0 2 3 (70008932717713) box12112_14_gram284 box12112_14_gram285
private theorem box12112_14_gram283_checked : box12112_14_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram283_run box12112_14_gram283_left_eq box12112_14_gram283_right_eq box12112_14_gram284_checked box12112_14_gram285_checked

def box12112_14_gram279 : Tree 12 := .split 1 0x7263 2 8 (-90676120585679) box12112_14_gram280 box12112_14_gram283
private theorem box12112_14_gram279_checked : box12112_14_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram279_run box12112_14_gram279_left_eq box12112_14_gram279_right_eq box12112_14_gram280_checked box12112_14_gram283_checked

private def box12112_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram278_right.bind (run row12112Orientation.signs 5 0x61307263506365326032))).map Grid.toRows)
private def box12112_14_gram288_run0 : Option (Grid 12) := box12112_14_gram288_run0Rows.map Grid.ofRows
private theorem box12112_14_gram288_run0_eq : (box12112_14_gram278_right.bind (run row12112Orientation.signs 5 0x61307263506365326032)) = box12112_14_gram288_run0 := by decide +kernel

private theorem box12112_14_gram288_run : box12112_14_gram278_right.bind (run row12112Orientation.signs 5 0x61307263506365326032) = box12112_14_gram288_run0 :=
  box12112_14_gram288_run0_eq

private def box12112_14_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram288_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram288_left : Option (Grid 12) := box12112_14_gram288_leftRows.map Grid.ofRows
private theorem box12112_14_gram288_left_eq : splitChild? row12112Orientation.signs box12112_14_gram288_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram288_left := by decide +kernel

private def box12112_14_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram288_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram288_right : Option (Grid 12) := box12112_14_gram288_rightRows.map Grid.ofRows
private theorem box12112_14_gram288_right_eq : splitChild? row12112Orientation.signs box12112_14_gram288_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram288_right := by decide +kernel

private def box12112_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram288_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_14_gram289_run0 : Option (Grid 12) := box12112_14_gram289_run0Rows.map Grid.ofRows
private theorem box12112_14_gram289_run0_eq : (box12112_14_gram288_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_14_gram289_run0 := by decide +kernel

private theorem box12112_14_gram289_run : box12112_14_gram288_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_14_gram289_run0 :=
  box12112_14_gram289_run0_eq

private def box12112_14_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram289_run0 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram289_left : Option (Grid 12) := box12112_14_gram289_leftRows.map Grid.ofRows
private theorem box12112_14_gram289_left_eq : splitChild? row12112Orientation.signs box12112_14_gram289_run0 0 0 2 3 (70008932717713) false = box12112_14_gram289_left := by decide +kernel

private def box12112_14_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram289_run0 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram289_right : Option (Grid 12) := box12112_14_gram289_rightRows.map Grid.ofRows
private theorem box12112_14_gram289_right_eq : splitChild? row12112Orientation.signs box12112_14_gram289_run0 0 0 2 3 (70008932717713) true = box12112_14_gram289_right := by decide +kernel

private def box12112_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram289_left.bind (run row12112Orientation.signs 9 0x865265328132927172835382815251322130))).map Grid.toRows)
private def box12112_14_gram290_run0 : Option (Grid 12) := box12112_14_gram290_run0Rows.map Grid.ofRows
private theorem box12112_14_gram290_run0_eq : (box12112_14_gram289_left.bind (run row12112Orientation.signs 9 0x865265328132927172835382815251322130)) = box12112_14_gram290_run0 := by decide +kernel

private theorem box12112_14_gram290_run : box12112_14_gram289_left.bind (run row12112Orientation.signs 9 0x865265328132927172835382815251322130) = box12112_14_gram290_run0 :=
  box12112_14_gram290_run0_eq

private def box12112_14_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram290_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram290_left : Option (Grid 12) := box12112_14_gram290_leftRows.map Grid.ofRows
private theorem box12112_14_gram290_left_eq : splitChild? row12112Orientation.signs box12112_14_gram290_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram290_left := by decide +kernel

private def box12112_14_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram290_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram290_right : Option (Grid 12) := box12112_14_gram290_rightRows.map Grid.ofRows
private theorem box12112_14_gram290_right_eq : splitChild? row12112Orientation.signs box12112_14_gram290_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram290_right := by decide +kernel

private def box12112_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram290_left.bind (run row12112Orientation.signs 3 0x926393626132))).map Grid.toRows)
private def box12112_14_gram291_run0 : Option (Grid 12) := box12112_14_gram291_run0Rows.map Grid.ofRows
private theorem box12112_14_gram291_run0_eq : (box12112_14_gram290_left.bind (run row12112Orientation.signs 3 0x926393626132)) = box12112_14_gram291_run0 := by decide +kernel

private theorem box12112_14_gram291_run : box12112_14_gram290_left.bind (run row12112Orientation.signs 3 0x926393626132) = box12112_14_gram291_run0 :=
  box12112_14_gram291_run0_eq

private def box12112_14_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram291_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram291_left : Option (Grid 12) := box12112_14_gram291_leftRows.map Grid.ofRows
private theorem box12112_14_gram291_left_eq : splitChild? row12112Orientation.signs box12112_14_gram291_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram291_left := by decide +kernel

private def box12112_14_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram291_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram291_right : Option (Grid 12) := box12112_14_gram291_rightRows.map Grid.ofRows
private theorem box12112_14_gram291_right_eq : splitChild? row12112Orientation.signs box12112_14_gram291_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram291_right := by decide +kernel

private def box12112_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram291_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632))).map Grid.toRows)
private def box12112_14_gram292_run0 : Option (Grid 12) := box12112_14_gram292_run0Rows.map Grid.ofRows
private theorem box12112_14_gram292_run0_eq : (box12112_14_gram291_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632)) = box12112_14_gram292_run0 := by decide +kernel

private theorem box12112_14_gram292_run : box12112_14_gram291_left.bind (run row12112Orientation.signs 7 0x8296928692859563958265828632) = box12112_14_gram292_run0 :=
  box12112_14_gram292_run0_eq

def box12112_14_gram292 : Tree 12 := .close 7 0x8296928692859563958265828632
private theorem box12112_14_gram292_checked : box12112_14_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram292_run (by decide +kernel)

private def box12112_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram291_right.bind (run row12112Orientation.signs 15 0x619464828491425154969182928642859563958265825382518286328132))).map Grid.toRows)
private def box12112_14_gram293_run0 : Option (Grid 12) := box12112_14_gram293_run0Rows.map Grid.ofRows
private theorem box12112_14_gram293_run0_eq : (box12112_14_gram291_right.bind (run row12112Orientation.signs 15 0x619464828491425154969182928642859563958265825382518286328132)) = box12112_14_gram293_run0 := by decide +kernel

private theorem box12112_14_gram293_run : box12112_14_gram291_right.bind (run row12112Orientation.signs 15 0x619464828491425154969182928642859563958265825382518286328132) = box12112_14_gram293_run0 :=
  box12112_14_gram293_run0_eq

def box12112_14_gram293 : Tree 12 := .close 15 0x619464828491425154969182928642859563958265825382518286328132
private theorem box12112_14_gram293_checked : box12112_14_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram293_run (by decide +kernel)

def box12112_14_gram291 : Tree 12 := .split 3 0x926393626132 2 8 (-102264373771162) box12112_14_gram292 box12112_14_gram293
private theorem box12112_14_gram291_checked : box12112_14_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram291_run box12112_14_gram291_left_eq box12112_14_gram291_right_eq box12112_14_gram292_checked box12112_14_gram293_checked

private def box12112_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram290_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_14_gram294_run0 : Option (Grid 12) := box12112_14_gram294_run0Rows.map Grid.ofRows
private theorem box12112_14_gram294_run0_eq : (box12112_14_gram290_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632)) = box12112_14_gram294_run0 := by decide +kernel

private theorem box12112_14_gram294_run : box12112_14_gram290_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632) = box12112_14_gram294_run0 :=
  box12112_14_gram294_run0_eq

private def box12112_14_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram294_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram294_left : Option (Grid 12) := box12112_14_gram294_leftRows.map Grid.ofRows
private theorem box12112_14_gram294_left_eq : splitChild? row12112Orientation.signs box12112_14_gram294_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram294_left := by decide +kernel

private def box12112_14_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram294_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram294_right : Option (Grid 12) := box12112_14_gram294_rightRows.map Grid.ofRows
private theorem box12112_14_gram294_right_eq : splitChild? row12112Orientation.signs box12112_14_gram294_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram294_right := by decide +kernel

private def box12112_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram294_left.bind (run row12112Orientation.signs 23 0x107371b27132703272b1b271b1a5a194b563b2639182b372b172713292867283b263658253825182b37286328132))).map Grid.toRows)
private def box12112_14_gram295_run0 : Option (Grid 12) := box12112_14_gram295_run0Rows.map Grid.ofRows
private theorem box12112_14_gram295_run0_eq : (box12112_14_gram294_left.bind (run row12112Orientation.signs 23 0x107371b27132703272b1b271b1a5a194b563b2639182b372b172713292867283b263658253825182b37286328132)) = box12112_14_gram295_run0 := by decide +kernel

private theorem box12112_14_gram295_run : box12112_14_gram294_left.bind (run row12112Orientation.signs 23 0x107371b27132703272b1b271b1a5a194b563b2639182b372b172713292867283b263658253825182b37286328132) = box12112_14_gram295_run0 :=
  box12112_14_gram295_run0_eq

def box12112_14_gram295 : Tree 12 := .close 23 0x107371b27132703272b1b271b1a5a194b563b2639182b372b172713292867283b263658253825182b37286328132
private theorem box12112_14_gram295_checked : box12112_14_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram295_run (by decide +kernel)

private def box12112_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram294_right.bind (run row12112Orientation.signs 20 0x72b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281))).map Grid.toRows)
private def box12112_14_gram296_run0 : Option (Grid 12) := box12112_14_gram296_run0Rows.map Grid.ofRows
private theorem box12112_14_gram296_run0_eq : (box12112_14_gram294_right.bind (run row12112Orientation.signs 20 0x72b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281)) = box12112_14_gram296_run0 := by decide +kernel

private theorem box12112_14_gram296_run : box12112_14_gram294_right.bind (run row12112Orientation.signs 20 0x72b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281) = box12112_14_gram296_run0 :=
  box12112_14_gram296_run0_eq

def box12112_14_gram296 : Tree 12 := .close 20 0x72b1b271b1a5a194b563b2639182b372713292867283b263658253825182b372b172863281327281
private theorem box12112_14_gram296_checked : box12112_14_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram294_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram296_run (by decide +kernel)

def box12112_14_gram294 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576838632 2 8 (-102264373771162) box12112_14_gram295 box12112_14_gram296
private theorem box12112_14_gram294_checked : box12112_14_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram290_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram294_run box12112_14_gram294_left_eq box12112_14_gram294_right_eq box12112_14_gram295_checked box12112_14_gram296_checked

def box12112_14_gram290 : Tree 12 := .split 9 0x865265328132927172835382815251322130 3 6 (-44723162674560) box12112_14_gram291 box12112_14_gram294
private theorem box12112_14_gram290_checked : box12112_14_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram290_run box12112_14_gram290_left_eq box12112_14_gram290_right_eq box12112_14_gram291_checked box12112_14_gram294_checked

private def box12112_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram289_right.bind (run row12112Orientation.signs 5 0x92717132728372632130))).map Grid.toRows)
private def box12112_14_gram297_run0 : Option (Grid 12) := box12112_14_gram297_run0Rows.map Grid.ofRows
private theorem box12112_14_gram297_run0_eq : (box12112_14_gram289_right.bind (run row12112Orientation.signs 5 0x92717132728372632130)) = box12112_14_gram297_run0 := by decide +kernel

private theorem box12112_14_gram297_run : box12112_14_gram289_right.bind (run row12112Orientation.signs 5 0x92717132728372632130) = box12112_14_gram297_run0 :=
  box12112_14_gram297_run0_eq

private def box12112_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram297_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram297_left : Option (Grid 12) := box12112_14_gram297_leftRows.map Grid.ofRows
private theorem box12112_14_gram297_left_eq : splitChild? row12112Orientation.signs box12112_14_gram297_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram297_left := by decide +kernel

private def box12112_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram297_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram297_right : Option (Grid 12) := box12112_14_gram297_rightRows.map Grid.ofRows
private theorem box12112_14_gram297_right_eq : splitChild? row12112Orientation.signs box12112_14_gram297_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram297_right := by decide +kernel

private def box12112_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram297_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532))).map Grid.toRows)
private def box12112_14_gram298_run0 : Option (Grid 12) := box12112_14_gram298_run0Rows.map Grid.ofRows
private theorem box12112_14_gram298_run0_eq : (box12112_14_gram297_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532)) = box12112_14_gram298_run0 := by decide +kernel

private theorem box12112_14_gram298_run : box12112_14_gram297_left.bind (run row12112Orientation.signs 9 0x829692869285867395639562936286326532) = box12112_14_gram298_run0 :=
  box12112_14_gram298_run0_eq

def box12112_14_gram298 : Tree 12 := .close 9 0x829692869285867395639562936286326532
private theorem box12112_14_gram298_checked : box12112_14_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram298_run (by decide +kernel)

private def box12112_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram297_right.bind (run row12112Orientation.signs 3 0x867376326132))).map Grid.toRows)
private def box12112_14_gram299_run0 : Option (Grid 12) := box12112_14_gram299_run0Rows.map Grid.ofRows
private theorem box12112_14_gram299_run0_eq : (box12112_14_gram297_right.bind (run row12112Orientation.signs 3 0x867376326132)) = box12112_14_gram299_run0 := by decide +kernel

private theorem box12112_14_gram299_run : box12112_14_gram297_right.bind (run row12112Orientation.signs 3 0x867376326132) = box12112_14_gram299_run0 :=
  box12112_14_gram299_run0_eq

private def box12112_14_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram299_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram299_left : Option (Grid 12) := box12112_14_gram299_leftRows.map Grid.ofRows
private theorem box12112_14_gram299_left_eq : splitChild? row12112Orientation.signs box12112_14_gram299_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram299_left := by decide +kernel

private def box12112_14_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram299_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram299_right : Option (Grid 12) := box12112_14_gram299_rightRows.map Grid.ofRows
private theorem box12112_14_gram299_right_eq : splitChild? row12112Orientation.signs box12112_14_gram299_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram299_right := by decide +kernel

private def box12112_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram299_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_14_gram300_run0 : Option (Grid 12) := box12112_14_gram300_run0Rows.map Grid.ofRows
private theorem box12112_14_gram300_run0_eq : (box12112_14_gram299_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_14_gram300_run0 := by decide +kernel

private theorem box12112_14_gram300_run : box12112_14_gram299_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_14_gram300_run0 :=
  box12112_14_gram300_run0_eq

def box12112_14_gram300 : Tree 12 := .close 3 0x829692868632
private theorem box12112_14_gram300_checked : box12112_14_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram300_run (by decide +kernel)

private def box12112_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram299_right.bind (run row12112Orientation.signs 15 0x321021988296819692869186816386929271619892867183918286328132))).map Grid.toRows)
private def box12112_14_gram301_run0 : Option (Grid 12) := box12112_14_gram301_run0Rows.map Grid.ofRows
private theorem box12112_14_gram301_run0_eq : (box12112_14_gram299_right.bind (run row12112Orientation.signs 15 0x321021988296819692869186816386929271619892867183918286328132)) = box12112_14_gram301_run0 := by decide +kernel

private theorem box12112_14_gram301_run : box12112_14_gram299_right.bind (run row12112Orientation.signs 15 0x321021988296819692869186816386929271619892867183918286328132) = box12112_14_gram301_run0 :=
  box12112_14_gram301_run0_eq

def box12112_14_gram301 : Tree 12 := .close 15 0x321021988296819692869186816386929271619892867183918286328132
private theorem box12112_14_gram301_checked : box12112_14_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram301_run (by decide +kernel)

def box12112_14_gram299 : Tree 12 := .split 3 0x867376326132 2 8 (-102264373771162) box12112_14_gram300 box12112_14_gram301
private theorem box12112_14_gram299_checked : box12112_14_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram299_run box12112_14_gram299_left_eq box12112_14_gram299_right_eq box12112_14_gram300_checked box12112_14_gram301_checked

def box12112_14_gram297 : Tree 12 := .split 5 0x92717132728372632130 3 6 (-44723162674560) box12112_14_gram298 box12112_14_gram299
private theorem box12112_14_gram297_checked : box12112_14_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram297_run box12112_14_gram297_left_eq box12112_14_gram297_right_eq box12112_14_gram298_checked box12112_14_gram299_checked

def box12112_14_gram289 : Tree 12 := .split 1 0x5120 2 3 (70008932717713) box12112_14_gram290 box12112_14_gram297
private theorem box12112_14_gram289_checked : box12112_14_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram289_run box12112_14_gram289_left_eq box12112_14_gram289_right_eq box12112_14_gram290_checked box12112_14_gram297_checked

private theorem box12112_14_gram302_run : box12112_14_gram288_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram288_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram288_right

private def box12112_14_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram288_right 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram302_left : Option (Grid 12) := box12112_14_gram302_leftRows.map Grid.ofRows
private theorem box12112_14_gram302_left_eq : splitChild? row12112Orientation.signs box12112_14_gram288_right 0 0 2 3 (70008932717713) false = box12112_14_gram302_left := by decide +kernel

private def box12112_14_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram288_right 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram302_right : Option (Grid 12) := box12112_14_gram302_rightRows.map Grid.ofRows
private theorem box12112_14_gram302_right_eq : splitChild? row12112Orientation.signs box12112_14_gram288_right 0 0 2 3 (70008932717713) true = box12112_14_gram302_right := by decide +kernel

private def box12112_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram302_left.bind (run row12112Orientation.signs 15 0x632161946480403180738632703243817283918286526532813260322130))).map Grid.toRows)
private def box12112_14_gram303_run0 : Option (Grid 12) := box12112_14_gram303_run0Rows.map Grid.ofRows
private theorem box12112_14_gram303_run0_eq : (box12112_14_gram302_left.bind (run row12112Orientation.signs 15 0x632161946480403180738632703243817283918286526532813260322130)) = box12112_14_gram303_run0 := by decide +kernel

private theorem box12112_14_gram303_run : box12112_14_gram302_left.bind (run row12112Orientation.signs 15 0x632161946480403180738632703243817283918286526532813260322130) = box12112_14_gram303_run0 :=
  box12112_14_gram303_run0_eq

def box12112_14_gram303 : Tree 12 := .close 15 0x632161946480403180738632703243817283918286526532813260322130
private theorem box12112_14_gram303_checked : box12112_14_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram303_run (by decide +kernel)

private def box12112_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram302_right.bind (run row12112Orientation.signs 6 0x421072837183865281322130))).map Grid.toRows)
private def box12112_14_gram304_run0 : Option (Grid 12) := box12112_14_gram304_run0Rows.map Grid.ofRows
private theorem box12112_14_gram304_run0_eq : (box12112_14_gram302_right.bind (run row12112Orientation.signs 6 0x421072837183865281322130)) = box12112_14_gram304_run0 := by decide +kernel

private theorem box12112_14_gram304_run : box12112_14_gram302_right.bind (run row12112Orientation.signs 6 0x421072837183865281322130) = box12112_14_gram304_run0 :=
  box12112_14_gram304_run0_eq

private def box12112_14_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram304_run0 0 0 3 6 (-44723162674560) false).map Grid.toRows)
private def box12112_14_gram304_left : Option (Grid 12) := box12112_14_gram304_leftRows.map Grid.ofRows
private theorem box12112_14_gram304_left_eq : splitChild? row12112Orientation.signs box12112_14_gram304_run0 0 0 3 6 (-44723162674560) false = box12112_14_gram304_left := by decide +kernel

private def box12112_14_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram304_run0 0 0 3 6 (-44723162674560) true).map Grid.toRows)
private def box12112_14_gram304_right : Option (Grid 12) := box12112_14_gram304_rightRows.map Grid.ofRows
private theorem box12112_14_gram304_right_eq : splitChild? row12112Orientation.signs box12112_14_gram304_run0 0 0 3 6 (-44723162674560) true = box12112_14_gram304_right := by decide +kernel

private def box12112_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram304_left.bind (run row12112Orientation.signs 8 0x93629263936292719182928686326532))).map Grid.toRows)
private def box12112_14_gram305_run0 : Option (Grid 12) := box12112_14_gram305_run0Rows.map Grid.ofRows
private theorem box12112_14_gram305_run0_eq : (box12112_14_gram304_left.bind (run row12112Orientation.signs 8 0x93629263936292719182928686326532)) = box12112_14_gram305_run0 := by decide +kernel

private theorem box12112_14_gram305_run : box12112_14_gram304_left.bind (run row12112Orientation.signs 8 0x93629263936292719182928686326532) = box12112_14_gram305_run0 :=
  box12112_14_gram305_run0_eq

private def box12112_14_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram305_run0 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram305_left : Option (Grid 12) := box12112_14_gram305_leftRows.map Grid.ofRows
private theorem box12112_14_gram305_left_eq : splitChild? row12112Orientation.signs box12112_14_gram305_run0 0 0 2 8 (-79087867400196) false = box12112_14_gram305_left := by decide +kernel

private def box12112_14_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram305_run0 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram305_right : Option (Grid 12) := box12112_14_gram305_rightRows.map Grid.ofRows
private theorem box12112_14_gram305_right_eq : splitChild? row12112Orientation.signs box12112_14_gram305_run0 0 0 2 8 (-79087867400196) true = box12112_14_gram305_right := by decide +kernel

private def box12112_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram305_left.bind (run row12112Orientation.signs 15 0x928692859563869293628652659895869286928595639582658253828632))).map Grid.toRows)
private def box12112_14_gram306_run0 : Option (Grid 12) := box12112_14_gram306_run0Rows.map Grid.ofRows
private theorem box12112_14_gram306_run0_eq : (box12112_14_gram305_left.bind (run row12112Orientation.signs 15 0x928692859563869293628652659895869286928595639582658253828632)) = box12112_14_gram306_run0 := by decide +kernel

private theorem box12112_14_gram306_run : box12112_14_gram305_left.bind (run row12112Orientation.signs 15 0x928692859563869293628652659895869286928595639582658253828632) = box12112_14_gram306_run0 :=
  box12112_14_gram306_run0_eq

def box12112_14_gram306 : Tree 12 := .close 15 0x928692859563869293628652659895869286928595639582658253828632
private theorem box12112_14_gram306_checked : box12112_14_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram306_run (by decide +kernel)

private def box12112_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram305_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_14_gram307_run0 : Option (Grid 12) := box12112_14_gram307_run0Rows.map Grid.ofRows
private theorem box12112_14_gram307_run0_eq : (box12112_14_gram305_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_14_gram307_run0 := by decide +kernel

private theorem box12112_14_gram307_run : box12112_14_gram305_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_14_gram307_run0 :=
  box12112_14_gram307_run0_eq

def box12112_14_gram307 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_14_gram307_checked : box12112_14_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram307_run (by decide +kernel)

def box12112_14_gram305 : Tree 12 := .split 8 0x93629263936292719182928686326532 2 8 (-79087867400196) box12112_14_gram306 box12112_14_gram307
private theorem box12112_14_gram305_checked : box12112_14_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram304_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram305_run box12112_14_gram305_left_eq box12112_14_gram305_right_eq box12112_14_gram306_checked box12112_14_gram307_checked

private def box12112_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram304_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_14_gram308_run0 : Option (Grid 12) := box12112_14_gram308_run0Rows.map Grid.ofRows
private theorem box12112_14_gram308_run0_eq : (box12112_14_gram304_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_14_gram308_run0 := by decide +kernel

private theorem box12112_14_gram308_run : box12112_14_gram304_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_14_gram308_run0 :=
  box12112_14_gram308_run0_eq

private def box12112_14_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram308_run0 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram308_left : Option (Grid 12) := box12112_14_gram308_leftRows.map Grid.ofRows
private theorem box12112_14_gram308_left_eq : splitChild? row12112Orientation.signs box12112_14_gram308_run0 0 0 2 8 (-79087867400196) false = box12112_14_gram308_left := by decide +kernel

private def box12112_14_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram308_run0 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram308_right : Option (Grid 12) := box12112_14_gram308_rightRows.map Grid.ofRows
private theorem box12112_14_gram308_right_eq : splitChild? row12112Orientation.signs box12112_14_gram308_run0 0 0 2 8 (-79087867400196) true = box12112_14_gram308_right := by decide +kernel

private def box12112_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram308_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132))).map Grid.toRows)
private def box12112_14_gram309_run0 : Option (Grid 12) := box12112_14_gram309_run0Rows.map Grid.ofRows
private theorem box12112_14_gram309_run0_eq : (box12112_14_gram308_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132)) = box12112_14_gram309_run0 := by decide +kernel

private theorem box12112_14_gram309_run : box12112_14_gram308_left.bind (run row12112Orientation.signs 9 0x619464838491439191829362928686328132) = box12112_14_gram309_run0 :=
  box12112_14_gram309_run0_eq

def box12112_14_gram309 : Tree 12 := .close 9 0x619464838491439191829362928686328132
private theorem box12112_14_gram309_checked : box12112_14_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram309_run (by decide +kernel)

private def box12112_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram308_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032))).map Grid.toRows)
private def box12112_14_gram310_run0 : Option (Grid 12) := box12112_14_gram310_run0Rows.map Grid.ofRows
private theorem box12112_14_gram310_run0_eq : (box12112_14_gram308_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032)) = box12112_14_gram310_run0 := by decide +kernel

private theorem box12112_14_gram310_run : box12112_14_gram308_right.bind (run row12112Orientation.signs 9 0x619491848421648042859182863281328032) = box12112_14_gram310_run0 :=
  box12112_14_gram310_run0_eq

def box12112_14_gram310 : Tree 12 := .close 9 0x619491848421648042859182863281328032
private theorem box12112_14_gram310_checked : box12112_14_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram308_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram310_run (by decide +kernel)

def box12112_14_gram308 : Tree 12 := .split 2 0x61326032 2 8 (-79087867400196) box12112_14_gram309 box12112_14_gram310
private theorem box12112_14_gram308_checked : box12112_14_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram304_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram308_run box12112_14_gram308_left_eq box12112_14_gram308_right_eq box12112_14_gram309_checked box12112_14_gram310_checked

def box12112_14_gram304 : Tree 12 := .split 6 0x421072837183865281322130 3 6 (-44723162674560) box12112_14_gram305 box12112_14_gram308
private theorem box12112_14_gram304_checked : box12112_14_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram302_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram304_run box12112_14_gram304_left_eq box12112_14_gram304_right_eq box12112_14_gram305_checked box12112_14_gram308_checked

def box12112_14_gram302 : Tree 12 := .split 0 0x0 2 3 (70008932717713) box12112_14_gram303 box12112_14_gram304
private theorem box12112_14_gram302_checked : box12112_14_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram302_run box12112_14_gram302_left_eq box12112_14_gram302_right_eq box12112_14_gram303_checked box12112_14_gram304_checked

def box12112_14_gram288 : Tree 12 := .split 5 0x61307263506365326032 2 8 (-90676120585679) box12112_14_gram289 box12112_14_gram302
private theorem box12112_14_gram288_checked : box12112_14_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram288_run box12112_14_gram288_left_eq box12112_14_gram288_right_eq box12112_14_gram289_checked box12112_14_gram302_checked

def box12112_14_gram278 : Tree 12 := .split 0 0x0 3 6 (-56688963394325) box12112_14_gram279 box12112_14_gram288
private theorem box12112_14_gram278_checked : box12112_14_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram278_run box12112_14_gram278_left_eq box12112_14_gram278_right_eq box12112_14_gram279_checked box12112_14_gram288_checked

def box12112_14_gram258 : Tree 12 := .split 0 0x0 2 3 (53721488969402) box12112_14_gram259 box12112_14_gram278
private theorem box12112_14_gram258_checked : box12112_14_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram257_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram258_run box12112_14_gram258_left_eq box12112_14_gram258_right_eq box12112_14_gram259_checked box12112_14_gram278_checked

private def box12112_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram257_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_14_gram311_run0 : Option (Grid 12) := box12112_14_gram311_run0Rows.map Grid.ofRows
private theorem box12112_14_gram311_run0_eq : (box12112_14_gram257_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_14_gram311_run0 := by decide +kernel

private theorem box12112_14_gram311_run : box12112_14_gram257_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_14_gram311_run0 :=
  box12112_14_gram311_run0_eq

private def box12112_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram311_run0 0 0 2 3 (53721488969402) false).map Grid.toRows)
private def box12112_14_gram311_left : Option (Grid 12) := box12112_14_gram311_leftRows.map Grid.ofRows
private theorem box12112_14_gram311_left_eq : splitChild? row12112Orientation.signs box12112_14_gram311_run0 0 0 2 3 (53721488969402) false = box12112_14_gram311_left := by decide +kernel

private def box12112_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram311_run0 0 0 2 3 (53721488969402) true).map Grid.toRows)
private def box12112_14_gram311_right : Option (Grid 12) := box12112_14_gram311_rightRows.map Grid.ofRows
private theorem box12112_14_gram311_right_eq : splitChild? row12112Orientation.signs box12112_14_gram311_run0 0 0 2 3 (53721488969402) true = box12112_14_gram311_right := by decide +kernel

private def box12112_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram311_left.bind (run row12112Orientation.signs 23 0x63b776836382863263b7768382636382863263b776836382863263b77683863263b7768382636382863286526532))).map Grid.toRows)
private def box12112_14_gram312_run0 : Option (Grid 12) := box12112_14_gram312_run0Rows.map Grid.ofRows
private theorem box12112_14_gram312_run0_eq : (box12112_14_gram311_left.bind (run row12112Orientation.signs 23 0x63b776836382863263b7768382636382863263b776836382863263b77683863263b7768382636382863286526532)) = box12112_14_gram312_run0 := by decide +kernel

private theorem box12112_14_gram312_run : box12112_14_gram311_left.bind (run row12112Orientation.signs 23 0x63b776836382863263b7768382636382863263b776836382863263b77683863263b7768382636382863286526532) = box12112_14_gram312_run0 :=
  box12112_14_gram312_run0_eq

def box12112_14_gram312 : Tree 12 := .close 23 0x63b776836382863263b7768382636382863263b776836382863263b77683863263b7768382636382863286526532
private theorem box12112_14_gram312_checked : box12112_14_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram311_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram312_run (by decide +kernel)

private def box12112_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram311_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_14_gram313_run0 : Option (Grid 12) := box12112_14_gram313_run0Rows.map Grid.ofRows
private theorem box12112_14_gram313_run0_eq : (box12112_14_gram311_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_14_gram313_run0 := by decide +kernel

private theorem box12112_14_gram313_run : box12112_14_gram311_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_14_gram313_run0 :=
  box12112_14_gram313_run0_eq

def box12112_14_gram313 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_14_gram313_checked : box12112_14_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram313_run (by decide +kernel)

def box12112_14_gram311 : Tree 12 := .split 1 0x4285 2 3 (53721488969402) box12112_14_gram312 box12112_14_gram313
private theorem box12112_14_gram311_checked : box12112_14_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram257_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram311_run box12112_14_gram311_left_eq box12112_14_gram311_right_eq box12112_14_gram312_checked box12112_14_gram313_checked

def box12112_14_gram257 : Tree 12 := .split 2 0xb2637263 2 8 (-67499614214713) box12112_14_gram258 box12112_14_gram311
theorem box12112_14_gram257_checked : box12112_14_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram257_run box12112_14_gram257_left_eq box12112_14_gram257_right_eq box12112_14_gram258_checked box12112_14_gram311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
