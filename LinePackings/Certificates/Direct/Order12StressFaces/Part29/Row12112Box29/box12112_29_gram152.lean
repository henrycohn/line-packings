module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram120_right.bind (run row12112Orientation.signs 14 0x92719183936271329271728575327521728372638632813251322130))).map Grid.toRows)
private def box12112_29_gram152_run0 : Option (Grid 12) := box12112_29_gram152_run0Rows.map Grid.ofRows
private theorem box12112_29_gram152_run0_eq : (box12112_29_gram120_right.bind (run row12112Orientation.signs 14 0x92719183936271329271728575327521728372638632813251322130)) = box12112_29_gram152_run0 := by decide +kernel

private theorem box12112_29_gram152_run : box12112_29_gram120_right.bind (run row12112Orientation.signs 14 0x92719183936271329271728575327521728372638632813251322130) = box12112_29_gram152_run0 :=
  box12112_29_gram152_run0_eq

private def box12112_29_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram152_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram152_left : Option (Grid 12) := box12112_29_gram152_leftRows.map Grid.ofRows
private theorem box12112_29_gram152_left_eq : splitChild? row12112Orientation.signs box12112_29_gram152_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram152_left := by decide +kernel

private def box12112_29_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram152_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram152_right : Option (Grid 12) := box12112_29_gram152_rightRows.map Grid.ofRows
private theorem box12112_29_gram152_right_eq : splitChild? row12112Orientation.signs box12112_29_gram152_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram152_right := by decide +kernel

private def box12112_29_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram152_left.bind (run row12112Orientation.signs 8 0x82969263936286328296928686738632))).map Grid.toRows)
private def box12112_29_gram153_run0 : Option (Grid 12) := box12112_29_gram153_run0Rows.map Grid.ofRows
private theorem box12112_29_gram153_run0_eq : (box12112_29_gram152_left.bind (run row12112Orientation.signs 8 0x82969263936286328296928686738632)) = box12112_29_gram153_run0 := by decide +kernel

private theorem box12112_29_gram153_run : box12112_29_gram152_left.bind (run row12112Orientation.signs 8 0x82969263936286328296928686738632) = box12112_29_gram153_run0 :=
  box12112_29_gram153_run0_eq

def box12112_29_gram153 : Tree 12 := .close 8 0x82969263936286328296928686738632
private theorem box12112_29_gram153_checked : box12112_29_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram152_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram153_run (by decide +kernel)

private def box12112_29_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram152_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_29_gram154_run0 : Option (Grid 12) := box12112_29_gram154_run0Rows.map Grid.ofRows
private theorem box12112_29_gram154_run0_eq : (box12112_29_gram152_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_29_gram154_run0 := by decide +kernel

private theorem box12112_29_gram154_run : box12112_29_gram152_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_29_gram154_run0 :=
  box12112_29_gram154_run0_eq

private def box12112_29_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram154_run0 0 0 2 8 (-149797387135465) false).map Grid.toRows)
private def box12112_29_gram154_left : Option (Grid 12) := box12112_29_gram154_leftRows.map Grid.ofRows
private theorem box12112_29_gram154_left_eq : splitChild? row12112Orientation.signs box12112_29_gram154_run0 0 0 2 8 (-149797387135465) false = box12112_29_gram154_left := by decide +kernel

private def box12112_29_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram154_run0 0 0 2 8 (-149797387135465) true).map Grid.toRows)
private def box12112_29_gram154_right : Option (Grid 12) := box12112_29_gram154_rightRows.map Grid.ofRows
private theorem box12112_29_gram154_right_eq : splitChild? row12112Orientation.signs box12112_29_gram154_run0 0 0 2 8 (-149797387135465) true = box12112_29_gram154_right := by decide +kernel

private def box12112_29_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram154_left.bind (run row12112Orientation.signs 5 0x71967683918386328132))).map Grid.toRows)
private def box12112_29_gram155_run0 : Option (Grid 12) := box12112_29_gram155_run0Rows.map Grid.ofRows
private theorem box12112_29_gram155_run0_eq : (box12112_29_gram154_left.bind (run row12112Orientation.signs 5 0x71967683918386328132)) = box12112_29_gram155_run0 := by decide +kernel

private theorem box12112_29_gram155_run : box12112_29_gram154_left.bind (run row12112Orientation.signs 5 0x71967683918386328132) = box12112_29_gram155_run0 :=
  box12112_29_gram155_run0_eq

def box12112_29_gram155 : Tree 12 := .close 5 0x71967683918386328132
private theorem box12112_29_gram155_checked : box12112_29_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram155_run (by decide +kernel)

private def box12112_29_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram154_right.bind (run row12112Orientation.signs 21 0x619464816197819676837183869291728491927161988196928681638692917271329271928672858132))).map Grid.toRows)
private def box12112_29_gram156_run0 : Option (Grid 12) := box12112_29_gram156_run0Rows.map Grid.ofRows
private theorem box12112_29_gram156_run0_eq : (box12112_29_gram154_right.bind (run row12112Orientation.signs 21 0x619464816197819676837183869291728491927161988196928681638692917271329271928672858132)) = box12112_29_gram156_run0 := by decide +kernel

private theorem box12112_29_gram156_run : box12112_29_gram154_right.bind (run row12112Orientation.signs 21 0x619464816197819676837183869291728491927161988196928681638692917271329271928672858132) = box12112_29_gram156_run0 :=
  box12112_29_gram156_run0_eq

def box12112_29_gram156 : Tree 12 := .close 21 0x619464816197819676837183869291728491927161988196928681638692917271329271928672858132
private theorem box12112_29_gram156_checked : box12112_29_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram156_run (by decide +kernel)

def box12112_29_gram154 : Tree 12 := .split 2 0x86736132 2 8 (-149797387135465) box12112_29_gram155 box12112_29_gram156
private theorem box12112_29_gram154_checked : box12112_29_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram154_run box12112_29_gram154_left_eq box12112_29_gram154_right_eq box12112_29_gram155_checked box12112_29_gram156_checked

def box12112_29_gram152 : Tree 12 := .split 14 0x92719183936271329271728575327521728372638632813251322130 3 6 (-37352136240708) box12112_29_gram153 box12112_29_gram154
theorem box12112_29_gram152_checked : box12112_29_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram152_run box12112_29_gram152_left_eq box12112_29_gram152_right_eq box12112_29_gram153_checked box12112_29_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
