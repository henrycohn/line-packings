module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram151_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_9_gram185_run0 : Option (Grid 12) := box12112_9_gram185_run0Rows.map Grid.ofRows
private theorem box12112_9_gram185_run0_eq : (box12112_9_gram151_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_9_gram185_run0 := by decide +kernel

private theorem box12112_9_gram185_run : box12112_9_gram151_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_9_gram185_run0 :=
  box12112_9_gram185_run0_eq

private def box12112_9_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram185_run0 0 0 3 6 (-11003575320874) false).map Grid.toRows)
private def box12112_9_gram185_left : Option (Grid 12) := box12112_9_gram185_leftRows.map Grid.ofRows
private theorem box12112_9_gram185_left_eq : splitChild? row12112Orientation.signs box12112_9_gram185_run0 0 0 3 6 (-11003575320874) false = box12112_9_gram185_left := by decide +kernel

private def box12112_9_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram185_run0 0 0 3 6 (-11003575320874) true).map Grid.toRows)
private def box12112_9_gram185_right : Option (Grid 12) := box12112_9_gram185_rightRows.map Grid.ofRows
private theorem box12112_9_gram185_right_eq : splitChild? row12112Orientation.signs box12112_9_gram185_run0 0 0 3 6 (-11003575320874) true = box12112_9_gram185_right := by decide +kernel

private def box12112_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram185_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_9_gram186_run0 : Option (Grid 12) := box12112_9_gram186_run0Rows.map Grid.ofRows
private theorem box12112_9_gram186_run0_eq : (box12112_9_gram185_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_9_gram186_run0 := by decide +kernel

private theorem box12112_9_gram186_run : box12112_9_gram185_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_9_gram186_run0 :=
  box12112_9_gram186_run0_eq

private def box12112_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram186_run0 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram186_left : Option (Grid 12) := box12112_9_gram186_leftRows.map Grid.ofRows
private theorem box12112_9_gram186_left_eq : splitChild? row12112Orientation.signs box12112_9_gram186_run0 0 0 2 8 (-135438415910918) false = box12112_9_gram186_left := by decide +kernel

private def box12112_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram186_run0 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram186_right : Option (Grid 12) := box12112_9_gram186_rightRows.map Grid.ofRows
private theorem box12112_9_gram186_right_eq : splitChild? row12112Orientation.signs box12112_9_gram186_run0 0 0 2 8 (-135438415910918) true = box12112_9_gram186_right := by decide +kernel

private def box12112_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram186_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_9_gram187_run0 : Option (Grid 12) := box12112_9_gram187_run0Rows.map Grid.ofRows
private theorem box12112_9_gram187_run0_eq : (box12112_9_gram186_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_9_gram187_run0 := by decide +kernel

private theorem box12112_9_gram187_run : box12112_9_gram186_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_9_gram187_run0 :=
  box12112_9_gram187_run0_eq

private def box12112_9_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram187_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram187_left : Option (Grid 12) := box12112_9_gram187_leftRows.map Grid.ofRows
private theorem box12112_9_gram187_left_eq : splitChild? row12112Orientation.signs box12112_9_gram187_run0 0 0 2 3 (62799646782819) false = box12112_9_gram187_left := by decide +kernel

private def box12112_9_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram187_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram187_right : Option (Grid 12) := box12112_9_gram187_rightRows.map Grid.ofRows
private theorem box12112_9_gram187_right_eq : splitChild? row12112Orientation.signs box12112_9_gram187_run0 0 0 2 3 (62799646782819) true = box12112_9_gram187_right := by decide +kernel

private def box12112_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram187_left.bind (run row12112Orientation.signs 25 0x8296928686328690829686929271907190317285728391837183936281528052863275328132513270326032503292712130))).map Grid.toRows)
private def box12112_9_gram188_run0 : Option (Grid 12) := box12112_9_gram188_run0Rows.map Grid.ofRows
private theorem box12112_9_gram188_run0_eq : (box12112_9_gram187_left.bind (run row12112Orientation.signs 25 0x8296928686328690829686929271907190317285728391837183936281528052863275328132513270326032503292712130)) = box12112_9_gram188_run0 := by decide +kernel

private theorem box12112_9_gram188_run : box12112_9_gram187_left.bind (run row12112Orientation.signs 25 0x8296928686328690829686929271907190317285728391837183936281528052863275328132513270326032503292712130) = box12112_9_gram188_run0 :=
  box12112_9_gram188_run0_eq

def box12112_9_gram188 : Tree 12 := .close 25 0x8296928686328690829686929271907190317285728391837183936281528052863275328132513270326032503292712130
private theorem box12112_9_gram188_checked : box12112_9_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram188_run (by decide +kernel)

private def box12112_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram187_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_9_gram189_run0 : Option (Grid 12) := box12112_9_gram189_run0Rows.map Grid.ofRows
private theorem box12112_9_gram189_run0_eq : (box12112_9_gram187_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_9_gram189_run0 := by decide +kernel

private theorem box12112_9_gram189_run : box12112_9_gram187_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_9_gram189_run0 :=
  box12112_9_gram189_run0_eq

def box12112_9_gram189 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_9_gram189_checked : box12112_9_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram189_run (by decide +kernel)

def box12112_9_gram187 : Tree 12 := .split 5 0x72857521728391838132 2 3 (62799646782819) box12112_9_gram188 box12112_9_gram189
private theorem box12112_9_gram187_checked : box12112_9_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram186_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram187_run box12112_9_gram187_left_eq box12112_9_gram187_right_eq box12112_9_gram188_checked box12112_9_gram189_checked

private theorem box12112_9_gram190_run : box12112_9_gram186_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram186_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram186_right

private def box12112_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram186_right 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram190_left : Option (Grid 12) := box12112_9_gram190_leftRows.map Grid.ofRows
private theorem box12112_9_gram190_left_eq : splitChild? row12112Orientation.signs box12112_9_gram186_right 0 0 2 3 (62799646782819) false = box12112_9_gram190_left := by decide +kernel

private def box12112_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram186_right 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram190_right : Option (Grid 12) := box12112_9_gram190_rightRows.map Grid.ofRows
private theorem box12112_9_gram190_right_eq : splitChild? row12112Orientation.signs box12112_9_gram186_right 0 0 2 3 (62799646782819) true = box12112_9_gram190_right := by decide +kernel

private def box12112_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram190_left.bind (run row12112Orientation.signs 4 0x8652815265322130))).map Grid.toRows)
private def box12112_9_gram191_run0 : Option (Grid 12) := box12112_9_gram191_run0Rows.map Grid.ofRows
private theorem box12112_9_gram191_run0_eq : (box12112_9_gram190_left.bind (run row12112Orientation.signs 4 0x8652815265322130)) = box12112_9_gram191_run0 := by decide +kernel

private theorem box12112_9_gram191_run : box12112_9_gram190_left.bind (run row12112Orientation.signs 4 0x8652815265322130) = box12112_9_gram191_run0 :=
  box12112_9_gram191_run0_eq

private def box12112_9_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram191_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram191_left : Option (Grid 12) := box12112_9_gram191_leftRows.map Grid.ofRows
private theorem box12112_9_gram191_left_eq : splitChild? row12112Orientation.signs box12112_9_gram191_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram191_left := by decide +kernel

private def box12112_9_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram191_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram191_right : Option (Grid 12) := box12112_9_gram191_rightRows.map Grid.ofRows
private theorem box12112_9_gram191_right_eq : splitChild? row12112Orientation.signs box12112_9_gram191_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram191_right := by decide +kernel

private def box12112_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram191_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_9_gram192_run0 : Option (Grid 12) := box12112_9_gram192_run0Rows.map Grid.ofRows
private theorem box12112_9_gram192_run0_eq : (box12112_9_gram191_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_9_gram192_run0 := by decide +kernel

private theorem box12112_9_gram192_run : box12112_9_gram191_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_9_gram192_run0 :=
  box12112_9_gram192_run0_eq

private def box12112_9_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram192_run0 0 0 2 8 (-123738974783875) false).map Grid.toRows)
private def box12112_9_gram192_left : Option (Grid 12) := box12112_9_gram192_leftRows.map Grid.ofRows
private theorem box12112_9_gram192_left_eq : splitChild? row12112Orientation.signs box12112_9_gram192_run0 0 0 2 8 (-123738974783875) false = box12112_9_gram192_left := by decide +kernel

private def box12112_9_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram192_run0 0 0 2 8 (-123738974783875) true).map Grid.toRows)
private def box12112_9_gram192_right : Option (Grid 12) := box12112_9_gram192_rightRows.map Grid.ofRows
private theorem box12112_9_gram192_right_eq : splitChild? row12112Orientation.signs box12112_9_gram192_run0 0 0 2 8 (-123738974783875) true = box12112_9_gram192_right := by decide +kernel

private def box12112_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram192_left.bind (run row12112Orientation.signs 16 0x8491846161988196918386929362813292719286728391837183816386328132))).map Grid.toRows)
private def box12112_9_gram193_run0 : Option (Grid 12) := box12112_9_gram193_run0Rows.map Grid.ofRows
private theorem box12112_9_gram193_run0_eq : (box12112_9_gram192_left.bind (run row12112Orientation.signs 16 0x8491846161988196918386929362813292719286728391837183816386328132)) = box12112_9_gram193_run0 := by decide +kernel

private theorem box12112_9_gram193_run : box12112_9_gram192_left.bind (run row12112Orientation.signs 16 0x8491846161988196918386929362813292719286728391837183816386328132) = box12112_9_gram193_run0 :=
  box12112_9_gram193_run0_eq

def box12112_9_gram193 : Tree 12 := .close 16 0x8491846161988196918386929362813292719286728391837183816386328132
private theorem box12112_9_gram193_checked : box12112_9_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram193_run (by decide +kernel)

private def box12112_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram192_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132))).map Grid.toRows)
private def box12112_9_gram194_run0 : Option (Grid 12) := box12112_9_gram194_run0Rows.map Grid.ofRows
private theorem box12112_9_gram194_run0_eq : (box12112_9_gram192_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132)) = box12112_9_gram194_run0 := by decide +kernel

private theorem box12112_9_gram194_run : box12112_9_gram192_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132) = box12112_9_gram194_run0 :=
  box12112_9_gram194_run0_eq

def box12112_9_gram194 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132
private theorem box12112_9_gram194_checked : box12112_9_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram194_run (by decide +kernel)

def box12112_9_gram192 : Tree 12 := .split 2 0x72636132 2 8 (-123738974783875) box12112_9_gram193 box12112_9_gram194
private theorem box12112_9_gram192_checked : box12112_9_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram192_run box12112_9_gram192_left_eq box12112_9_gram192_right_eq box12112_9_gram193_checked box12112_9_gram194_checked

private def box12112_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram191_right.bind (run row12112Orientation.signs 5 0x72637683865265326132))).map Grid.toRows)
private def box12112_9_gram195_run0 : Option (Grid 12) := box12112_9_gram195_run0Rows.map Grid.ofRows
private theorem box12112_9_gram195_run0_eq : (box12112_9_gram191_right.bind (run row12112Orientation.signs 5 0x72637683865265326132)) = box12112_9_gram195_run0 := by decide +kernel

private theorem box12112_9_gram195_run : box12112_9_gram191_right.bind (run row12112Orientation.signs 5 0x72637683865265326132) = box12112_9_gram195_run0 :=
  box12112_9_gram195_run0_eq

private def box12112_9_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram195_run0 0 0 2 8 (-123738974783875) false).map Grid.toRows)
private def box12112_9_gram195_left : Option (Grid 12) := box12112_9_gram195_leftRows.map Grid.ofRows
private theorem box12112_9_gram195_left_eq : splitChild? row12112Orientation.signs box12112_9_gram195_run0 0 0 2 8 (-123738974783875) false = box12112_9_gram195_left := by decide +kernel

private def box12112_9_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram195_run0 0 0 2 8 (-123738974783875) true).map Grid.toRows)
private def box12112_9_gram195_right : Option (Grid 12) := box12112_9_gram195_rightRows.map Grid.ofRows
private theorem box12112_9_gram195_right_eq : splitChild? row12112Orientation.signs box12112_9_gram195_run0 0 0 2 8 (-123738974783875) true = box12112_9_gram195_right := by decide +kernel

private def box12112_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram195_left.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b372a1949183b2635182b37293628132713251329271b276b16576837283816365828632))).map Grid.toRows)
private def box12112_9_gram196_run0 : Option (Grid 12) := box12112_9_gram196_run0Rows.map Grid.ofRows
private theorem box12112_9_gram196_run0_eq : (box12112_9_gram195_left.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b372a1949183b2635182b37293628132713251329271b276b16576837283816365828632)) = box12112_9_gram196_run0 := by decide +kernel

private theorem box12112_9_gram196_run : box12112_9_gram195_left.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b263b372a1949183b2635182b37293628132713251329271b276b16576837283816365828632) = box12112_9_gram196_run0 :=
  box12112_9_gram196_run0_eq

def box12112_9_gram196 : Tree 12 := .close 22 0x21b7b1a5b563b263b372a1949183b2635182b37293628132713251329271b276b16576837283816365828632
private theorem box12112_9_gram196_checked : box12112_9_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram195_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram196_run (by decide +kernel)

private def box12112_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram195_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132))).map Grid.toRows)
private def box12112_9_gram197_run0 : Option (Grid 12) := box12112_9_gram197_run0Rows.map Grid.ofRows
private theorem box12112_9_gram197_run0_eq : (box12112_9_gram195_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132)) = box12112_9_gram197_run0 := by decide +kernel

private theorem box12112_9_gram197_run : box12112_9_gram195_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132) = box12112_9_gram197_run0 :=
  box12112_9_gram197_run0_eq

def box12112_9_gram197 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b3729286b276b16576837283718365825382518286328132
private theorem box12112_9_gram197_checked : box12112_9_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram197_run (by decide +kernel)

def box12112_9_gram195 : Tree 12 := .split 5 0x72637683865265326132 2 8 (-123738974783875) box12112_9_gram196 box12112_9_gram197
private theorem box12112_9_gram195_checked : box12112_9_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram195_run box12112_9_gram195_left_eq box12112_9_gram195_right_eq box12112_9_gram196_checked box12112_9_gram197_checked

def box12112_9_gram191 : Tree 12 := .split 4 0x8652815265322130 3 6 (-23039055209433) box12112_9_gram192 box12112_9_gram195
private theorem box12112_9_gram191_checked : box12112_9_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram190_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram191_run box12112_9_gram191_left_eq box12112_9_gram191_right_eq box12112_9_gram192_checked box12112_9_gram195_checked

private def box12112_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram190_right.bind (run row12112Orientation.signs 20 0x90719052703272858692958295629271752176837283918393628632653281325132503292712130))).map Grid.toRows)
private def box12112_9_gram198_run0 : Option (Grid 12) := box12112_9_gram198_run0Rows.map Grid.ofRows
private theorem box12112_9_gram198_run0_eq : (box12112_9_gram190_right.bind (run row12112Orientation.signs 20 0x90719052703272858692958295629271752176837283918393628632653281325132503292712130)) = box12112_9_gram198_run0 := by decide +kernel

private theorem box12112_9_gram198_run : box12112_9_gram190_right.bind (run row12112Orientation.signs 20 0x90719052703272858692958295629271752176837283918393628632653281325132503292712130) = box12112_9_gram198_run0 :=
  box12112_9_gram198_run0_eq

private def box12112_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram198_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram198_left : Option (Grid 12) := box12112_9_gram198_leftRows.map Grid.ofRows
private theorem box12112_9_gram198_left_eq : splitChild? row12112Orientation.signs box12112_9_gram198_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram198_left := by decide +kernel

private def box12112_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram198_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram198_right : Option (Grid 12) := box12112_9_gram198_rightRows.map Grid.ofRows
private theorem box12112_9_gram198_right_eq : splitChild? row12112Orientation.signs box12112_9_gram198_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram198_right := by decide +kernel

private def box12112_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram198_left.bind (run row12112Orientation.signs 9 0x986286528690659882969562863265326032))).map Grid.toRows)
private def box12112_9_gram199_run0 : Option (Grid 12) := box12112_9_gram199_run0Rows.map Grid.ofRows
private theorem box12112_9_gram199_run0_eq : (box12112_9_gram198_left.bind (run row12112Orientation.signs 9 0x986286528690659882969562863265326032)) = box12112_9_gram199_run0 := by decide +kernel

private theorem box12112_9_gram199_run : box12112_9_gram198_left.bind (run row12112Orientation.signs 9 0x986286528690659882969562863265326032) = box12112_9_gram199_run0 :=
  box12112_9_gram199_run0_eq

def box12112_9_gram199 : Tree 12 := .close 9 0x986286528690659882969562863265326032
private theorem box12112_9_gram199_checked : box12112_9_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram199_run (by decide +kernel)

private def box12112_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram198_right.bind (run row12112Orientation.signs 21 0x619881969183816393628690619892868163806390718690706390719031768391837063936261326032))).map Grid.toRows)
private def box12112_9_gram200_run0 : Option (Grid 12) := box12112_9_gram200_run0Rows.map Grid.ofRows
private theorem box12112_9_gram200_run0_eq : (box12112_9_gram198_right.bind (run row12112Orientation.signs 21 0x619881969183816393628690619892868163806390718690706390719031768391837063936261326032)) = box12112_9_gram200_run0 := by decide +kernel

private theorem box12112_9_gram200_run : box12112_9_gram198_right.bind (run row12112Orientation.signs 21 0x619881969183816393628690619892868163806390718690706390719031768391837063936261326032) = box12112_9_gram200_run0 :=
  box12112_9_gram200_run0_eq

def box12112_9_gram200 : Tree 12 := .close 21 0x619881969183816393628690619892868163806390718690706390719031768391837063936261326032
private theorem box12112_9_gram200_checked : box12112_9_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram200_run (by decide +kernel)

def box12112_9_gram198 : Tree 12 := .split 20 0x90719052703272858692958295629271752176837283918393628632653281325132503292712130 3 6 (-23039055209433) box12112_9_gram199 box12112_9_gram200
private theorem box12112_9_gram198_checked : box12112_9_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram190_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram198_run box12112_9_gram198_left_eq box12112_9_gram198_right_eq box12112_9_gram199_checked box12112_9_gram200_checked

def box12112_9_gram190 : Tree 12 := .split 0 0x0 2 3 (62799646782819) box12112_9_gram191 box12112_9_gram198
private theorem box12112_9_gram190_checked : box12112_9_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram186_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram190_run box12112_9_gram190_left_eq box12112_9_gram190_right_eq box12112_9_gram191_checked box12112_9_gram198_checked

def box12112_9_gram186 : Tree 12 := .split 2 0x72639362 2 8 (-135438415910918) box12112_9_gram187 box12112_9_gram190
private theorem box12112_9_gram186_checked : box12112_9_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram185_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram186_run box12112_9_gram186_left_eq box12112_9_gram186_right_eq box12112_9_gram187_checked box12112_9_gram190_checked

private theorem box12112_9_gram201_run : box12112_9_gram185_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram185_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram185_right

private def box12112_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram185_right 0 0 2 8 (-135438415910918) false).map Grid.toRows)
private def box12112_9_gram201_left : Option (Grid 12) := box12112_9_gram201_leftRows.map Grid.ofRows
private theorem box12112_9_gram201_left_eq : splitChild? row12112Orientation.signs box12112_9_gram185_right 0 0 2 8 (-135438415910918) false = box12112_9_gram201_left := by decide +kernel

private def box12112_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram185_right 0 0 2 8 (-135438415910918) true).map Grid.toRows)
private def box12112_9_gram201_right : Option (Grid 12) := box12112_9_gram201_rightRows.map Grid.ofRows
private theorem box12112_9_gram201_right_eq : splitChild? row12112Orientation.signs box12112_9_gram185_right 0 0 2 8 (-135438415910918) true = box12112_9_gram201_right := by decide +kernel

private def box12112_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram201_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_9_gram202_run0 : Option (Grid 12) := box12112_9_gram202_run0Rows.map Grid.ofRows
private theorem box12112_9_gram202_run0_eq : (box12112_9_gram201_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_9_gram202_run0 := by decide +kernel

private theorem box12112_9_gram202_run : box12112_9_gram201_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_9_gram202_run0 :=
  box12112_9_gram202_run0_eq

private def box12112_9_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram202_run0 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram202_left : Option (Grid 12) := box12112_9_gram202_leftRows.map Grid.ofRows
private theorem box12112_9_gram202_left_eq : splitChild? row12112Orientation.signs box12112_9_gram202_run0 0 0 2 3 (62799646782819) false = box12112_9_gram202_left := by decide +kernel

private def box12112_9_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram202_run0 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram202_right : Option (Grid 12) := box12112_9_gram202_rightRows.map Grid.ofRows
private theorem box12112_9_gram202_right_eq : splitChild? row12112Orientation.signs box12112_9_gram202_run0 0 0 2 3 (62799646782819) true = box12112_9_gram202_right := by decide +kernel

private def box12112_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram202_left.bind (run row12112Orientation.signs 32 0x869086108196908661946483849143218690421042969286918381638063936290629071403186906480928691839362906271327032849143919071869092867285918393629062713270329071752186909286728571327032907175218690728586927532713270329271907140317285713270324391752172857283918371839362906281528052863275328132613251326032503292712130))).map Grid.toRows)
private def box12112_9_gram203_run0 : Option (Grid 12) := box12112_9_gram203_run0Rows.map Grid.ofRows
private theorem box12112_9_gram203_run0_eq : (box12112_9_gram202_left.bind (run row12112Orientation.signs 32 0x869086108196908661946483849143218690421042969286918381638063936290629071403186906480928691839362906271327032849143919071869092867285918393629062713270329071752186909286728571327032907175218690728586927532713270329271907140317285713270324391752172857283918371839362906281528052863275328132613251326032503292712130)) = box12112_9_gram203_run0 := by decide +kernel

private def box12112_9_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram203_run0.bind (run row12112Orientation.signs 32 0x8690861081969086619464838491432186904210429692869183816380639362906290714031869064809286918393629062713270328491439190718690928672859183936290627132703290717521869092867285713270329071))).map Grid.toRows)
private def box12112_9_gram203_run32 : Option (Grid 12) := box12112_9_gram203_run32Rows.map Grid.ofRows
private theorem box12112_9_gram203_run32_eq : (box12112_9_gram203_run0.bind (run row12112Orientation.signs 32 0x8690861081969086619464838491432186904210429692869183816380639362906290714031869064809286918393629062713270328491439190718690928672859183936290627132703290717521869092867285713270329071)) = box12112_9_gram203_run32 := by decide +kernel

private def box12112_9_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram203_run32.bind (run row12112Orientation.signs 14 0x86908610819690866194648384914321869042104296928691838163))).map Grid.toRows)
private def box12112_9_gram203_run64 : Option (Grid 12) := box12112_9_gram203_run64Rows.map Grid.ofRows
private theorem box12112_9_gram203_run64_eq : (box12112_9_gram203_run32.bind (run row12112Orientation.signs 14 0x86908610819690866194648384914321869042104296928691838163)) = box12112_9_gram203_run64 := by decide +kernel

private theorem box12112_9_gram203_run : box12112_9_gram202_left.bind (run row12112Orientation.signs 78 0x869086108196908661946483849143218690421042969286918381638063936290629071403186906480928691839362906271327032849143919071869092867285918393629062713270329071752186909286728571327032907175218690728586927532713270329271907140317285713270324391752172857283918371839362906281528052863275328132613251326032503292712130) = box12112_9_gram203_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x869086108196908661946483849143218690421042969286918381638063936290629071403186906480928691839362906271327032849143919071869092867285918393629062713270329071752186909286728571327032907175218690728586927532713270329271907140317285713270324391752172857283918371839362906281528052863275328132613251326032503292712130 box12112_9_gram203_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x8690861081969086619464838491432186904210429692869183816380639362906290714031869064809286918393629062713270328491439190718690928672859183936290627132703290717521869092867285713270329071 box12112_9_gram203_run32_eq (box12112_9_gram203_run64_eq))

def box12112_9_gram203 : Tree 12 := .close 78 0x869086108196908661946483849143218690421042969286918381638063936290629071403186906480928691839362906271327032849143919071869092867285918393629062713270329071752186909286728571327032907175218690728586927532713270329271907140317285713270324391752172857283918371839362906281528052863275328132613251326032503292712130
private theorem box12112_9_gram203_checked : box12112_9_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram203_run (by decide +kernel)

private def box12112_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram202_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_9_gram204_run0 : Option (Grid 12) := box12112_9_gram204_run0Rows.map Grid.ofRows
private theorem box12112_9_gram204_run0_eq : (box12112_9_gram202_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_9_gram204_run0 := by decide +kernel

private theorem box12112_9_gram204_run : box12112_9_gram202_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_9_gram204_run0 :=
  box12112_9_gram204_run0_eq

def box12112_9_gram204 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_9_gram204_checked : box12112_9_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram204_run (by decide +kernel)

def box12112_9_gram202 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (62799646782819) box12112_9_gram203 box12112_9_gram204
private theorem box12112_9_gram202_checked : box12112_9_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram202_run box12112_9_gram202_left_eq box12112_9_gram202_right_eq box12112_9_gram203_checked box12112_9_gram204_checked

private theorem box12112_9_gram205_run : box12112_9_gram201_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram201_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram201_right

private def box12112_9_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram201_right 0 0 2 3 (62799646782819) false).map Grid.toRows)
private def box12112_9_gram205_left : Option (Grid 12) := box12112_9_gram205_leftRows.map Grid.ofRows
private theorem box12112_9_gram205_left_eq : splitChild? row12112Orientation.signs box12112_9_gram201_right 0 0 2 3 (62799646782819) false = box12112_9_gram205_left := by decide +kernel

private def box12112_9_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram201_right 0 0 2 3 (62799646782819) true).map Grid.toRows)
private def box12112_9_gram205_right : Option (Grid 12) := box12112_9_gram205_rightRows.map Grid.ofRows
private theorem box12112_9_gram205_right_eq : splitChild? row12112Orientation.signs box12112_9_gram201_right 0 0 2 3 (62799646782819) true = box12112_9_gram205_right := by decide +kernel

private def box12112_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram205_left.bind (run row12112Orientation.signs 8 0x92717285b16286528152653261322130))).map Grid.toRows)
private def box12112_9_gram206_run0 : Option (Grid 12) := box12112_9_gram206_run0Rows.map Grid.ofRows
private theorem box12112_9_gram206_run0_eq : (box12112_9_gram205_left.bind (run row12112Orientation.signs 8 0x92717285b16286528152653261322130)) = box12112_9_gram206_run0 := by decide +kernel

private theorem box12112_9_gram206_run : box12112_9_gram205_left.bind (run row12112Orientation.signs 8 0x92717285b16286528152653261322130) = box12112_9_gram206_run0 :=
  box12112_9_gram206_run0_eq

private def box12112_9_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram206_run0 0 0 3 6 (1031904567684) false).map Grid.toRows)
private def box12112_9_gram206_left : Option (Grid 12) := box12112_9_gram206_leftRows.map Grid.ofRows
private theorem box12112_9_gram206_left_eq : splitChild? row12112Orientation.signs box12112_9_gram206_run0 0 0 3 6 (1031904567684) false = box12112_9_gram206_left := by decide +kernel

private def box12112_9_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram206_run0 0 0 3 6 (1031904567684) true).map Grid.toRows)
private def box12112_9_gram206_right : Option (Grid 12) := box12112_9_gram206_rightRows.map Grid.ofRows
private theorem box12112_9_gram206_right_eq : splitChild? row12112Orientation.signs box12112_9_gram206_run0 0 0 3 6 (1031904567684) true = box12112_9_gram206_right := by decide +kernel

private def box12112_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram206_left.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_9_gram207_run0 : Option (Grid 12) := box12112_9_gram207_run0Rows.map Grid.ofRows
private theorem box12112_9_gram207_run0_eq : (box12112_9_gram206_left.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_9_gram207_run0 := by decide +kernel

private theorem box12112_9_gram207_run : box12112_9_gram206_left.bind (run row12112Orientation.signs 2 0x72637683) = box12112_9_gram207_run0 :=
  box12112_9_gram207_run0_eq

private def box12112_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram207_run0 0 0 2 8 (-123738974783875) false).map Grid.toRows)
private def box12112_9_gram207_left : Option (Grid 12) := box12112_9_gram207_leftRows.map Grid.ofRows
private theorem box12112_9_gram207_left_eq : splitChild? row12112Orientation.signs box12112_9_gram207_run0 0 0 2 8 (-123738974783875) false = box12112_9_gram207_left := by decide +kernel

private def box12112_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram207_run0 0 0 2 8 (-123738974783875) true).map Grid.toRows)
private def box12112_9_gram207_right : Option (Grid 12) := box12112_9_gram207_rightRows.map Grid.ofRows
private theorem box12112_9_gram207_right_eq : splitChild? row12112Orientation.signs box12112_9_gram207_run0 0 0 2 8 (-123738974783875) true = box12112_9_gram207_right := by decide +kernel

private def box12112_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram207_left.bind (run row12112Orientation.signs 22 0xb372b36272b1b271b1a5a1949183b563b2635182b372936265328132713251329286b2767683728381638632))).map Grid.toRows)
private def box12112_9_gram208_run0 : Option (Grid 12) := box12112_9_gram208_run0Rows.map Grid.ofRows
private theorem box12112_9_gram208_run0_eq : (box12112_9_gram207_left.bind (run row12112Orientation.signs 22 0xb372b36272b1b271b1a5a1949183b563b2635182b372936265328132713251329286b2767683728381638632)) = box12112_9_gram208_run0 := by decide +kernel

private theorem box12112_9_gram208_run : box12112_9_gram207_left.bind (run row12112Orientation.signs 22 0xb372b36272b1b271b1a5a1949183b563b2635182b372936265328132713251329286b2767683728381638632) = box12112_9_gram208_run0 :=
  box12112_9_gram208_run0_eq

def box12112_9_gram208 : Tree 12 := .close 22 0xb372b36272b1b271b1a5a1949183b563b2635182b372936265328132713251329286b2767683728381638632
private theorem box12112_9_gram208_checked : box12112_9_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram208_run (by decide +kernel)

private def box12112_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram207_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132))).map Grid.toRows)
private def box12112_9_gram209_run0 : Option (Grid 12) := box12112_9_gram209_run0Rows.map Grid.ofRows
private theorem box12112_9_gram209_run0_eq : (box12112_9_gram207_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132)) = box12112_9_gram209_run0 := by decide +kernel

private theorem box12112_9_gram209_run : box12112_9_gram207_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132) = box12112_9_gram209_run0 :=
  box12112_9_gram209_run0_eq

def box12112_9_gram209 : Tree 12 := .close 15 0x21b7b1a5b563b263b372b276a19476837283718365829182518286328132
private theorem box12112_9_gram209_checked : box12112_9_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram209_run (by decide +kernel)

def box12112_9_gram207 : Tree 12 := .split 2 0x72637683 2 8 (-123738974783875) box12112_9_gram208 box12112_9_gram209
private theorem box12112_9_gram207_checked : box12112_9_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram207_run box12112_9_gram207_left_eq box12112_9_gram207_right_eq box12112_9_gram208_checked box12112_9_gram209_checked

private def box12112_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram206_right.bind (run row12112Orientation.signs 5 0x72637683936286526532))).map Grid.toRows)
private def box12112_9_gram210_run0 : Option (Grid 12) := box12112_9_gram210_run0Rows.map Grid.ofRows
private theorem box12112_9_gram210_run0_eq : (box12112_9_gram206_right.bind (run row12112Orientation.signs 5 0x72637683936286526532)) = box12112_9_gram210_run0 := by decide +kernel

private theorem box12112_9_gram210_run : box12112_9_gram206_right.bind (run row12112Orientation.signs 5 0x72637683936286526532) = box12112_9_gram210_run0 :=
  box12112_9_gram210_run0_eq

private def box12112_9_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram210_run0 0 0 2 8 (-123738974783875) false).map Grid.toRows)
private def box12112_9_gram210_left : Option (Grid 12) := box12112_9_gram210_leftRows.map Grid.ofRows
private theorem box12112_9_gram210_left_eq : splitChild? row12112Orientation.signs box12112_9_gram210_run0 0 0 2 8 (-123738974783875) false = box12112_9_gram210_left := by decide +kernel

private def box12112_9_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram210_run0 0 0 2 8 (-123738974783875) true).map Grid.toRows)
private def box12112_9_gram210_right : Option (Grid 12) := box12112_9_gram210_rightRows.map Grid.ofRows
private theorem box12112_9_gram210_right_eq : splitChild? row12112Orientation.signs box12112_9_gram210_run0 0 0 2 8 (-123738974783875) true = box12112_9_gram210_right := by decide +kernel

private def box12112_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram210_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b37271325132b276a19476837283918386328132))).map Grid.toRows)
private def box12112_9_gram211_run0 : Option (Grid 12) := box12112_9_gram211_run0Rows.map Grid.ofRows
private theorem box12112_9_gram211_run0_eq : (box12112_9_gram210_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b37271325132b276a19476837283918386328132)) = box12112_9_gram211_run0 := by decide +kernel

private theorem box12112_9_gram211_run : box12112_9_gram210_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b37271325132b276a19476837283918386328132) = box12112_9_gram211_run0 :=
  box12112_9_gram211_run0_eq

def box12112_9_gram211 : Tree 12 := .close 14 0x21b7b1a5b563b263b37271325132b276a19476837283918386328132
private theorem box12112_9_gram211_checked : box12112_9_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram210_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram211_run (by decide +kernel)

private def box12112_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram210_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132))).map Grid.toRows)
private def box12112_9_gram212_run0 : Option (Grid 12) := box12112_9_gram212_run0Rows.map Grid.ofRows
private theorem box12112_9_gram212_run0_eq : (box12112_9_gram210_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132)) = box12112_9_gram212_run0 := by decide +kernel

private theorem box12112_9_gram212_run : box12112_9_gram210_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132) = box12112_9_gram212_run0 :=
  box12112_9_gram212_run0_eq

def box12112_9_gram212 : Tree 12 := .close 15 0xb1a5b563b372b1726532713251325386b276a19476837283918286328132
private theorem box12112_9_gram212_checked : box12112_9_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram212_run (by decide +kernel)

def box12112_9_gram210 : Tree 12 := .split 5 0x72637683936286526532 2 8 (-123738974783875) box12112_9_gram211 box12112_9_gram212
private theorem box12112_9_gram210_checked : box12112_9_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram210_run box12112_9_gram210_left_eq box12112_9_gram210_right_eq box12112_9_gram211_checked box12112_9_gram212_checked

def box12112_9_gram206 : Tree 12 := .split 8 0x92717285b16286528152653261322130 3 6 (1031904567684) box12112_9_gram207 box12112_9_gram210
private theorem box12112_9_gram206_checked : box12112_9_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram206_run box12112_9_gram206_left_eq box12112_9_gram206_right_eq box12112_9_gram207_checked box12112_9_gram210_checked

private def box12112_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram205_right.bind (run row12112Orientation.signs 18 0x907170327285752172839183726393629062865286326532813251326032927172302130))).map Grid.toRows)
private def box12112_9_gram213_run0 : Option (Grid 12) := box12112_9_gram213_run0Rows.map Grid.ofRows
private theorem box12112_9_gram213_run0_eq : (box12112_9_gram205_right.bind (run row12112Orientation.signs 18 0x907170327285752172839183726393629062865286326532813251326032927172302130)) = box12112_9_gram213_run0 := by decide +kernel

private theorem box12112_9_gram213_run : box12112_9_gram205_right.bind (run row12112Orientation.signs 18 0x907170327285752172839183726393629062865286326532813251326032927172302130) = box12112_9_gram213_run0 :=
  box12112_9_gram213_run0_eq

private def box12112_9_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram213_run0 0 0 3 6 (1031904567684) false).map Grid.toRows)
private def box12112_9_gram213_left : Option (Grid 12) := box12112_9_gram213_leftRows.map Grid.ofRows
private theorem box12112_9_gram213_left_eq : splitChild? row12112Orientation.signs box12112_9_gram213_run0 0 0 3 6 (1031904567684) false = box12112_9_gram213_left := by decide +kernel

private def box12112_9_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram213_run0 0 0 3 6 (1031904567684) true).map Grid.toRows)
private def box12112_9_gram213_right : Option (Grid 12) := box12112_9_gram213_rightRows.map Grid.ofRows
private theorem box12112_9_gram213_right_eq : splitChild? row12112Orientation.signs box12112_9_gram213_run0 0 0 3 6 (1031904567684) true = box12112_9_gram213_right := by decide +kernel

private def box12112_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram213_left.bind (run row12112Orientation.signs 32 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b26372638163806365829062907186909286b37676837183816380639062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032))).map Grid.toRows)
private def box12112_9_gram214_run0 : Option (Grid 12) := box12112_9_gram214_run0Rows.map Grid.ofRows
private theorem box12112_9_gram214_run0_eq : (box12112_9_gram213_left.bind (run row12112Orientation.signs 32 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b26372638163806365829062907186909286b37676837183816380639062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032)) = box12112_9_gram214_run0 := by decide +kernel

private def box12112_9_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram214_run0.bind (run row12112Orientation.signs 20 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b263726381638063))).map Grid.toRows)
private def box12112_9_gram214_run32 : Option (Grid 12) := box12112_9_gram214_run32Rows.map Grid.ofRows
private theorem box12112_9_gram214_run32_eq : (box12112_9_gram214_run0.bind (run row12112Orientation.signs 20 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b263726381638063)) = box12112_9_gram214_run32 := by decide +kernel

private theorem box12112_9_gram214_run : box12112_9_gram213_left.bind (run row12112Orientation.signs 52 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b26372638163806365829062907186909286b37676837183816380639062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032) = box12112_9_gram214_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b26372638163806365829062907186909286b37676837183816380639062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032 box12112_9_gram214_run0_eq (box12112_9_gram214_run32_eq)

def box12112_9_gram214 : Tree 12 := .close 52 0x763276b172b1619861b7b1a57683b5636582b1727132513286905386b3767683b26372638163806365829062907186909286b37676837183816380639062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032
private theorem box12112_9_gram214_checked : box12112_9_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram214_run (by decide +kernel)

private def box12112_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram213_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b26372638063713290718690b37676837183726381638063869076838063907186907183816380637063907186907683918370639362b16290627632653261326032))).map Grid.toRows)
private def box12112_9_gram215_run0 : Option (Grid 12) := box12112_9_gram215_run0Rows.map Grid.ofRows
private theorem box12112_9_gram215_run0_eq : (box12112_9_gram213_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b26372638063713290718690b37676837183726381638063869076838063907186907183816380637063907186907683918370639362b16290627632653261326032)) = box12112_9_gram215_run0 := by decide +kernel

private def box12112_9_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram215_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b263))).map Grid.toRows)
private def box12112_9_gram215_run32 : Option (Grid 12) := box12112_9_gram215_run32Rows.map Grid.ofRows
private theorem box12112_9_gram215_run32_eq : (box12112_9_gram215_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b263)) = box12112_9_gram215_run32 := by decide +kernel

private def box12112_9_gram215_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram215_run32.bind (run row12112Orientation.signs 2 0xb1a2a152))).map Grid.toRows)
private def box12112_9_gram215_run64 : Option (Grid 12) := box12112_9_gram215_run64Rows.map Grid.ofRows
private theorem box12112_9_gram215_run64_eq : (box12112_9_gram215_run32.bind (run row12112Orientation.signs 2 0xb1a2a152)) = box12112_9_gram215_run64 := by decide +kernel

private theorem box12112_9_gram215_run : box12112_9_gram213_right.bind (run row12112Orientation.signs 66 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b26372638063713290718690b37676837183726381638063869076838063907186907183816380637063907186907683918370639362b16290627632653261326032) = box12112_9_gram215_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b26372638063713290718690b37676837183726381638063869076838063907186907183816380637063907186907683918370639362b16290627632653261326032 box12112_9_gram215_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b263 box12112_9_gram215_run32_eq (box12112_9_gram215_run64_eq))

def box12112_9_gram215 : Tree 12 := .close 66 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1729362a152653271325132a2b19271b3215386b1a5a1949183b563b2637263b372b17293627132927186907683b26372638063713290718690b37676837183726381638063869076838063907186907183816380637063907186907683918370639362b16290627632653261326032
private theorem box12112_9_gram215_checked : box12112_9_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram215_run (by decide +kernel)

def box12112_9_gram213 : Tree 12 := .split 18 0x907170327285752172839183726393629062865286326532813251326032927172302130 3 6 (1031904567684) box12112_9_gram214 box12112_9_gram215
private theorem box12112_9_gram213_checked : box12112_9_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram213_run box12112_9_gram213_left_eq box12112_9_gram213_right_eq box12112_9_gram214_checked box12112_9_gram215_checked

def box12112_9_gram205 : Tree 12 := .split 0 0x0 2 3 (62799646782819) box12112_9_gram206 box12112_9_gram213
private theorem box12112_9_gram205_checked : box12112_9_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram201_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram205_run box12112_9_gram205_left_eq box12112_9_gram205_right_eq box12112_9_gram206_checked box12112_9_gram213_checked

def box12112_9_gram201 : Tree 12 := .split 0 0x0 2 8 (-135438415910918) box12112_9_gram202 box12112_9_gram205
private theorem box12112_9_gram201_checked : box12112_9_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram201_run box12112_9_gram201_left_eq box12112_9_gram201_right_eq box12112_9_gram202_checked box12112_9_gram205_checked

def box12112_9_gram185 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-11003575320874) box12112_9_gram186 box12112_9_gram201
theorem box12112_9_gram185_checked : box12112_9_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram185_run box12112_9_gram185_left_eq box12112_9_gram185_right_eq box12112_9_gram186_checked box12112_9_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
