module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_10_gram103_run0 : Option (Grid 12) := box11663_10_gram103_run0Rows.map Grid.ofRows
private theorem box11663_10_gram103_run0_eq : (box11663_10_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_10_gram103_run0 := by decide +kernel

private theorem box11663_10_gram103_run : box11663_10_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_10_gram103_run0 :=
  box11663_10_gram103_run0_eq

private def box11663_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram103_run0 0 0 3 11 (70267208676881) false).map Grid.toRows)
private def box11663_10_gram103_left : Option (Grid 12) := box11663_10_gram103_leftRows.map Grid.ofRows
private theorem box11663_10_gram103_left_eq : splitChild? row11663Orientation.signs box11663_10_gram103_run0 0 0 3 11 (70267208676881) false = box11663_10_gram103_left := by decide +kernel

private def box11663_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram103_run0 0 0 3 11 (70267208676881) true).map Grid.toRows)
private def box11663_10_gram103_right : Option (Grid 12) := box11663_10_gram103_rightRows.map Grid.ofRows
private theorem box11663_10_gram103_right_eq : splitChild? row11663Orientation.signs box11663_10_gram103_run0 0 0 3 11 (70267208676881) true = box11663_10_gram103_right := by decide +kernel

private def box11663_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram103_left.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_10_gram104_run0 : Option (Grid 12) := box11663_10_gram104_run0Rows.map Grid.ofRows
private theorem box11663_10_gram104_run0_eq : (box11663_10_gram103_left.bind (run row11663Orientation.signs 1 0xb230)) = box11663_10_gram104_run0 := by decide +kernel

private theorem box11663_10_gram104_run : box11663_10_gram103_left.bind (run row11663Orientation.signs 1 0xb230) = box11663_10_gram104_run0 :=
  box11663_10_gram104_run0_eq

private def box11663_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram104_run0 0 0 8 11 (-69685450903132) false).map Grid.toRows)
private def box11663_10_gram104_left : Option (Grid 12) := box11663_10_gram104_leftRows.map Grid.ofRows
private theorem box11663_10_gram104_left_eq : splitChild? row11663Orientation.signs box11663_10_gram104_run0 0 0 8 11 (-69685450903132) false = box11663_10_gram104_left := by decide +kernel

private def box11663_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram104_run0 0 0 8 11 (-69685450903132) true).map Grid.toRows)
private def box11663_10_gram104_right : Option (Grid 12) := box11663_10_gram104_rightRows.map Grid.ofRows
private theorem box11663_10_gram104_right_eq : splitChild? row11663Orientation.signs box11663_10_gram104_run0 0 0 8 11 (-69685450903132) true = box11663_10_gram104_right := by decide +kernel

private theorem box11663_10_gram105_run : box11663_10_gram104_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram104_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram104_left

private def box11663_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram104_left 0 0 0 11 (172140495013777) false).map Grid.toRows)
private def box11663_10_gram105_left : Option (Grid 12) := box11663_10_gram105_leftRows.map Grid.ofRows
private theorem box11663_10_gram105_left_eq : splitChild? row11663Orientation.signs box11663_10_gram104_left 0 0 0 11 (172140495013777) false = box11663_10_gram105_left := by decide +kernel

private def box11663_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram104_left 0 0 0 11 (172140495013777) true).map Grid.toRows)
private def box11663_10_gram105_right : Option (Grid 12) := box11663_10_gram105_rightRows.map Grid.ofRows
private theorem box11663_10_gram105_right_eq : splitChild? row11663Orientation.signs box11663_10_gram104_left 0 0 0 11 (172140495013777) true = box11663_10_gram105_right := by decide +kernel

private def box11663_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram105_left.bind (run row11663Orientation.signs 7 0xb32032b6b26332b0b230b26332b0))).map Grid.toRows)
private def box11663_10_gram106_run0 : Option (Grid 12) := box11663_10_gram106_run0Rows.map Grid.ofRows
private theorem box11663_10_gram106_run0_eq : (box11663_10_gram105_left.bind (run row11663Orientation.signs 7 0xb32032b6b26332b0b230b26332b0)) = box11663_10_gram106_run0 := by decide +kernel

private theorem box11663_10_gram106_run : box11663_10_gram105_left.bind (run row11663Orientation.signs 7 0xb32032b6b26332b0b230b26332b0) = box11663_10_gram106_run0 :=
  box11663_10_gram106_run0_eq

def box11663_10_gram106 : Tree 12 := .close 7 0xb32032b6b26332b0b230b26332b0
private theorem box11663_10_gram106_checked : box11663_10_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram106_run (by decide +kernel)

private def box11663_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram105_right.bind (run row11663Orientation.signs 5 0x632032b660b3b230b320))).map Grid.toRows)
private def box11663_10_gram107_run0 : Option (Grid 12) := box11663_10_gram107_run0Rows.map Grid.ofRows
private theorem box11663_10_gram107_run0_eq : (box11663_10_gram105_right.bind (run row11663Orientation.signs 5 0x632032b660b3b230b320)) = box11663_10_gram107_run0 := by decide +kernel

private theorem box11663_10_gram107_run : box11663_10_gram105_right.bind (run row11663Orientation.signs 5 0x632032b660b3b230b320) = box11663_10_gram107_run0 :=
  box11663_10_gram107_run0_eq

def box11663_10_gram107 : Tree 12 := .close 5 0x632032b660b3b230b320
private theorem box11663_10_gram107_checked : box11663_10_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram107_run (by decide +kernel)

def box11663_10_gram105 : Tree 12 := .split 0 0x0 0 11 (172140495013777) box11663_10_gram106 box11663_10_gram107
private theorem box11663_10_gram105_checked : box11663_10_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram105_run box11663_10_gram105_left_eq box11663_10_gram105_right_eq box11663_10_gram106_checked box11663_10_gram107_checked

private def box11663_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram104_right.bind (run row11663Orientation.signs 10 0xb320329892b682b6b89696b893b893b6b89696b8))).map Grid.toRows)
private def box11663_10_gram108_run0 : Option (Grid 12) := box11663_10_gram108_run0Rows.map Grid.ofRows
private theorem box11663_10_gram108_run0_eq : (box11663_10_gram104_right.bind (run row11663Orientation.signs 10 0xb320329892b682b6b89696b893b893b6b89696b8)) = box11663_10_gram108_run0 := by decide +kernel

private theorem box11663_10_gram108_run : box11663_10_gram104_right.bind (run row11663Orientation.signs 10 0xb320329892b682b6b89696b893b893b6b89696b8) = box11663_10_gram108_run0 :=
  box11663_10_gram108_run0_eq

def box11663_10_gram108 : Tree 12 := .close 10 0xb320329892b682b6b89696b893b893b6b89696b8
private theorem box11663_10_gram108_checked : box11663_10_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram108_run (by decide +kernel)

def box11663_10_gram104 : Tree 12 := .split 1 0xb230 8 11 (-69685450903132) box11663_10_gram105 box11663_10_gram108
private theorem box11663_10_gram104_checked : box11663_10_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram104_run box11663_10_gram104_left_eq box11663_10_gram104_right_eq box11663_10_gram105_checked box11663_10_gram108_checked

private theorem box11663_10_gram109_run : box11663_10_gram103_right.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram103_right :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram103_right

private def box11663_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram103_right 0 0 8 11 (-69685450903132) false).map Grid.toRows)
private def box11663_10_gram109_left : Option (Grid 12) := box11663_10_gram109_leftRows.map Grid.ofRows
private theorem box11663_10_gram109_left_eq : splitChild? row11663Orientation.signs box11663_10_gram103_right 0 0 8 11 (-69685450903132) false = box11663_10_gram109_left := by decide +kernel

private def box11663_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram103_right 0 0 8 11 (-69685450903132) true).map Grid.toRows)
private def box11663_10_gram109_right : Option (Grid 12) := box11663_10_gram109_rightRows.map Grid.ofRows
private theorem box11663_10_gram109_right_eq : splitChild? row11663Orientation.signs box11663_10_gram103_right 0 0 8 11 (-69685450903132) true = box11663_10_gram109_right := by decide +kernel

private def box11663_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram109_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_10_gram110_run0 : Option (Grid 12) := box11663_10_gram110_run0Rows.map Grid.ofRows
private theorem box11663_10_gram110_run0_eq : (box11663_10_gram109_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_10_gram110_run0 := by decide +kernel

private theorem box11663_10_gram110_run : box11663_10_gram109_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_10_gram110_run0 :=
  box11663_10_gram110_run0_eq

private def box11663_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram110_run0 0 0 0 11 (172140495013777) false).map Grid.toRows)
private def box11663_10_gram110_left : Option (Grid 12) := box11663_10_gram110_leftRows.map Grid.ofRows
private theorem box11663_10_gram110_left_eq : splitChild? row11663Orientation.signs box11663_10_gram110_run0 0 0 0 11 (172140495013777) false = box11663_10_gram110_left := by decide +kernel

private def box11663_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram110_run0 0 0 0 11 (172140495013777) true).map Grid.toRows)
private def box11663_10_gram110_right : Option (Grid 12) := box11663_10_gram110_rightRows.map Grid.ofRows
private theorem box11663_10_gram110_right_eq : splitChild? row11663Orientation.signs box11663_10_gram110_run0 0 0 0 11 (172140495013777) true = box11663_10_gram110_right := by decide +kernel

private theorem box11663_10_gram111_run : box11663_10_gram110_left.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram110_left :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram110_left

private def box11663_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram110_left 0 0 3 11 (93197953583196) false).map Grid.toRows)
private def box11663_10_gram111_left : Option (Grid 12) := box11663_10_gram111_leftRows.map Grid.ofRows
private theorem box11663_10_gram111_left_eq : splitChild? row11663Orientation.signs box11663_10_gram110_left 0 0 3 11 (93197953583196) false = box11663_10_gram111_left := by decide +kernel

private def box11663_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram110_left 0 0 3 11 (93197953583196) true).map Grid.toRows)
private def box11663_10_gram111_right : Option (Grid 12) := box11663_10_gram111_rightRows.map Grid.ofRows
private theorem box11663_10_gram111_right_eq : splitChild? row11663Orientation.signs box11663_10_gram110_left 0 0 3 11 (93197953583196) true = box11663_10_gram111_right := by decide +kernel

private def box11663_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram111_left.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b62183b2302130321021838172873232b0b280213082b672b3b26332b0b230b26332b0b263726332b0b230723087b376b370b3b26332b0))).map Grid.toRows)
private def box11663_10_gram112_run0 : Option (Grid 12) := box11663_10_gram112_run0Rows.map Grid.ofRows
private theorem box11663_10_gram112_run0_eq : (box11663_10_gram111_left.bind (run row11663Orientation.signs 32 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b62183b2302130321021838172873232b0b280213082b672b3b26332b0b230b26332b0b263726332b0b230723087b376b370b3b26332b0)) = box11663_10_gram112_run0 := by decide +kernel

private def box11663_10_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram112_run0.bind (run row11663Orientation.signs 14 0x3182813282312130321082b62183b2302130321082b62183b2302130))).map Grid.toRows)
private def box11663_10_gram112_run32 : Option (Grid 12) := box11663_10_gram112_run32Rows.map Grid.ofRows
private theorem box11663_10_gram112_run32_eq : (box11663_10_gram112_run0.bind (run row11663Orientation.signs 14 0x3182813282312130321082b62183b2302130321082b62183b2302130)) = box11663_10_gram112_run32 := by decide +kernel

private theorem box11663_10_gram112_run : box11663_10_gram111_left.bind (run row11663Orientation.signs 46 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b62183b2302130321021838172873232b0b280213082b672b3b26332b0b230b26332b0b263726332b0b230723087b376b370b3b26332b0) = box11663_10_gram112_run32 :=
  run_from_eq row11663Orientation.signs 32 14 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b62183b2302130321021838172873232b0b280213082b672b3b26332b0b230b26332b0b263726332b0b230723087b376b370b3b26332b0 box11663_10_gram112_run0_eq (box11663_10_gram112_run32_eq)

def box11663_10_gram112 : Tree 12 := .close 46 0x3182813282312130321082b62183b2302130321082b62183b2302130321021832130321082b62183b2302130321021838172873232b0b280213082b672b3b26332b0b230b26332b0b263726332b0b230723087b376b370b3b26332b0
private theorem box11663_10_gram112_checked : box11663_10_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram111_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram112_run (by decide +kernel)

private def box11663_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram111_right.bind (run row11663Orientation.signs 4 0x70b3603232b0b130))).map Grid.toRows)
private def box11663_10_gram113_run0 : Option (Grid 12) := box11663_10_gram113_run0Rows.map Grid.ofRows
private theorem box11663_10_gram113_run0_eq : (box11663_10_gram111_right.bind (run row11663Orientation.signs 4 0x70b3603232b0b130)) = box11663_10_gram113_run0 := by decide +kernel

private theorem box11663_10_gram113_run : box11663_10_gram111_right.bind (run row11663Orientation.signs 4 0x70b3603232b0b130) = box11663_10_gram113_run0 :=
  box11663_10_gram113_run0_eq

private def box11663_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram113_run0 0 0 8 11 (-92325316922573) false).map Grid.toRows)
private def box11663_10_gram113_left : Option (Grid 12) := box11663_10_gram113_leftRows.map Grid.ofRows
private theorem box11663_10_gram113_left_eq : splitChild? row11663Orientation.signs box11663_10_gram113_run0 0 0 8 11 (-92325316922573) false = box11663_10_gram113_left := by decide +kernel

private def box11663_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram113_run0 0 0 8 11 (-92325316922573) true).map Grid.toRows)
private def box11663_10_gram113_right : Option (Grid 12) := box11663_10_gram113_rightRows.map Grid.ofRows
private theorem box11663_10_gram113_right_eq : splitChild? row11663Orientation.signs box11663_10_gram113_run0 0 0 8 11 (-92325316922573) true = box11663_10_gram113_right := by decide +kernel

private def box11663_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram113_left.bind (run row11663Orientation.signs 32 0x31828132823121303210218321303210218332b0b2802130b276728080b672b372b032b0b260609880b6603232b0b26090b860b890b680b6603232b0b26060b8609890ba90b6ba73a073807396b8a3b882b687b381b3))).map Grid.toRows)
private def box11663_10_gram114_run0 : Option (Grid 12) := box11663_10_gram114_run0Rows.map Grid.ofRows
private theorem box11663_10_gram114_run0_eq : (box11663_10_gram113_left.bind (run row11663Orientation.signs 32 0x31828132823121303210218321303210218332b0b2802130b276728080b672b372b032b0b260609880b6603232b0b26090b860b890b680b6603232b0b26060b8609890ba90b6ba73a073807396b8a3b882b687b381b3)) = box11663_10_gram114_run0 := by decide +kernel

private def box11663_10_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram114_run0.bind (run row11663Orientation.signs 11 0x31828132823121303210218321303210218332b0b280))).map Grid.toRows)
private def box11663_10_gram114_run32 : Option (Grid 12) := box11663_10_gram114_run32Rows.map Grid.ofRows
private theorem box11663_10_gram114_run32_eq : (box11663_10_gram114_run0.bind (run row11663Orientation.signs 11 0x31828132823121303210218321303210218332b0b280)) = box11663_10_gram114_run32 := by decide +kernel

private theorem box11663_10_gram114_run : box11663_10_gram113_left.bind (run row11663Orientation.signs 43 0x31828132823121303210218321303210218332b0b2802130b276728080b672b372b032b0b260609880b6603232b0b26090b860b890b680b6603232b0b26060b8609890ba90b6ba73a073807396b8a3b882b687b381b3) = box11663_10_gram114_run32 :=
  run_from_eq row11663Orientation.signs 32 11 0x31828132823121303210218321303210218332b0b2802130b276728080b672b372b032b0b260609880b6603232b0b26090b860b890b680b6603232b0b26060b8609890ba90b6ba73a073807396b8a3b882b687b381b3 box11663_10_gram114_run0_eq (box11663_10_gram114_run32_eq)

def box11663_10_gram114 : Tree 12 := .close 43 0x31828132823121303210218321303210218332b0b2802130b276728080b672b372b032b0b260609880b6603232b0b26090b860b890b680b6603232b0b26060b8609890ba90b6ba73a073807396b8a3b882b687b381b3
private theorem box11663_10_gram114_checked : box11663_10_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram113_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram114_run (by decide +kernel)

private def box11663_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram113_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8))).map Grid.toRows)
private def box11663_10_gram115_run0 : Option (Grid 12) := box11663_10_gram115_run0Rows.map Grid.ofRows
private theorem box11663_10_gram115_run0_eq : (box11663_10_gram113_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8)) = box11663_10_gram115_run0 := by decide +kernel

private theorem box11663_10_gram115_run : box11663_10_gram113_right.bind (run row11663Orientation.signs 3 0x96b8a3b893b8) = box11663_10_gram115_run0 :=
  box11663_10_gram115_run0_eq

private def box11663_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram115_run0 0 0 0 11 (154284903463279) false).map Grid.toRows)
private def box11663_10_gram115_left : Option (Grid 12) := box11663_10_gram115_leftRows.map Grid.ofRows
private theorem box11663_10_gram115_left_eq : splitChild? row11663Orientation.signs box11663_10_gram115_run0 0 0 0 11 (154284903463279) false = box11663_10_gram115_left := by decide +kernel

private def box11663_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram115_run0 0 0 0 11 (154284903463279) true).map Grid.toRows)
private def box11663_10_gram115_right : Option (Grid 12) := box11663_10_gram115_rightRows.map Grid.ofRows
private theorem box11663_10_gram115_right_eq : splitChild? row11663Orientation.signs box11663_10_gram115_run0 0 0 0 11 (154284903463279) true = box11663_10_gram115_right := by decide +kernel

private def box11663_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram115_left.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b28642932183813243918231932132b0213091b892b6b28621839132813282b072b032b0b280213080b69286603282b032b0b26060b880b681b360b3603232b0b130))).map Grid.toRows)
private def box11663_10_gram116_run0 : Option (Grid 12) := box11663_10_gram116_run0Rows.map Grid.ofRows
private theorem box11663_10_gram116_run0_eq : (box11663_10_gram115_left.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b28642932183813243918231932132b0213091b892b6b28621839132813282b072b032b0b280213080b69286603282b032b0b26060b880b681b360b3603232b0b130)) = box11663_10_gram116_run0 := by decide +kernel

private def box11663_10_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram116_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b286))).map Grid.toRows)
private def box11663_10_gram116_run32 : Option (Grid 12) := box11663_10_gram116_run32Rows.map Grid.ofRows
private theorem box11663_10_gram116_run32_eq : (box11663_10_gram116_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b286)) = box11663_10_gram116_run32 := by decide +kernel

private def box11663_10_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram116_run32.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8))).map Grid.toRows)
private def box11663_10_gram116_run64 : Option (Grid 12) := box11663_10_gram116_run64Rows.map Grid.ofRows
private theorem box11663_10_gram116_run64_eq : (box11663_10_gram116_run32.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8)) = box11663_10_gram116_run64 := by decide +kernel

private def box11663_10_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram116_run64.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286))).map Grid.toRows)
private def box11663_10_gram116_run96 : Option (Grid 12) := box11663_10_gram116_run96Rows.map Grid.ofRows
private theorem box11663_10_gram116_run96_eq : (box11663_10_gram116_run64.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286)) = box11663_10_gram116_run96 := by decide +kernel

private def box11663_10_gram116_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram116_run96.bind (run row11663Orientation.signs 27 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432))).map Grid.toRows)
private def box11663_10_gram116_run128 : Option (Grid 12) := box11663_10_gram116_run128Rows.map Grid.ofRows
private theorem box11663_10_gram116_run128_eq : (box11663_10_gram116_run96.bind (run row11663Orientation.signs 27 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432)) = box11663_10_gram116_run128 := by decide +kernel

private theorem box11663_10_gram116_run : box11663_10_gram115_left.bind (run row11663Orientation.signs 155 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b28642932183813243918231932132b0213091b892b6b28621839132813282b072b032b0b280213080b69286603282b032b0b26060b880b681b360b3603232b0b130) = box11663_10_gram116_run128 :=
  run_from_eq row11663Orientation.signs 32 123 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b28642932183813243918231932132b0213091b892b6b28621839132813282b072b032b0b280213080b69286603282b032b0b26060b880b681b360b3603232b0b130 box11663_10_gram116_run0_eq (run_from_eq row11663Orientation.signs 32 91 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b286 box11663_10_gram116_run32_eq (run_from_eq row11663Orientation.signs 32 59 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8 box11663_10_gram116_run64_eq (run_from_eq row11663Orientation.signs 32 27 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286 box11663_10_gram116_run96_eq (box11663_10_gram116_run128_eq))))

def box11663_10_gram116 : Tree 12 := .close 155 0x42a5a2544293a483a2838243a392439293424361932132b0213084b9b498619892b6b28642a5a2544293a483a2832183924381436432843182319321432132b0b430213084b9b49892b6b28642a5a495a483a2832183a27381438132436184318231403132b09540b430213084b9b498619890b6b286218350426432813261326032436190418431823140314321402132b0b430421084b96198b286649342936432813261328231403193214321b4302130421060b8619892b6218340314321402132b021304210b2866493429321838132823140319321432132b021304210b286429321838132823140319321432132b02130b28642932183813243918231932132b0213091b892b6b28621839132813282b072b032b0b280213080b69286603282b032b0b26060b880b681b360b3603232b0b130
private theorem box11663_10_gram116_checked : box11663_10_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram115_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram116_run (by decide +kernel)

private def box11663_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram115_right.bind (run row11663Orientation.signs 12 0x3182813282312130218332b0b28082b6b28681b382b0b230))).map Grid.toRows)
private def box11663_10_gram117_run0 : Option (Grid 12) := box11663_10_gram117_run0Rows.map Grid.ofRows
private theorem box11663_10_gram117_run0_eq : (box11663_10_gram115_right.bind (run row11663Orientation.signs 12 0x3182813282312130218332b0b28082b6b28681b382b0b230)) = box11663_10_gram117_run0 := by decide +kernel

private theorem box11663_10_gram117_run : box11663_10_gram115_right.bind (run row11663Orientation.signs 12 0x3182813282312130218332b0b28082b6b28681b382b0b230) = box11663_10_gram117_run0 :=
  box11663_10_gram117_run0_eq

def box11663_10_gram117 : Tree 12 := .close 12 0x3182813282312130218332b0b28082b6b28681b382b0b230
private theorem box11663_10_gram117_checked : box11663_10_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram117_run (by decide +kernel)

def box11663_10_gram115 : Tree 12 := .split 3 0x96b8a3b893b8 0 11 (154284903463279) box11663_10_gram116 box11663_10_gram117
private theorem box11663_10_gram115_checked : box11663_10_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram113_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram115_run box11663_10_gram115_left_eq box11663_10_gram115_right_eq box11663_10_gram116_checked box11663_10_gram117_checked

def box11663_10_gram113 : Tree 12 := .split 4 0x70b3603232b0b130 8 11 (-92325316922573) box11663_10_gram114 box11663_10_gram115
private theorem box11663_10_gram113_checked : box11663_10_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram111_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram113_run box11663_10_gram113_left_eq box11663_10_gram113_right_eq box11663_10_gram114_checked box11663_10_gram115_checked

def box11663_10_gram111 : Tree 12 := .split 0 0x0 3 11 (93197953583196) box11663_10_gram112 box11663_10_gram113
private theorem box11663_10_gram111_checked : box11663_10_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram110_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram111_run box11663_10_gram111_left_eq box11663_10_gram111_right_eq box11663_10_gram112_checked box11663_10_gram113_checked

private def box11663_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram110_right.bind (run row11663Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11663_10_gram118_run0 : Option (Grid 12) := box11663_10_gram118_run0Rows.map Grid.ofRows
private theorem box11663_10_gram118_run0_eq : (box11663_10_gram110_right.bind (run row11663Orientation.signs 2 0x32b0b230)) = box11663_10_gram118_run0 := by decide +kernel

private theorem box11663_10_gram118_run : box11663_10_gram110_right.bind (run row11663Orientation.signs 2 0x32b0b230) = box11663_10_gram118_run0 :=
  box11663_10_gram118_run0_eq

private def box11663_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram118_run0 0 0 3 11 (93197953583196) false).map Grid.toRows)
private def box11663_10_gram118_left : Option (Grid 12) := box11663_10_gram118_leftRows.map Grid.ofRows
private theorem box11663_10_gram118_left_eq : splitChild? row11663Orientation.signs box11663_10_gram118_run0 0 0 3 11 (93197953583196) false = box11663_10_gram118_left := by decide +kernel

private def box11663_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram118_run0 0 0 3 11 (93197953583196) true).map Grid.toRows)
private def box11663_10_gram118_right : Option (Grid 12) := box11663_10_gram118_rightRows.map Grid.ofRows
private theorem box11663_10_gram118_right_eq : splitChild? row11663Orientation.signs box11663_10_gram118_run0 0 0 3 11 (93197953583196) true = box11663_10_gram118_right := by decide +kernel

private def box11663_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram118_left.bind (run row11663Orientation.signs 21 0x3210218782b632b672b3873272b172b032b0b2307230b1302130b32082b632b687b370b3b26332b0b230))).map Grid.toRows)
private def box11663_10_gram119_run0 : Option (Grid 12) := box11663_10_gram119_run0Rows.map Grid.ofRows
private theorem box11663_10_gram119_run0_eq : (box11663_10_gram118_left.bind (run row11663Orientation.signs 21 0x3210218782b632b672b3873272b172b032b0b2307230b1302130b32082b632b687b370b3b26332b0b230)) = box11663_10_gram119_run0 := by decide +kernel

private theorem box11663_10_gram119_run : box11663_10_gram118_left.bind (run row11663Orientation.signs 21 0x3210218782b632b672b3873272b172b032b0b2307230b1302130b32082b632b687b370b3b26332b0b230) = box11663_10_gram119_run0 :=
  box11663_10_gram119_run0_eq

def box11663_10_gram119 : Tree 12 := .close 21 0x3210218782b632b672b3873272b172b032b0b2307230b1302130b32082b632b687b370b3b26332b0b230
private theorem box11663_10_gram119_checked : box11663_10_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram118_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram119_run (by decide +kernel)

private def box11663_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram118_right.bind (run row11663Orientation.signs 8 0x82b672b6b230213087b370b332b0b130))).map Grid.toRows)
private def box11663_10_gram120_run0 : Option (Grid 12) := box11663_10_gram120_run0Rows.map Grid.ofRows
private theorem box11663_10_gram120_run0_eq : (box11663_10_gram118_right.bind (run row11663Orientation.signs 8 0x82b672b6b230213087b370b332b0b130)) = box11663_10_gram120_run0 := by decide +kernel

private theorem box11663_10_gram120_run : box11663_10_gram118_right.bind (run row11663Orientation.signs 8 0x82b672b6b230213087b370b332b0b130) = box11663_10_gram120_run0 :=
  box11663_10_gram120_run0_eq

private def box11663_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram120_run0 0 0 8 11 (-92325316922573) false).map Grid.toRows)
private def box11663_10_gram120_left : Option (Grid 12) := box11663_10_gram120_leftRows.map Grid.ofRows
private theorem box11663_10_gram120_left_eq : splitChild? row11663Orientation.signs box11663_10_gram120_run0 0 0 8 11 (-92325316922573) false = box11663_10_gram120_left := by decide +kernel

private def box11663_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram120_run0 0 0 8 11 (-92325316922573) true).map Grid.toRows)
private def box11663_10_gram120_right : Option (Grid 12) := box11663_10_gram120_rightRows.map Grid.ofRows
private theorem box11663_10_gram120_right_eq : splitChild? row11663Orientation.signs box11663_10_gram120_run0 0 0 8 11 (-92325316922573) true = box11663_10_gram120_right := by decide +kernel

private def box11663_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram120_left.bind (run row11663Orientation.signs 8 0x31828132823121303210218382b681b3))).map Grid.toRows)
private def box11663_10_gram121_run0 : Option (Grid 12) := box11663_10_gram121_run0Rows.map Grid.ofRows
private theorem box11663_10_gram121_run0_eq : (box11663_10_gram120_left.bind (run row11663Orientation.signs 8 0x31828132823121303210218382b681b3)) = box11663_10_gram121_run0 := by decide +kernel

private theorem box11663_10_gram121_run : box11663_10_gram120_left.bind (run row11663Orientation.signs 8 0x31828132823121303210218382b681b3) = box11663_10_gram121_run0 :=
  box11663_10_gram121_run0_eq

def box11663_10_gram121 : Tree 12 := .close 8 0x31828132823121303210218382b681b3
private theorem box11663_10_gram121_checked : box11663_10_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram121_run (by decide +kernel)

private theorem box11663_10_gram122_run : box11663_10_gram120_right.bind (run row11663Orientation.signs 0 0x0) = box11663_10_gram120_right :=
  run_from_zero row11663Orientation.signs 0 box11663_10_gram120_right

private def box11663_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram120_right 0 0 0 11 (189996086564275) false).map Grid.toRows)
private def box11663_10_gram122_left : Option (Grid 12) := box11663_10_gram122_leftRows.map Grid.ofRows
private theorem box11663_10_gram122_left_eq : splitChild? row11663Orientation.signs box11663_10_gram120_right 0 0 0 11 (189996086564275) false = box11663_10_gram122_left := by decide +kernel

private def box11663_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_10_gram120_right 0 0 0 11 (189996086564275) true).map Grid.toRows)
private def box11663_10_gram122_right : Option (Grid 12) := box11663_10_gram122_rightRows.map Grid.ofRows
private theorem box11663_10_gram122_right_eq : splitChild? row11663Orientation.signs box11663_10_gram120_right 0 0 0 11 (189996086564275) true = box11663_10_gram122_right := by decide +kernel

private def box11663_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram122_left.bind (run row11663Orientation.signs 16 0x31828132823132b0b280b23021308120321082b62183b2638172873272b032b0))).map Grid.toRows)
private def box11663_10_gram123_run0 : Option (Grid 12) := box11663_10_gram123_run0Rows.map Grid.ofRows
private theorem box11663_10_gram123_run0_eq : (box11663_10_gram122_left.bind (run row11663Orientation.signs 16 0x31828132823132b0b280b23021308120321082b62183b2638172873272b032b0)) = box11663_10_gram123_run0 := by decide +kernel

private theorem box11663_10_gram123_run : box11663_10_gram122_left.bind (run row11663Orientation.signs 16 0x31828132823132b0b280b23021308120321082b62183b2638172873272b032b0) = box11663_10_gram123_run0 :=
  box11663_10_gram123_run0_eq

def box11663_10_gram123 : Tree 12 := .close 16 0x31828132823132b0b280b23021308120321082b62183b2638172873272b032b0
private theorem box11663_10_gram123_checked : box11663_10_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram122_left = true :=
  Tree.checkToFrom_close_eq box11663_10_gram123_run (by decide +kernel)

private def box11663_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram122_right.bind (run row11663Orientation.signs 20 0xb872b862873272b18231b280b23021308120321082b672b62183b2638172873272b032b0b230b130))).map Grid.toRows)
private def box11663_10_gram124_run0 : Option (Grid 12) := box11663_10_gram124_run0Rows.map Grid.ofRows
private theorem box11663_10_gram124_run0_eq : (box11663_10_gram122_right.bind (run row11663Orientation.signs 20 0xb872b862873272b18231b280b23021308120321082b672b62183b2638172873272b032b0b230b130)) = box11663_10_gram124_run0 := by decide +kernel

private theorem box11663_10_gram124_run : box11663_10_gram122_right.bind (run row11663Orientation.signs 20 0xb872b862873272b18231b280b23021308120321082b672b62183b2638172873272b032b0b230b130) = box11663_10_gram124_run0 :=
  box11663_10_gram124_run0_eq

def box11663_10_gram124 : Tree 12 := .close 20 0xb872b862873272b18231b280b23021308120321082b672b62183b2638172873272b032b0b230b130
private theorem box11663_10_gram124_checked : box11663_10_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram122_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram124_run (by decide +kernel)

def box11663_10_gram122 : Tree 12 := .split 0 0x0 0 11 (189996086564275) box11663_10_gram123 box11663_10_gram124
private theorem box11663_10_gram122_checked : box11663_10_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram120_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram122_run box11663_10_gram122_left_eq box11663_10_gram122_right_eq box11663_10_gram123_checked box11663_10_gram124_checked

def box11663_10_gram120 : Tree 12 := .split 8 0x82b672b6b230213087b370b332b0b130 8 11 (-92325316922573) box11663_10_gram121 box11663_10_gram122
private theorem box11663_10_gram120_checked : box11663_10_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram120_run box11663_10_gram120_left_eq box11663_10_gram120_right_eq box11663_10_gram121_checked box11663_10_gram122_checked

def box11663_10_gram118 : Tree 12 := .split 2 0x32b0b230 3 11 (93197953583196) box11663_10_gram119 box11663_10_gram120
private theorem box11663_10_gram118_checked : box11663_10_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram110_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram118_run box11663_10_gram118_left_eq box11663_10_gram118_right_eq box11663_10_gram119_checked box11663_10_gram120_checked

def box11663_10_gram110 : Tree 12 := .split 1 0x82b6 0 11 (172140495013777) box11663_10_gram111 box11663_10_gram118
private theorem box11663_10_gram110_checked : box11663_10_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box11663_10_gram110_run box11663_10_gram110_left_eq box11663_10_gram110_right_eq box11663_10_gram111_checked box11663_10_gram118_checked

private def box11663_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram109_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_10_gram125_run0 : Option (Grid 12) := box11663_10_gram125_run0Rows.map Grid.ofRows
private theorem box11663_10_gram125_run0_eq : (box11663_10_gram109_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8)) = box11663_10_gram125_run0 := by decide +kernel

private theorem box11663_10_gram125_run : box11663_10_gram109_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8) = box11663_10_gram125_run0 :=
  box11663_10_gram125_run0_eq

def box11663_10_gram125 : Tree 12 := .close 10 0xb69898b6b896b98686b996b8b89696b8b89696b8
private theorem box11663_10_gram125_checked : box11663_10_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram125_run (by decide +kernel)

def box11663_10_gram109 : Tree 12 := .split 0 0x0 8 11 (-69685450903132) box11663_10_gram110 box11663_10_gram125
private theorem box11663_10_gram109_checked : box11663_10_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram109_run box11663_10_gram109_left_eq box11663_10_gram109_right_eq box11663_10_gram110_checked box11663_10_gram125_checked

def box11663_10_gram103 : Tree 12 := .split 1 0xb230 3 11 (70267208676881) box11663_10_gram104 box11663_10_gram109
theorem box11663_10_gram103_checked : box11663_10_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_10_gram103_run box11663_10_gram103_left_eq box11663_10_gram103_right_eq box11663_10_gram104_checked box11663_10_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
