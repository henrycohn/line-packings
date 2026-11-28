module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds

/-! # Gram checks for row 11663 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_11_gram107_run0 : Option (Grid 12) := box11663_11_gram107_run0Rows.map Grid.ofRows
private theorem box11663_11_gram107_run0_eq : (box11663_11_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_11_gram107_run0 := by decide +kernel

private theorem box11663_11_gram107_run : box11663_11_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_11_gram107_run0 :=
  box11663_11_gram107_run0_eq

private def box11663_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram107_run0 0 0 3 11 (71177256309250) false).map Grid.toRows)
private def box11663_11_gram107_left : Option (Grid 12) := box11663_11_gram107_leftRows.map Grid.ofRows
private theorem box11663_11_gram107_left_eq : splitChild? row11663Orientation.signs box11663_11_gram107_run0 0 0 3 11 (71177256309250) false = box11663_11_gram107_left := by decide +kernel

private def box11663_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram107_run0 0 0 3 11 (71177256309250) true).map Grid.toRows)
private def box11663_11_gram107_right : Option (Grid 12) := box11663_11_gram107_rightRows.map Grid.ofRows
private theorem box11663_11_gram107_right_eq : splitChild? row11663Orientation.signs box11663_11_gram107_run0 0 0 3 11 (71177256309250) true = box11663_11_gram107_right := by decide +kernel

private def box11663_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram107_left.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_11_gram108_run0 : Option (Grid 12) := box11663_11_gram108_run0Rows.map Grid.ofRows
private theorem box11663_11_gram108_run0_eq : (box11663_11_gram107_left.bind (run row11663Orientation.signs 1 0xb230)) = box11663_11_gram108_run0 := by decide +kernel

private theorem box11663_11_gram108_run : box11663_11_gram107_left.bind (run row11663Orientation.signs 1 0xb230) = box11663_11_gram108_run0 :=
  box11663_11_gram108_run0_eq

private def box11663_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram108_run0 0 0 8 11 (-70274246969372) false).map Grid.toRows)
private def box11663_11_gram108_left : Option (Grid 12) := box11663_11_gram108_leftRows.map Grid.ofRows
private theorem box11663_11_gram108_left_eq : splitChild? row11663Orientation.signs box11663_11_gram108_run0 0 0 8 11 (-70274246969372) false = box11663_11_gram108_left := by decide +kernel

private def box11663_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram108_run0 0 0 8 11 (-70274246969372) true).map Grid.toRows)
private def box11663_11_gram108_right : Option (Grid 12) := box11663_11_gram108_rightRows.map Grid.ofRows
private theorem box11663_11_gram108_right_eq : splitChild? row11663Orientation.signs box11663_11_gram108_run0 0 0 8 11 (-70274246969372) true = box11663_11_gram108_right := by decide +kernel

private theorem box11663_11_gram109_run : box11663_11_gram108_left.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram108_left :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram108_left

private def box11663_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram108_left 0 0 0 11 (172913095737228) false).map Grid.toRows)
private def box11663_11_gram109_left : Option (Grid 12) := box11663_11_gram109_leftRows.map Grid.ofRows
private theorem box11663_11_gram109_left_eq : splitChild? row11663Orientation.signs box11663_11_gram108_left 0 0 0 11 (172913095737228) false = box11663_11_gram109_left := by decide +kernel

private def box11663_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram108_left 0 0 0 11 (172913095737228) true).map Grid.toRows)
private def box11663_11_gram109_right : Option (Grid 12) := box11663_11_gram109_rightRows.map Grid.ofRows
private theorem box11663_11_gram109_right_eq : splitChild? row11663Orientation.signs box11663_11_gram108_left 0 0 0 11 (172913095737228) true = box11663_11_gram109_right := by decide +kernel

private def box11663_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram109_left.bind (run row11663Orientation.signs 18 0x321021b882b632b682b381b3b26332b0b230b1302130b32032b6b26332b0b230b26332b0))).map Grid.toRows)
private def box11663_11_gram110_run0 : Option (Grid 12) := box11663_11_gram110_run0Rows.map Grid.ofRows
private theorem box11663_11_gram110_run0_eq : (box11663_11_gram109_left.bind (run row11663Orientation.signs 18 0x321021b882b632b682b381b3b26332b0b230b1302130b32032b6b26332b0b230b26332b0)) = box11663_11_gram110_run0 := by decide +kernel

private theorem box11663_11_gram110_run : box11663_11_gram109_left.bind (run row11663Orientation.signs 18 0x321021b882b632b682b381b3b26332b0b230b1302130b32032b6b26332b0b230b26332b0) = box11663_11_gram110_run0 :=
  box11663_11_gram110_run0_eq

def box11663_11_gram110 : Tree 12 := .close 18 0x321021b882b632b682b381b3b26332b0b230b1302130b32032b6b26332b0b230b26332b0
private theorem box11663_11_gram110_checked : box11663_11_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram110_run (by decide +kernel)

private def box11663_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram109_right.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_11_gram111_run0 : Option (Grid 12) := box11663_11_gram111_run0Rows.map Grid.ofRows
private theorem box11663_11_gram111_run0_eq : (box11663_11_gram109_right.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_11_gram111_run0 := by decide +kernel

private theorem box11663_11_gram111_run : box11663_11_gram109_right.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_11_gram111_run0 :=
  box11663_11_gram111_run0_eq

def box11663_11_gram111 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_11_gram111_checked : box11663_11_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram111_run (by decide +kernel)

def box11663_11_gram109 : Tree 12 := .split 0 0x0 0 11 (172913095737228) box11663_11_gram110 box11663_11_gram111
private theorem box11663_11_gram109_checked : box11663_11_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram108_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram109_run box11663_11_gram109_left_eq box11663_11_gram109_right_eq box11663_11_gram110_checked box11663_11_gram111_checked

private def box11663_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram108_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_11_gram112_run0 : Option (Grid 12) := box11663_11_gram112_run0Rows.map Grid.ofRows
private theorem box11663_11_gram112_run0_eq : (box11663_11_gram108_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8)) = box11663_11_gram112_run0 := by decide +kernel

private theorem box11663_11_gram112_run : box11663_11_gram108_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8) = box11663_11_gram112_run0 :=
  box11663_11_gram112_run0_eq

def box11663_11_gram112 : Tree 12 := .close 5 0x96b8b89696b8b89696b8
private theorem box11663_11_gram112_checked : box11663_11_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram108_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram112_run (by decide +kernel)

def box11663_11_gram108 : Tree 12 := .split 1 0xb230 8 11 (-70274246969372) box11663_11_gram109 box11663_11_gram112
private theorem box11663_11_gram108_checked : box11663_11_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram108_run box11663_11_gram108_left_eq box11663_11_gram108_right_eq box11663_11_gram109_checked box11663_11_gram112_checked

private theorem box11663_11_gram113_run : box11663_11_gram107_right.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram107_right :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram107_right

private def box11663_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram107_right 0 0 8 11 (-70274246969372) false).map Grid.toRows)
private def box11663_11_gram113_left : Option (Grid 12) := box11663_11_gram113_leftRows.map Grid.ofRows
private theorem box11663_11_gram113_left_eq : splitChild? row11663Orientation.signs box11663_11_gram107_right 0 0 8 11 (-70274246969372) false = box11663_11_gram113_left := by decide +kernel

private def box11663_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram107_right 0 0 8 11 (-70274246969372) true).map Grid.toRows)
private def box11663_11_gram113_right : Option (Grid 12) := box11663_11_gram113_rightRows.map Grid.ofRows
private theorem box11663_11_gram113_right_eq : splitChild? row11663Orientation.signs box11663_11_gram107_right 0 0 8 11 (-70274246969372) true = box11663_11_gram113_right := by decide +kernel

private def box11663_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram113_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_11_gram114_run0 : Option (Grid 12) := box11663_11_gram114_run0Rows.map Grid.ofRows
private theorem box11663_11_gram114_run0_eq : (box11663_11_gram113_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_11_gram114_run0 := by decide +kernel

private theorem box11663_11_gram114_run : box11663_11_gram113_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_11_gram114_run0 :=
  box11663_11_gram114_run0_eq

private def box11663_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram114_run0 0 0 0 11 (172913095737228) false).map Grid.toRows)
private def box11663_11_gram114_left : Option (Grid 12) := box11663_11_gram114_leftRows.map Grid.ofRows
private theorem box11663_11_gram114_left_eq : splitChild? row11663Orientation.signs box11663_11_gram114_run0 0 0 0 11 (172913095737228) false = box11663_11_gram114_left := by decide +kernel

private def box11663_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram114_run0 0 0 0 11 (172913095737228) true).map Grid.toRows)
private def box11663_11_gram114_right : Option (Grid 12) := box11663_11_gram114_rightRows.map Grid.ofRows
private theorem box11663_11_gram114_right_eq : splitChild? row11663Orientation.signs box11663_11_gram114_run0 0 0 0 11 (172913095737228) true = box11663_11_gram114_right := by decide +kernel

private theorem box11663_11_gram115_run : box11663_11_gram114_left.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram114_left :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram114_left

private def box11663_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram114_left 0 0 3 11 (94017899261326) false).map Grid.toRows)
private def box11663_11_gram115_left : Option (Grid 12) := box11663_11_gram115_leftRows.map Grid.ofRows
private theorem box11663_11_gram115_left_eq : splitChild? row11663Orientation.signs box11663_11_gram114_left 0 0 3 11 (94017899261326) false = box11663_11_gram115_left := by decide +kernel

private def box11663_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram114_left 0 0 3 11 (94017899261326) true).map Grid.toRows)
private def box11663_11_gram115_right : Option (Grid 12) := box11663_11_gram115_rightRows.map Grid.ofRows
private theorem box11663_11_gram115_right_eq : splitChild? row11663Orientation.signs box11663_11_gram114_left 0 0 3 11 (94017899261326) true = box11663_11_gram115_right := by decide +kernel

private def box11663_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram115_left.bind (run row11663Orientation.signs 14 0x32b082b6b263b23032b0b230b26332b0b26332b0b230b26332b0b130))).map Grid.toRows)
private def box11663_11_gram116_run0 : Option (Grid 12) := box11663_11_gram116_run0Rows.map Grid.ofRows
private theorem box11663_11_gram116_run0_eq : (box11663_11_gram115_left.bind (run row11663Orientation.signs 14 0x32b082b6b263b23032b0b230b26332b0b26332b0b230b26332b0b130)) = box11663_11_gram116_run0 := by decide +kernel

private theorem box11663_11_gram116_run : box11663_11_gram115_left.bind (run row11663Orientation.signs 14 0x32b082b6b263b23032b0b230b26332b0b26332b0b230b26332b0b130) = box11663_11_gram116_run0 :=
  box11663_11_gram116_run0_eq

private def box11663_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram116_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram116_left : Option (Grid 12) := box11663_11_gram116_leftRows.map Grid.ofRows
private theorem box11663_11_gram116_left_eq : splitChild? row11663Orientation.signs box11663_11_gram116_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram116_left := by decide +kernel

private def box11663_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram116_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram116_right : Option (Grid 12) := box11663_11_gram116_rightRows.map Grid.ofRows
private theorem box11663_11_gram116_right_eq : splitChild? row11663Orientation.signs box11663_11_gram116_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram116_right := by decide +kernel

private def box11663_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram116_left.bind (run row11663Orientation.signs 9 0x823121303210218332b0b280213082b681b3))).map Grid.toRows)
private def box11663_11_gram117_run0 : Option (Grid 12) := box11663_11_gram117_run0Rows.map Grid.ofRows
private theorem box11663_11_gram117_run0_eq : (box11663_11_gram116_left.bind (run row11663Orientation.signs 9 0x823121303210218332b0b280213082b681b3)) = box11663_11_gram117_run0 := by decide +kernel

private theorem box11663_11_gram117_run : box11663_11_gram116_left.bind (run row11663Orientation.signs 9 0x823121303210218332b0b280213082b681b3) = box11663_11_gram117_run0 :=
  box11663_11_gram117_run0_eq

def box11663_11_gram117 : Tree 12 := .close 9 0x823121303210218332b0b280213082b681b3
private theorem box11663_11_gram117_checked : box11663_11_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram117_run (by decide +kernel)

private def box11663_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram116_right.bind (run row11663Orientation.signs 32 0x321032b821b882b682b3b283b1328132b230b1302130b320321032b882b6b2832183b2302130321082b62183b2302130321082b682b3218381b232b0b280b2302130))).map Grid.toRows)
private def box11663_11_gram118_run0 : Option (Grid 12) := box11663_11_gram118_run0Rows.map Grid.ofRows
private theorem box11663_11_gram118_run0_eq : (box11663_11_gram116_right.bind (run row11663Orientation.signs 32 0x321032b821b882b682b3b283b1328132b230b1302130b320321032b882b6b2832183b2302130321082b62183b2302130321082b682b3218381b232b0b280b2302130)) = box11663_11_gram118_run0 := by decide +kernel

private def box11663_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram118_run0.bind (run row11663Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11663_11_gram118_run32 : Option (Grid 12) := box11663_11_gram118_run32Rows.map Grid.ofRows
private theorem box11663_11_gram118_run32_eq : (box11663_11_gram118_run0.bind (run row11663Orientation.signs 1 0x3210)) = box11663_11_gram118_run32 := by decide +kernel

private theorem box11663_11_gram118_run : box11663_11_gram116_right.bind (run row11663Orientation.signs 33 0x321032b821b882b682b3b283b1328132b230b1302130b320321032b882b6b2832183b2302130321082b62183b2302130321082b682b3218381b232b0b280b2302130) = box11663_11_gram118_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x321032b821b882b682b3b283b1328132b230b1302130b320321032b882b6b2832183b2302130321082b62183b2302130321082b682b3218381b232b0b280b2302130 box11663_11_gram118_run0_eq (box11663_11_gram118_run32_eq)

def box11663_11_gram118 : Tree 12 := .close 33 0x321032b821b882b682b3b283b1328132b230b1302130b320321032b882b6b2832183b2302130321082b62183b2302130321082b682b3218381b232b0b280b2302130
private theorem box11663_11_gram118_checked : box11663_11_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram118_run (by decide +kernel)

def box11663_11_gram116 : Tree 12 := .split 14 0x32b082b6b263b23032b0b230b26332b0b26332b0b230b26332b0b130 8 11 (-92663385251509) box11663_11_gram117 box11663_11_gram118
private theorem box11663_11_gram116_checked : box11663_11_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram116_run box11663_11_gram116_left_eq box11663_11_gram116_right_eq box11663_11_gram117_checked box11663_11_gram118_checked

private def box11663_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram115_right.bind (run row11663Orientation.signs 6 0x63b776b370b3603232b0b130))).map Grid.toRows)
private def box11663_11_gram119_run0 : Option (Grid 12) := box11663_11_gram119_run0Rows.map Grid.ofRows
private theorem box11663_11_gram119_run0_eq : (box11663_11_gram115_right.bind (run row11663Orientation.signs 6 0x63b776b370b3603232b0b130)) = box11663_11_gram119_run0 := by decide +kernel

private theorem box11663_11_gram119_run : box11663_11_gram115_right.bind (run row11663Orientation.signs 6 0x63b776b370b3603232b0b130) = box11663_11_gram119_run0 :=
  box11663_11_gram119_run0_eq

private def box11663_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram119_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram119_left : Option (Grid 12) := box11663_11_gram119_leftRows.map Grid.ofRows
private theorem box11663_11_gram119_left_eq : splitChild? row11663Orientation.signs box11663_11_gram119_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram119_left := by decide +kernel

private def box11663_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram119_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram119_right : Option (Grid 12) := box11663_11_gram119_rightRows.map Grid.ofRows
private theorem box11663_11_gram119_right_eq : splitChild? row11663Orientation.signs box11663_11_gram119_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram119_right := by decide +kernel

private def box11663_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram119_left.bind (run row11663Orientation.signs 21 0x609890b880b6603232b0b260609890b880b660b86098907697ba90ba90b6ba73a07396b8a3b882b681b3))).map Grid.toRows)
private def box11663_11_gram120_run0 : Option (Grid 12) := box11663_11_gram120_run0Rows.map Grid.ofRows
private theorem box11663_11_gram120_run0_eq : (box11663_11_gram119_left.bind (run row11663Orientation.signs 21 0x609890b880b6603232b0b260609890b880b660b86098907697ba90ba90b6ba73a07396b8a3b882b681b3)) = box11663_11_gram120_run0 := by decide +kernel

private theorem box11663_11_gram120_run : box11663_11_gram119_left.bind (run row11663Orientation.signs 21 0x609890b880b6603232b0b260609890b880b660b86098907697ba90ba90b6ba73a07396b8a3b882b681b3) = box11663_11_gram120_run0 :=
  box11663_11_gram120_run0_eq

private def box11663_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram120_run0 0 0 0 11 (155259086594988) false).map Grid.toRows)
private def box11663_11_gram120_left : Option (Grid 12) := box11663_11_gram120_leftRows.map Grid.ofRows
private theorem box11663_11_gram120_left_eq : splitChild? row11663Orientation.signs box11663_11_gram120_run0 0 0 0 11 (155259086594988) false = box11663_11_gram120_left := by decide +kernel

private def box11663_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram120_run0 0 0 0 11 (155259086594988) true).map Grid.toRows)
private def box11663_11_gram120_right : Option (Grid 12) := box11663_11_gram120_rightRows.map Grid.ofRows
private theorem box11663_11_gram120_right_eq : splitChild? row11663Orientation.signs box11663_11_gram120_run0 0 0 0 11 (155259086594988) true = box11663_11_gram120_right := by decide +kernel

private def box11663_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram120_left.bind (run row11663Orientation.signs 19 0xb821b830b130b320b286b08660828132603282312130321080b62183603232b0b280b2602130))).map Grid.toRows)
private def box11663_11_gram121_run0 : Option (Grid 12) := box11663_11_gram121_run0Rows.map Grid.ofRows
private theorem box11663_11_gram121_run0_eq : (box11663_11_gram120_left.bind (run row11663Orientation.signs 19 0xb821b830b130b320b286b08660828132603282312130321080b62183603232b0b280b2602130)) = box11663_11_gram121_run0 := by decide +kernel

private theorem box11663_11_gram121_run : box11663_11_gram120_left.bind (run row11663Orientation.signs 19 0xb821b830b130b320b286b08660828132603282312130321080b62183603232b0b280b2602130) = box11663_11_gram121_run0 :=
  box11663_11_gram121_run0_eq

def box11663_11_gram121 : Tree 12 := .close 19 0xb821b830b130b320b286b08660828132603282312130321080b62183603232b0b280b2602130
private theorem box11663_11_gram121_checked : box11663_11_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram120_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram121_run (by decide +kernel)

private def box11663_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram120_right.bind (run row11663Orientation.signs 14 0xb82182b0b2802130321082b62183813232b0b280b260b230b1302130))).map Grid.toRows)
private def box11663_11_gram122_run0 : Option (Grid 12) := box11663_11_gram122_run0Rows.map Grid.ofRows
private theorem box11663_11_gram122_run0_eq : (box11663_11_gram120_right.bind (run row11663Orientation.signs 14 0xb82182b0b2802130321082b62183813232b0b280b260b230b1302130)) = box11663_11_gram122_run0 := by decide +kernel

private theorem box11663_11_gram122_run : box11663_11_gram120_right.bind (run row11663Orientation.signs 14 0xb82182b0b2802130321082b62183813232b0b280b260b230b1302130) = box11663_11_gram122_run0 :=
  box11663_11_gram122_run0_eq

def box11663_11_gram122 : Tree 12 := .close 14 0xb82182b0b2802130321082b62183813232b0b280b260b230b1302130
private theorem box11663_11_gram122_checked : box11663_11_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram120_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram122_run (by decide +kernel)

def box11663_11_gram120 : Tree 12 := .split 21 0x609890b880b6603232b0b260609890b880b660b86098907697ba90ba90b6ba73a07396b8a3b882b681b3 0 11 (155259086594988) box11663_11_gram121 box11663_11_gram122
private theorem box11663_11_gram120_checked : box11663_11_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram120_run box11663_11_gram120_left_eq box11663_11_gram120_right_eq box11663_11_gram121_checked box11663_11_gram122_checked

private def box11663_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram119_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8))).map Grid.toRows)
private def box11663_11_gram123_run0 : Option (Grid 12) := box11663_11_gram123_run0Rows.map Grid.ofRows
private theorem box11663_11_gram123_run0_eq : (box11663_11_gram119_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8)) = box11663_11_gram123_run0 := by decide +kernel

private theorem box11663_11_gram123_run : box11663_11_gram119_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8) = box11663_11_gram123_run0 :=
  box11663_11_gram123_run0_eq

private def box11663_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram123_run0 0 0 0 11 (155259086594988) false).map Grid.toRows)
private def box11663_11_gram123_left : Option (Grid 12) := box11663_11_gram123_leftRows.map Grid.ofRows
private theorem box11663_11_gram123_left_eq : splitChild? row11663Orientation.signs box11663_11_gram123_run0 0 0 0 11 (155259086594988) false = box11663_11_gram123_left := by decide +kernel

private def box11663_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram123_run0 0 0 0 11 (155259086594988) true).map Grid.toRows)
private def box11663_11_gram123_right : Option (Grid 12) := box11663_11_gram123_rightRows.map Grid.ofRows
private theorem box11663_11_gram123_right_eq : splitChild? row11663Orientation.signs box11663_11_gram123_run0 0 0 0 11 (155259086594988) true = box11663_11_gram123_right := by decide +kernel

private def box11663_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram123_left.bind (run row11663Orientation.signs 32 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b84031432142104293813243618231403143919321213091b861b8619892b6218391328132613272b032b0b280b260213060b892b680b6603282b032b06170b26060b8619860b781b3b130))).map Grid.toRows)
private def box11663_11_gram124_run0 : Option (Grid 12) := box11663_11_gram124_run0Rows.map Grid.ofRows
private theorem box11663_11_gram124_run0_eq : (box11663_11_gram123_left.bind (run row11663Orientation.signs 32 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b84031432142104293813243618231403143919321213091b861b8619892b6218391328132613272b032b0b280b260213060b892b680b6603282b032b06170b26060b8619860b781b3b130)) = box11663_11_gram124_run0 := by decide +kernel

private def box11663_11_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram124_run0.bind (run row11663Orientation.signs 32 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b840314321421042938132))).map Grid.toRows)
private def box11663_11_gram124_run32 : Option (Grid 12) := box11663_11_gram124_run32Rows.map Grid.ofRows
private theorem box11663_11_gram124_run32_eq : (box11663_11_gram124_run0.bind (run row11663Orientation.signs 32 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b840314321421042938132)) = box11663_11_gram124_run32 := by decide +kernel

private def box11663_11_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram124_run32.bind (run row11663Orientation.signs 3 0x64b964324361))).map Grid.toRows)
private def box11663_11_gram124_run64 : Option (Grid 12) := box11663_11_gram124_run64Rows.map Grid.ofRows
private theorem box11663_11_gram124_run64_eq : (box11663_11_gram124_run32.bind (run row11663Orientation.signs 3 0x64b964324361)) = box11663_11_gram124_run64 := by decide +kernel

private theorem box11663_11_gram124_run : box11663_11_gram123_left.bind (run row11663Orientation.signs 67 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b84031432142104293813243618231403143919321213091b861b8619892b6218391328132613272b032b0b280b260213060b892b680b6603282b032b06170b26060b8619860b781b3b130) = box11663_11_gram124_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b84031432142104293813243618231403143919321213091b861b8619892b6218391328132613272b032b0b280b260213060b892b680b6603282b032b06170b26060b8619860b781b3b130 box11663_11_gram124_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b840314321421042938132 box11663_11_gram124_run32_eq (box11663_11_gram124_run64_eq))

private def box11663_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram124_run64 0 0 3 11 (105438220737364) false).map Grid.toRows)
private def box11663_11_gram124_left : Option (Grid 12) := box11663_11_gram124_leftRows.map Grid.ofRows
private theorem box11663_11_gram124_left_eq : splitChild? row11663Orientation.signs box11663_11_gram124_run64 0 0 3 11 (105438220737364) false = box11663_11_gram124_left := by decide +kernel

private def box11663_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram124_run64 0 0 3 11 (105438220737364) true).map Grid.toRows)
private def box11663_11_gram124_right : Option (Grid 12) := box11663_11_gram124_rightRows.map Grid.ofRows
private theorem box11663_11_gram124_right_eq : splitChild? row11663Orientation.signs box11663_11_gram124_run64 0 0 3 11 (105438220737364) true = box11663_11_gram124_right := by decide +kernel

private def box11663_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram124_left.bind (run row11663Orientation.signs 32 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b2864293904393826082813284318231403193214321b4302130421084b992b690b64293a2832183a0738132603240319321432132b0b280b4302130421021b892b682b6b28670b3403182b032b0b230b130))).map Grid.toRows)
private def box11663_11_gram125_run0 : Option (Grid 12) := box11663_11_gram125_run0Rows.map Grid.ofRows
private theorem box11663_11_gram125_run0_eq : (box11663_11_gram124_left.bind (run row11663Orientation.signs 32 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b2864293904393826082813284318231403193214321b4302130421084b992b690b64293a2832183a0738132603240319321432132b0b280b4302130421021b892b682b6b28670b3403182b032b0b230b130)) = box11663_11_gram125_run0 := by decide +kernel

private def box11663_11_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram125_run0.bind (run row11663Orientation.signs 32 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b28642939043938260828132843182314031))).map Grid.toRows)
private def box11663_11_gram125_run32 : Option (Grid 12) := box11663_11_gram125_run32Rows.map Grid.ofRows
private theorem box11663_11_gram125_run32_eq : (box11663_11_gram125_run0.bind (run row11663Orientation.signs 32 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b28642939043938260828132843182314031)) = box11663_11_gram125_run32 := by decide +kernel

private def box11663_11_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram125_run32.bind (run row11663Orientation.signs 3 0x6432432164b9))).map Grid.toRows)
private def box11663_11_gram125_run64 : Option (Grid 12) := box11663_11_gram125_run64Rows.map Grid.ofRows
private theorem box11663_11_gram125_run64_eq : (box11663_11_gram125_run32.bind (run row11663Orientation.signs 3 0x6432432164b9)) = box11663_11_gram125_run64 := by decide +kernel

private theorem box11663_11_gram125_run : box11663_11_gram124_left.bind (run row11663Orientation.signs 67 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b2864293904393826082813284318231403193214321b4302130421084b992b690b64293a2832183a0738132603240319321432132b0b280b4302130421021b892b682b6b28670b3403182b032b0b230b130) = box11663_11_gram125_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b2864293904393826082813284318231403193214321b4302130421084b992b690b64293a2832183a0738132603240319321432132b0b280b4302130421021b892b682b6b28670b3403182b032b0b230b130 box11663_11_gram125_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b28642939043938260828132843182314031 box11663_11_gram125_run32_eq (box11663_11_gram125_run64_eq))

def box11663_11_gram125 : Tree 12 := .close 67 0x6432432164b9b49842a56384a2544293a28321839382a4526432843132b0a490b4304320421084b964b9a0b8b49892b690b680b6b2864293904393826082813284318231403193214321b4302130421084b992b690b64293a2832183a0738132603240319321432132b0b280b4302130421021b892b682b6b28670b3403182b032b0b230b130
private theorem box11663_11_gram125_checked : box11663_11_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram125_run (by decide +kernel)

private def box11663_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram124_right.bind (run row11663Orientation.signs 32 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463b2637263406364328132613260324361403132b021304210a3b893b861b8a3b763b792b6b27672b3429364328132613276b143618231403132b0b430b1304210))).map Grid.toRows)
private def box11663_11_gram126_run0 : Option (Grid 12) := box11663_11_gram126_run0Rows.map Grid.ofRows
private theorem box11663_11_gram126_run0_eq : (box11663_11_gram124_right.bind (run row11663Orientation.signs 32 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463b2637263406364328132613260324361403132b021304210a3b893b861b8a3b763b792b6b27672b3429364328132613276b143618231403132b0b430b1304210)) = box11663_11_gram126_run0 := by decide +kernel

private def box11663_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram126_run0.bind (run row11663Orientation.signs 32 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463))).map Grid.toRows)
private def box11663_11_gram126_run32 : Option (Grid 12) := box11663_11_gram126_run32Rows.map Grid.ofRows
private theorem box11663_11_gram126_run32_eq : (box11663_11_gram126_run0.bind (run row11663Orientation.signs 32 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463)) = box11663_11_gram126_run32 := by decide +kernel

private def box11663_11_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram126_run32.bind (run row11663Orientation.signs 32 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263))).map Grid.toRows)
private def box11663_11_gram126_run64 : Option (Grid 12) := box11663_11_gram126_run64Rows.map Grid.ofRows
private theorem box11663_11_gram126_run64_eq : (box11663_11_gram126_run32.bind (run row11663Orientation.signs 32 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263)) = box11663_11_gram126_run64 := by decide +kernel

private def box11663_11_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram126_run64.bind (run row11663Orientation.signs 7 0x934243619241932132b0213091b8))).map Grid.toRows)
private def box11663_11_gram126_run96 : Option (Grid 12) := box11663_11_gram126_run96Rows.map Grid.ofRows
private theorem box11663_11_gram126_run96_eq : (box11663_11_gram126_run64.bind (run row11663Orientation.signs 7 0x934243619241932132b0213091b8)) = box11663_11_gram126_run96 := by decide +kernel

private theorem box11663_11_gram126_run : box11663_11_gram124_right.bind (run row11663Orientation.signs 103 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463b2637263406364328132613260324361403132b021304210a3b893b861b8a3b763b792b6b27672b3429364328132613276b143618231403132b0b430b1304210) = box11663_11_gram126_run96 :=
  run_from_eq row11663Orientation.signs 32 71 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463b2637263406364328132613260324361403132b021304210a3b893b861b8a3b763b792b6b27672b3429364328132613276b143618231403132b0b430b1304210 box11663_11_gram126_run0_eq (run_from_eq row11663Orientation.signs 32 39 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463 box11663_11_gram126_run32_eq (run_from_eq row11663Orientation.signs 32 7 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263 box11663_11_gram126_run64_eq (box11663_11_gram126_run96_eq)))

def box11663_11_gram126 : Tree 12 := .close 103 0x934243619241932132b0213091b861b892b6b28642a5a25464934293a4832183a27382438143a452934264328132613284319321432132b0213084b992b642a572b34293a4832183a273b463b263813243618431932132b0b430213084b961b892b672b36493b463b2636432813261324361823140319321402132b0b4302130421064b961b892b642932183b463b2637263406364328132613260324361403132b021304210a3b893b861b8a3b763b792b6b27672b3429364328132613276b143618231403132b0b430b1304210
private theorem box11663_11_gram126_checked : box11663_11_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram126_run (by decide +kernel)

def box11663_11_gram124 : Tree 12 := .split 67 0x64b9643243614031b430421064324361403140214210429364324361403143214210643240314321421064b940314321b430421040314321421061b84031432142104293813243618231403143919321213091b861b8619892b6218391328132613272b032b0b280b260213060b892b680b6603282b032b06170b26060b8619860b781b3b130 3 11 (105438220737364) box11663_11_gram125 box11663_11_gram126
private theorem box11663_11_gram124_checked : box11663_11_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram123_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram124_run box11663_11_gram124_left_eq box11663_11_gram124_right_eq box11663_11_gram125_checked box11663_11_gram126_checked

private def box11663_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram123_right.bind (run row11663Orientation.signs 15 0x31828132823121303210218332b0b280213082b681b3b26382b032b0b230))).map Grid.toRows)
private def box11663_11_gram127_run0 : Option (Grid 12) := box11663_11_gram127_run0Rows.map Grid.ofRows
private theorem box11663_11_gram127_run0_eq : (box11663_11_gram123_right.bind (run row11663Orientation.signs 15 0x31828132823121303210218332b0b280213082b681b3b26382b032b0b230)) = box11663_11_gram127_run0 := by decide +kernel

private theorem box11663_11_gram127_run : box11663_11_gram123_right.bind (run row11663Orientation.signs 15 0x31828132823121303210218332b0b280213082b681b3b26382b032b0b230) = box11663_11_gram127_run0 :=
  box11663_11_gram127_run0_eq

def box11663_11_gram127 : Tree 12 := .close 15 0x31828132823121303210218332b0b280213082b681b3b26382b032b0b230
private theorem box11663_11_gram127_checked : box11663_11_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram123_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram127_run (by decide +kernel)

def box11663_11_gram123 : Tree 12 := .split 4 0x64b996b8a3b893b8 0 11 (155259086594988) box11663_11_gram124 box11663_11_gram127
private theorem box11663_11_gram123_checked : box11663_11_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram123_run box11663_11_gram123_left_eq box11663_11_gram123_right_eq box11663_11_gram124_checked box11663_11_gram127_checked

def box11663_11_gram119 : Tree 12 := .split 6 0x63b776b370b3603232b0b130 8 11 (-92663385251509) box11663_11_gram120 box11663_11_gram123
private theorem box11663_11_gram119_checked : box11663_11_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram115_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram119_run box11663_11_gram119_left_eq box11663_11_gram119_right_eq box11663_11_gram120_checked box11663_11_gram123_checked

def box11663_11_gram115 : Tree 12 := .split 0 0x0 3 11 (94017899261326) box11663_11_gram116 box11663_11_gram119
private theorem box11663_11_gram115_checked : box11663_11_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram114_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram115_run box11663_11_gram115_left_eq box11663_11_gram115_right_eq box11663_11_gram116_checked box11663_11_gram119_checked

private def box11663_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram114_right.bind (run row11663Orientation.signs 2 0x32b0b230))).map Grid.toRows)
private def box11663_11_gram128_run0 : Option (Grid 12) := box11663_11_gram128_run0Rows.map Grid.ofRows
private theorem box11663_11_gram128_run0_eq : (box11663_11_gram114_right.bind (run row11663Orientation.signs 2 0x32b0b230)) = box11663_11_gram128_run0 := by decide +kernel

private theorem box11663_11_gram128_run : box11663_11_gram114_right.bind (run row11663Orientation.signs 2 0x32b0b230) = box11663_11_gram128_run0 :=
  box11663_11_gram128_run0_eq

private def box11663_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram128_run0 0 0 3 11 (94017899261326) false).map Grid.toRows)
private def box11663_11_gram128_left : Option (Grid 12) := box11663_11_gram128_leftRows.map Grid.ofRows
private theorem box11663_11_gram128_left_eq : splitChild? row11663Orientation.signs box11663_11_gram128_run0 0 0 3 11 (94017899261326) false = box11663_11_gram128_left := by decide +kernel

private def box11663_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram128_run0 0 0 3 11 (94017899261326) true).map Grid.toRows)
private def box11663_11_gram128_right : Option (Grid 12) := box11663_11_gram128_rightRows.map Grid.ofRows
private theorem box11663_11_gram128_right_eq : splitChild? row11663Orientation.signs box11663_11_gram128_run0 0 0 3 11 (94017899261326) true = box11663_11_gram128_right := by decide +kernel

private def box11663_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram128_left.bind (run row11663Orientation.signs 9 0xb32032b6b26332b0b23032b6b23032b0b230))).map Grid.toRows)
private def box11663_11_gram129_run0 : Option (Grid 12) := box11663_11_gram129_run0Rows.map Grid.ofRows
private theorem box11663_11_gram129_run0_eq : (box11663_11_gram128_left.bind (run row11663Orientation.signs 9 0xb32032b6b26332b0b23032b6b23032b0b230)) = box11663_11_gram129_run0 := by decide +kernel

private theorem box11663_11_gram129_run : box11663_11_gram128_left.bind (run row11663Orientation.signs 9 0xb32032b6b26332b0b23032b6b23032b0b230) = box11663_11_gram129_run0 :=
  box11663_11_gram129_run0_eq

def box11663_11_gram129 : Tree 12 := .close 9 0xb32032b6b26332b0b23032b6b23032b0b230
private theorem box11663_11_gram129_checked : box11663_11_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram128_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram129_run (by decide +kernel)

private def box11663_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram128_right.bind (run row11663Orientation.signs 11 0x213082b6b23072b632b0b23063b787b370b332b0b130))).map Grid.toRows)
private def box11663_11_gram130_run0 : Option (Grid 12) := box11663_11_gram130_run0Rows.map Grid.ofRows
private theorem box11663_11_gram130_run0_eq : (box11663_11_gram128_right.bind (run row11663Orientation.signs 11 0x213082b6b23072b632b0b23063b787b370b332b0b130)) = box11663_11_gram130_run0 := by decide +kernel

private theorem box11663_11_gram130_run : box11663_11_gram128_right.bind (run row11663Orientation.signs 11 0x213082b6b23072b632b0b23063b787b370b332b0b130) = box11663_11_gram130_run0 :=
  box11663_11_gram130_run0_eq

private def box11663_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram130_run0 0 0 8 11 (-92663385251509) false).map Grid.toRows)
private def box11663_11_gram130_left : Option (Grid 12) := box11663_11_gram130_leftRows.map Grid.ofRows
private theorem box11663_11_gram130_left_eq : splitChild? row11663Orientation.signs box11663_11_gram130_run0 0 0 8 11 (-92663385251509) false = box11663_11_gram130_left := by decide +kernel

private def box11663_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram130_run0 0 0 8 11 (-92663385251509) true).map Grid.toRows)
private def box11663_11_gram130_right : Option (Grid 12) := box11663_11_gram130_rightRows.map Grid.ofRows
private theorem box11663_11_gram130_right_eq : splitChild? row11663Orientation.signs box11663_11_gram130_run0 0 0 8 11 (-92663385251509) true = box11663_11_gram130_right := by decide +kernel

private def box11663_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram130_left.bind (run row11663Orientation.signs 6 0x312021833210218382b681b3))).map Grid.toRows)
private def box11663_11_gram131_run0 : Option (Grid 12) := box11663_11_gram131_run0Rows.map Grid.ofRows
private theorem box11663_11_gram131_run0_eq : (box11663_11_gram130_left.bind (run row11663Orientation.signs 6 0x312021833210218382b681b3)) = box11663_11_gram131_run0 := by decide +kernel

private theorem box11663_11_gram131_run : box11663_11_gram130_left.bind (run row11663Orientation.signs 6 0x312021833210218382b681b3) = box11663_11_gram131_run0 :=
  box11663_11_gram131_run0_eq

def box11663_11_gram131 : Tree 12 := .close 6 0x312021833210218382b681b3
private theorem box11663_11_gram131_checked : box11663_11_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram131_run (by decide +kernel)

private theorem box11663_11_gram132_run : box11663_11_gram130_right.bind (run row11663Orientation.signs 0 0x0) = box11663_11_gram130_right :=
  run_from_zero row11663Orientation.signs 0 box11663_11_gram130_right

private def box11663_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram130_right 0 0 0 11 (190567104879467) false).map Grid.toRows)
private def box11663_11_gram132_left : Option (Grid 12) := box11663_11_gram132_leftRows.map Grid.ofRows
private theorem box11663_11_gram132_left_eq : splitChild? row11663Orientation.signs box11663_11_gram130_right 0 0 0 11 (190567104879467) false = box11663_11_gram132_left := by decide +kernel

private def box11663_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_11_gram130_right 0 0 0 11 (190567104879467) true).map Grid.toRows)
private def box11663_11_gram132_right : Option (Grid 12) := box11663_11_gram132_rightRows.map Grid.ofRows
private theorem box11663_11_gram132_right_eq : splitChild? row11663Orientation.signs box11663_11_gram130_right 0 0 0 11 (190567104879467) true = box11663_11_gram132_right := by decide +kernel

private def box11663_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram132_left.bind (run row11663Orientation.signs 19 0x3120218782b672b672b387b28732813282b072b032b0b280b230213082b681b370b3b26332b0))).map Grid.toRows)
private def box11663_11_gram133_run0 : Option (Grid 12) := box11663_11_gram133_run0Rows.map Grid.ofRows
private theorem box11663_11_gram133_run0_eq : (box11663_11_gram132_left.bind (run row11663Orientation.signs 19 0x3120218782b672b672b387b28732813282b072b032b0b280b230213082b681b370b3b26332b0)) = box11663_11_gram133_run0 := by decide +kernel

private theorem box11663_11_gram133_run : box11663_11_gram132_left.bind (run row11663Orientation.signs 19 0x3120218782b672b672b387b28732813282b072b032b0b280b230213082b681b370b3b26332b0) = box11663_11_gram133_run0 :=
  box11663_11_gram133_run0_eq

def box11663_11_gram133 : Tree 12 := .close 19 0x3120218782b672b672b387b28732813282b072b032b0b280b230213082b681b370b3b26332b0
private theorem box11663_11_gram133_checked : box11663_11_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram132_left = true :=
  Tree.checkToFrom_close_eq box11663_11_gram133_run (by decide +kernel)

private def box11663_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram132_right.bind (run row11663Orientation.signs 24 0x318281728732713272b18231872172b032b0b280b23021308120321082b672b62183b2638172873272b032b0b230b130))).map Grid.toRows)
private def box11663_11_gram134_run0 : Option (Grid 12) := box11663_11_gram134_run0Rows.map Grid.ofRows
private theorem box11663_11_gram134_run0_eq : (box11663_11_gram132_right.bind (run row11663Orientation.signs 24 0x318281728732713272b18231872172b032b0b280b23021308120321082b672b62183b2638172873272b032b0b230b130)) = box11663_11_gram134_run0 := by decide +kernel

private theorem box11663_11_gram134_run : box11663_11_gram132_right.bind (run row11663Orientation.signs 24 0x318281728732713272b18231872172b032b0b280b23021308120321082b672b62183b2638172873272b032b0b230b130) = box11663_11_gram134_run0 :=
  box11663_11_gram134_run0_eq

def box11663_11_gram134 : Tree 12 := .close 24 0x318281728732713272b18231872172b032b0b280b23021308120321082b672b62183b2638172873272b032b0b230b130
private theorem box11663_11_gram134_checked : box11663_11_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram134_run (by decide +kernel)

def box11663_11_gram132 : Tree 12 := .split 0 0x0 0 11 (190567104879467) box11663_11_gram133 box11663_11_gram134
private theorem box11663_11_gram132_checked : box11663_11_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram130_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram132_run box11663_11_gram132_left_eq box11663_11_gram132_right_eq box11663_11_gram133_checked box11663_11_gram134_checked

def box11663_11_gram130 : Tree 12 := .split 11 0x213082b6b23072b632b0b23063b787b370b332b0b130 8 11 (-92663385251509) box11663_11_gram131 box11663_11_gram132
private theorem box11663_11_gram130_checked : box11663_11_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram128_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram130_run box11663_11_gram130_left_eq box11663_11_gram130_right_eq box11663_11_gram131_checked box11663_11_gram132_checked

def box11663_11_gram128 : Tree 12 := .split 2 0x32b0b230 3 11 (94017899261326) box11663_11_gram129 box11663_11_gram130
private theorem box11663_11_gram128_checked : box11663_11_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram114_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram128_run box11663_11_gram128_left_eq box11663_11_gram128_right_eq box11663_11_gram129_checked box11663_11_gram130_checked

def box11663_11_gram114 : Tree 12 := .split 1 0x82b6 0 11 (172913095737228) box11663_11_gram115 box11663_11_gram128
private theorem box11663_11_gram114_checked : box11663_11_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram114_run box11663_11_gram114_left_eq box11663_11_gram114_right_eq box11663_11_gram115_checked box11663_11_gram128_checked

private def box11663_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_11_gram113_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_11_gram135_run0 : Option (Grid 12) := box11663_11_gram135_run0Rows.map Grid.ofRows
private theorem box11663_11_gram135_run0_eq : (box11663_11_gram113_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8)) = box11663_11_gram135_run0 := by decide +kernel

private theorem box11663_11_gram135_run : box11663_11_gram113_right.bind (run row11663Orientation.signs 5 0x96b8b89696b8b89696b8) = box11663_11_gram135_run0 :=
  box11663_11_gram135_run0_eq

def box11663_11_gram135 : Tree 12 := .close 5 0x96b8b89696b8b89696b8
private theorem box11663_11_gram135_checked : box11663_11_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box11663_11_gram135_run (by decide +kernel)

def box11663_11_gram113 : Tree 12 := .split 0 0x0 8 11 (-70274246969372) box11663_11_gram114 box11663_11_gram135
private theorem box11663_11_gram113_checked : box11663_11_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram113_run box11663_11_gram113_left_eq box11663_11_gram113_right_eq box11663_11_gram114_checked box11663_11_gram135_checked

def box11663_11_gram107 : Tree 12 := .split 1 0xb230 3 11 (71177256309250) box11663_11_gram108 box11663_11_gram113
theorem box11663_11_gram107_checked : box11663_11_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram107_run box11663_11_gram107_left_eq box11663_11_gram107_right_eq box11663_11_gram108_checked box11663_11_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
