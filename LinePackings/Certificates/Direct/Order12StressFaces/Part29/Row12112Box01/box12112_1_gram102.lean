module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram101_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_1_gram102_run0 : Option (Grid 12) := box12112_1_gram102_run0Rows.map Grid.ofRows
private theorem box12112_1_gram102_run0_eq : (box12112_1_gram101_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_1_gram102_run0 := by decide +kernel

private theorem box12112_1_gram102_run : box12112_1_gram101_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_1_gram102_run0 :=
  box12112_1_gram102_run0_eq

private def box12112_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram102_run0 0 0 2 8 (-180405787128448) false).map Grid.toRows)
private def box12112_1_gram102_left : Option (Grid 12) := box12112_1_gram102_leftRows.map Grid.ofRows
private theorem box12112_1_gram102_left_eq : splitChild? row12112Orientation.signs box12112_1_gram102_run0 0 0 2 8 (-180405787128448) false = box12112_1_gram102_left := by decide +kernel

private def box12112_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram102_run0 0 0 2 8 (-180405787128448) true).map Grid.toRows)
private def box12112_1_gram102_right : Option (Grid 12) := box12112_1_gram102_rightRows.map Grid.ofRows
private theorem box12112_1_gram102_right_eq : splitChild? row12112Orientation.signs box12112_1_gram102_run0 0 0 2 8 (-180405787128448) true = box12112_1_gram102_right := by decide +kernel

private def box12112_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram102_left.bind (run row12112Orientation.signs 32 0x907190319076936591839582653281327032328021309285728593659065728395829286928575638653958290626052653280326032328092857683508286328032))).map Grid.toRows)
private def box12112_1_gram103_run0 : Option (Grid 12) := box12112_1_gram103_run0Rows.map Grid.ofRows
private theorem box12112_1_gram103_run0_eq : (box12112_1_gram102_left.bind (run row12112Orientation.signs 32 0x907190319076936591839582653281327032328021309285728593659065728395829286928575638653958290626052653280326032328092857683508286328032)) = box12112_1_gram103_run0 := by decide +kernel

private def box12112_1_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram103_run0.bind (run row12112Orientation.signs 1 0x9071))).map Grid.toRows)
private def box12112_1_gram103_run32 : Option (Grid 12) := box12112_1_gram103_run32Rows.map Grid.ofRows
private theorem box12112_1_gram103_run32_eq : (box12112_1_gram103_run0.bind (run row12112Orientation.signs 1 0x9071)) = box12112_1_gram103_run32 := by decide +kernel

private theorem box12112_1_gram103_run : box12112_1_gram102_left.bind (run row12112Orientation.signs 33 0x907190319076936591839582653281327032328021309285728593659065728395829286928575638653958290626052653280326032328092857683508286328032) = box12112_1_gram103_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x907190319076936591839582653281327032328021309285728593659065728395829286928575638653958290626052653280326032328092857683508286328032 box12112_1_gram103_run0_eq (box12112_1_gram103_run32_eq)

private def box12112_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram103_run32 0 0 2 3 (29272451486638) false).map Grid.toRows)
private def box12112_1_gram103_left : Option (Grid 12) := box12112_1_gram103_leftRows.map Grid.ofRows
private theorem box12112_1_gram103_left_eq : splitChild? row12112Orientation.signs box12112_1_gram103_run32 0 0 2 3 (29272451486638) false = box12112_1_gram103_left := by decide +kernel

private def box12112_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram103_run32 0 0 2 3 (29272451486638) true).map Grid.toRows)
private def box12112_1_gram103_right : Option (Grid 12) := box12112_1_gram103_rightRows.map Grid.ofRows
private theorem box12112_1_gram103_right_eq : splitChild? row12112Orientation.signs box12112_1_gram103_run32 0 0 2 3 (29272451486638) true = box12112_1_gram103_right := by decide +kernel

private def box12112_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram103_left.bind (run row12112Orientation.signs 32 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031758043986197957691767695936581937632753265327132703295804210907672857085936572835382b3725062753265328132613280327032603295802130))).map Grid.toRows)
private def box12112_1_gram104_run0 : Option (Grid 12) := box12112_1_gram104_run0Rows.map Grid.ofRows
private theorem box12112_1_gram104_run0_eq : (box12112_1_gram103_left.bind (run row12112Orientation.signs 32 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031758043986197957691767695936581937632753265327132703295804210907672857085936572835382b3725062753265328132613280327032603295802130)) = box12112_1_gram104_run0 := by decide +kernel

private def box12112_1_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram104_run0.bind (run row12112Orientation.signs 23 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031))).map Grid.toRows)
private def box12112_1_gram104_run32 : Option (Grid 12) := box12112_1_gram104_run32Rows.map Grid.ofRows
private theorem box12112_1_gram104_run32_eq : (box12112_1_gram104_run0.bind (run row12112Orientation.signs 23 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031)) = box12112_1_gram104_run32 := by decide +kernel

private theorem box12112_1_gram104_run : box12112_1_gram103_left.bind (run row12112Orientation.signs 55 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031758043986197957691767695936581937632753265327132703295804210907672857085936572835382b3725062753265328132613280327032603295802130) = box12112_1_gram104_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031758043986197957691767695936581937632753265327132703295804210907672857085936572835382b3725062753265328132613280327032603295802130 box12112_1_gram104_run0_eq (box12112_1_gram104_run32_eq)

def box12112_1_gram104 : Tree 12 := .close 55 0xb4a5b5a4b563b4635463b4326491648143618490428061978196b376b27691767695906597838491439190714031758043986197957691767695936581937632753265327132703295804210907672857085936572835382b3725062753265328132613280327032603295802130
private theorem box12112_1_gram104_checked : box12112_1_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram103_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram104_run (by decide +kernel)

private def box12112_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram103_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_1_gram105_run0 : Option (Grid 12) := box12112_1_gram105_run0Rows.map Grid.ofRows
private theorem box12112_1_gram105_run0_eq : (box12112_1_gram103_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_1_gram105_run0 := by decide +kernel

private theorem box12112_1_gram105_run : box12112_1_gram103_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_1_gram105_run0 :=
  box12112_1_gram105_run0_eq

def box12112_1_gram105 : Tree 12 := .close 1 0x8032
private theorem box12112_1_gram105_checked : box12112_1_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram105_run (by decide +kernel)

def box12112_1_gram103 : Tree 12 := .split 33 0x907190319076936591839582653281327032328021309285728593659065728395829286928575638653958290626052653280326032328092857683508286328032 2 3 (29272451486638) box12112_1_gram104 box12112_1_gram105
private theorem box12112_1_gram103_checked : box12112_1_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram103_run box12112_1_gram103_left_eq box12112_1_gram103_right_eq box12112_1_gram104_checked box12112_1_gram105_checked

private def box12112_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram102_right.bind (run row12112Orientation.signs 1 0x5082))).map Grid.toRows)
private def box12112_1_gram106_run0 : Option (Grid 12) := box12112_1_gram106_run0Rows.map Grid.ofRows
private theorem box12112_1_gram106_run0_eq : (box12112_1_gram102_right.bind (run row12112Orientation.signs 1 0x5082)) = box12112_1_gram106_run0 := by decide +kernel

private theorem box12112_1_gram106_run : box12112_1_gram102_right.bind (run row12112Orientation.signs 1 0x5082) = box12112_1_gram106_run0 :=
  box12112_1_gram106_run0_eq

private def box12112_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram106_run0 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram106_left : Option (Grid 12) := box12112_1_gram106_leftRows.map Grid.ofRows
private theorem box12112_1_gram106_left_eq : splitChild? row12112Orientation.signs box12112_1_gram106_run0 0 0 2 3 (29931728633646) false = box12112_1_gram106_left := by decide +kernel

private def box12112_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram106_run0 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram106_right : Option (Grid 12) := box12112_1_gram106_rightRows.map Grid.ofRows
private theorem box12112_1_gram106_right_eq : splitChild? row12112Orientation.signs box12112_1_gram106_run0 0 0 2 3 (29931728633646) true = box12112_1_gram106_right := by decide +kernel

private def box12112_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram106_left.bind (run row12112Orientation.signs 15 0x728575327285753272857532513242107285728375635162653261322130))).map Grid.toRows)
private def box12112_1_gram107_run0 : Option (Grid 12) := box12112_1_gram107_run0Rows.map Grid.ofRows
private theorem box12112_1_gram107_run0_eq : (box12112_1_gram106_left.bind (run row12112Orientation.signs 15 0x728575327285753272857532513242107285728375635162653261322130)) = box12112_1_gram107_run0 := by decide +kernel

private theorem box12112_1_gram107_run : box12112_1_gram106_left.bind (run row12112Orientation.signs 15 0x728575327285753272857532513242107285728375635162653261322130) = box12112_1_gram107_run0 :=
  box12112_1_gram107_run0_eq

private def box12112_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram107_run0 0 0 3 6 (-26569581703539) false).map Grid.toRows)
private def box12112_1_gram107_left : Option (Grid 12) := box12112_1_gram107_leftRows.map Grid.ofRows
private theorem box12112_1_gram107_left_eq : splitChild? row12112Orientation.signs box12112_1_gram107_run0 0 0 3 6 (-26569581703539) false = box12112_1_gram107_left := by decide +kernel

private def box12112_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram107_run0 0 0 3 6 (-26569581703539) true).map Grid.toRows)
private def box12112_1_gram107_right : Option (Grid 12) := box12112_1_gram107_rightRows.map Grid.ofRows
private theorem box12112_1_gram107_right_eq : splitChild? row12112Orientation.signs box12112_1_gram107_run0 0 0 3 6 (-26569581703539) true = box12112_1_gram107_right := by decide +kernel

private def box12112_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram107_left.bind (run row12112Orientation.signs 2 0x51636132))).map Grid.toRows)
private def box12112_1_gram108_run0 : Option (Grid 12) := box12112_1_gram108_run0Rows.map Grid.ofRows
private theorem box12112_1_gram108_run0_eq : (box12112_1_gram107_left.bind (run row12112Orientation.signs 2 0x51636132)) = box12112_1_gram108_run0 := by decide +kernel

private theorem box12112_1_gram108_run : box12112_1_gram107_left.bind (run row12112Orientation.signs 2 0x51636132) = box12112_1_gram108_run0 :=
  box12112_1_gram108_run0_eq

private def box12112_1_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram108_run0 0 0 2 8 (-168530021169949) false).map Grid.toRows)
private def box12112_1_gram108_left : Option (Grid 12) := box12112_1_gram108_leftRows.map Grid.ofRows
private theorem box12112_1_gram108_left_eq : splitChild? row12112Orientation.signs box12112_1_gram108_run0 0 0 2 8 (-168530021169949) false = box12112_1_gram108_left := by decide +kernel

private def box12112_1_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram108_run0 0 0 2 8 (-168530021169949) true).map Grid.toRows)
private def box12112_1_gram108_right : Option (Grid 12) := box12112_1_gram108_rightRows.map Grid.ofRows
private theorem box12112_1_gram108_right_eq : splitChild? row12112Orientation.signs box12112_1_gram108_run0 0 0 2 8 (-168530021169949) true = box12112_1_gram108_right := by decide +kernel

private def box12112_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram108_left.bind (run row12112Orientation.signs 8 0x71327285917275329286728386528632))).map Grid.toRows)
private def box12112_1_gram109_run0 : Option (Grid 12) := box12112_1_gram109_run0Rows.map Grid.ofRows
private theorem box12112_1_gram109_run0_eq : (box12112_1_gram108_left.bind (run row12112Orientation.signs 8 0x71327285917275329286728386528632)) = box12112_1_gram109_run0 := by decide +kernel

private theorem box12112_1_gram109_run : box12112_1_gram108_left.bind (run row12112Orientation.signs 8 0x71327285917275329286728386528632) = box12112_1_gram109_run0 :=
  box12112_1_gram109_run0_eq

private def box12112_1_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram109_run0 0 0 2 3 (22038396171554) false).map Grid.toRows)
private def box12112_1_gram109_left : Option (Grid 12) := box12112_1_gram109_leftRows.map Grid.ofRows
private theorem box12112_1_gram109_left_eq : splitChild? row12112Orientation.signs box12112_1_gram109_run0 0 0 2 3 (22038396171554) false = box12112_1_gram109_left := by decide +kernel

private def box12112_1_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram109_run0 0 0 2 3 (22038396171554) true).map Grid.toRows)
private def box12112_1_gram109_right : Option (Grid 12) := box12112_1_gram109_rightRows.map Grid.ofRows
private theorem box12112_1_gram109_right_eq : splitChild? row12112Orientation.signs box12112_1_gram109_run0 0 0 2 3 (22038396171554) true = box12112_1_gram109_right := by decide +kernel

private def box12112_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram109_left.bind (run row12112Orientation.signs 18 0x329692868693936292719286917672859783768372839362865275326532713292712130))).map Grid.toRows)
private def box12112_1_gram110_run0 : Option (Grid 12) := box12112_1_gram110_run0Rows.map Grid.ofRows
private theorem box12112_1_gram110_run0_eq : (box12112_1_gram109_left.bind (run row12112Orientation.signs 18 0x329692868693936292719286917672859783768372839362865275326532713292712130)) = box12112_1_gram110_run0 := by decide +kernel

private theorem box12112_1_gram110_run : box12112_1_gram109_left.bind (run row12112Orientation.signs 18 0x329692868693936292719286917672859783768372839362865275326532713292712130) = box12112_1_gram110_run0 :=
  box12112_1_gram110_run0_eq

def box12112_1_gram110 : Tree 12 := .close 18 0x329692868693936292719286917672859783768372839362865275326532713292712130
private theorem box12112_1_gram110_checked : box12112_1_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram109_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram110_run (by decide +kernel)

private def box12112_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram109_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_1_gram111_run0 : Option (Grid 12) := box12112_1_gram111_run0Rows.map Grid.ofRows
private theorem box12112_1_gram111_run0_eq : (box12112_1_gram109_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_1_gram111_run0 := by decide +kernel

private theorem box12112_1_gram111_run : box12112_1_gram109_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_1_gram111_run0 :=
  box12112_1_gram111_run0_eq

def box12112_1_gram111 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_1_gram111_checked : box12112_1_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram109_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram111_run (by decide +kernel)

def box12112_1_gram109 : Tree 12 := .split 8 0x71327285917275329286728386528632 2 3 (22038396171554) box12112_1_gram110 box12112_1_gram111
private theorem box12112_1_gram109_checked : box12112_1_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram109_run box12112_1_gram109_left_eq box12112_1_gram109_right_eq box12112_1_gram110_checked box12112_1_gram111_checked

private def box12112_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram108_right.bind (run row12112Orientation.signs 27 0x54bab372b532b263b372b263b372b263b372b263b372b263b372b263b372b173b263b3729172b2639286b37676838632713272838652))).map Grid.toRows)
private def box12112_1_gram112_run0 : Option (Grid 12) := box12112_1_gram112_run0Rows.map Grid.ofRows
private theorem box12112_1_gram112_run0_eq : (box12112_1_gram108_right.bind (run row12112Orientation.signs 27 0x54bab372b532b263b372b263b372b263b372b263b372b263b372b263b372b173b263b3729172b2639286b37676838632713272838652)) = box12112_1_gram112_run0 := by decide +kernel

private theorem box12112_1_gram112_run : box12112_1_gram108_right.bind (run row12112Orientation.signs 27 0x54bab372b532b263b372b263b372b263b372b263b372b263b372b263b372b173b263b3729172b2639286b37676838632713272838652) = box12112_1_gram112_run0 :=
  box12112_1_gram112_run0_eq

private def box12112_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram112_run0 0 0 2 3 (22038396171554) false).map Grid.toRows)
private def box12112_1_gram112_left : Option (Grid 12) := box12112_1_gram112_leftRows.map Grid.ofRows
private theorem box12112_1_gram112_left_eq : splitChild? row12112Orientation.signs box12112_1_gram112_run0 0 0 2 3 (22038396171554) false = box12112_1_gram112_left := by decide +kernel

private def box12112_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram112_run0 0 0 2 3 (22038396171554) true).map Grid.toRows)
private def box12112_1_gram112_right : Option (Grid 12) := box12112_1_gram112_rightRows.map Grid.ofRows
private theorem box12112_1_gram112_right_eq : splitChild? row12112Orientation.signs box12112_1_gram112_run0 0 0 2 3 (22038396171554) true = box12112_1_gram112_right := by decide +kernel

private def box12112_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram112_left.bind (run row12112Orientation.signs 31 0xb194b962b432b13242b14251421054ba9286b1a5a194b98392839183b873b263816351635382b37293628632b5326532b432b13261325132927142512130))).map Grid.toRows)
private def box12112_1_gram113_run0 : Option (Grid 12) := box12112_1_gram113_run0Rows.map Grid.ofRows
private theorem box12112_1_gram113_run0_eq : (box12112_1_gram112_left.bind (run row12112Orientation.signs 31 0xb194b962b432b13242b14251421054ba9286b1a5a194b98392839183b873b263816351635382b37293628632b5326532b432b13261325132927142512130)) = box12112_1_gram113_run0 := by decide +kernel

private theorem box12112_1_gram113_run : box12112_1_gram112_left.bind (run row12112Orientation.signs 31 0xb194b962b432b13242b14251421054ba9286b1a5a194b98392839183b873b263816351635382b37293628632b5326532b432b13261325132927142512130) = box12112_1_gram113_run0 :=
  box12112_1_gram113_run0_eq

def box12112_1_gram113 : Tree 12 := .close 31 0xb194b962b432b13242b14251421054ba9286b1a5a194b98392839183b873b263816351635382b37293628632b5326532b432b13261325132927142512130
private theorem box12112_1_gram113_checked : box12112_1_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram113_run (by decide +kernel)

private def box12112_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram112_right.bind (run row12112Orientation.signs 6 0xb1a5a1949172b13251322130))).map Grid.toRows)
private def box12112_1_gram114_run0 : Option (Grid 12) := box12112_1_gram114_run0Rows.map Grid.ofRows
private theorem box12112_1_gram114_run0_eq : (box12112_1_gram112_right.bind (run row12112Orientation.signs 6 0xb1a5a1949172b13251322130)) = box12112_1_gram114_run0 := by decide +kernel

private theorem box12112_1_gram114_run : box12112_1_gram112_right.bind (run row12112Orientation.signs 6 0xb1a5a1949172b13251322130) = box12112_1_gram114_run0 :=
  box12112_1_gram114_run0_eq

def box12112_1_gram114 : Tree 12 := .close 6 0xb1a5a1949172b13251322130
private theorem box12112_1_gram114_checked : box12112_1_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram114_run (by decide +kernel)

def box12112_1_gram112 : Tree 12 := .split 27 0x54bab372b532b263b372b263b372b263b372b263b372b263b372b263b372b173b263b3729172b2639286b37676838632713272838652 2 3 (22038396171554) box12112_1_gram113 box12112_1_gram114
private theorem box12112_1_gram112_checked : box12112_1_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram108_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram112_run box12112_1_gram112_left_eq box12112_1_gram112_right_eq box12112_1_gram113_checked box12112_1_gram114_checked

def box12112_1_gram108 : Tree 12 := .split 2 0x51636132 2 8 (-168530021169949) box12112_1_gram109 box12112_1_gram112
private theorem box12112_1_gram108_checked : box12112_1_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram107_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram108_run box12112_1_gram108_left_eq box12112_1_gram108_right_eq box12112_1_gram109_checked box12112_1_gram112_checked

private def box12112_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram107_right.bind (run row12112Orientation.signs 5 0x51635063763265326132))).map Grid.toRows)
private def box12112_1_gram115_run0 : Option (Grid 12) := box12112_1_gram115_run0Rows.map Grid.ofRows
private theorem box12112_1_gram115_run0_eq : (box12112_1_gram107_right.bind (run row12112Orientation.signs 5 0x51635063763265326132)) = box12112_1_gram115_run0 := by decide +kernel

private theorem box12112_1_gram115_run : box12112_1_gram107_right.bind (run row12112Orientation.signs 5 0x51635063763265326132) = box12112_1_gram115_run0 :=
  box12112_1_gram115_run0_eq

private def box12112_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram115_run0 0 0 2 8 (-168530021169949) false).map Grid.toRows)
private def box12112_1_gram115_left : Option (Grid 12) := box12112_1_gram115_leftRows.map Grid.ofRows
private theorem box12112_1_gram115_left_eq : splitChild? row12112Orientation.signs box12112_1_gram115_run0 0 0 2 8 (-168530021169949) false = box12112_1_gram115_left := by decide +kernel

private def box12112_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram115_run0 0 0 2 8 (-168530021169949) true).map Grid.toRows)
private def box12112_1_gram115_right : Option (Grid 12) := box12112_1_gram115_rightRows.map Grid.ofRows
private theorem box12112_1_gram115_right_eq : splitChild? row12112Orientation.signs box12112_1_gram115_run0 0 0 2 8 (-168530021169949) true = box12112_1_gram115_right := by decide +kernel

private def box12112_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram115_left.bind (run row12112Orientation.signs 32 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba9365b563b2639582b3729271b263b3727132b263b3727285b263b3727532b263b3727285b263b37275327285b26375329286b376768372838163508286528632))).map Grid.toRows)
private def box12112_1_gram116_run0 : Option (Grid 12) := box12112_1_gram116_run0Rows.map Grid.ofRows
private theorem box12112_1_gram116_run0_eq : (box12112_1_gram115_left.bind (run row12112Orientation.signs 32 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba9365b563b2639582b3729271b263b3727132b263b3727285b263b3727532b263b3727285b263b37275327285b26375329286b376768372838163508286528632)) = box12112_1_gram116_run0 := by decide +kernel

private def box12112_1_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram116_run0.bind (run row12112Orientation.signs 32 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba))).map Grid.toRows)
private def box12112_1_gram116_run32 : Option (Grid 12) := box12112_1_gram116_run32Rows.map Grid.ofRows
private theorem box12112_1_gram116_run32_eq : (box12112_1_gram116_run0.bind (run row12112Orientation.signs 32 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba)) = box12112_1_gram116_run32 := by decide +kernel

private def box12112_1_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram116_run32.bind (run row12112Orientation.signs 8 0x429643656194645343b2b372b4329271))).map Grid.toRows)
private def box12112_1_gram116_run64 : Option (Grid 12) := box12112_1_gram116_run64Rows.map Grid.ofRows
private theorem box12112_1_gram116_run64_eq : (box12112_1_gram116_run32.bind (run row12112Orientation.signs 8 0x429643656194645343b2b372b4329271)) = box12112_1_gram116_run64 := by decide +kernel

private theorem box12112_1_gram116_run : box12112_1_gram115_left.bind (run row12112Orientation.signs 72 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba9365b563b2639582b3729271b263b3727132b263b3727285b263b3727532b263b3727285b263b37275327285b26375329286b376768372838163508286528632) = box12112_1_gram116_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba9365b563b2639582b3729271b263b3727132b263b3727285b263b3727532b263b3727285b263b37275327285b26375329286b376768372838163508286528632 box12112_1_gram116_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba box12112_1_gram116_run32_eq (box12112_1_gram116_run64_eq))

private def box12112_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram116_run64 0 0 2 3 (22038396171554) false).map Grid.toRows)
private def box12112_1_gram116_left : Option (Grid 12) := box12112_1_gram116_leftRows.map Grid.ofRows
private theorem box12112_1_gram116_left_eq : splitChild? row12112Orientation.signs box12112_1_gram116_run64 0 0 2 3 (22038396171554) false = box12112_1_gram116_left := by decide +kernel

private def box12112_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram116_run64 0 0 2 3 (22038396171554) true).map Grid.toRows)
private def box12112_1_gram116_right : Option (Grid 12) := box12112_1_gram116_rightRows.map Grid.ofRows
private theorem box12112_1_gram116_right_eq : splitChild? row12112Orientation.signs box12112_1_gram116_run64 0 0 2 3 (22038396171554) true = box12112_1_gram116_right := by decide +kernel

private def box12112_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram116_left.bind (run row12112Orientation.signs 7 0xb432436164314231432121304310))).map Grid.toRows)
private def box12112_1_gram117_run0 : Option (Grid 12) := box12112_1_gram117_run0Rows.map Grid.ofRows
private theorem box12112_1_gram117_run0_eq : (box12112_1_gram116_left.bind (run row12112Orientation.signs 7 0xb432436164314231432121304310)) = box12112_1_gram117_run0 := by decide +kernel

private theorem box12112_1_gram117_run : box12112_1_gram116_left.bind (run row12112Orientation.signs 7 0xb432436164314231432121304310) = box12112_1_gram117_run0 :=
  box12112_1_gram117_run0_eq

def box12112_1_gram117 : Tree 12 := .close 7 0xb432436164314231432121304310
private theorem box12112_1_gram117_checked : box12112_1_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram117_run (by decide +kernel)

private def box12112_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram116_right.bind (run row12112Orientation.signs 4 0x6432423143212130))).map Grid.toRows)
private def box12112_1_gram118_run0 : Option (Grid 12) := box12112_1_gram118_run0Rows.map Grid.ofRows
private theorem box12112_1_gram118_run0_eq : (box12112_1_gram116_right.bind (run row12112Orientation.signs 4 0x6432423143212130)) = box12112_1_gram118_run0 := by decide +kernel

private theorem box12112_1_gram118_run : box12112_1_gram116_right.bind (run row12112Orientation.signs 4 0x6432423143212130) = box12112_1_gram118_run0 :=
  box12112_1_gram118_run0_eq

def box12112_1_gram118 : Tree 12 := .close 4 0x6432423143212130
private theorem box12112_1_gram118_checked : box12112_1_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram118_run (by decide +kernel)

def box12112_1_gram116 : Tree 12 := .split 72 0x429643656194645343b2b372b432927142514031431054ba9783b563b26343b2b372b43242514051431054ba9365b563b2639582b372b432927142514051431054ba97839183b563b263b372405154ba9365b563b2639582b3729271b263b3727132b263b3727285b263b3727532b263b3727285b263b37275327285b26375329286b376768372838163508286528632 2 3 (22038396171554) box12112_1_gram117 box12112_1_gram118
private theorem box12112_1_gram116_checked : box12112_1_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram115_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram116_run box12112_1_gram116_left_eq box12112_1_gram116_right_eq box12112_1_gram117_checked box12112_1_gram118_checked

private def box12112_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram115_right.bind (run row12112Orientation.signs 32 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031431054baa7b5a285b532b4324031b26343b2b372425154baa8b5b873b563b263b372b263b163b372b263b372b263b372917275327132b2767683728350828652))).map Grid.toRows)
private def box12112_1_gram119_run0 : Option (Grid 12) := box12112_1_gram119_run0Rows.map Grid.ofRows
private theorem box12112_1_gram119_run0_eq : (box12112_1_gram115_right.bind (run row12112Orientation.signs 32 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031431054baa7b5a285b532b4324031b26343b2b372425154baa8b5b873b563b263b372b263b163b372b263b372b263b372917275327132b2767683728350828652)) = box12112_1_gram119_run0 := by decide +kernel

private def box12112_1_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram119_run0.bind (run row12112Orientation.signs 15 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031))).map Grid.toRows)
private def box12112_1_gram119_run32 : Option (Grid 12) := box12112_1_gram119_run32Rows.map Grid.ofRows
private theorem box12112_1_gram119_run32_eq : (box12112_1_gram119_run0.bind (run row12112Orientation.signs 15 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031)) = box12112_1_gram119_run32 := by decide +kernel

private theorem box12112_1_gram119_run : box12112_1_gram115_right.bind (run row12112Orientation.signs 47 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031431054baa7b5a285b532b4324031b26343b2b372425154baa8b5b873b563b263b372b263b163b372b263b372b263b372917275327132b2767683728350828652) = box12112_1_gram119_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031431054baa7b5a285b532b4324031b26343b2b372425154baa8b5b873b563b263b372b263b163b372b263b372b263b372917275327132b2767683728350828652 box12112_1_gram119_run0_eq (box12112_1_gram119_run32_eq)

def box12112_1_gram119 : Tree 12 := .close 47 0x654164315410431054ba51bab1a46194645343b2a172b432b13242514031431054baa7b5a285b532b4324031b26343b2b372425154baa8b5b873b563b263b372b263b163b372b263b372b263b372917275327132b2767683728350828652
private theorem box12112_1_gram119_checked : box12112_1_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram119_run (by decide +kernel)

def box12112_1_gram115 : Tree 12 := .split 5 0x51635063763265326132 2 8 (-168530021169949) box12112_1_gram116 box12112_1_gram119
private theorem box12112_1_gram115_checked : box12112_1_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram107_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram115_run box12112_1_gram115_left_eq box12112_1_gram115_right_eq box12112_1_gram116_checked box12112_1_gram119_checked

def box12112_1_gram107 : Tree 12 := .split 15 0x728575327285753272857532513242107285728375635162653261322130 3 6 (-26569581703539) box12112_1_gram108 box12112_1_gram115
private theorem box12112_1_gram107_checked : box12112_1_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram106_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram107_run box12112_1_gram107_left_eq box12112_1_gram107_right_eq box12112_1_gram108_checked box12112_1_gram115_checked

private def box12112_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram106_right.bind (run row12112Orientation.signs 31 0x8096907160989065713270329071728595828052753270325032927190317521728391837263506386539362516286326532813261325132603292712130))).map Grid.toRows)
private def box12112_1_gram120_run0 : Option (Grid 12) := box12112_1_gram120_run0Rows.map Grid.ofRows
private theorem box12112_1_gram120_run0_eq : (box12112_1_gram106_right.bind (run row12112Orientation.signs 31 0x8096907160989065713270329071728595828052753270325032927190317521728391837263506386539362516286326532813261325132603292712130)) = box12112_1_gram120_run0 := by decide +kernel

private theorem box12112_1_gram120_run : box12112_1_gram106_right.bind (run row12112Orientation.signs 31 0x8096907160989065713270329071728595828052753270325032927190317521728391837263506386539362516286326532813261325132603292712130) = box12112_1_gram120_run0 :=
  box12112_1_gram120_run0_eq

def box12112_1_gram120 : Tree 12 := .close 31 0x8096907160989065713270329071728595828052753270325032927190317521728391837263506386539362516286326532813261325132603292712130
private theorem box12112_1_gram120_checked : box12112_1_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram120_run (by decide +kernel)

def box12112_1_gram106 : Tree 12 := .split 1 0x5082 2 3 (29931728633646) box12112_1_gram107 box12112_1_gram120
private theorem box12112_1_gram106_checked : box12112_1_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram106_run box12112_1_gram106_left_eq box12112_1_gram106_right_eq box12112_1_gram107_checked box12112_1_gram120_checked

def box12112_1_gram102 : Tree 12 := .split 2 0x76838632 2 8 (-180405787128448) box12112_1_gram103 box12112_1_gram106
theorem box12112_1_gram102_checked : box12112_1_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram102_run box12112_1_gram102_left_eq box12112_1_gram102_right_eq box12112_1_gram103_checked box12112_1_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
