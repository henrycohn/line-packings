module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram213_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_20_gram281_run0 : Option (Grid 12) := box12112_20_gram281_run0Rows.map Grid.ofRows
private theorem box12112_20_gram281_run0_eq : (box12112_20_gram213_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_20_gram281_run0 := by decide +kernel

private theorem box12112_20_gram281_run : box12112_20_gram213_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_20_gram281_run0 :=
  box12112_20_gram281_run0_eq

private def box12112_20_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram281_run0 0 0 3 6 (-6172800511338) false).map Grid.toRows)
private def box12112_20_gram281_left : Option (Grid 12) := box12112_20_gram281_leftRows.map Grid.ofRows
private theorem box12112_20_gram281_left_eq : splitChild? row12112Orientation.signs box12112_20_gram281_run0 0 0 3 6 (-6172800511338) false = box12112_20_gram281_left := by decide +kernel

private def box12112_20_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram281_run0 0 0 3 6 (-6172800511338) true).map Grid.toRows)
private def box12112_20_gram281_right : Option (Grid 12) := box12112_20_gram281_rightRows.map Grid.ofRows
private theorem box12112_20_gram281_right_eq : splitChild? row12112Orientation.signs box12112_20_gram281_run0 0 0 3 6 (-6172800511338) true = box12112_20_gram281_right := by decide +kernel

private def box12112_20_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram281_left.bind (run row12112Orientation.signs 8 0x93629271512086737263506365326032))).map Grid.toRows)
private def box12112_20_gram282_run0 : Option (Grid 12) := box12112_20_gram282_run0Rows.map Grid.ofRows
private theorem box12112_20_gram282_run0_eq : (box12112_20_gram281_left.bind (run row12112Orientation.signs 8 0x93629271512086737263506365326032)) = box12112_20_gram282_run0 := by decide +kernel

private theorem box12112_20_gram282_run : box12112_20_gram281_left.bind (run row12112Orientation.signs 8 0x93629271512086737263506365326032) = box12112_20_gram282_run0 :=
  box12112_20_gram282_run0_eq

private def box12112_20_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram282_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram282_left : Option (Grid 12) := box12112_20_gram282_leftRows.map Grid.ofRows
private theorem box12112_20_gram282_left_eq : splitChild? row12112Orientation.signs box12112_20_gram282_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram282_left := by decide +kernel

private def box12112_20_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram282_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram282_right : Option (Grid 12) := box12112_20_gram282_rightRows.map Grid.ofRows
private theorem box12112_20_gram282_right_eq : splitChild? row12112Orientation.signs box12112_20_gram282_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram282_right := by decide +kernel

private def box12112_20_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram282_left.bind (run row12112Orientation.signs 13 0x8032829686329271829691839362927192867283918386328132))).map Grid.toRows)
private def box12112_20_gram283_run0 : Option (Grid 12) := box12112_20_gram283_run0Rows.map Grid.ofRows
private theorem box12112_20_gram283_run0_eq : (box12112_20_gram282_left.bind (run row12112Orientation.signs 13 0x8032829686329271829691839362927192867283918386328132)) = box12112_20_gram283_run0 := by decide +kernel

private theorem box12112_20_gram283_run : box12112_20_gram282_left.bind (run row12112Orientation.signs 13 0x8032829686329271829691839362927192867283918386328132) = box12112_20_gram283_run0 :=
  box12112_20_gram283_run0_eq

def box12112_20_gram283 : Tree 12 := .close 13 0x8032829686329271829691839362927192867283918386328132
private theorem box12112_20_gram283_checked : box12112_20_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram283_run (by decide +kernel)

private theorem box12112_20_gram284_run : box12112_20_gram282_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram282_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram282_right

private def box12112_20_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram282_right 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram284_left : Option (Grid 12) := box12112_20_gram284_leftRows.map Grid.ofRows
private theorem box12112_20_gram284_left_eq : splitChild? row12112Orientation.signs box12112_20_gram282_right 0 0 2 3 (64440156103779) false = box12112_20_gram284_left := by decide +kernel

private def box12112_20_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram282_right 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram284_right : Option (Grid 12) := box12112_20_gram284_rightRows.map Grid.ofRows
private theorem box12112_20_gram284_right_eq : splitChild? row12112Orientation.signs box12112_20_gram282_right 0 0 2 3 (64440156103779) true = box12112_20_gram284_right := by decide +kernel

private def box12112_20_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram284_left.bind (run row12112Orientation.signs 3 0x513250322130))).map Grid.toRows)
private def box12112_20_gram285_run0 : Option (Grid 12) := box12112_20_gram285_run0Rows.map Grid.ofRows
private theorem box12112_20_gram285_run0_eq : (box12112_20_gram284_left.bind (run row12112Orientation.signs 3 0x513250322130)) = box12112_20_gram285_run0 := by decide +kernel

private theorem box12112_20_gram285_run : box12112_20_gram284_left.bind (run row12112Orientation.signs 3 0x513250322130) = box12112_20_gram285_run0 :=
  box12112_20_gram285_run0_eq

private def box12112_20_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram285_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram285_left : Option (Grid 12) := box12112_20_gram285_leftRows.map Grid.ofRows
private theorem box12112_20_gram285_left_eq : splitChild? row12112Orientation.signs box12112_20_gram285_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram285_left := by decide +kernel

private def box12112_20_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram285_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram285_right : Option (Grid 12) := box12112_20_gram285_rightRows.map Grid.ofRows
private theorem box12112_20_gram285_right_eq : splitChild? row12112Orientation.signs box12112_20_gram285_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram285_right := by decide +kernel

private def box12112_20_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram285_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032))).map Grid.toRows)
private def box12112_20_gram286_run0 : Option (Grid 12) := box12112_20_gram286_run0Rows.map Grid.ofRows
private theorem box12112_20_gram286_run0_eq : (box12112_20_gram285_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032)) = box12112_20_gram286_run0 := by decide +kernel

private theorem box12112_20_gram286_run : box12112_20_gram285_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032) = box12112_20_gram286_run0 :=
  box12112_20_gram286_run0_eq

private def box12112_20_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram286_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram286_left : Option (Grid 12) := box12112_20_gram286_leftRows.map Grid.ofRows
private theorem box12112_20_gram286_left_eq : splitChild? row12112Orientation.signs box12112_20_gram286_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram286_left := by decide +kernel

private def box12112_20_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram286_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram286_right : Option (Grid 12) := box12112_20_gram286_rightRows.map Grid.ofRows
private theorem box12112_20_gram286_right_eq : splitChild? row12112Orientation.signs box12112_20_gram286_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram286_right := by decide +kernel

private def box12112_20_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram286_left.bind (run row12112Orientation.signs 27 0x632161988196918681638690906586929582927190717132728591837063936292717521928676837283718350828152805286328132))).map Grid.toRows)
private def box12112_20_gram287_run0 : Option (Grid 12) := box12112_20_gram287_run0Rows.map Grid.ofRows
private theorem box12112_20_gram287_run0_eq : (box12112_20_gram286_left.bind (run row12112Orientation.signs 27 0x632161988196918681638690906586929582927190717132728591837063936292717521928676837283718350828152805286328132)) = box12112_20_gram287_run0 := by decide +kernel

private theorem box12112_20_gram287_run : box12112_20_gram286_left.bind (run row12112Orientation.signs 27 0x632161988196918681638690906586929582927190717132728591837063936292717521928676837283718350828152805286328132) = box12112_20_gram287_run0 :=
  box12112_20_gram287_run0_eq

def box12112_20_gram287 : Tree 12 := .close 27 0x632161988196918681638690906586929582927190717132728591837063936292717521928676837283718350828152805286328132
private theorem box12112_20_gram287_checked : box12112_20_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram286_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram287_run (by decide +kernel)

private def box12112_20_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram286_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b2636582b37286909086b2638063b37286909065b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132))).map Grid.toRows)
private def box12112_20_gram288_run0 : Option (Grid 12) := box12112_20_gram288_run0Rows.map Grid.ofRows
private theorem box12112_20_gram288_run0_eq : (box12112_20_gram286_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b2636582b37286909086b2638063b37286909065b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132)) = box12112_20_gram288_run0 := by decide +kernel

private def box12112_20_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram288_run0.bind (run row12112Orientation.signs 5 0x21b7b1a5a194b563b263))).map Grid.toRows)
private def box12112_20_gram288_run32 : Option (Grid 12) := box12112_20_gram288_run32Rows.map Grid.ofRows
private theorem box12112_20_gram288_run32_eq : (box12112_20_gram288_run0.bind (run row12112Orientation.signs 5 0x21b7b1a5a194b563b263)) = box12112_20_gram288_run32 := by decide +kernel

private theorem box12112_20_gram288_run : box12112_20_gram286_right.bind (run row12112Orientation.signs 37 0x21b7b1a5a194b563b2636582b37286909086b2638063b37286909065b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132) = box12112_20_gram288_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x21b7b1a5a194b563b2636582b37286909086b2638063b37286909065b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132 box12112_20_gram288_run0_eq (box12112_20_gram288_run32_eq)

def box12112_20_gram288 : Tree 12 := .close 37 0x21b7b1a5a194b563b2636582b37286909086b2638063b37286909065b2639582b3729172927190719286b276b16576838063863265327132513270325032728391835382508286528132
private theorem box12112_20_gram288_checked : box12112_20_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram286_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram288_run (by decide +kernel)

def box12112_20_gram286 : Tree 12 := .split 7 0x8673726393629062653261326032 2 8 (-127490167093845) box12112_20_gram287 box12112_20_gram288
private theorem box12112_20_gram286_checked : box12112_20_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram286_run box12112_20_gram286_left_eq box12112_20_gram286_right_eq box12112_20_gram287_checked box12112_20_gram288_checked

private def box12112_20_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram285_right.bind (run row12112Orientation.signs 6 0xb26393629062653261326032))).map Grid.toRows)
private def box12112_20_gram289_run0 : Option (Grid 12) := box12112_20_gram289_run0Rows.map Grid.ofRows
private theorem box12112_20_gram289_run0_eq : (box12112_20_gram285_right.bind (run row12112Orientation.signs 6 0xb26393629062653261326032)) = box12112_20_gram289_run0 := by decide +kernel

private theorem box12112_20_gram289_run : box12112_20_gram285_right.bind (run row12112Orientation.signs 6 0xb26393629062653261326032) = box12112_20_gram289_run0 :=
  box12112_20_gram289_run0_eq

private def box12112_20_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram289_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram289_left : Option (Grid 12) := box12112_20_gram289_leftRows.map Grid.ofRows
private theorem box12112_20_gram289_left_eq : splitChild? row12112Orientation.signs box12112_20_gram289_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram289_left := by decide +kernel

private def box12112_20_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram289_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram289_right : Option (Grid 12) := box12112_20_gram289_rightRows.map Grid.ofRows
private theorem box12112_20_gram289_right_eq : splitChild? row12112Orientation.signs box12112_20_gram289_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram289_right := by decide +kernel

private def box12112_20_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram289_left.bind (run row12112Orientation.signs 9 0x713272857063752176837283918386328132))).map Grid.toRows)
private def box12112_20_gram290_run0 : Option (Grid 12) := box12112_20_gram290_run0Rows.map Grid.ofRows
private theorem box12112_20_gram290_run0_eq : (box12112_20_gram289_left.bind (run row12112Orientation.signs 9 0x713272857063752176837283918386328132)) = box12112_20_gram290_run0 := by decide +kernel

private theorem box12112_20_gram290_run : box12112_20_gram289_left.bind (run row12112Orientation.signs 9 0x713272857063752176837283918386328132) = box12112_20_gram290_run0 :=
  box12112_20_gram290_run0_eq

private def box12112_20_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram290_run0 0 0 2 3 (57767749897191) false).map Grid.toRows)
private def box12112_20_gram290_left : Option (Grid 12) := box12112_20_gram290_leftRows.map Grid.ofRows
private theorem box12112_20_gram290_left_eq : splitChild? row12112Orientation.signs box12112_20_gram290_run0 0 0 2 3 (57767749897191) false = box12112_20_gram290_left := by decide +kernel

private def box12112_20_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram290_run0 0 0 2 3 (57767749897191) true).map Grid.toRows)
private def box12112_20_gram290_right : Option (Grid 12) := box12112_20_gram290_rightRows.map Grid.ofRows
private theorem box12112_20_gram290_right_eq : splitChild? row12112Orientation.signs box12112_20_gram290_run0 0 0 2 3 (57767749897191) true = box12112_20_gram290_right := by decide +kernel

private def box12112_20_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram290_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130))).map Grid.toRows)
private def box12112_20_gram291_run0 : Option (Grid 12) := box12112_20_gram291_run0Rows.map Grid.ofRows
private theorem box12112_20_gram291_run0_eq : (box12112_20_gram290_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130)) = box12112_20_gram291_run0 := by decide +kernel

private theorem box12112_20_gram291_run : box12112_20_gram290_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130) = box12112_20_gram291_run0 :=
  box12112_20_gram291_run0_eq

def box12112_20_gram291 : Tree 12 := .close 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130
private theorem box12112_20_gram291_checked : box12112_20_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram290_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram291_run (by decide +kernel)

private def box12112_20_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram290_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130))).map Grid.toRows)
private def box12112_20_gram292_run0 : Option (Grid 12) := box12112_20_gram292_run0Rows.map Grid.ofRows
private theorem box12112_20_gram292_run0_eq : (box12112_20_gram290_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130)) = box12112_20_gram292_run0 := by decide +kernel

private theorem box12112_20_gram292_run : box12112_20_gram290_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130) = box12112_20_gram292_run0 :=
  box12112_20_gram292_run0_eq

def box12112_20_gram292 : Tree 12 := .close 6 0x829692868652863292712130
private theorem box12112_20_gram292_checked : box12112_20_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram290_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram292_run (by decide +kernel)

def box12112_20_gram290 : Tree 12 := .split 9 0x713272857063752176837283918386328132 2 3 (57767749897191) box12112_20_gram291 box12112_20_gram292
private theorem box12112_20_gram290_checked : box12112_20_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram290_run box12112_20_gram290_left_eq box12112_20_gram290_right_eq box12112_20_gram291_checked box12112_20_gram292_checked

private def box12112_20_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram289_right.bind (run row12112Orientation.signs 27 0x873272b12130321021b7b1a5b563b263b372a1949183b263b372936292719286b276b165768386326532813271325132728353828652))).map Grid.toRows)
private def box12112_20_gram293_run0 : Option (Grid 12) := box12112_20_gram293_run0Rows.map Grid.ofRows
private theorem box12112_20_gram293_run0_eq : (box12112_20_gram289_right.bind (run row12112Orientation.signs 27 0x873272b12130321021b7b1a5b563b263b372a1949183b263b372936292719286b276b165768386326532813271325132728353828652)) = box12112_20_gram293_run0 := by decide +kernel

private theorem box12112_20_gram293_run : box12112_20_gram289_right.bind (run row12112Orientation.signs 27 0x873272b12130321021b7b1a5b563b263b372a1949183b263b372936292719286b276b165768386326532813271325132728353828652) = box12112_20_gram293_run0 :=
  box12112_20_gram293_run0_eq

def box12112_20_gram293 : Tree 12 := .close 27 0x873272b12130321021b7b1a5b563b263b372a1949183b263b372936292719286b276b165768386326532813271325132728353828652
private theorem box12112_20_gram293_checked : box12112_20_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram293_run (by decide +kernel)

def box12112_20_gram289 : Tree 12 := .split 6 0xb26393629062653261326032 2 8 (-127490167093845) box12112_20_gram290 box12112_20_gram293
private theorem box12112_20_gram289_checked : box12112_20_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram289_run box12112_20_gram289_left_eq box12112_20_gram289_right_eq box12112_20_gram290_checked box12112_20_gram293_checked

def box12112_20_gram285 : Tree 12 := .split 3 0x513250322130 3 6 (-18052787215374) box12112_20_gram286 box12112_20_gram289
private theorem box12112_20_gram285_checked : box12112_20_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram285_run box12112_20_gram285_left_eq box12112_20_gram285_right_eq box12112_20_gram286_checked box12112_20_gram289_checked

private def box12112_20_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram284_right.bind (run row12112Orientation.signs 12 0x728592717521728391837183815286328132513250322130))).map Grid.toRows)
private def box12112_20_gram294_run0 : Option (Grid 12) := box12112_20_gram294_run0Rows.map Grid.ofRows
private theorem box12112_20_gram294_run0_eq : (box12112_20_gram284_right.bind (run row12112Orientation.signs 12 0x728592717521728391837183815286328132513250322130)) = box12112_20_gram294_run0 := by decide +kernel

private theorem box12112_20_gram294_run : box12112_20_gram284_right.bind (run row12112Orientation.signs 12 0x728592717521728391837183815286328132513250322130) = box12112_20_gram294_run0 :=
  box12112_20_gram294_run0_eq

private def box12112_20_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram294_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram294_left : Option (Grid 12) := box12112_20_gram294_leftRows.map Grid.ofRows
private theorem box12112_20_gram294_left_eq : splitChild? row12112Orientation.signs box12112_20_gram294_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram294_left := by decide +kernel

private def box12112_20_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram294_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram294_right : Option (Grid 12) := box12112_20_gram294_rightRows.map Grid.ofRows
private theorem box12112_20_gram294_right_eq : splitChild? row12112Orientation.signs box12112_20_gram294_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram294_right := by decide +kernel

private def box12112_20_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram294_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632))).map Grid.toRows)
private def box12112_20_gram295_run0 : Option (Grid 12) := box12112_20_gram295_run0Rows.map Grid.ofRows
private theorem box12112_20_gram295_run0_eq : (box12112_20_gram294_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632)) = box12112_20_gram295_run0 := by decide +kernel

private theorem box12112_20_gram295_run : box12112_20_gram294_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632) = box12112_20_gram295_run0 :=
  box12112_20_gram295_run0_eq

def box12112_20_gram295 : Tree 12 := .close 6 0x986286328296928686738632
private theorem box12112_20_gram295_checked : box12112_20_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram294_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram295_run (by decide +kernel)

private def box12112_20_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram294_right.bind (run row12112Orientation.signs 12 0x907170639562927190317683918386739362653261326032))).map Grid.toRows)
private def box12112_20_gram296_run0 : Option (Grid 12) := box12112_20_gram296_run0Rows.map Grid.ofRows
private theorem box12112_20_gram296_run0_eq : (box12112_20_gram294_right.bind (run row12112Orientation.signs 12 0x907170639562927190317683918386739362653261326032)) = box12112_20_gram296_run0 := by decide +kernel

private theorem box12112_20_gram296_run : box12112_20_gram294_right.bind (run row12112Orientation.signs 12 0x907170639562927190317683918386739362653261326032) = box12112_20_gram296_run0 :=
  box12112_20_gram296_run0_eq

private def box12112_20_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram296_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram296_left : Option (Grid 12) := box12112_20_gram296_leftRows.map Grid.ofRows
private theorem box12112_20_gram296_left_eq : splitChild? row12112Orientation.signs box12112_20_gram296_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram296_left := by decide +kernel

private def box12112_20_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram296_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram296_right : Option (Grid 12) := box12112_20_gram296_rightRows.map Grid.ofRows
private theorem box12112_20_gram296_right_eq : splitChild? row12112Orientation.signs box12112_20_gram296_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram296_right := by decide +kernel

private def box12112_20_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram296_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_20_gram297_run0 : Option (Grid 12) := box12112_20_gram297_run0Rows.map Grid.ofRows
private theorem box12112_20_gram297_run0_eq : (box12112_20_gram296_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_20_gram297_run0 := by decide +kernel

private theorem box12112_20_gram297_run : box12112_20_gram296_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_20_gram297_run0 :=
  box12112_20_gram297_run0_eq

def box12112_20_gram297 : Tree 12 := .close 2 0x82968632
private theorem box12112_20_gram297_checked : box12112_20_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram296_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram297_run (by decide +kernel)

private def box12112_20_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram296_right.bind (run row12112Orientation.signs 19 0x8196918386929362813292716198829692867183816392718690906571839582508281528132))).map Grid.toRows)
private def box12112_20_gram298_run0 : Option (Grid 12) := box12112_20_gram298_run0Rows.map Grid.ofRows
private theorem box12112_20_gram298_run0_eq : (box12112_20_gram296_right.bind (run row12112Orientation.signs 19 0x8196918386929362813292716198829692867183816392718690906571839582508281528132)) = box12112_20_gram298_run0 := by decide +kernel

private theorem box12112_20_gram298_run : box12112_20_gram296_right.bind (run row12112Orientation.signs 19 0x8196918386929362813292716198829692867183816392718690906571839582508281528132) = box12112_20_gram298_run0 :=
  box12112_20_gram298_run0_eq

def box12112_20_gram298 : Tree 12 := .close 19 0x8196918386929362813292716198829692867183816392718690906571839582508281528132
private theorem box12112_20_gram298_checked : box12112_20_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram298_run (by decide +kernel)

def box12112_20_gram296 : Tree 12 := .split 12 0x907170639562927190317683918386739362653261326032 2 8 (-127490167093845) box12112_20_gram297 box12112_20_gram298
private theorem box12112_20_gram296_checked : box12112_20_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram296_run box12112_20_gram296_left_eq box12112_20_gram296_right_eq box12112_20_gram297_checked box12112_20_gram298_checked

def box12112_20_gram294 : Tree 12 := .split 12 0x728592717521728391837183815286328132513250322130 3 6 (-18052787215374) box12112_20_gram295 box12112_20_gram296
private theorem box12112_20_gram294_checked : box12112_20_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram294_run box12112_20_gram294_left_eq box12112_20_gram294_right_eq box12112_20_gram295_checked box12112_20_gram296_checked

def box12112_20_gram284 : Tree 12 := .split 0 0x0 2 3 (64440156103779) box12112_20_gram285 box12112_20_gram294
private theorem box12112_20_gram284_checked : box12112_20_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram282_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram284_run box12112_20_gram284_left_eq box12112_20_gram284_right_eq box12112_20_gram285_checked box12112_20_gram294_checked

def box12112_20_gram282 : Tree 12 := .split 8 0x93629271512086737263506365326032 2 8 (-138943994674911) box12112_20_gram283 box12112_20_gram284
private theorem box12112_20_gram282_checked : box12112_20_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram282_run box12112_20_gram282_left_eq box12112_20_gram282_right_eq box12112_20_gram283_checked box12112_20_gram284_checked

private def box12112_20_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram281_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_20_gram299_run0 : Option (Grid 12) := box12112_20_gram299_run0Rows.map Grid.ofRows
private theorem box12112_20_gram299_run0_eq : (box12112_20_gram281_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_20_gram299_run0 := by decide +kernel

private theorem box12112_20_gram299_run : box12112_20_gram281_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_20_gram299_run0 :=
  box12112_20_gram299_run0_eq

private def box12112_20_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram299_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram299_left : Option (Grid 12) := box12112_20_gram299_leftRows.map Grid.ofRows
private theorem box12112_20_gram299_left_eq : splitChild? row12112Orientation.signs box12112_20_gram299_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram299_left := by decide +kernel

private def box12112_20_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram299_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram299_right : Option (Grid 12) := box12112_20_gram299_rightRows.map Grid.ofRows
private theorem box12112_20_gram299_right_eq : splitChild? row12112Orientation.signs box12112_20_gram299_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram299_right := by decide +kernel

private def box12112_20_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram299_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram300_run0 : Option (Grid 12) := box12112_20_gram300_run0Rows.map Grid.ofRows
private theorem box12112_20_gram300_run0_eq : (box12112_20_gram299_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram300_run0 := by decide +kernel

private theorem box12112_20_gram300_run : box12112_20_gram299_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram300_run0 :=
  box12112_20_gram300_run0_eq

private def box12112_20_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram300_run0 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram300_left : Option (Grid 12) := box12112_20_gram300_leftRows.map Grid.ofRows
private theorem box12112_20_gram300_left_eq : splitChild? row12112Orientation.signs box12112_20_gram300_run0 0 0 2 3 (64440156103779) false = box12112_20_gram300_left := by decide +kernel

private def box12112_20_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram300_run0 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram300_right : Option (Grid 12) := box12112_20_gram300_rightRows.map Grid.ofRows
private theorem box12112_20_gram300_right_eq : splitChild? row12112Orientation.signs box12112_20_gram300_run0 0 0 2 3 (64440156103779) true = box12112_20_gram300_right := by decide +kernel

private def box12112_20_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram300_left.bind (run row12112Orientation.signs 18 0x907170329271728590317521728391837183936281528052863281325132503292712130))).map Grid.toRows)
private def box12112_20_gram301_run0 : Option (Grid 12) := box12112_20_gram301_run0Rows.map Grid.ofRows
private theorem box12112_20_gram301_run0_eq : (box12112_20_gram300_left.bind (run row12112Orientation.signs 18 0x907170329271728590317521728391837183936281528052863281325132503292712130)) = box12112_20_gram301_run0 := by decide +kernel

private theorem box12112_20_gram301_run : box12112_20_gram300_left.bind (run row12112Orientation.signs 18 0x907170329271728590317521728391837183936281528052863281325132503292712130) = box12112_20_gram301_run0 :=
  box12112_20_gram301_run0_eq

private def box12112_20_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram301_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram301_left : Option (Grid 12) := box12112_20_gram301_leftRows.map Grid.ofRows
private theorem box12112_20_gram301_left_eq : splitChild? row12112Orientation.signs box12112_20_gram301_run0 0 0 3 6 (5707186192698) false = box12112_20_gram301_left := by decide +kernel

private def box12112_20_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram301_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram301_right : Option (Grid 12) := box12112_20_gram301_rightRows.map Grid.ofRows
private theorem box12112_20_gram301_right_eq : splitChild? row12112Orientation.signs box12112_20_gram301_run0 0 0 3 6 (5707186192698) true = box12112_20_gram301_right := by decide +kernel

private def box12112_20_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram301_left.bind (run row12112Orientation.signs 13 0x8196918381638632813286908296928686738632763261326032))).map Grid.toRows)
private def box12112_20_gram302_run0 : Option (Grid 12) := box12112_20_gram302_run0Rows.map Grid.ofRows
private theorem box12112_20_gram302_run0_eq : (box12112_20_gram301_left.bind (run row12112Orientation.signs 13 0x8196918381638632813286908296928686738632763261326032)) = box12112_20_gram302_run0 := by decide +kernel

private theorem box12112_20_gram302_run : box12112_20_gram301_left.bind (run row12112Orientation.signs 13 0x8196918381638632813286908296928686738632763261326032) = box12112_20_gram302_run0 :=
  box12112_20_gram302_run0_eq

def box12112_20_gram302 : Tree 12 := .close 13 0x8196918381638632813286908296928686738632763261326032
private theorem box12112_20_gram302_checked : box12112_20_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram302_run (by decide +kernel)

private def box12112_20_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram301_right.bind (run row12112Orientation.signs 18 0x861061988196816380628690908691839071869070638653936290627632653261326032))).map Grid.toRows)
private def box12112_20_gram303_run0 : Option (Grid 12) := box12112_20_gram303_run0Rows.map Grid.ofRows
private theorem box12112_20_gram303_run0_eq : (box12112_20_gram301_right.bind (run row12112Orientation.signs 18 0x861061988196816380628690908691839071869070638653936290627632653261326032)) = box12112_20_gram303_run0 := by decide +kernel

private theorem box12112_20_gram303_run : box12112_20_gram301_right.bind (run row12112Orientation.signs 18 0x861061988196816380628690908691839071869070638653936290627632653261326032) = box12112_20_gram303_run0 :=
  box12112_20_gram303_run0_eq

def box12112_20_gram303 : Tree 12 := .close 18 0x861061988196816380628690908691839071869070638653936290627632653261326032
private theorem box12112_20_gram303_checked : box12112_20_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram303_run (by decide +kernel)

def box12112_20_gram301 : Tree 12 := .split 18 0x907170329271728590317521728391837183936281528052863281325132503292712130 3 6 (5707186192698) box12112_20_gram302 box12112_20_gram303
private theorem box12112_20_gram301_checked : box12112_20_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram301_run box12112_20_gram301_left_eq box12112_20_gram301_right_eq box12112_20_gram302_checked box12112_20_gram303_checked

private def box12112_20_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram300_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram304_run0 : Option (Grid 12) := box12112_20_gram304_run0Rows.map Grid.ofRows
private theorem box12112_20_gram304_run0_eq : (box12112_20_gram300_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram304_run0 := by decide +kernel

private theorem box12112_20_gram304_run : box12112_20_gram300_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram304_run0 :=
  box12112_20_gram304_run0_eq

def box12112_20_gram304 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram304_checked : box12112_20_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram304_run (by decide +kernel)

def box12112_20_gram300 : Tree 12 := .split 1 0x7283 2 3 (64440156103779) box12112_20_gram301 box12112_20_gram304
private theorem box12112_20_gram300_checked : box12112_20_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram300_run box12112_20_gram300_left_eq box12112_20_gram300_right_eq box12112_20_gram301_checked box12112_20_gram304_checked

private theorem box12112_20_gram305_run : box12112_20_gram299_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram299_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram299_right

private def box12112_20_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram299_right 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram305_left : Option (Grid 12) := box12112_20_gram305_leftRows.map Grid.ofRows
private theorem box12112_20_gram305_left_eq : splitChild? row12112Orientation.signs box12112_20_gram299_right 0 0 2 3 (64440156103779) false = box12112_20_gram305_left := by decide +kernel

private def box12112_20_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram299_right 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram305_right : Option (Grid 12) := box12112_20_gram305_rightRows.map Grid.ofRows
private theorem box12112_20_gram305_right_eq : splitChild? row12112Orientation.signs box12112_20_gram299_right 0 0 2 3 (64440156103779) true = box12112_20_gram305_right := by decide +kernel

private def box12112_20_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram305_left.bind (run row12112Orientation.signs 12 0x728592717521728575217285b16286526532513250322130))).map Grid.toRows)
private def box12112_20_gram306_run0 : Option (Grid 12) := box12112_20_gram306_run0Rows.map Grid.ofRows
private theorem box12112_20_gram306_run0_eq : (box12112_20_gram305_left.bind (run row12112Orientation.signs 12 0x728592717521728575217285b16286526532513250322130)) = box12112_20_gram306_run0 := by decide +kernel

private theorem box12112_20_gram306_run : box12112_20_gram305_left.bind (run row12112Orientation.signs 12 0x728592717521728575217285b16286526532513250322130) = box12112_20_gram306_run0 :=
  box12112_20_gram306_run0_eq

private def box12112_20_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram306_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram306_left : Option (Grid 12) := box12112_20_gram306_leftRows.map Grid.ofRows
private theorem box12112_20_gram306_left_eq : splitChild? row12112Orientation.signs box12112_20_gram306_run0 0 0 3 6 (5707186192698) false = box12112_20_gram306_left := by decide +kernel

private def box12112_20_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram306_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram306_right : Option (Grid 12) := box12112_20_gram306_rightRows.map Grid.ofRows
private theorem box12112_20_gram306_right_eq : splitChild? row12112Orientation.signs box12112_20_gram306_run0 0 0 3 6 (5707186192698) true = box12112_20_gram306_right := by decide +kernel

private def box12112_20_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram306_left.bind (run row12112Orientation.signs 4 0xb263936290626032))).map Grid.toRows)
private def box12112_20_gram307_run0 : Option (Grid 12) := box12112_20_gram307_run0Rows.map Grid.ofRows
private theorem box12112_20_gram307_run0_eq : (box12112_20_gram306_left.bind (run row12112Orientation.signs 4 0xb263936290626032)) = box12112_20_gram307_run0 := by decide +kernel

private theorem box12112_20_gram307_run : box12112_20_gram306_left.bind (run row12112Orientation.signs 4 0xb263936290626032) = box12112_20_gram307_run0 :=
  box12112_20_gram307_run0_eq

private def box12112_20_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram307_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram307_left : Option (Grid 12) := box12112_20_gram307_leftRows.map Grid.ofRows
private theorem box12112_20_gram307_left_eq : splitChild? row12112Orientation.signs box12112_20_gram307_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram307_left := by decide +kernel

private def box12112_20_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram307_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram307_right : Option (Grid 12) := box12112_20_gram307_rightRows.map Grid.ofRows
private theorem box12112_20_gram307_right_eq : splitChild? row12112Orientation.signs box12112_20_gram307_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram307_right := by decide +kernel

private def box12112_20_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram307_left.bind (run row12112Orientation.signs 10 0x7285907175217063768372839183805286328132))).map Grid.toRows)
private def box12112_20_gram308_run0 : Option (Grid 12) := box12112_20_gram308_run0Rows.map Grid.ofRows
private theorem box12112_20_gram308_run0_eq : (box12112_20_gram307_left.bind (run row12112Orientation.signs 10 0x7285907175217063768372839183805286328132)) = box12112_20_gram308_run0 := by decide +kernel

private theorem box12112_20_gram308_run : box12112_20_gram307_left.bind (run row12112Orientation.signs 10 0x7285907175217063768372839183805286328132) = box12112_20_gram308_run0 :=
  box12112_20_gram308_run0_eq

private def box12112_20_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram308_run0 0 0 2 3 (57767749897191) false).map Grid.toRows)
private def box12112_20_gram308_left : Option (Grid 12) := box12112_20_gram308_leftRows.map Grid.ofRows
private theorem box12112_20_gram308_left_eq : splitChild? row12112Orientation.signs box12112_20_gram308_run0 0 0 2 3 (57767749897191) false = box12112_20_gram308_left := by decide +kernel

private def box12112_20_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram308_run0 0 0 2 3 (57767749897191) true).map Grid.toRows)
private def box12112_20_gram308_right : Option (Grid 12) := box12112_20_gram308_rightRows.map Grid.ofRows
private theorem box12112_20_gram308_right_eq : splitChild? row12112Orientation.signs box12112_20_gram308_run0 0 0 2 3 (57767749897191) true = box12112_20_gram308_right := by decide +kernel

private def box12112_20_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram308_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132b276a194768372835382863286902130))).map Grid.toRows)
private def box12112_20_gram309_run0 : Option (Grid 12) := box12112_20_gram309_run0Rows.map Grid.ofRows
private theorem box12112_20_gram309_run0_eq : (box12112_20_gram308_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132b276a194768372835382863286902130)) = box12112_20_gram309_run0 := by decide +kernel

private theorem box12112_20_gram309_run : box12112_20_gram308_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372653271325132b276a194768372835382863286902130) = box12112_20_gram309_run0 :=
  box12112_20_gram309_run0_eq

def box12112_20_gram309 : Tree 12 := .close 16 0x21b7b1a5b563b263b372653271325132b276a194768372835382863286902130
private theorem box12112_20_gram309_checked : box12112_20_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram309_run (by decide +kernel)

private def box12112_20_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram308_right.bind (run row12112Orientation.signs 14 0x61988196918381638692938292719286863281327132613286902130))).map Grid.toRows)
private def box12112_20_gram310_run0 : Option (Grid 12) := box12112_20_gram310_run0Rows.map Grid.ofRows
private theorem box12112_20_gram310_run0_eq : (box12112_20_gram308_right.bind (run row12112Orientation.signs 14 0x61988196918381638692938292719286863281327132613286902130)) = box12112_20_gram310_run0 := by decide +kernel

private theorem box12112_20_gram310_run : box12112_20_gram308_right.bind (run row12112Orientation.signs 14 0x61988196918381638692938292719286863281327132613286902130) = box12112_20_gram310_run0 :=
  box12112_20_gram310_run0_eq

def box12112_20_gram310 : Tree 12 := .close 14 0x61988196918381638692938292719286863281327132613286902130
private theorem box12112_20_gram310_checked : box12112_20_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram308_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram310_run (by decide +kernel)

def box12112_20_gram308 : Tree 12 := .split 10 0x7285907175217063768372839183805286328132 2 3 (57767749897191) box12112_20_gram309 box12112_20_gram310
private theorem box12112_20_gram308_checked : box12112_20_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram307_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram308_run box12112_20_gram308_left_eq box12112_20_gram308_right_eq box12112_20_gram309_checked box12112_20_gram310_checked

private def box12112_20_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram307_right.bind (run row12112Orientation.signs 23 0x825151baa152b132a2b1b1a5b563b372b172b263b372b263b3726532813271325132a19472839183538281528132))).map Grid.toRows)
private def box12112_20_gram311_run0 : Option (Grid 12) := box12112_20_gram311_run0Rows.map Grid.ofRows
private theorem box12112_20_gram311_run0_eq : (box12112_20_gram307_right.bind (run row12112Orientation.signs 23 0x825151baa152b132a2b1b1a5b563b372b172b263b372b263b3726532813271325132a19472839183538281528132)) = box12112_20_gram311_run0 := by decide +kernel

private theorem box12112_20_gram311_run : box12112_20_gram307_right.bind (run row12112Orientation.signs 23 0x825151baa152b132a2b1b1a5b563b372b172b263b372b263b3726532813271325132a19472839183538281528132) = box12112_20_gram311_run0 :=
  box12112_20_gram311_run0_eq

def box12112_20_gram311 : Tree 12 := .close 23 0x825151baa152b132a2b1b1a5b563b372b172b263b372b263b3726532813271325132a19472839183538281528132
private theorem box12112_20_gram311_checked : box12112_20_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram311_run (by decide +kernel)

def box12112_20_gram307 : Tree 12 := .split 4 0xb263936290626032 2 8 (-127490167093845) box12112_20_gram308 box12112_20_gram311
private theorem box12112_20_gram307_checked : box12112_20_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram307_run box12112_20_gram307_left_eq box12112_20_gram307_right_eq box12112_20_gram308_checked box12112_20_gram311_checked

private def box12112_20_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram306_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_20_gram312_run0 : Option (Grid 12) := box12112_20_gram312_run0Rows.map Grid.ofRows
private theorem box12112_20_gram312_run0_eq : (box12112_20_gram306_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_20_gram312_run0 := by decide +kernel

private theorem box12112_20_gram312_run : box12112_20_gram306_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_20_gram312_run0 :=
  box12112_20_gram312_run0_eq

private def box12112_20_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram312_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram312_left : Option (Grid 12) := box12112_20_gram312_leftRows.map Grid.ofRows
private theorem box12112_20_gram312_left_eq : splitChild? row12112Orientation.signs box12112_20_gram312_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram312_left := by decide +kernel

private def box12112_20_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram312_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram312_right : Option (Grid 12) := box12112_20_gram312_rightRows.map Grid.ofRows
private theorem box12112_20_gram312_right_eq : splitChild? row12112Orientation.signs box12112_20_gram312_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram312_right := by decide +kernel

private def box12112_20_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram312_left.bind (run row12112Orientation.signs 32 0xb263b372b263b3727285b263b3727521b263b372b263b37271327285b263b3727521b263b372713272857521b263b3727132728575327285752172857283718381528132))).map Grid.toRows)
private def box12112_20_gram313_run0 : Option (Grid 12) := box12112_20_gram313_run0Rows.map Grid.ofRows
private theorem box12112_20_gram313_run0_eq : (box12112_20_gram312_left.bind (run row12112Orientation.signs 32 0xb263b372b263b3727285b263b3727521b263b372b263b37271327285b263b3727521b263b372713272857521b263b3727132728575327285752172857283718381528132)) = box12112_20_gram313_run0 := by decide +kernel

private def box12112_20_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram313_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_20_gram313_run32 : Option (Grid 12) := box12112_20_gram313_run32Rows.map Grid.ofRows
private theorem box12112_20_gram313_run32_eq : (box12112_20_gram313_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_20_gram313_run32 := by decide +kernel

private theorem box12112_20_gram313_run : box12112_20_gram312_left.bind (run row12112Orientation.signs 34 0xb263b372b263b3727285b263b3727521b263b372b263b37271327285b263b3727521b263b372713272857521b263b3727132728575327285752172857283718381528132) = box12112_20_gram313_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b3727285b263b3727521b263b372b263b37271327285b263b3727521b263b372713272857521b263b3727132728575327285752172857283718381528132 box12112_20_gram313_run0_eq (box12112_20_gram313_run32_eq)

private def box12112_20_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram313_run32 0 0 2 3 (57767749897191) false).map Grid.toRows)
private def box12112_20_gram313_left : Option (Grid 12) := box12112_20_gram313_leftRows.map Grid.ofRows
private theorem box12112_20_gram313_left_eq : splitChild? row12112Orientation.signs box12112_20_gram313_run32 0 0 2 3 (57767749897191) false = box12112_20_gram313_left := by decide +kernel

private def box12112_20_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram313_run32 0 0 2 3 (57767749897191) true).map Grid.toRows)
private def box12112_20_gram313_right : Option (Grid 12) := box12112_20_gram313_rightRows.map Grid.ofRows
private theorem box12112_20_gram313_right_eq : splitChild? row12112Orientation.signs box12112_20_gram313_run32 0 0 2 3 (57767749897191) true = box12112_20_gram313_right := by decide +kernel

private def box12112_20_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram313_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b263b3729362653251322130))).map Grid.toRows)
private def box12112_20_gram314_run0 : Option (Grid 12) := box12112_20_gram314_run0Rows.map Grid.ofRows
private theorem box12112_20_gram314_run0_eq : (box12112_20_gram313_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b263b3729362653251322130)) = box12112_20_gram314_run0 := by decide +kernel

private theorem box12112_20_gram314_run : box12112_20_gram313_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b263b3729362653251322130) = box12112_20_gram314_run0 :=
  box12112_20_gram314_run0_eq

def box12112_20_gram314 : Tree 12 := .close 12 0x21b7b1a5a19472839183b563b263b3729362653251322130
private theorem box12112_20_gram314_checked : box12112_20_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram314_run (by decide +kernel)

private def box12112_20_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram313_right.bind (run row12112Orientation.signs 24 0x719691a476b3b372a1527632a2b1b321b1a57285a19472839183b563b263b37293626532b13281326132513275212130))).map Grid.toRows)
private def box12112_20_gram315_run0 : Option (Grid 12) := box12112_20_gram315_run0Rows.map Grid.ofRows
private theorem box12112_20_gram315_run0_eq : (box12112_20_gram313_right.bind (run row12112Orientation.signs 24 0x719691a476b3b372a1527632a2b1b321b1a57285a19472839183b563b263b37293626532b13281326132513275212130)) = box12112_20_gram315_run0 := by decide +kernel

private theorem box12112_20_gram315_run : box12112_20_gram313_right.bind (run row12112Orientation.signs 24 0x719691a476b3b372a1527632a2b1b321b1a57285a19472839183b563b263b37293626532b13281326132513275212130) = box12112_20_gram315_run0 :=
  box12112_20_gram315_run0_eq

def box12112_20_gram315 : Tree 12 := .close 24 0x719691a476b3b372a1527632a2b1b321b1a57285a19472839183b563b263b37293626532b13281326132513275212130
private theorem box12112_20_gram315_checked : box12112_20_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram315_run (by decide +kernel)

def box12112_20_gram313 : Tree 12 := .split 34 0xb263b372b263b3727285b263b3727521b263b372b263b37271327285b263b3727521b263b372713272857521b263b3727132728575327285752172857283718381528132 2 3 (57767749897191) box12112_20_gram314 box12112_20_gram315
private theorem box12112_20_gram313_checked : box12112_20_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram313_run box12112_20_gram313_left_eq box12112_20_gram313_right_eq box12112_20_gram314_checked box12112_20_gram315_checked

private def box12112_20_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram312_right.bind (run row12112Orientation.signs 26 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132728353828152))).map Grid.toRows)
private def box12112_20_gram316_run0 : Option (Grid 12) := box12112_20_gram316_run0Rows.map Grid.ofRows
private theorem box12112_20_gram316_run0_eq : (box12112_20_gram312_right.bind (run row12112Orientation.signs 26 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132728353828152)) = box12112_20_gram316_run0 := by decide +kernel

private theorem box12112_20_gram316_run : box12112_20_gram312_right.bind (run row12112Orientation.signs 26 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132728353828152) = box12112_20_gram316_run0 :=
  box12112_20_gram316_run0_eq

def box12112_20_gram316 : Tree 12 := .close 26 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132728353828152
private theorem box12112_20_gram316_checked : box12112_20_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram316_run (by decide +kernel)

def box12112_20_gram312 : Tree 12 := .split 1 0xb263 2 8 (-127490167093845) box12112_20_gram313 box12112_20_gram316
private theorem box12112_20_gram312_checked : box12112_20_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram306_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram312_run box12112_20_gram312_left_eq box12112_20_gram312_right_eq box12112_20_gram313_checked box12112_20_gram316_checked

def box12112_20_gram306 : Tree 12 := .split 12 0x728592717521728575217285b16286526532513250322130 3 6 (5707186192698) box12112_20_gram307 box12112_20_gram312
private theorem box12112_20_gram306_checked : box12112_20_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram306_run box12112_20_gram306_left_eq box12112_20_gram306_right_eq box12112_20_gram307_checked box12112_20_gram312_checked

private def box12112_20_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram305_right.bind (run row12112Orientation.signs 9 0x728592717521728371838152813251322130))).map Grid.toRows)
private def box12112_20_gram317_run0 : Option (Grid 12) := box12112_20_gram317_run0Rows.map Grid.ofRows
private theorem box12112_20_gram317_run0_eq : (box12112_20_gram305_right.bind (run row12112Orientation.signs 9 0x728592717521728371838152813251322130)) = box12112_20_gram317_run0 := by decide +kernel

private theorem box12112_20_gram317_run : box12112_20_gram305_right.bind (run row12112Orientation.signs 9 0x728592717521728371838152813251322130) = box12112_20_gram317_run0 :=
  box12112_20_gram317_run0_eq

private def box12112_20_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram317_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram317_left : Option (Grid 12) := box12112_20_gram317_leftRows.map Grid.ofRows
private theorem box12112_20_gram317_left_eq : splitChild? row12112Orientation.signs box12112_20_gram317_run0 0 0 3 6 (5707186192698) false = box12112_20_gram317_left := by decide +kernel

private def box12112_20_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram317_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram317_right : Option (Grid 12) := box12112_20_gram317_rightRows.map Grid.ofRows
private theorem box12112_20_gram317_right_eq : splitChild? row12112Orientation.signs box12112_20_gram317_run0 0 0 3 6 (5707186192698) true = box12112_20_gram317_right := by decide +kernel

private def box12112_20_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram317_left.bind (run row12112Orientation.signs 11 0x90717063927176839183867393629062863261326032))).map Grid.toRows)
private def box12112_20_gram318_run0 : Option (Grid 12) := box12112_20_gram318_run0Rows.map Grid.ofRows
private theorem box12112_20_gram318_run0_eq : (box12112_20_gram317_left.bind (run row12112Orientation.signs 11 0x90717063927176839183867393629062863261326032)) = box12112_20_gram318_run0 := by decide +kernel

private theorem box12112_20_gram318_run : box12112_20_gram317_left.bind (run row12112Orientation.signs 11 0x90717063927176839183867393629062863261326032) = box12112_20_gram318_run0 :=
  box12112_20_gram318_run0_eq

private def box12112_20_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram318_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram318_left : Option (Grid 12) := box12112_20_gram318_leftRows.map Grid.ofRows
private theorem box12112_20_gram318_left_eq : splitChild? row12112Orientation.signs box12112_20_gram318_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram318_left := by decide +kernel

private def box12112_20_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram318_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram318_right : Option (Grid 12) := box12112_20_gram318_rightRows.map Grid.ofRows
private theorem box12112_20_gram318_right_eq : splitChild? row12112Orientation.signs box12112_20_gram318_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram318_right := by decide +kernel

private def box12112_20_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram318_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_20_gram319_run0 : Option (Grid 12) := box12112_20_gram319_run0Rows.map Grid.ofRows
private theorem box12112_20_gram319_run0_eq : (box12112_20_gram318_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_20_gram319_run0 := by decide +kernel

private theorem box12112_20_gram319_run : box12112_20_gram318_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_20_gram319_run0 :=
  box12112_20_gram319_run0_eq

def box12112_20_gram319 : Tree 12 := .close 3 0x829692868632
private theorem box12112_20_gram319_checked : box12112_20_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram319_run (by decide +kernel)

private def box12112_20_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram318_right.bind (run row12112Orientation.signs 21 0x916464916481648061989183816393628491927186909183718381638063936290629286869086528132))).map Grid.toRows)
private def box12112_20_gram320_run0 : Option (Grid 12) := box12112_20_gram320_run0Rows.map Grid.ofRows
private theorem box12112_20_gram320_run0_eq : (box12112_20_gram318_right.bind (run row12112Orientation.signs 21 0x916464916481648061989183816393628491927186909183718381638063936290629286869086528132)) = box12112_20_gram320_run0 := by decide +kernel

private theorem box12112_20_gram320_run : box12112_20_gram318_right.bind (run row12112Orientation.signs 21 0x916464916481648061989183816393628491927186909183718381638063936290629286869086528132) = box12112_20_gram320_run0 :=
  box12112_20_gram320_run0_eq

def box12112_20_gram320 : Tree 12 := .close 21 0x916464916481648061989183816393628491927186909183718381638063936290629286869086528132
private theorem box12112_20_gram320_checked : box12112_20_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram320_run (by decide +kernel)

def box12112_20_gram318 : Tree 12 := .split 11 0x90717063927176839183867393629062863261326032 2 8 (-127490167093845) box12112_20_gram319 box12112_20_gram320
private theorem box12112_20_gram318_checked : box12112_20_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram318_run box12112_20_gram318_left_eq box12112_20_gram318_right_eq box12112_20_gram319_checked box12112_20_gram320_checked

private def box12112_20_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram317_right.bind (run row12112Orientation.signs 11 0x9071a1949183867370639362b1629062763261326032))).map Grid.toRows)
private def box12112_20_gram321_run0 : Option (Grid 12) := box12112_20_gram321_run0Rows.map Grid.ofRows
private theorem box12112_20_gram321_run0_eq : (box12112_20_gram317_right.bind (run row12112Orientation.signs 11 0x9071a1949183867370639362b1629062763261326032)) = box12112_20_gram321_run0 := by decide +kernel

private theorem box12112_20_gram321_run : box12112_20_gram317_right.bind (run row12112Orientation.signs 11 0x9071a1949183867370639362b1629062763261326032) = box12112_20_gram321_run0 :=
  box12112_20_gram321_run0_eq

private def box12112_20_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram321_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram321_left : Option (Grid 12) := box12112_20_gram321_leftRows.map Grid.ofRows
private theorem box12112_20_gram321_left_eq : splitChild? row12112Orientation.signs box12112_20_gram321_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram321_left := by decide +kernel

private def box12112_20_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram321_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram321_right : Option (Grid 12) := box12112_20_gram321_rightRows.map Grid.ofRows
private theorem box12112_20_gram321_right_eq : splitChild? row12112Orientation.signs box12112_20_gram321_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram321_right := by decide +kernel

private def box12112_20_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram321_left.bind (run row12112Orientation.signs 10 0x8196819386929172936292719286863281328690))).map Grid.toRows)
private def box12112_20_gram322_run0 : Option (Grid 12) := box12112_20_gram322_run0Rows.map Grid.ofRows
private theorem box12112_20_gram322_run0_eq : (box12112_20_gram321_left.bind (run row12112Orientation.signs 10 0x8196819386929172936292719286863281328690)) = box12112_20_gram322_run0 := by decide +kernel

private theorem box12112_20_gram322_run : box12112_20_gram321_left.bind (run row12112Orientation.signs 10 0x8196819386929172936292719286863281328690) = box12112_20_gram322_run0 :=
  box12112_20_gram322_run0_eq

def box12112_20_gram322 : Tree 12 := .close 10 0x8196819386929172936292719286863281328690
private theorem box12112_20_gram322_checked : box12112_20_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram322_run (by decide +kernel)

private theorem box12112_20_gram323_run : box12112_20_gram321_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram321_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram321_right

private def box12112_20_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram321_right 0 0 2 3 (71112562310367) false).map Grid.toRows)
private def box12112_20_gram323_left : Option (Grid 12) := box12112_20_gram323_leftRows.map Grid.ofRows
private theorem box12112_20_gram323_left_eq : splitChild? row12112Orientation.signs box12112_20_gram321_right 0 0 2 3 (71112562310367) false = box12112_20_gram323_left := by decide +kernel

private def box12112_20_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram321_right 0 0 2 3 (71112562310367) true).map Grid.toRows)
private def box12112_20_gram323_right : Option (Grid 12) := box12112_20_gram323_rightRows.map Grid.ofRows
private theorem box12112_20_gram323_right_eq : splitChild? row12112Orientation.signs box12112_20_gram321_right 0 0 2 3 (71112562310367) true = box12112_20_gram323_right := by decide +kernel

private def box12112_20_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram323_left.bind (run row12112Orientation.signs 18 0xb372b36272b1b271b1a5b563b263b372653271325132b276768372835382863286902130))).map Grid.toRows)
private def box12112_20_gram324_run0 : Option (Grid 12) := box12112_20_gram324_run0Rows.map Grid.ofRows
private theorem box12112_20_gram324_run0_eq : (box12112_20_gram323_left.bind (run row12112Orientation.signs 18 0xb372b36272b1b271b1a5b563b263b372653271325132b276768372835382863286902130)) = box12112_20_gram324_run0 := by decide +kernel

private theorem box12112_20_gram324_run : box12112_20_gram323_left.bind (run row12112Orientation.signs 18 0xb372b36272b1b271b1a5b563b263b372653271325132b276768372835382863286902130) = box12112_20_gram324_run0 :=
  box12112_20_gram324_run0_eq

def box12112_20_gram324 : Tree 12 := .close 18 0xb372b36272b1b271b1a5b563b263b372653271325132b276768372835382863286902130
private theorem box12112_20_gram324_checked : box12112_20_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram324_run (by decide +kernel)

private def box12112_20_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram323_right.bind (run row12112Orientation.signs 15 0x819691838692936292719286728391837183816386328132613286902130))).map Grid.toRows)
private def box12112_20_gram325_run0 : Option (Grid 12) := box12112_20_gram325_run0Rows.map Grid.ofRows
private theorem box12112_20_gram325_run0_eq : (box12112_20_gram323_right.bind (run row12112Orientation.signs 15 0x819691838692936292719286728391837183816386328132613286902130)) = box12112_20_gram325_run0 := by decide +kernel

private theorem box12112_20_gram325_run : box12112_20_gram323_right.bind (run row12112Orientation.signs 15 0x819691838692936292719286728391837183816386328132613286902130) = box12112_20_gram325_run0 :=
  box12112_20_gram325_run0_eq

def box12112_20_gram325 : Tree 12 := .close 15 0x819691838692936292719286728391837183816386328132613286902130
private theorem box12112_20_gram325_checked : box12112_20_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram325_run (by decide +kernel)

def box12112_20_gram323 : Tree 12 := .split 0 0x0 2 3 (71112562310367) box12112_20_gram324 box12112_20_gram325
private theorem box12112_20_gram323_checked : box12112_20_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram323_run box12112_20_gram323_left_eq box12112_20_gram323_right_eq box12112_20_gram324_checked box12112_20_gram325_checked

def box12112_20_gram321 : Tree 12 := .split 11 0x9071a1949183867370639362b1629062763261326032 2 8 (-127490167093845) box12112_20_gram322 box12112_20_gram323
private theorem box12112_20_gram321_checked : box12112_20_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram317_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram321_run box12112_20_gram321_left_eq box12112_20_gram321_right_eq box12112_20_gram322_checked box12112_20_gram323_checked

def box12112_20_gram317 : Tree 12 := .split 9 0x728592717521728371838152813251322130 3 6 (5707186192698) box12112_20_gram318 box12112_20_gram321
private theorem box12112_20_gram317_checked : box12112_20_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram317_run box12112_20_gram317_left_eq box12112_20_gram317_right_eq box12112_20_gram318_checked box12112_20_gram321_checked

def box12112_20_gram305 : Tree 12 := .split 0 0x0 2 3 (64440156103779) box12112_20_gram306 box12112_20_gram317
private theorem box12112_20_gram305_checked : box12112_20_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram305_run box12112_20_gram305_left_eq box12112_20_gram305_right_eq box12112_20_gram306_checked box12112_20_gram317_checked

def box12112_20_gram299 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-138943994674911) box12112_20_gram300 box12112_20_gram305
private theorem box12112_20_gram299_checked : box12112_20_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram299_run box12112_20_gram299_left_eq box12112_20_gram299_right_eq box12112_20_gram300_checked box12112_20_gram305_checked

def box12112_20_gram281 : Tree 12 := .split 2 0x72832130 3 6 (-6172800511338) box12112_20_gram282 box12112_20_gram299
theorem box12112_20_gram281_checked : box12112_20_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram281_run box12112_20_gram281_left_eq box12112_20_gram281_right_eq box12112_20_gram282_checked box12112_20_gram299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
