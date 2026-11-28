module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram164_left.bind (run row12112Orientation.signs 6 0x815351325163516265326132))).map Grid.toRows)
private def box12112_12_gram165_run0 : Option (Grid 12) := box12112_12_gram165_run0Rows.map Grid.ofRows
private theorem box12112_12_gram165_run0_eq : (box12112_12_gram164_left.bind (run row12112Orientation.signs 6 0x815351325163516265326132)) = box12112_12_gram165_run0 := by decide +kernel

private theorem box12112_12_gram165_run : box12112_12_gram164_left.bind (run row12112Orientation.signs 6 0x815351325163516265326132) = box12112_12_gram165_run0 :=
  box12112_12_gram165_run0_eq

private def box12112_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram165_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram165_left : Option (Grid 12) := box12112_12_gram165_leftRows.map Grid.ofRows
private theorem box12112_12_gram165_left_eq : splitChild? row12112Orientation.signs box12112_12_gram165_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram165_left := by decide +kernel

private def box12112_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram165_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram165_right : Option (Grid 12) := box12112_12_gram165_rightRows.map Grid.ofRows
private theorem box12112_12_gram165_right_eq : splitChild? row12112Orientation.signs box12112_12_gram165_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram165_right := by decide +kernel

private theorem box12112_12_gram166_run : box12112_12_gram165_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram165_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram165_left

private def box12112_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram165_left 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram166_left : Option (Grid 12) := box12112_12_gram166_leftRows.map Grid.ofRows
private theorem box12112_12_gram166_left_eq : splitChild? row12112Orientation.signs box12112_12_gram165_left 0 0 2 3 (34464347539126) false = box12112_12_gram166_left := by decide +kernel

private def box12112_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram165_left 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram166_right : Option (Grid 12) := box12112_12_gram166_rightRows.map Grid.ofRows
private theorem box12112_12_gram166_right_eq : splitChild? row12112Orientation.signs box12112_12_gram165_left 0 0 2 3 (34464347539126) true = box12112_12_gram166_right := by decide +kernel

private def box12112_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram166_left.bind (run row12112Orientation.signs 4 0x4210865265322130))).map Grid.toRows)
private def box12112_12_gram167_run0 : Option (Grid 12) := box12112_12_gram167_run0Rows.map Grid.ofRows
private theorem box12112_12_gram167_run0_eq : (box12112_12_gram166_left.bind (run row12112Orientation.signs 4 0x4210865265322130)) = box12112_12_gram167_run0 := by decide +kernel

private theorem box12112_12_gram167_run : box12112_12_gram166_left.bind (run row12112Orientation.signs 4 0x4210865265322130) = box12112_12_gram167_run0 :=
  box12112_12_gram167_run0_eq

private def box12112_12_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram167_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram167_left : Option (Grid 12) := box12112_12_gram167_leftRows.map Grid.ofRows
private theorem box12112_12_gram167_left_eq : splitChild? row12112Orientation.signs box12112_12_gram167_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram167_left := by decide +kernel

private def box12112_12_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram167_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram167_right : Option (Grid 12) := box12112_12_gram167_rightRows.map Grid.ofRows
private theorem box12112_12_gram167_right_eq : splitChild? row12112Orientation.signs box12112_12_gram167_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram167_right := by decide +kernel

private def box12112_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram167_left.bind (run row12112Orientation.signs 18 0xb263b372b263b163b372b263b372b263b3727283b26372b6b3767683b263816386326132))).map Grid.toRows)
private def box12112_12_gram168_run0 : Option (Grid 12) := box12112_12_gram168_run0Rows.map Grid.ofRows
private theorem box12112_12_gram168_run0_eq : (box12112_12_gram167_left.bind (run row12112Orientation.signs 18 0xb263b372b263b163b372b263b372b263b3727283b26372b6b3767683b263816386326132)) = box12112_12_gram168_run0 := by decide +kernel

private theorem box12112_12_gram168_run : box12112_12_gram167_left.bind (run row12112Orientation.signs 18 0xb263b372b263b163b372b263b372b263b3727283b26372b6b3767683b263816386326132) = box12112_12_gram168_run0 :=
  box12112_12_gram168_run0_eq

private def box12112_12_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram168_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram168_left : Option (Grid 12) := box12112_12_gram168_leftRows.map Grid.ofRows
private theorem box12112_12_gram168_left_eq : splitChild? row12112Orientation.signs box12112_12_gram168_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram168_left := by decide +kernel

private def box12112_12_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram168_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram168_right : Option (Grid 12) := box12112_12_gram168_rightRows.map Grid.ofRows
private theorem box12112_12_gram168_right_eq : splitChild? row12112Orientation.signs box12112_12_gram168_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram168_right := by decide +kernel

private def box12112_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram168_left.bind (run row12112Orientation.signs 3 0xb263b3727283))).map Grid.toRows)
private def box12112_12_gram169_run0 : Option (Grid 12) := box12112_12_gram169_run0Rows.map Grid.ofRows
private theorem box12112_12_gram169_run0_eq : (box12112_12_gram168_left.bind (run row12112Orientation.signs 3 0xb263b3727283)) = box12112_12_gram169_run0 := by decide +kernel

private theorem box12112_12_gram169_run : box12112_12_gram168_left.bind (run row12112Orientation.signs 3 0xb263b3727283) = box12112_12_gram169_run0 :=
  box12112_12_gram169_run0_eq

private def box12112_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram169_run0 0 0 2 3 (27264227812552) false).map Grid.toRows)
private def box12112_12_gram169_left : Option (Grid 12) := box12112_12_gram169_leftRows.map Grid.ofRows
private theorem box12112_12_gram169_left_eq : splitChild? row12112Orientation.signs box12112_12_gram169_run0 0 0 2 3 (27264227812552) false = box12112_12_gram169_left := by decide +kernel

private def box12112_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram169_run0 0 0 2 3 (27264227812552) true).map Grid.toRows)
private def box12112_12_gram169_right : Option (Grid 12) := box12112_12_gram169_rightRows.map Grid.ofRows
private theorem box12112_12_gram169_right_eq : splitChild? row12112Orientation.signs box12112_12_gram169_run0 0 0 2 3 (27264227812552) true = box12112_12_gram169_right := by decide +kernel

private def box12112_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram169_left.bind (run row12112Orientation.signs 30 0x41baa1b8a8b5b1a5a194b873b3729172b832b532b432b132713251324251421054ba92867283b563b263816351635382b37286326532813261322130))).map Grid.toRows)
private def box12112_12_gram170_run0 : Option (Grid 12) := box12112_12_gram170_run0Rows.map Grid.ofRows
private theorem box12112_12_gram170_run0_eq : (box12112_12_gram169_left.bind (run row12112Orientation.signs 30 0x41baa1b8a8b5b1a5a194b873b3729172b832b532b432b132713251324251421054ba92867283b563b263816351635382b37286326532813261322130)) = box12112_12_gram170_run0 := by decide +kernel

private theorem box12112_12_gram170_run : box12112_12_gram169_left.bind (run row12112Orientation.signs 30 0x41baa1b8a8b5b1a5a194b873b3729172b832b532b432b132713251324251421054ba92867283b563b263816351635382b37286326532813261322130) = box12112_12_gram170_run0 :=
  box12112_12_gram170_run0_eq

def box12112_12_gram170 : Tree 12 := .close 30 0x41baa1b8a8b5b1a5a194b873b3729172b832b532b432b132713251324251421054ba92867283b563b263816351635382b37286326532813261322130
private theorem box12112_12_gram170_checked : box12112_12_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram170_run (by decide +kernel)

private def box12112_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram169_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_12_gram171_run0 : Option (Grid 12) := box12112_12_gram171_run0Rows.map Grid.ofRows
private theorem box12112_12_gram171_run0_eq : (box12112_12_gram169_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_12_gram171_run0 := by decide +kernel

private theorem box12112_12_gram171_run : box12112_12_gram169_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_12_gram171_run0 :=
  box12112_12_gram171_run0_eq

def box12112_12_gram171 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_12_gram171_checked : box12112_12_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram171_run (by decide +kernel)

def box12112_12_gram169 : Tree 12 := .split 3 0xb263b3727283 2 3 (27264227812552) box12112_12_gram170 box12112_12_gram171
private theorem box12112_12_gram169_checked : box12112_12_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram169_run box12112_12_gram169_left_eq box12112_12_gram169_right_eq box12112_12_gram170_checked box12112_12_gram171_checked

private def box12112_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram168_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432425154ba42a5b873b263a182b372b832b532b432b132425154baa2b8a8b5a285b873b563b2635163b372b83265327283b2635382b3728132))).map Grid.toRows)
private def box12112_12_gram172_run0 : Option (Grid 12) := box12112_12_gram172_run0Rows.map Grid.ofRows
private theorem box12112_12_gram172_run0_eq : (box12112_12_gram168_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432425154ba42a5b873b263a182b372b832b532b432b132425154baa2b8a8b5a285b873b563b2635163b372b83265327283b2635382b3728132)) = box12112_12_gram172_run0 := by decide +kernel

private theorem box12112_12_gram172_run : box12112_12_gram168_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b432425154ba42a5b873b263a182b372b832b532b432b132425154baa2b8a8b5a285b873b563b2635163b372b83265327283b2635382b3728132) = box12112_12_gram172_run0 :=
  box12112_12_gram172_run0_eq

def box12112_12_gram172 : Tree 12 := .close 32 0x51baa1b8b1a4b432425154ba42a5b873b263a182b372b832b532b432b132425154baa2b8a8b5a285b873b563b2635163b372b83265327283b2635382b3728132
private theorem box12112_12_gram172_checked : box12112_12_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram172_run (by decide +kernel)

def box12112_12_gram168 : Tree 12 := .split 18 0xb263b372b263b163b372b263b372b263b3727283b26372b6b3767683b263816386326132 2 8 (-148025120143702) box12112_12_gram169 box12112_12_gram172
private theorem box12112_12_gram168_checked : box12112_12_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram168_run box12112_12_gram168_left_eq box12112_12_gram168_right_eq box12112_12_gram169_checked box12112_12_gram172_checked

private def box12112_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram167_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b27676837283726381638632b16576835163865265326132))).map Grid.toRows)
private def box12112_12_gram173_run0 : Option (Grid 12) := box12112_12_gram173_run0Rows.map Grid.ofRows
private theorem box12112_12_gram173_run0_eq : (box12112_12_gram167_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b27676837283726381638632b16576835163865265326132)) = box12112_12_gram173_run0 := by decide +kernel

private theorem box12112_12_gram173_run : box12112_12_gram167_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b27676837283726381638632b16576835163865265326132) = box12112_12_gram173_run0 :=
  box12112_12_gram173_run0_eq

private def box12112_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram173_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram173_left : Option (Grid 12) := box12112_12_gram173_leftRows.map Grid.ofRows
private theorem box12112_12_gram173_left_eq : splitChild? row12112Orientation.signs box12112_12_gram173_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram173_left := by decide +kernel

private def box12112_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram173_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram173_right : Option (Grid 12) := box12112_12_gram173_rightRows.map Grid.ofRows
private theorem box12112_12_gram173_right_eq : splitChild? row12112Orientation.signs box12112_12_gram173_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram173_right := by decide +kernel

private def box12112_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram173_left.bind (run row12112Orientation.signs 6 0x54bab563b263b37291727283))).map Grid.toRows)
private def box12112_12_gram174_run0 : Option (Grid 12) := box12112_12_gram174_run0Rows.map Grid.ofRows
private theorem box12112_12_gram174_run0_eq : (box12112_12_gram173_left.bind (run row12112Orientation.signs 6 0x54bab563b263b37291727283)) = box12112_12_gram174_run0 := by decide +kernel

private theorem box12112_12_gram174_run : box12112_12_gram173_left.bind (run row12112Orientation.signs 6 0x54bab563b263b37291727283) = box12112_12_gram174_run0 :=
  box12112_12_gram174_run0_eq

private def box12112_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram174_run0 0 0 2 3 (27264227812552) false).map Grid.toRows)
private def box12112_12_gram174_left : Option (Grid 12) := box12112_12_gram174_leftRows.map Grid.ofRows
private theorem box12112_12_gram174_left_eq : splitChild? row12112Orientation.signs box12112_12_gram174_run0 0 0 2 3 (27264227812552) false = box12112_12_gram174_left := by decide +kernel

private def box12112_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram174_run0 0 0 2 3 (27264227812552) true).map Grid.toRows)
private def box12112_12_gram174_right : Option (Grid 12) := box12112_12_gram174_rightRows.map Grid.ofRows
private theorem box12112_12_gram174_right_eq : splitChild? row12112Orientation.signs box12112_12_gram174_run0 0 0 2 3 (27264227812552) true = box12112_12_gram174_right := by decide +kernel

private def box12112_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram174_left.bind (run row12112Orientation.signs 31 0xb194b983b37291729362b832b432b132713242b14251421054ba9286b1a592837283b26351635382b37293628632b5326532b432b1326132927142512130))).map Grid.toRows)
private def box12112_12_gram175_run0 : Option (Grid 12) := box12112_12_gram175_run0Rows.map Grid.ofRows
private theorem box12112_12_gram175_run0_eq : (box12112_12_gram174_left.bind (run row12112Orientation.signs 31 0xb194b983b37291729362b832b432b132713242b14251421054ba9286b1a592837283b26351635382b37293628632b5326532b432b1326132927142512130)) = box12112_12_gram175_run0 := by decide +kernel

private theorem box12112_12_gram175_run : box12112_12_gram174_left.bind (run row12112Orientation.signs 31 0xb194b983b37291729362b832b432b132713242b14251421054ba9286b1a592837283b26351635382b37293628632b5326532b432b1326132927142512130) = box12112_12_gram175_run0 :=
  box12112_12_gram175_run0_eq

def box12112_12_gram175 : Tree 12 := .close 31 0xb194b983b37291729362b832b432b132713242b14251421054ba9286b1a592837283b26351635382b37293628632b5326532b432b1326132927142512130
private theorem box12112_12_gram175_checked : box12112_12_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram175_run (by decide +kernel)

private def box12112_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram174_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_12_gram176_run0 : Option (Grid 12) := box12112_12_gram176_run0Rows.map Grid.ofRows
private theorem box12112_12_gram176_run0_eq : (box12112_12_gram174_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_12_gram176_run0 := by decide +kernel

private theorem box12112_12_gram176_run : box12112_12_gram174_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_12_gram176_run0 :=
  box12112_12_gram176_run0_eq

def box12112_12_gram176 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_12_gram176_checked : box12112_12_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram174_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram176_run (by decide +kernel)

def box12112_12_gram174 : Tree 12 := .split 6 0x54bab563b263b37291727283 2 3 (27264227812552) box12112_12_gram175 box12112_12_gram176
private theorem box12112_12_gram174_checked : box12112_12_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram173_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram174_run box12112_12_gram174_left_eq box12112_12_gram174_right_eq box12112_12_gram175_checked box12112_12_gram176_checked

private def box12112_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram173_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a15275326532b1325132a2b8b3875386a8b5a2857283b873b563b2635382b372b83286328132))).map Grid.toRows)
private def box12112_12_gram177_run0 : Option (Grid 12) := box12112_12_gram177_run0Rows.map Grid.ofRows
private theorem box12112_12_gram177_run0_eq : (box12112_12_gram173_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a15275326532b1325132a2b8b3875386a8b5a2857283b873b563b2635382b372b83286328132)) = box12112_12_gram177_run0 := by decide +kernel

private theorem box12112_12_gram177_run : box12112_12_gram173_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a15275326532b1325132a2b8b3875386a8b5a2857283b873b563b2635382b372b83286328132) = box12112_12_gram177_run0 :=
  box12112_12_gram177_run0_eq

def box12112_12_gram177 : Tree 12 := .close 29 0x51baa1b8a187a8b5a7b5b1a5b873b5635163b372a15275326532b1325132a2b8b3875386a8b5a2857283b873b563b2635382b372b83286328132
private theorem box12112_12_gram177_checked : box12112_12_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram177_run (by decide +kernel)

def box12112_12_gram173 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b27676837283726381638632b16576835163865265326132 2 8 (-148025120143702) box12112_12_gram174 box12112_12_gram177
private theorem box12112_12_gram173_checked : box12112_12_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram167_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram173_run box12112_12_gram173_left_eq box12112_12_gram173_right_eq box12112_12_gram174_checked box12112_12_gram177_checked

def box12112_12_gram167 : Tree 12 := .split 4 0x4210865265322130 3 6 (-21694348053361) box12112_12_gram168 box12112_12_gram173
private theorem box12112_12_gram167_checked : box12112_12_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram166_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram167_run box12112_12_gram167_left_eq box12112_12_gram167_right_eq box12112_12_gram168_checked box12112_12_gram173_checked

private def box12112_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram166_right.bind (run row12112Orientation.signs 13 0x7532728575327285753272857521728372638652653251322130))).map Grid.toRows)
private def box12112_12_gram178_run0 : Option (Grid 12) := box12112_12_gram178_run0Rows.map Grid.ofRows
private theorem box12112_12_gram178_run0_eq : (box12112_12_gram166_right.bind (run row12112Orientation.signs 13 0x7532728575327285753272857521728372638652653251322130)) = box12112_12_gram178_run0 := by decide +kernel

private theorem box12112_12_gram178_run : box12112_12_gram166_right.bind (run row12112Orientation.signs 13 0x7532728575327285753272857521728372638652653251322130) = box12112_12_gram178_run0 :=
  box12112_12_gram178_run0_eq

private def box12112_12_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram178_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram178_left : Option (Grid 12) := box12112_12_gram178_leftRows.map Grid.ofRows
private theorem box12112_12_gram178_left_eq : splitChild? row12112Orientation.signs box12112_12_gram178_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram178_left := by decide +kernel

private def box12112_12_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram178_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram178_right : Option (Grid 12) := box12112_12_gram178_rightRows.map Grid.ofRows
private theorem box12112_12_gram178_right_eq : splitChild? row12112Orientation.signs box12112_12_gram178_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram178_right := by decide +kernel

private def box12112_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram178_left.bind (run row12112Orientation.signs 6 0x936290627132613260329271))).map Grid.toRows)
private def box12112_12_gram179_run0 : Option (Grid 12) := box12112_12_gram179_run0Rows.map Grid.ofRows
private theorem box12112_12_gram179_run0_eq : (box12112_12_gram178_left.bind (run row12112Orientation.signs 6 0x936290627132613260329271)) = box12112_12_gram179_run0 := by decide +kernel

private theorem box12112_12_gram179_run : box12112_12_gram178_left.bind (run row12112Orientation.signs 6 0x936290627132613260329271) = box12112_12_gram179_run0 :=
  box12112_12_gram179_run0_eq

private def box12112_12_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram179_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram179_left : Option (Grid 12) := box12112_12_gram179_leftRows.map Grid.ofRows
private theorem box12112_12_gram179_left_eq : splitChild? row12112Orientation.signs box12112_12_gram179_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram179_left := by decide +kernel

private def box12112_12_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram179_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram179_right : Option (Grid 12) := box12112_12_gram179_rightRows.map Grid.ofRows
private theorem box12112_12_gram179_right_eq : splitChild? row12112Orientation.signs box12112_12_gram179_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram179_right := by decide +kernel

private def box12112_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram179_left.bind (run row12112Orientation.signs 27 0x816464838463816386928491927143616198829681969286728591838163869293627532713243919271928672857283918386328132))).map Grid.toRows)
private def box12112_12_gram180_run0 : Option (Grid 12) := box12112_12_gram180_run0Rows.map Grid.ofRows
private theorem box12112_12_gram180_run0_eq : (box12112_12_gram179_left.bind (run row12112Orientation.signs 27 0x816464838463816386928491927143616198829681969286728591838163869293627532713243919271928672857283918386328132)) = box12112_12_gram180_run0 := by decide +kernel

private theorem box12112_12_gram180_run : box12112_12_gram179_left.bind (run row12112Orientation.signs 27 0x816464838463816386928491927143616198829681969286728591838163869293627532713243919271928672857283918386328132) = box12112_12_gram180_run0 :=
  box12112_12_gram180_run0_eq

def box12112_12_gram180 : Tree 12 := .close 27 0x816464838463816386928491927143616198829681969286728591838163869293627532713243919271928672857283918386328132
private theorem box12112_12_gram180_checked : box12112_12_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram180_run (by decide +kernel)

private def box12112_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram179_right.bind (run row12112Orientation.signs 32 0x614343b2b372b432648142814321849043104210429681969286b263b3724081869064809086b2638063b3728491907186909183b263936290628132927190719286b376768381638632713270327283918386528132))).map Grid.toRows)
private def box12112_12_gram181_run0 : Option (Grid 12) := box12112_12_gram181_run0Rows.map Grid.ofRows
private theorem box12112_12_gram181_run0_eq : (box12112_12_gram179_right.bind (run row12112Orientation.signs 32 0x614343b2b372b432648142814321849043104210429681969286b263b3724081869064809086b2638063b3728491907186909183b263936290628132927190719286b376768381638632713270327283918386528132)) = box12112_12_gram181_run0 := by decide +kernel

private def box12112_12_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram181_run0.bind (run row12112Orientation.signs 11 0x614343b2b372b4326481428143218490431042104296))).map Grid.toRows)
private def box12112_12_gram181_run32 : Option (Grid 12) := box12112_12_gram181_run32Rows.map Grid.ofRows
private theorem box12112_12_gram181_run32_eq : (box12112_12_gram181_run0.bind (run row12112Orientation.signs 11 0x614343b2b372b4326481428143218490431042104296)) = box12112_12_gram181_run32 := by decide +kernel

private theorem box12112_12_gram181_run : box12112_12_gram179_right.bind (run row12112Orientation.signs 43 0x614343b2b372b432648142814321849043104210429681969286b263b3724081869064809086b2638063b3728491907186909183b263936290628132927190719286b376768381638632713270327283918386528132) = box12112_12_gram181_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x614343b2b372b432648142814321849043104210429681969286b263b3724081869064809086b2638063b3728491907186909183b263936290628132927190719286b376768381638632713270327283918386528132 box12112_12_gram181_run0_eq (box12112_12_gram181_run32_eq)

def box12112_12_gram181 : Tree 12 := .close 43 0x614343b2b372b432648142814321849043104210429681969286b263b3724081869064809086b2638063b3728491907186909183b263936290628132927190719286b376768381638632713270327283918386528132
private theorem box12112_12_gram181_checked : box12112_12_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram181_run (by decide +kernel)

def box12112_12_gram179 : Tree 12 := .split 6 0x936290627132613260329271 2 8 (-148025120143702) box12112_12_gram180 box12112_12_gram181
private theorem box12112_12_gram179_checked : box12112_12_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram178_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram179_run box12112_12_gram179_left_eq box12112_12_gram179_right_eq box12112_12_gram180_checked box12112_12_gram181_checked

private def box12112_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram178_right.bind (run row12112Orientation.signs 9 0x5032b1655063936286526532613260329271))).map Grid.toRows)
private def box12112_12_gram182_run0 : Option (Grid 12) := box12112_12_gram182_run0Rows.map Grid.ofRows
private theorem box12112_12_gram182_run0_eq : (box12112_12_gram178_right.bind (run row12112Orientation.signs 9 0x5032b1655063936286526532613260329271)) = box12112_12_gram182_run0 := by decide +kernel

private theorem box12112_12_gram182_run : box12112_12_gram178_right.bind (run row12112Orientation.signs 9 0x5032b1655063936286526532613260329271) = box12112_12_gram182_run0 :=
  box12112_12_gram182_run0_eq

private def box12112_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram182_run0 0 0 2 8 (-148025120143702) false).map Grid.toRows)
private def box12112_12_gram182_left : Option (Grid 12) := box12112_12_gram182_leftRows.map Grid.ofRows
private theorem box12112_12_gram182_left_eq : splitChild? row12112Orientation.signs box12112_12_gram182_run0 0 0 2 8 (-148025120143702) false = box12112_12_gram182_left := by decide +kernel

private def box12112_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram182_run0 0 0 2 8 (-148025120143702) true).map Grid.toRows)
private def box12112_12_gram182_right : Option (Grid 12) := box12112_12_gram182_rightRows.map Grid.ofRows
private theorem box12112_12_gram182_right_eq : splitChild? row12112Orientation.signs box12112_12_gram182_run0 0 0 2 8 (-148025120143702) true = box12112_12_gram182_right := by decide +kernel

private def box12112_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram182_left.bind (run row12112Orientation.signs 25 0x6194648186906480849190714031819690658193918395829362906271327032439192719286728391835082805286328132))).map Grid.toRows)
private def box12112_12_gram183_run0 : Option (Grid 12) := box12112_12_gram183_run0Rows.map Grid.ofRows
private theorem box12112_12_gram183_run0_eq : (box12112_12_gram182_left.bind (run row12112Orientation.signs 25 0x6194648186906480849190714031819690658193918395829362906271327032439192719286728391835082805286328132)) = box12112_12_gram183_run0 := by decide +kernel

private theorem box12112_12_gram183_run : box12112_12_gram182_left.bind (run row12112Orientation.signs 25 0x6194648186906480849190714031819690658193918395829362906271327032439192719286728391835082805286328132) = box12112_12_gram183_run0 :=
  box12112_12_gram183_run0_eq

def box12112_12_gram183 : Tree 12 := .close 25 0x6194648186906480849190714031819690658193918395829362906271327032439192719286728391835082805286328132
private theorem box12112_12_gram183_checked : box12112_12_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram183_run (by decide +kernel)

private def box12112_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram182_right.bind (run row12112Orientation.signs 19 0xb1a551bab1a5b563b372b172a1949183b263b37293629286b276768386327132728386528132))).map Grid.toRows)
private def box12112_12_gram184_run0 : Option (Grid 12) := box12112_12_gram184_run0Rows.map Grid.ofRows
private theorem box12112_12_gram184_run0_eq : (box12112_12_gram182_right.bind (run row12112Orientation.signs 19 0xb1a551bab1a5b563b372b172a1949183b263b37293629286b276768386327132728386528132)) = box12112_12_gram184_run0 := by decide +kernel

private theorem box12112_12_gram184_run : box12112_12_gram182_right.bind (run row12112Orientation.signs 19 0xb1a551bab1a5b563b372b172a1949183b263b37293629286b276768386327132728386528132) = box12112_12_gram184_run0 :=
  box12112_12_gram184_run0_eq

def box12112_12_gram184 : Tree 12 := .close 19 0xb1a551bab1a5b563b372b172a1949183b263b37293629286b276768386327132728386528132
private theorem box12112_12_gram184_checked : box12112_12_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram184_run (by decide +kernel)

def box12112_12_gram182 : Tree 12 := .split 9 0x5032b1655063936286526532613260329271 2 8 (-148025120143702) box12112_12_gram183 box12112_12_gram184
private theorem box12112_12_gram182_checked : box12112_12_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram178_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram182_run box12112_12_gram182_left_eq box12112_12_gram182_right_eq box12112_12_gram183_checked box12112_12_gram184_checked

def box12112_12_gram178 : Tree 12 := .split 13 0x7532728575327285753272857521728372638652653251322130 3 6 (-21694348053361) box12112_12_gram179 box12112_12_gram182
private theorem box12112_12_gram178_checked : box12112_12_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram166_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram178_run box12112_12_gram178_left_eq box12112_12_gram178_right_eq box12112_12_gram179_checked box12112_12_gram182_checked

def box12112_12_gram166 : Tree 12 := .split 0 0x0 2 3 (34464347539126) box12112_12_gram167 box12112_12_gram178
private theorem box12112_12_gram166_checked : box12112_12_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram166_run box12112_12_gram166_left_eq box12112_12_gram166_right_eq box12112_12_gram167_checked box12112_12_gram178_checked

private def box12112_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram165_right.bind (run row12112Orientation.signs 5 0x72638163863276838652))).map Grid.toRows)
private def box12112_12_gram185_run0 : Option (Grid 12) := box12112_12_gram185_run0Rows.map Grid.ofRows
private theorem box12112_12_gram185_run0_eq : (box12112_12_gram165_right.bind (run row12112Orientation.signs 5 0x72638163863276838652)) = box12112_12_gram185_run0 := by decide +kernel

private theorem box12112_12_gram185_run : box12112_12_gram165_right.bind (run row12112Orientation.signs 5 0x72638163863276838652) = box12112_12_gram185_run0 :=
  box12112_12_gram185_run0_eq

private def box12112_12_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram185_run0 0 0 2 3 (34464347539126) false).map Grid.toRows)
private def box12112_12_gram185_left : Option (Grid 12) := box12112_12_gram185_leftRows.map Grid.ofRows
private theorem box12112_12_gram185_left_eq : splitChild? row12112Orientation.signs box12112_12_gram185_run0 0 0 2 3 (34464347539126) false = box12112_12_gram185_left := by decide +kernel

private def box12112_12_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram185_run0 0 0 2 3 (34464347539126) true).map Grid.toRows)
private def box12112_12_gram185_right : Option (Grid 12) := box12112_12_gram185_rightRows.map Grid.ofRows
private theorem box12112_12_gram185_right_eq : splitChild? row12112Orientation.signs box12112_12_gram185_run0 0 0 2 3 (34464347539126) true = box12112_12_gram185_right := by decide +kernel

private def box12112_12_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram185_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13251324251431054baa2b8b3875386a8b5a28576b3b873b563b2635163b372b832653240315386b263b372653243814210b276b165768372838632813261322130))).map Grid.toRows)
private def box12112_12_gram186_run0 : Option (Grid 12) := box12112_12_gram186_run0Rows.map Grid.ofRows
private theorem box12112_12_gram186_run0_eq : (box12112_12_gram185_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13251324251431054baa2b8b3875386a8b5a28576b3b873b563b2635163b372b832653240315386b263b372653243814210b276b165768372838632813261322130)) = box12112_12_gram186_run0 := by decide +kernel

private def box12112_12_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram186_run0.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b132))).map Grid.toRows)
private def box12112_12_gram186_run32 : Option (Grid 12) := box12112_12_gram186_run32Rows.map Grid.ofRows
private theorem box12112_12_gram186_run32_eq : (box12112_12_gram186_run0.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b132)) = box12112_12_gram186_run32 := by decide +kernel

private theorem box12112_12_gram186_run : box12112_12_gram185_left.bind (run row12112Orientation.signs 48 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13251324251431054baa2b8b3875386a8b5a28576b3b873b563b2635163b372b832653240315386b263b372653243814210b276b165768372838632813261322130) = box12112_12_gram186_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13251324251431054baa2b8b3875386a8b5a28576b3b873b563b2635163b372b832653240315386b263b372653243814210b276b165768372838632813261322130 box12112_12_gram186_run0_eq (box12112_12_gram186_run32_eq)

def box12112_12_gram186 : Tree 12 := .close 48 0x51baa1b8a187a8b5a7b5b1a4b873b5637563a182b832b53275326532b432b13251324251431054baa2b8b3875386a8b5a28576b3b873b563b2635163b372b832653240315386b263b372653243814210b276b165768372838632813261322130
private theorem box12112_12_gram186_checked : box12112_12_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram186_run (by decide +kernel)

private def box12112_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram185_right.bind (run row12112Orientation.signs 21 0x76b3b263b372b263b372b263b063b372b263b372a0525032b276b1657683728350635382653260322130))).map Grid.toRows)
private def box12112_12_gram187_run0 : Option (Grid 12) := box12112_12_gram187_run0Rows.map Grid.ofRows
private theorem box12112_12_gram187_run0_eq : (box12112_12_gram185_right.bind (run row12112Orientation.signs 21 0x76b3b263b372b263b372b263b063b372b263b372a0525032b276b1657683728350635382653260322130)) = box12112_12_gram187_run0 := by decide +kernel

private theorem box12112_12_gram187_run : box12112_12_gram185_right.bind (run row12112Orientation.signs 21 0x76b3b263b372b263b372b263b063b372b263b372a0525032b276b1657683728350635382653260322130) = box12112_12_gram187_run0 :=
  box12112_12_gram187_run0_eq

private def box12112_12_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram187_run0 0 0 3 6 (-21694348053361) false).map Grid.toRows)
private def box12112_12_gram187_left : Option (Grid 12) := box12112_12_gram187_leftRows.map Grid.ofRows
private theorem box12112_12_gram187_left_eq : splitChild? row12112Orientation.signs box12112_12_gram187_run0 0 0 3 6 (-21694348053361) false = box12112_12_gram187_left := by decide +kernel

private def box12112_12_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram187_run0 0 0 3 6 (-21694348053361) true).map Grid.toRows)
private def box12112_12_gram187_right : Option (Grid 12) := box12112_12_gram187_rightRows.map Grid.ofRows
private theorem box12112_12_gram187_right_eq : splitChild? row12112Orientation.signs box12112_12_gram187_run0 0 0 3 6 (-21694348053361) true = box12112_12_gram187_right := by decide +kernel

private def box12112_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram187_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b5326532b1325132b032a150a0b85386a8b576b3b873b563b26372638063b372b83265325132b0325032538676b38673b2637263b3726532538676b3b263b3728632))).map Grid.toRows)
private def box12112_12_gram188_run0 : Option (Grid 12) := box12112_12_gram188_run0Rows.map Grid.ofRows
private theorem box12112_12_gram188_run0_eq : (box12112_12_gram187_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b5326532b1325132b032a150a0b85386a8b576b3b873b563b26372638063b372b83265325132b0325032538676b38673b2637263b3726532538676b3b263b3728632)) = box12112_12_gram188_run0 := by decide +kernel

private def box12112_12_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram188_run0.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b532))).map Grid.toRows)
private def box12112_12_gram188_run32 : Option (Grid 12) := box12112_12_gram188_run32Rows.map Grid.ofRows
private theorem box12112_12_gram188_run32_eq : (box12112_12_gram188_run0.bind (run row12112Orientation.signs 23 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b532)) = box12112_12_gram188_run32 := by decide +kernel

private theorem box12112_12_gram188_run : box12112_12_gram187_left.bind (run row12112Orientation.signs 55 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b5326532b1325132b032a150a0b85386a8b576b3b873b563b26372638063b372b83265325132b0325032538676b38673b2637263b3726532538676b3b263b3728632) = box12112_12_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b5326532b1325132b032a150a0b85386a8b576b3b873b563b26372638063b372b83265325132b0325032538676b38673b2637263b3726532538676b3b263b3728632 box12112_12_gram188_run0_eq (box12112_12_gram188_run32_eq)

def box12112_12_gram188 : Tree 12 := .close 55 0x51bab1a5b563b372a152b532b1325132a2b1a150a0b85386a8b5b1a5a285b8738673b563b2637263b372b832b5326532b1325132b032a150a0b85386a8b576b3b873b563b26372638063b372b83265325132b0325032538676b38673b2637263b3726532538676b3b263b3728632
private theorem box12112_12_gram188_checked : box12112_12_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram188_run (by decide +kernel)

private def box12112_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram187_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372a1526532b1325132a2b85386a8b5b8738673b863b563b2637263b37286326532))).map Grid.toRows)
private def box12112_12_gram189_run0 : Option (Grid 12) := box12112_12_gram189_run0Rows.map Grid.ofRows
private theorem box12112_12_gram189_run0_eq : (box12112_12_gram187_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372a1526532b1325132a2b85386a8b5b8738673b863b563b2637263b37286326532)) = box12112_12_gram189_run0 := by decide +kernel

private theorem box12112_12_gram189_run : box12112_12_gram187_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372a1526532b1325132a2b85386a8b5b8738673b863b563b2637263b37286326532) = box12112_12_gram189_run0 :=
  box12112_12_gram189_run0_eq

def box12112_12_gram189 : Tree 12 := .close 19 0xb1a5b563b372a1526532b1325132a2b85386a8b5b8738673b863b563b2637263b37286326532
private theorem box12112_12_gram189_checked : box12112_12_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram189_run (by decide +kernel)

def box12112_12_gram187 : Tree 12 := .split 21 0x76b3b263b372b263b372b263b063b372b263b372a0525032b276b1657683728350635382653260322130 3 6 (-21694348053361) box12112_12_gram188 box12112_12_gram189
private theorem box12112_12_gram187_checked : box12112_12_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram185_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram187_run box12112_12_gram187_left_eq box12112_12_gram187_right_eq box12112_12_gram188_checked box12112_12_gram189_checked

def box12112_12_gram185 : Tree 12 := .split 5 0x72638163863276838652 2 3 (34464347539126) box12112_12_gram186 box12112_12_gram187
private theorem box12112_12_gram185_checked : box12112_12_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram185_run box12112_12_gram185_left_eq box12112_12_gram185_right_eq box12112_12_gram186_checked box12112_12_gram187_checked

def box12112_12_gram165 : Tree 12 := .split 6 0x815351325163516265326132 2 8 (-136392300865727) box12112_12_gram166 box12112_12_gram185
theorem box12112_12_gram165_checked : box12112_12_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram164_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram165_run box12112_12_gram165_left_eq box12112_12_gram165_right_eq box12112_12_gram166_checked box12112_12_gram185_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
