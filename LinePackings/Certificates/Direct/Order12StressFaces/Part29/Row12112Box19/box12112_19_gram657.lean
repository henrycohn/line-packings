module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram641_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_19_gram657_run0 : Option (Grid 12) := box12112_19_gram657_run0Rows.map Grid.ofRows
private theorem box12112_19_gram657_run0_eq : (box12112_19_gram641_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_19_gram657_run0 := by decide +kernel

private theorem box12112_19_gram657_run : box12112_19_gram641_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_19_gram657_run0 :=
  box12112_19_gram657_run0_eq

private def box12112_19_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram657_run0 0 0 2 3 (50819758165927) false).map Grid.toRows)
private def box12112_19_gram657_left : Option (Grid 12) := box12112_19_gram657_leftRows.map Grid.ofRows
private theorem box12112_19_gram657_left_eq : splitChild? row12112Orientation.signs box12112_19_gram657_run0 0 0 2 3 (50819758165927) false = box12112_19_gram657_left := by decide +kernel

private def box12112_19_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram657_run0 0 0 2 3 (50819758165927) true).map Grid.toRows)
private def box12112_19_gram657_right : Option (Grid 12) := box12112_19_gram657_rightRows.map Grid.ofRows
private theorem box12112_19_gram657_right_eq : splitChild? row12112Orientation.signs box12112_19_gram657_run0 0 0 2 3 (50819758165927) true = box12112_19_gram657_right := by decide +kernel

private def box12112_19_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram657_left.bind (run row12112Orientation.signs 10 0xb387b873b263b387b873b387b873b362b2632130))).map Grid.toRows)
private def box12112_19_gram658_run0 : Option (Grid 12) := box12112_19_gram658_run0Rows.map Grid.ofRows
private theorem box12112_19_gram658_run0_eq : (box12112_19_gram657_left.bind (run row12112Orientation.signs 10 0xb387b873b263b387b873b387b873b362b2632130)) = box12112_19_gram658_run0 := by decide +kernel

private theorem box12112_19_gram658_run : box12112_19_gram657_left.bind (run row12112Orientation.signs 10 0xb387b873b263b387b873b387b873b362b2632130) = box12112_19_gram658_run0 :=
  box12112_19_gram658_run0_eq

private def box12112_19_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram658_run0 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram658_left : Option (Grid 12) := box12112_19_gram658_leftRows.map Grid.ofRows
private theorem box12112_19_gram658_left_eq : splitChild? row12112Orientation.signs box12112_19_gram658_run0 0 0 3 6 (88537680917979) false = box12112_19_gram658_left := by decide +kernel

private def box12112_19_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram658_run0 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram658_right : Option (Grid 12) := box12112_19_gram658_rightRows.map Grid.ofRows
private theorem box12112_19_gram658_right_eq : splitChild? row12112Orientation.signs box12112_19_gram658_run0 0 0 3 6 (88537680917979) true = box12112_19_gram658_right := by decide +kernel

private def box12112_19_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram658_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b3727285b1737563b2637263b362b3877683b873b263b36265326132))).map Grid.toRows)
private def box12112_19_gram659_run0 : Option (Grid 12) := box12112_19_gram659_run0Rows.map Grid.ofRows
private theorem box12112_19_gram659_run0_eq : (box12112_19_gram658_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b3727285b1737563b2637263b362b3877683b873b263b36265326132)) = box12112_19_gram659_run0 := by decide +kernel

private theorem box12112_19_gram659_run : box12112_19_gram658_left.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b362b263b3727285b1737563b2637263b362b3877683b873b263b36265326132) = box12112_19_gram659_run0 :=
  box12112_19_gram659_run0_eq

private def box12112_19_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram659_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram659_left : Option (Grid 12) := box12112_19_gram659_leftRows.map Grid.ofRows
private theorem box12112_19_gram659_left_eq : splitChild? row12112Orientation.signs box12112_19_gram659_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram659_left := by decide +kernel

private def box12112_19_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram659_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram659_right : Option (Grid 12) := box12112_19_gram659_rightRows.map Grid.ofRows
private theorem box12112_19_gram659_right_eq : splitChild? row12112Orientation.signs box12112_19_gram659_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram659_right := by decide +kernel

private def box12112_19_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram659_left.bind (run row12112Orientation.signs 16 0x516351b2b132b563b263b372b362b263b372b362a28572857283b263b372b362))).map Grid.toRows)
private def box12112_19_gram660_run0 : Option (Grid 12) := box12112_19_gram660_run0Rows.map Grid.ofRows
private theorem box12112_19_gram660_run0_eq : (box12112_19_gram659_left.bind (run row12112Orientation.signs 16 0x516351b2b132b563b263b372b362b263b372b362a28572857283b263b372b362)) = box12112_19_gram660_run0 := by decide +kernel

private theorem box12112_19_gram660_run : box12112_19_gram659_left.bind (run row12112Orientation.signs 16 0x516351b2b132b563b263b372b362b263b372b362a28572857283b263b372b362) = box12112_19_gram660_run0 :=
  box12112_19_gram660_run0_eq

private def box12112_19_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram660_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram660_left : Option (Grid 12) := box12112_19_gram660_leftRows.map Grid.ofRows
private theorem box12112_19_gram660_left_eq : splitChild? row12112Orientation.signs box12112_19_gram660_run0 0 0 2 3 (37340539293347) false = box12112_19_gram660_left := by decide +kernel

private def box12112_19_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram660_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram660_right : Option (Grid 12) := box12112_19_gram660_rightRows.map Grid.ofRows
private theorem box12112_19_gram660_right_eq : splitChild? row12112Orientation.signs box12112_19_gram660_run0 0 0 2 3 (37340539293347) true = box12112_19_gram660_right := by decide +kernel

private def box12112_19_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram660_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372b362a352a632b5326532b132a1325132a3b853b8a2b8a3b6a8b5a285728582b3b873b5637563b26376b2b37272b3b263b372b362653261322130))).map Grid.toRows)
private def box12112_19_gram661_run0 : Option (Grid 12) := box12112_19_gram661_run0Rows.map Grid.ofRows
private theorem box12112_19_gram661_run0_eq : (box12112_19_gram660_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372b362a352a632b5326532b132a1325132a3b853b8a2b8a3b6a8b5a285728582b3b873b5637563b26376b2b37272b3b263b372b362653261322130)) = box12112_19_gram661_run0 := by decide +kernel

private def box12112_19_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram661_run0.bind (run row12112Orientation.signs 3 0x51baa165a6b3))).map Grid.toRows)
private def box12112_19_gram661_run32 : Option (Grid 12) := box12112_19_gram661_run32Rows.map Grid.ofRows
private theorem box12112_19_gram661_run32_eq : (box12112_19_gram661_run0.bind (run row12112Orientation.signs 3 0x51baa165a6b3)) = box12112_19_gram661_run32 := by decide +kernel

private theorem box12112_19_gram661_run : box12112_19_gram660_left.bind (run row12112Orientation.signs 35 0x51baa165a6b3b583b873b372b362a352a632b5326532b132a1325132a3b853b8a2b8a3b6a8b5a285728582b3b873b5637563b26376b2b37272b3b263b372b362653261322130) = box12112_19_gram661_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa165a6b3b583b873b372b362a352a632b5326532b132a1325132a3b853b8a2b8a3b6a8b5a285728582b3b873b5637563b26376b2b37272b3b263b372b362653261322130 box12112_19_gram661_run0_eq (box12112_19_gram661_run32_eq)

def box12112_19_gram661 : Tree 12 := .close 35 0x51baa165a6b3b583b873b372b362a352a632b5326532b132a1325132a3b853b8a2b8a3b6a8b5a285728582b3b873b5637563b26376b2b37272b3b263b372b362653261322130
private theorem box12112_19_gram661_checked : box12112_19_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram660_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram661_run (by decide +kernel)

private def box12112_19_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram660_right.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2b3729172b362a15275b8a2b8a8b5728572b3b873b563b263b372b36275327132728572b3b263b372b3627532728572837563b263b372b3626532613251322130))).map Grid.toRows)
private def box12112_19_gram662_run0 : Option (Grid 12) := box12112_19_gram662_run0Rows.map Grid.ofRows
private theorem box12112_19_gram662_run0_eq : (box12112_19_gram660_right.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2b3729172b362a15275b8a2b8a8b5728572b3b873b563b263b372b36275327132728572b3b263b372b3627532728572837563b263b372b3626532613251322130)) = box12112_19_gram662_run0 := by decide +kernel

private def box12112_19_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram662_run0.bind (run row12112Orientation.signs 24 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2))).map Grid.toRows)
private def box12112_19_gram662_run32 : Option (Grid 12) := box12112_19_gram662_run32Rows.map Grid.ofRows
private theorem box12112_19_gram662_run32_eq : (box12112_19_gram662_run0.bind (run row12112Orientation.signs 24 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2)) = box12112_19_gram662_run32 := by decide +kernel

private theorem box12112_19_gram662_run : box12112_19_gram660_right.bind (run row12112Orientation.signs 56 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2b3729172b362a15275b8a2b8a8b5728572b3b873b563b263b372b36275327132728572b3b263b372b3627532728572837563b263b372b3626532613251322130) = box12112_19_gram662_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2b3729172b362a15275b8a2b8a8b5728572b3b873b563b263b372b36275327132728572b3b263b372b3627532728572837563b263b372b3626532613251322130 box12112_19_gram662_run0_eq (box12112_19_gram662_run32_eq)

def box12112_19_gram662 : Tree 12 := .close 56 0x51bab1a5a165a194a6b3a6b2b3729172a352b532b1327132a321a3b8a2b8a3b6a8b57285a19472b3b873b563b263a6b2b3729172b362a15275b8a2b8a8b5728572b3b873b563b263b372b36275327132728572b3b263b372b3627532728572837563b263b372b3626532613251322130
private theorem box12112_19_gram662_checked : box12112_19_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram660_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram662_run (by decide +kernel)

def box12112_19_gram660 : Tree 12 := .split 16 0x516351b2b132b563b263b372b362b263b372b362a28572857283b263b372b362 2 3 (37340539293347) box12112_19_gram661 box12112_19_gram662
private theorem box12112_19_gram660_checked : box12112_19_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram659_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram660_run box12112_19_gram660_left_eq box12112_19_gram660_right_eq box12112_19_gram661_checked box12112_19_gram662_checked

private def box12112_19_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram659_right.bind (run row12112Orientation.signs 5 0x32b6b283b873b3727283))).map Grid.toRows)
private def box12112_19_gram663_run0 : Option (Grid 12) := box12112_19_gram663_run0Rows.map Grid.ofRows
private theorem box12112_19_gram663_run0_eq : (box12112_19_gram659_right.bind (run row12112Orientation.signs 5 0x32b6b283b873b3727283)) = box12112_19_gram663_run0 := by decide +kernel

private theorem box12112_19_gram663_run : box12112_19_gram659_right.bind (run row12112Orientation.signs 5 0x32b6b283b873b3727283) = box12112_19_gram663_run0 :=
  box12112_19_gram663_run0_eq

def box12112_19_gram663 : Tree 12 := .close 5 0x32b6b283b873b3727283
private theorem box12112_19_gram663_checked : box12112_19_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram659_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram663_run (by decide +kernel)

def box12112_19_gram659 : Tree 12 := .split 21 0xb263b372b362b263b372b362b263b3727285b1737563b2637263b362b3877683b873b263b36265326132 2 8 (-138624396537689) box12112_19_gram660 box12112_19_gram663
private theorem box12112_19_gram659_checked : box12112_19_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram659_run box12112_19_gram659_left_eq box12112_19_gram659_right_eq box12112_19_gram660_checked box12112_19_gram663_checked

private def box12112_19_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram658_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b382b372b3b583b873b563b26351b2b372b362b5326532b132213053b832b6b873b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532))).map Grid.toRows)
private def box12112_19_gram664_run0 : Option (Grid 12) := box12112_19_gram664_run0Rows.map Grid.ofRows
private theorem box12112_19_gram664_run0_eq : (box12112_19_gram658_right.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b382b372b3b583b873b563b26351b2b372b362b5326532b132213053b832b6b873b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532)) = box12112_19_gram664_run0 := by decide +kernel

private def box12112_19_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram664_run0.bind (run row12112Orientation.signs 20 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b3))).map Grid.toRows)
private def box12112_19_gram664_run32 : Option (Grid 12) := box12112_19_gram664_run32Rows.map Grid.ofRows
private theorem box12112_19_gram664_run32_eq : (box12112_19_gram664_run0.bind (run row12112Orientation.signs 20 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b3)) = box12112_19_gram664_run32 := by decide +kernel

private theorem box12112_19_gram664_run : box12112_19_gram658_right.bind (run row12112Orientation.signs 52 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b382b372b3b583b873b563b26351b2b372b362b5326532b132213053b832b6b873b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532) = box12112_19_gram664_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b382b372b3b583b873b563b26351b2b372b362b5326532b132213053b832b6b873b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532 box12112_19_gram664_run0_eq (box12112_19_gram664_run32_eq)

def box12112_19_gram664 : Tree 12 := .close 52 0xb1a5a194b583b873b372b1729172b532a1327132513292712130a3b853b8a3b732b6a8b5728575b382b372b3b583b873b563b26351b2b372b362b5326532b132213053b832b6b873b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532
private theorem box12112_19_gram664_checked : box12112_19_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram658_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram664_run (by decide +kernel)

def box12112_19_gram658 : Tree 12 := .split 10 0xb387b873b263b387b873b387b873b362b2632130 3 6 (88537680917979) box12112_19_gram659 box12112_19_gram664
private theorem box12112_19_gram658_checked : box12112_19_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram658_run box12112_19_gram658_left_eq box12112_19_gram658_right_eq box12112_19_gram659_checked box12112_19_gram664_checked

private theorem box12112_19_gram665_run : box12112_19_gram657_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram657_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram657_right

private def box12112_19_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram657_right 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram665_left : Option (Grid 12) := box12112_19_gram665_leftRows.map Grid.ofRows
private theorem box12112_19_gram665_left_eq : splitChild? row12112Orientation.signs box12112_19_gram657_right 0 0 3 6 (88537680917979) false = box12112_19_gram665_left := by decide +kernel

private def box12112_19_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram657_right 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram665_right : Option (Grid 12) := box12112_19_gram665_rightRows.map Grid.ofRows
private theorem box12112_19_gram665_right_eq : splitChild? row12112Orientation.signs box12112_19_gram657_right 0 0 3 6 (88537680917979) true = box12112_19_gram665_right := by decide +kernel

private def box12112_19_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram665_left.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_19_gram666_run0 : Option (Grid 12) := box12112_19_gram666_run0Rows.map Grid.ofRows
private theorem box12112_19_gram666_run0_eq : (box12112_19_gram665_left.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_19_gram666_run0 := by decide +kernel

private theorem box12112_19_gram666_run : box12112_19_gram665_left.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_19_gram666_run0 :=
  box12112_19_gram666_run0_eq

private def box12112_19_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram666_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram666_left : Option (Grid 12) := box12112_19_gram666_leftRows.map Grid.ofRows
private theorem box12112_19_gram666_left_eq : splitChild? row12112Orientation.signs box12112_19_gram666_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram666_left := by decide +kernel

private def box12112_19_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram666_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram666_right : Option (Grid 12) := box12112_19_gram666_rightRows.map Grid.ofRows
private theorem box12112_19_gram666_right_eq : splitChild? row12112Orientation.signs box12112_19_gram666_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram666_right := by decide +kernel

private def box12112_19_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram666_left.bind (run row12112Orientation.signs 4 0xb120b263b063a285))).map Grid.toRows)
private def box12112_19_gram667_run0 : Option (Grid 12) := box12112_19_gram667_run0Rows.map Grid.ofRows
private theorem box12112_19_gram667_run0_eq : (box12112_19_gram666_left.bind (run row12112Orientation.signs 4 0xb120b263b063a285)) = box12112_19_gram667_run0 := by decide +kernel

private theorem box12112_19_gram667_run : box12112_19_gram666_left.bind (run row12112Orientation.signs 4 0xb120b263b063a285) = box12112_19_gram667_run0 :=
  box12112_19_gram667_run0_eq

private def box12112_19_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram667_run0 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram667_left : Option (Grid 12) := box12112_19_gram667_leftRows.map Grid.ofRows
private theorem box12112_19_gram667_left_eq : splitChild? row12112Orientation.signs box12112_19_gram667_run0 0 0 2 3 (64298977038506) false = box12112_19_gram667_left := by decide +kernel

private def box12112_19_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram667_run0 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram667_right : Option (Grid 12) := box12112_19_gram667_rightRows.map Grid.ofRows
private theorem box12112_19_gram667_right_eq : splitChild? row12112Orientation.signs box12112_19_gram667_run0 0 0 2 3 (64298977038506) true = box12112_19_gram667_right := by decide +kernel

private def box12112_19_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram667_left.bind (run row12112Orientation.signs 27 0x76b2b372b263b372b362b263b372b362b263b372b362a721b263b3727285a194b263b372917275217285b26392717521728351322130))).map Grid.toRows)
private def box12112_19_gram668_run0 : Option (Grid 12) := box12112_19_gram668_run0Rows.map Grid.ofRows
private theorem box12112_19_gram668_run0_eq : (box12112_19_gram667_left.bind (run row12112Orientation.signs 27 0x76b2b372b263b372b362b263b372b362b263b372b362a721b263b3727285a194b263b372917275217285b26392717521728351322130)) = box12112_19_gram668_run0 := by decide +kernel

private theorem box12112_19_gram668_run : box12112_19_gram667_left.bind (run row12112Orientation.signs 27 0x76b2b372b263b372b362b263b372b362b263b372b362a721b263b3727285a194b263b372917275217285b26392717521728351322130) = box12112_19_gram668_run0 :=
  box12112_19_gram668_run0_eq

private def box12112_19_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram668_run0 0 0 3 6 (76643224788993) false).map Grid.toRows)
private def box12112_19_gram668_left : Option (Grid 12) := box12112_19_gram668_leftRows.map Grid.ofRows
private theorem box12112_19_gram668_left_eq : splitChild? row12112Orientation.signs box12112_19_gram668_run0 0 0 3 6 (76643224788993) false = box12112_19_gram668_left := by decide +kernel

private def box12112_19_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram668_run0 0 0 3 6 (76643224788993) true).map Grid.toRows)
private def box12112_19_gram668_right : Option (Grid 12) := box12112_19_gram668_rightRows.map Grid.ofRows
private theorem box12112_19_gram668_right_eq : splitChild? row12112Orientation.signs box12112_19_gram668_run0 0 0 3 6 (76643224788993) true = box12112_19_gram668_right := by decide +kernel

private def box12112_19_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram668_left.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152b132a2b1a251b32151bab1a5b563b263b372a152b132a2b1b321b1a57285a194b5637563b26391626532b1326132))).map Grid.toRows)
private def box12112_19_gram669_run0 : Option (Grid 12) := box12112_19_gram669_run0Rows.map Grid.ofRows
private theorem box12112_19_gram669_run0_eq : (box12112_19_gram668_left.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152b132a2b1a251b32151bab1a5b563b263b372a152b132a2b1b321b1a57285a194b5637563b26391626532b1326132)) = box12112_19_gram669_run0 := by decide +kernel

private theorem box12112_19_gram669_run : box12112_19_gram668_left.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152b132a2b1a251b32151bab1a5b563b263b372a152b132a2b1b321b1a57285a194b5637563b26391626532b1326132) = box12112_19_gram669_run0 :=
  box12112_19_gram669_run0_eq

def box12112_19_gram669 : Tree 12 := .close 26 0xa1b2b1a2a152b132a2b1a251b32151bab1a5b563b263b372a152b132a2b1b321b1a57285a194b5637563b26391626532b1326132
private theorem box12112_19_gram669_checked : box12112_19_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram668_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram669_run (by decide +kernel)

private def box12112_19_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram668_right.bind (run row12112Orientation.signs 25 0xba32a2b1a351a251a321532151baa3b8a8b5b1a5b873b563b372a152a2b1a3b7b1a5a194b563b263b36291626532b1326132))).map Grid.toRows)
private def box12112_19_gram670_run0 : Option (Grid 12) := box12112_19_gram670_run0Rows.map Grid.ofRows
private theorem box12112_19_gram670_run0_eq : (box12112_19_gram668_right.bind (run row12112Orientation.signs 25 0xba32a2b1a351a251a321532151baa3b8a8b5b1a5b873b563b372a152a2b1a3b7b1a5a194b563b263b36291626532b1326132)) = box12112_19_gram670_run0 := by decide +kernel

private theorem box12112_19_gram670_run : box12112_19_gram668_right.bind (run row12112Orientation.signs 25 0xba32a2b1a351a251a321532151baa3b8a8b5b1a5b873b563b372a152a2b1a3b7b1a5a194b563b263b36291626532b1326132) = box12112_19_gram670_run0 :=
  box12112_19_gram670_run0_eq

def box12112_19_gram670 : Tree 12 := .close 25 0xba32a2b1a351a251a321532151baa3b8a8b5b1a5b873b563b372a152a2b1a3b7b1a5a194b563b263b36291626532b1326132
private theorem box12112_19_gram670_checked : box12112_19_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram668_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram670_run (by decide +kernel)

def box12112_19_gram668 : Tree 12 := .split 27 0x76b2b372b263b372b362b263b372b362b263b372b362a721b263b3727285a194b263b372917275217285b26392717521728351322130 3 6 (76643224788993) box12112_19_gram669 box12112_19_gram670
private theorem box12112_19_gram668_checked : box12112_19_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram667_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram668_run box12112_19_gram668_left_eq box12112_19_gram668_right_eq box12112_19_gram669_checked box12112_19_gram670_checked

private def box12112_19_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram667_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram671_run0 : Option (Grid 12) := box12112_19_gram671_run0Rows.map Grid.ofRows
private theorem box12112_19_gram671_run0_eq : (box12112_19_gram667_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram671_run0 := by decide +kernel

private theorem box12112_19_gram671_run : box12112_19_gram667_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram671_run0 :=
  box12112_19_gram671_run0_eq

def box12112_19_gram671 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram671_checked : box12112_19_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram671_run (by decide +kernel)

def box12112_19_gram667 : Tree 12 := .split 4 0xb120b263b063a285 2 3 (64298977038506) box12112_19_gram668 box12112_19_gram671
private theorem box12112_19_gram667_checked : box12112_19_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram666_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram667_run box12112_19_gram667_left_eq box12112_19_gram667_right_eq box12112_19_gram668_checked box12112_19_gram671_checked

private theorem box12112_19_gram672_run : box12112_19_gram666_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram666_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram666_right

private def box12112_19_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram666_right 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram672_left : Option (Grid 12) := box12112_19_gram672_leftRows.map Grid.ofRows
private theorem box12112_19_gram672_left_eq : splitChild? row12112Orientation.signs box12112_19_gram666_right 0 0 2 3 (64298977038506) false = box12112_19_gram672_left := by decide +kernel

private def box12112_19_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram666_right 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram672_right : Option (Grid 12) := box12112_19_gram672_rightRows.map Grid.ofRows
private theorem box12112_19_gram672_right_eq : splitChild? row12112Orientation.signs box12112_19_gram666_right 0 0 2 3 (64298977038506) true = box12112_19_gram672_right := by decide +kernel

private def box12112_19_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram672_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130))).map Grid.toRows)
private def box12112_19_gram673_run0 : Option (Grid 12) := box12112_19_gram673_run0Rows.map Grid.ofRows
private theorem box12112_19_gram673_run0_eq : (box12112_19_gram672_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130)) = box12112_19_gram673_run0 := by decide +kernel

private theorem box12112_19_gram673_run : box12112_19_gram672_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130) = box12112_19_gram673_run0 :=
  box12112_19_gram673_run0_eq

private def box12112_19_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram673_run0 0 0 3 6 (76643224788993) false).map Grid.toRows)
private def box12112_19_gram673_left : Option (Grid 12) := box12112_19_gram673_leftRows.map Grid.ofRows
private theorem box12112_19_gram673_left_eq : splitChild? row12112Orientation.signs box12112_19_gram673_run0 0 0 3 6 (76643224788993) false = box12112_19_gram673_left := by decide +kernel

private def box12112_19_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram673_run0 0 0 3 6 (76643224788993) true).map Grid.toRows)
private def box12112_19_gram673_right : Option (Grid 12) := box12112_19_gram673_rightRows.map Grid.ofRows
private theorem box12112_19_gram673_right_eq : splitChild? row12112Orientation.signs box12112_19_gram673_run0 0 0 3 6 (76643224788993) true = box12112_19_gram673_right := by decide +kernel

private def box12112_19_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram673_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5b563b263b372b13272857563b2637263b372b3627285a19476837563b2637263b372916265326132))).map Grid.toRows)
private def box12112_19_gram674_run0 : Option (Grid 12) := box12112_19_gram674_run0Rows.map Grid.ofRows
private theorem box12112_19_gram674_run0_eq : (box12112_19_gram673_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5b563b263b372b13272857563b2637263b372b3627285a19476837563b2637263b372916265326132)) = box12112_19_gram674_run0 := by decide +kernel

private theorem box12112_19_gram674_run : box12112_19_gram673_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5b563b263b372b13272857563b2637263b372b3627285a19476837563b2637263b372916265326132) = box12112_19_gram674_run0 :=
  box12112_19_gram674_run0_eq

def box12112_19_gram674 : Tree 12 := .close 32 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b321b1a5b563b263b372b13272857563b2637263b372b3627285a19476837563b2637263b372916265326132
private theorem box12112_19_gram674_checked : box12112_19_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram673_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram674_run (by decide +kernel)

private def box12112_19_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram673_right.bind (run row12112Orientation.signs 29 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172a152b132a2b8a8b57285a194b873b5637563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_19_gram675_run0 : Option (Grid 12) := box12112_19_gram675_run0Rows.map Grid.ofRows
private theorem box12112_19_gram675_run0_eq : (box12112_19_gram673_right.bind (run row12112Orientation.signs 29 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172a152b132a2b8a8b57285a194b873b5637563b2637263b372b362916265326132)) = box12112_19_gram675_run0 := by decide +kernel

private theorem box12112_19_gram675_run : box12112_19_gram673_right.bind (run row12112Orientation.signs 29 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172a152b132a2b8a8b57285a194b873b5637563b2637263b372b362916265326132) = box12112_19_gram675_run0 :=
  box12112_19_gram675_run0_eq

def box12112_19_gram675 : Tree 12 := .close 29 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172a152b132a2b8a8b57285a194b873b5637563b2637263b372b362916265326132
private theorem box12112_19_gram675_checked : box12112_19_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram675_run (by decide +kernel)

def box12112_19_gram673 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130 3 6 (76643224788993) box12112_19_gram674 box12112_19_gram675
private theorem box12112_19_gram673_checked : box12112_19_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram672_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram673_run box12112_19_gram673_left_eq box12112_19_gram673_right_eq box12112_19_gram674_checked box12112_19_gram675_checked

private def box12112_19_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram672_right.bind (run row12112Orientation.signs 17 0xb263b3727285b263b37292717521b160728572837563b263b0634253613251322130))).map Grid.toRows)
private def box12112_19_gram676_run0 : Option (Grid 12) := box12112_19_gram676_run0Rows.map Grid.ofRows
private theorem box12112_19_gram676_run0_eq : (box12112_19_gram672_right.bind (run row12112Orientation.signs 17 0xb263b3727285b263b37292717521b160728572837563b263b0634253613251322130)) = box12112_19_gram676_run0 := by decide +kernel

private theorem box12112_19_gram676_run : box12112_19_gram672_right.bind (run row12112Orientation.signs 17 0xb263b3727285b263b37292717521b160728572837563b263b0634253613251322130) = box12112_19_gram676_run0 :=
  box12112_19_gram676_run0_eq

private def box12112_19_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram676_run0 0 0 3 6 (76643224788993) false).map Grid.toRows)
private def box12112_19_gram676_left : Option (Grid 12) := box12112_19_gram676_leftRows.map Grid.ofRows
private theorem box12112_19_gram676_left_eq : splitChild? row12112Orientation.signs box12112_19_gram676_run0 0 0 3 6 (76643224788993) false = box12112_19_gram676_left := by decide +kernel

private def box12112_19_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram676_run0 0 0 3 6 (76643224788993) true).map Grid.toRows)
private def box12112_19_gram676_right : Option (Grid 12) := box12112_19_gram676_rightRows.map Grid.ofRows
private theorem box12112_19_gram676_right_eq : splitChild? row12112Orientation.signs box12112_19_gram676_run0 0 0 3 6 (76643224788993) true = box12112_19_gram676_right := by decide +kernel

private def box12112_19_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram676_left.bind (run row12112Orientation.signs 22 0x4210b263b3724031b263b372439172857563b2637063b37293629271a1947683b263b3729162653261326032))).map Grid.toRows)
private def box12112_19_gram677_run0 : Option (Grid 12) := box12112_19_gram677_run0Rows.map Grid.ofRows
private theorem box12112_19_gram677_run0_eq : (box12112_19_gram676_left.bind (run row12112Orientation.signs 22 0x4210b263b3724031b263b372439172857563b2637063b37293629271a1947683b263b3729162653261326032)) = box12112_19_gram677_run0 := by decide +kernel

private theorem box12112_19_gram677_run : box12112_19_gram676_left.bind (run row12112Orientation.signs 22 0x4210b263b3724031b263b372439172857563b2637063b37293629271a1947683b263b3729162653261326032) = box12112_19_gram677_run0 :=
  box12112_19_gram677_run0_eq

private def box12112_19_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram677_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram677_left : Option (Grid 12) := box12112_19_gram677_leftRows.map Grid.ofRows
private theorem box12112_19_gram677_left_eq : splitChild? row12112Orientation.signs box12112_19_gram677_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram677_left := by decide +kernel

private def box12112_19_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram677_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram677_right : Option (Grid 12) := box12112_19_gram677_rightRows.map Grid.ofRows
private theorem box12112_19_gram677_right_eq : splitChild? row12112Orientation.signs box12112_19_gram677_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram677_right := by decide +kernel

private def box12112_19_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram677_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a57285b563b263b372b172936292717521728572837183b263b372815281327280))).map Grid.toRows)
private def box12112_19_gram678_run0 : Option (Grid 12) := box12112_19_gram678_run0Rows.map Grid.ofRows
private theorem box12112_19_gram678_run0_eq : (box12112_19_gram677_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a57285b563b263b372b172936292717521728572837183b263b372815281327280)) = box12112_19_gram678_run0 := by decide +kernel

private def box12112_19_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram678_run0.bind (run row12112Orientation.signs 5 0xb1a2a152b142b432a2b1))).map Grid.toRows)
private def box12112_19_gram678_run32 : Option (Grid 12) := box12112_19_gram678_run32Rows.map Grid.ofRows
private theorem box12112_19_gram678_run32_eq : (box12112_19_gram678_run0.bind (run row12112Orientation.signs 5 0xb1a2a152b142b432a2b1)) = box12112_19_gram678_run32 := by decide +kernel

private theorem box12112_19_gram678_run : box12112_19_gram677_left.bind (run row12112Orientation.signs 37 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a57285b563b263b372b172936292717521728572837183b263b372815281327280) = box12112_19_gram678_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a57285b563b263b372b172936292717521728572837183b263b372815281327280 box12112_19_gram678_run0_eq (box12112_19_gram678_run32_eq)

def box12112_19_gram678 : Tree 12 := .close 37 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a57285b563b263b372b172936292717521728572837183b263b372815281327280
private theorem box12112_19_gram678_checked : box12112_19_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram678_run (by decide +kernel)

private def box12112_19_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram677_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432b132a2b14251432151ba42a5b563a152a2b1b263b372a152b132a2b1b1a5b563b263b372b17272857183b263b37281528132))).map Grid.toRows)
private def box12112_19_gram679_run0 : Option (Grid 12) := box12112_19_gram679_run0Rows.map Grid.ofRows
private theorem box12112_19_gram679_run0_eq : (box12112_19_gram677_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432b132a2b14251432151ba42a5b563a152a2b1b263b372a152b132a2b1b1a5b563b263b372b17272857183b263b37281528132)) = box12112_19_gram679_run0 := by decide +kernel

private theorem box12112_19_gram679_run : box12112_19_gram677_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432b132a2b14251432151ba42a5b563a152a2b1b263b372a152b132a2b1b1a5b563b263b372b17272857183b263b37281528132) = box12112_19_gram679_run0 :=
  box12112_19_gram679_run0_eq

def box12112_19_gram679 : Tree 12 := .close 28 0xb1a4a152b432b132a2b14251432151ba42a5b563a152a2b1b263b372a152b132a2b1b1a5b563b263b372b17272857183b263b37281528132
private theorem box12112_19_gram679_checked : box12112_19_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram679_run (by decide +kernel)

def box12112_19_gram677 : Tree 12 := .split 22 0x4210b263b3724031b263b372439172857563b2637063b37293629271a1947683b263b3729162653261326032 2 8 (-127148088925997) box12112_19_gram678 box12112_19_gram679
private theorem box12112_19_gram677_checked : box12112_19_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram676_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram677_run box12112_19_gram677_left_eq box12112_19_gram677_right_eq box12112_19_gram678_checked box12112_19_gram679_checked

private def box12112_19_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram676_right.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5b563b263b372b172b36293629271403172857563b2637263b372b36243917285a19476837563b263b372b3629362916265326132))).map Grid.toRows)
private def box12112_19_gram680_run0 : Option (Grid 12) := box12112_19_gram680_run0Rows.map Grid.ofRows
private theorem box12112_19_gram680_run0_eq : (box12112_19_gram676_right.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5b563b263b372b172b36293629271403172857563b2637263b372b36243917285a19476837563b263b372b3629362916265326132)) = box12112_19_gram680_run0 := by decide +kernel

private def box12112_19_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram680_run0.bind (run row12112Orientation.signs 16 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152))).map Grid.toRows)
private def box12112_19_gram680_run32 : Option (Grid 12) := box12112_19_gram680_run32Rows.map Grid.ofRows
private theorem box12112_19_gram680_run32_eq : (box12112_19_gram680_run0.bind (run row12112Orientation.signs 16 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152)) = box12112_19_gram680_run32 := by decide +kernel

private theorem box12112_19_gram680_run : box12112_19_gram676_right.bind (run row12112Orientation.signs 48 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5b563b263b372b172b36293629271403172857563b2637263b372b36243917285a19476837563b263b372b3629362916265326132) = box12112_19_gram680_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5b563b263b372b172b36293629271403172857563b2637263b372b36243917285a19476837563b263b372b3629362916265326132 box12112_19_gram680_run0_eq (box12112_19_gram680_run32_eq)

def box12112_19_gram680 : Tree 12 := .close 48 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4b563b372a152b432b132a2b143914210b1a5b563b263b372b172b36293629271403172857563b2637263b372b36243917285a19476837563b263b372b3629362916265326132
private theorem box12112_19_gram680_checked : box12112_19_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram676_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram680_run (by decide +kernel)

def box12112_19_gram676 : Tree 12 := .split 17 0xb263b3727285b263b37292717521b160728572837563b263b0634253613251322130 3 6 (76643224788993) box12112_19_gram677 box12112_19_gram680
private theorem box12112_19_gram676_checked : box12112_19_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram672_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram676_run box12112_19_gram676_left_eq box12112_19_gram676_right_eq box12112_19_gram677_checked box12112_19_gram680_checked

def box12112_19_gram672 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram673 box12112_19_gram676
private theorem box12112_19_gram672_checked : box12112_19_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram666_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram672_run box12112_19_gram672_left_eq box12112_19_gram672_right_eq box12112_19_gram673_checked box12112_19_gram676_checked

def box12112_19_gram666 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-138624396537689) box12112_19_gram667 box12112_19_gram672
private theorem box12112_19_gram666_checked : box12112_19_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram665_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram666_run box12112_19_gram666_left_eq box12112_19_gram666_right_eq box12112_19_gram667_checked box12112_19_gram672_checked

private def box12112_19_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram665_right.bind (run row12112Orientation.signs 10 0x75637263b12051207683b263b063506365326032))).map Grid.toRows)
private def box12112_19_gram681_run0 : Option (Grid 12) := box12112_19_gram681_run0Rows.map Grid.ofRows
private theorem box12112_19_gram681_run0_eq : (box12112_19_gram665_right.bind (run row12112Orientation.signs 10 0x75637263b12051207683b263b063506365326032)) = box12112_19_gram681_run0 := by decide +kernel

private theorem box12112_19_gram681_run : box12112_19_gram665_right.bind (run row12112Orientation.signs 10 0x75637263b12051207683b263b063506365326032) = box12112_19_gram681_run0 :=
  box12112_19_gram681_run0_eq

private def box12112_19_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram681_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram681_left : Option (Grid 12) := box12112_19_gram681_leftRows.map Grid.ofRows
private theorem box12112_19_gram681_left_eq : splitChild? row12112Orientation.signs box12112_19_gram681_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram681_left := by decide +kernel

private def box12112_19_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram681_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram681_right : Option (Grid 12) := box12112_19_gram681_rightRows.map Grid.ofRows
private theorem box12112_19_gram681_right_eq : splitChild? row12112Orientation.signs box12112_19_gram681_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram681_right := by decide +kernel

private def box12112_19_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram681_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857283))).map Grid.toRows)
private def box12112_19_gram682_run0 : Option (Grid 12) := box12112_19_gram682_run0Rows.map Grid.ofRows
private theorem box12112_19_gram682_run0_eq : (box12112_19_gram681_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857283)) = box12112_19_gram682_run0 := by decide +kernel

private theorem box12112_19_gram682_run : box12112_19_gram681_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857283) = box12112_19_gram682_run0 :=
  box12112_19_gram682_run0_eq

private def box12112_19_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram682_run0 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram682_left : Option (Grid 12) := box12112_19_gram682_leftRows.map Grid.ofRows
private theorem box12112_19_gram682_left_eq : splitChild? row12112Orientation.signs box12112_19_gram682_run0 0 0 2 3 (64298977038506) false = box12112_19_gram682_left := by decide +kernel

private def box12112_19_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram682_run0 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram682_right : Option (Grid 12) := box12112_19_gram682_rightRows.map Grid.ofRows
private theorem box12112_19_gram682_right_eq : splitChild? row12112Orientation.signs box12112_19_gram682_run0 0 0 2 3 (64298977038506) true = box12112_19_gram682_right := by decide +kernel

private def box12112_19_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram682_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130))).map Grid.toRows)
private def box12112_19_gram683_run0 : Option (Grid 12) := box12112_19_gram683_run0Rows.map Grid.ofRows
private theorem box12112_19_gram683_run0_eq : (box12112_19_gram682_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130)) = box12112_19_gram683_run0 := by decide +kernel

private def box12112_19_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram683_run0.bind (run row12112Orientation.signs 5 0x51bab1a5a194b583b873))).map Grid.toRows)
private def box12112_19_gram683_run32 : Option (Grid 12) := box12112_19_gram683_run32Rows.map Grid.ofRows
private theorem box12112_19_gram683_run32_eq : (box12112_19_gram683_run0.bind (run row12112Orientation.signs 5 0x51bab1a5a194b583b873)) = box12112_19_gram683_run32 := by decide +kernel

private theorem box12112_19_gram683_run : box12112_19_gram682_left.bind (run row12112Orientation.signs 37 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130) = box12112_19_gram683_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130 box12112_19_gram683_run0_eq (box12112_19_gram683_run32_eq)

def box12112_19_gram683 : Tree 12 := .close 37 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130
private theorem box12112_19_gram683_checked : box12112_19_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram682_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram683_run (by decide +kernel)

private def box12112_19_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram682_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram684_run0 : Option (Grid 12) := box12112_19_gram684_run0Rows.map Grid.ofRows
private theorem box12112_19_gram684_run0_eq : (box12112_19_gram682_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram684_run0 := by decide +kernel

private theorem box12112_19_gram684_run : box12112_19_gram682_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram684_run0 :=
  box12112_19_gram684_run0_eq

def box12112_19_gram684 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram684_checked : box12112_19_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram682_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram684_run (by decide +kernel)

def box12112_19_gram682 : Tree 12 := .split 18 0xb263b372b263b372b362b263b372b362b263b372b362b263b372b362b263b37272857283 2 3 (64298977038506) box12112_19_gram683 box12112_19_gram684
private theorem box12112_19_gram682_checked : box12112_19_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram681_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram682_run box12112_19_gram682_left_eq box12112_19_gram682_right_eq box12112_19_gram683_checked box12112_19_gram684_checked

private def box12112_19_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram681_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b3627285))).map Grid.toRows)
private def box12112_19_gram685_run0 : Option (Grid 12) := box12112_19_gram685_run0Rows.map Grid.ofRows
private theorem box12112_19_gram685_run0_eq : (box12112_19_gram681_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b3627285)) = box12112_19_gram685_run0 := by decide +kernel

private theorem box12112_19_gram685_run : box12112_19_gram681_right.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b3627285) = box12112_19_gram685_run0 :=
  box12112_19_gram685_run0_eq

private def box12112_19_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram685_run0 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram685_left : Option (Grid 12) := box12112_19_gram685_leftRows.map Grid.ofRows
private theorem box12112_19_gram685_left_eq : splitChild? row12112Orientation.signs box12112_19_gram685_run0 0 0 2 3 (64298977038506) false = box12112_19_gram685_left := by decide +kernel

private def box12112_19_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram685_run0 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram685_right : Option (Grid 12) := box12112_19_gram685_rightRows.map Grid.ofRows
private theorem box12112_19_gram685_right_eq : splitChild? row12112Orientation.signs box12112_19_gram685_run0 0 0 2 3 (64298977038506) true = box12112_19_gram685_right := by decide +kernel

private def box12112_19_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram685_left.bind (run row12112Orientation.signs 24 0x51bab1a5a194b583b873b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130))).map Grid.toRows)
private def box12112_19_gram686_run0 : Option (Grid 12) := box12112_19_gram686_run0Rows.map Grid.ofRows
private theorem box12112_19_gram686_run0_eq : (box12112_19_gram685_left.bind (run row12112Orientation.signs 24 0x51bab1a5a194b583b873b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130)) = box12112_19_gram686_run0 := by decide +kernel

private theorem box12112_19_gram686_run : box12112_19_gram685_left.bind (run row12112Orientation.signs 24 0x51bab1a5a194b583b873b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130) = box12112_19_gram686_run0 :=
  box12112_19_gram686_run0_eq

def box12112_19_gram686 : Tree 12 := .close 24 0x51bab1a5a194b583b873b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b362653251322130
private theorem box12112_19_gram686_checked : box12112_19_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram685_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram686_run (by decide +kernel)

private def box12112_19_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram685_right.bind (run row12112Orientation.signs 32 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263b372b172b362b1324391a7217521728572b3b263b372b36293629271a25175217285a19471837563b26372638163b372b3629162815265326132513292712130))).map Grid.toRows)
private def box12112_19_gram687_run0 : Option (Grid 12) := box12112_19_gram687_run0Rows.map Grid.ofRows
private theorem box12112_19_gram687_run0_eq : (box12112_19_gram685_right.bind (run row12112Orientation.signs 32 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263b372b172b362b1324391a7217521728572b3b263b372b36293629271a25175217285a19471837563b26372638163b372b3629162815265326132513292712130)) = box12112_19_gram687_run0 := by decide +kernel

private def box12112_19_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram687_run0.bind (run row12112Orientation.signs 32 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263))).map Grid.toRows)
private def box12112_19_gram687_run32 : Option (Grid 12) := box12112_19_gram687_run32Rows.map Grid.ofRows
private theorem box12112_19_gram687_run32_eq : (box12112_19_gram687_run0.bind (run row12112Orientation.signs 32 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263)) = box12112_19_gram687_run32 := by decide +kernel

private def box12112_19_gram687_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram687_run32.bind (run row12112Orientation.signs 12 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321))).map Grid.toRows)
private def box12112_19_gram687_run64 : Option (Grid 12) := box12112_19_gram687_run64Rows.map Grid.ofRows
private theorem box12112_19_gram687_run64_eq : (box12112_19_gram687_run32.bind (run row12112Orientation.signs 12 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321)) = box12112_19_gram687_run64 := by decide +kernel

private theorem box12112_19_gram687_run : box12112_19_gram685_right.bind (run row12112Orientation.signs 76 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263b372b172b362b1324391a7217521728572b3b263b372b36293629271a25175217285a19471837563b26372638163b372b3629162815265326132513292712130) = box12112_19_gram687_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263b372b172b362b1324391a7217521728572b3b263b372b36293629271a25175217285a19471837563b26372638163b372b3629162815265326132513292712130 box12112_19_gram687_run0_eq (run_from_eq row12112Orientation.signs 32 12 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263 box12112_19_gram687_run32_eq (box12112_19_gram687_run64_eq))

def box12112_19_gram687 : Tree 12 := .close 76 0x325454b342b3b5a3b4a342a343b2b372a352b532b432a321432142a5a2b372b3b263a253b372b362a3214210a3b8a2b8a3b7a8b5728572b3b873b563b263b372b362a132a2b14031a7217521a3b8a3b7728572b3b873b263b372b172b362b1324391a7217521728572b3b263b372b36293629271a25175217285a19471837563b26372638163b372b3629162815265326132513292712130
private theorem box12112_19_gram687_checked : box12112_19_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram685_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram687_run (by decide +kernel)

def box12112_19_gram685 : Tree 12 := .split 19 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b3627285 2 3 (64298977038506) box12112_19_gram686 box12112_19_gram687
private theorem box12112_19_gram685_checked : box12112_19_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram681_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram685_run box12112_19_gram685_left_eq box12112_19_gram685_right_eq box12112_19_gram686_checked box12112_19_gram687_checked

def box12112_19_gram681 : Tree 12 := .split 10 0x75637263b12051207683b263b063506365326032 2 8 (-138624396537689) box12112_19_gram682 box12112_19_gram685
private theorem box12112_19_gram681_checked : box12112_19_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram681_run box12112_19_gram681_left_eq box12112_19_gram681_right_eq box12112_19_gram682_checked box12112_19_gram685_checked

def box12112_19_gram665 : Tree 12 := .split 0 0x0 3 6 (88537680917979) box12112_19_gram666 box12112_19_gram681
private theorem box12112_19_gram665_checked : box12112_19_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram665_run box12112_19_gram665_left_eq box12112_19_gram665_right_eq box12112_19_gram666_checked box12112_19_gram681_checked

def box12112_19_gram657 : Tree 12 := .split 1 0x6582 2 3 (50819758165927) box12112_19_gram658 box12112_19_gram665
theorem box12112_19_gram657_checked : box12112_19_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram641_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram657_run box12112_19_gram657_left_eq box12112_19_gram657_right_eq box12112_19_gram658_checked box12112_19_gram665_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
