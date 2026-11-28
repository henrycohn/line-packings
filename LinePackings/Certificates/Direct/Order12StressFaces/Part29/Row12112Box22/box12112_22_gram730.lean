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
private def box12112_22_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram729_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130))).map Grid.toRows)
private def box12112_22_gram730_run0 : Option (Grid 12) := box12112_22_gram730_run0Rows.map Grid.ofRows
private theorem box12112_22_gram730_run0_eq : (box12112_22_gram729_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130)) = box12112_22_gram730_run0 := by decide +kernel

private theorem box12112_22_gram730_run : box12112_22_gram729_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130) = box12112_22_gram730_run0 :=
  box12112_22_gram730_run0_eq

private def box12112_22_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram730_run0 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram730_left : Option (Grid 12) := box12112_22_gram730_leftRows.map Grid.ofRows
private theorem box12112_22_gram730_left_eq : splitChild? row12112Orientation.signs box12112_22_gram730_run0 0 0 3 6 (89527927366841) false = box12112_22_gram730_left := by decide +kernel

private def box12112_22_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram730_run0 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram730_right : Option (Grid 12) := box12112_22_gram730_rightRows.map Grid.ofRows
private theorem box12112_22_gram730_right_eq : splitChild? row12112Orientation.signs box12112_22_gram730_run0 0 0 3 6 (89527927366841) true = box12112_22_gram730_right := by decide +kernel

private def box12112_22_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram730_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b173b263b372b36272857563b2637263768365326132))).map Grid.toRows)
private def box12112_22_gram731_run0 : Option (Grid 12) := box12112_22_gram731_run0Rows.map Grid.ofRows
private theorem box12112_22_gram731_run0_eq : (box12112_22_gram730_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b173b263b372b36272857563b2637263768365326132)) = box12112_22_gram731_run0 := by decide +kernel

private theorem box12112_22_gram731_run : box12112_22_gram730_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b173b263b372b36272857563b2637263768365326132) = box12112_22_gram731_run0 :=
  box12112_22_gram731_run0_eq

private def box12112_22_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram731_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram731_left : Option (Grid 12) := box12112_22_gram731_leftRows.map Grid.ofRows
private theorem box12112_22_gram731_left_eq : splitChild? row12112Orientation.signs box12112_22_gram731_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram731_left := by decide +kernel

private def box12112_22_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram731_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram731_right : Option (Grid 12) := box12112_22_gram731_rightRows.map Grid.ofRows
private theorem box12112_22_gram731_right_eq : splitChild? row12112Orientation.signs box12112_22_gram731_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram731_right := by decide +kernel

private def box12112_22_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram731_left.bind (run row12112Orientation.signs 28 0x516351b2b132b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263b372b362))).map Grid.toRows)
private def box12112_22_gram732_run0 : Option (Grid 12) := box12112_22_gram732_run0Rows.map Grid.ofRows
private theorem box12112_22_gram732_run0_eq : (box12112_22_gram731_left.bind (run row12112Orientation.signs 28 0x516351b2b132b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263b372b362)) = box12112_22_gram732_run0 := by decide +kernel

private theorem box12112_22_gram732_run : box12112_22_gram731_left.bind (run row12112Orientation.signs 28 0x516351b2b132b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263b372b362) = box12112_22_gram732_run0 :=
  box12112_22_gram732_run0_eq

private def box12112_22_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram732_run0 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram732_left : Option (Grid 12) := box12112_22_gram732_leftRows.map Grid.ofRows
private theorem box12112_22_gram732_left_eq : splitChild? row12112Orientation.signs box12112_22_gram732_run0 0 0 2 3 (38569662837059) false = box12112_22_gram732_left := by decide +kernel

private def box12112_22_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram732_run0 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram732_right : Option (Grid 12) := box12112_22_gram732_rightRows.map Grid.ofRows
private theorem box12112_22_gram732_right_eq : splitChild? row12112Orientation.signs box12112_22_gram732_run0 0 0 2 3 (38569662837059) true = box12112_22_gram732_right := by decide +kernel

private def box12112_22_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram732_left.bind (run row12112Orientation.signs 32 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132a321213032b6b263a253b372b362a352a1525132a3b853b8a2b8a3b7a8b5728582b3b873b5637563b26376b2b372b362728572b37563b263b372b36265322130))).map Grid.toRows)
private def box12112_22_gram733_run0 : Option (Grid 12) := box12112_22_gram733_run0Rows.map Grid.ofRows
private theorem box12112_22_gram733_run0_eq : (box12112_22_gram732_left.bind (run row12112Orientation.signs 32 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132a321213032b6b263a253b372b362a352a1525132a3b853b8a2b8a3b7a8b5728582b3b873b5637563b26376b2b372b362728572b37563b263b372b36265322130)) = box12112_22_gram733_run0 := by decide +kernel

private def box12112_22_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram733_run0.bind (run row12112Orientation.signs 13 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132))).map Grid.toRows)
private def box12112_22_gram733_run32 : Option (Grid 12) := box12112_22_gram733_run32Rows.map Grid.ofRows
private theorem box12112_22_gram733_run32_eq : (box12112_22_gram733_run0.bind (run row12112Orientation.signs 13 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132)) = box12112_22_gram733_run32 := by decide +kernel

private theorem box12112_22_gram733_run : box12112_22_gram732_left.bind (run row12112Orientation.signs 45 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132a321213032b6b263a253b372b362a352a1525132a3b853b8a2b8a3b7a8b5728582b3b873b5637563b26376b2b372b362728572b37563b263b372b36265322130) = box12112_22_gram733_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132a321213032b6b263a253b372b362a352a1525132a3b853b8a2b8a3b7a8b5728582b3b873b5637563b26376b2b372b362728572b37563b263b372b36265322130 box12112_22_gram733_run0_eq (box12112_22_gram733_run32_eq)

def box12112_22_gram733 : Tree 12 := .close 45 0x21ba21a5a165a6b3a2b3b263a653a253b372b362b13261325132a321213032b6b263a253b372b362a352a1525132a3b853b8a2b8a3b7a8b5728582b3b873b5637563b26376b2b372b362728572b37563b263b372b36265322130
private theorem box12112_22_gram733_checked : box12112_22_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram732_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram733_run (by decide +kernel)

private def box12112_22_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram732_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2b3727532a2b8a8b572b3b873b563b263b372b3627285b263b3727532728572b3b263b372b36275327285b263b3727532728572837563b2638152653251322130))).map Grid.toRows)
private def box12112_22_gram734_run0 : Option (Grid 12) := box12112_22_gram734_run0Rows.map Grid.ofRows
private theorem box12112_22_gram734_run0_eq : (box12112_22_gram732_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2b3727532a2b8a8b572b3b873b563b263b372b3627285b263b3727532728572b3b263b372b36275327285b263b3727532728572837563b2638152653251322130)) = box12112_22_gram734_run0 := by decide +kernel

private def box12112_22_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram734_run0.bind (run row12112Orientation.signs 17 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2))).map Grid.toRows)
private def box12112_22_gram734_run32 : Option (Grid 12) := box12112_22_gram734_run32Rows.map Grid.ofRows
private theorem box12112_22_gram734_run32_eq : (box12112_22_gram734_run0.bind (run row12112Orientation.signs 17 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2)) = box12112_22_gram734_run32 := by decide +kernel

private theorem box12112_22_gram734_run : box12112_22_gram732_right.bind (run row12112Orientation.signs 49 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2b3727532a2b8a8b572b3b873b563b263b372b3627285b263b3727532728572b3b263b372b36275327285b263b3727532728572837563b2638152653251322130) = box12112_22_gram734_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2b3727532a2b8a8b572b3b873b563b263b372b3627285b263b3727532728572b3b263b372b36275327285b263b3727532728572837563b2638152653251322130 box12112_22_gram734_run0_eq (box12112_22_gram734_run32_eq)

private def box12112_22_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram734_run32 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram734_left : Option (Grid 12) := box12112_22_gram734_leftRows.map Grid.ofRows
private theorem box12112_22_gram734_left_eq : splitChild? row12112Orientation.signs box12112_22_gram734_run32 0 0 3 6 (77677080496701) false = box12112_22_gram734_left := by decide +kernel

private def box12112_22_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram734_run32 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram734_right : Option (Grid 12) := box12112_22_gram734_rightRows.map Grid.ofRows
private theorem box12112_22_gram734_right_eq : splitChild? row12112Orientation.signs box12112_22_gram734_run32 0 0 3 6 (77677080496701) true = box12112_22_gram734_right := by decide +kernel

private def box12112_22_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram734_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b3729172b3626532b1327132a321532151baa3b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_22_gram735_run0 : Option (Grid 12) := box12112_22_gram735_run0Rows.map Grid.ofRows
private theorem box12112_22_gram735_run0_eq : (box12112_22_gram734_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b3729172b3626532b1327132a321532151baa3b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532)) = box12112_22_gram735_run0 := by decide +kernel

private def box12112_22_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram735_run0.bind (run row12112Orientation.signs 9 0xb1a5a194b5a3b563b3729172b3626532b132))).map Grid.toRows)
private def box12112_22_gram735_run32 : Option (Grid 12) := box12112_22_gram735_run32Rows.map Grid.ofRows
private theorem box12112_22_gram735_run32_eq : (box12112_22_gram735_run0.bind (run row12112Orientation.signs 9 0xb1a5a194b5a3b563b3729172b3626532b132)) = box12112_22_gram735_run32 := by decide +kernel

private theorem box12112_22_gram735_run : box12112_22_gram734_left.bind (run row12112Orientation.signs 41 0xb1a5a194b5a3b563b3729172b3626532b1327132a321532151baa3b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532) = box12112_22_gram735_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a5a194b5a3b563b3729172b3626532b1327132a321532151baa3b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532 box12112_22_gram735_run0_eq (box12112_22_gram735_run32_eq)

def box12112_22_gram735 : Tree 12 := .close 41 0xb1a5a194b5a3b563b3729172b3626532b1327132a321532151baa3b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532
private theorem box12112_22_gram735_checked : box12112_22_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram734_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram735_run (by decide +kernel)

private def box12112_22_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram734_right.bind (run row12112Orientation.signs 32 0x61a5a19461539172653271329271532151baa6b8a8b57285a19486b375b372b3b583b183b8738673b563b2638163b372b3629162a15276326532b132713261329271))).map Grid.toRows)
private def box12112_22_gram736_run0 : Option (Grid 12) := box12112_22_gram736_run0Rows.map Grid.ofRows
private theorem box12112_22_gram736_run0_eq : (box12112_22_gram734_right.bind (run row12112Orientation.signs 32 0x61a5a19461539172653271329271532151baa6b8a8b57285a19486b375b372b3b583b183b8738673b563b2638163b372b3629162a15276326532b132713261329271)) = box12112_22_gram736_run0 := by decide +kernel

private def box12112_22_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram736_run0.bind (run row12112Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box12112_22_gram736_run32 : Option (Grid 12) := box12112_22_gram736_run32Rows.map Grid.ofRows
private theorem box12112_22_gram736_run32_eq : (box12112_22_gram736_run0.bind (run row12112Orientation.signs 1 0x61a5)) = box12112_22_gram736_run32 := by decide +kernel

private theorem box12112_22_gram736_run : box12112_22_gram734_right.bind (run row12112Orientation.signs 33 0x61a5a19461539172653271329271532151baa6b8a8b57285a19486b375b372b3b583b183b8738673b563b2638163b372b3629162a15276326532b132713261329271) = box12112_22_gram736_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x61a5a19461539172653271329271532151baa6b8a8b57285a19486b375b372b3b583b183b8738673b563b2638163b372b3629162a15276326532b132713261329271 box12112_22_gram736_run0_eq (box12112_22_gram736_run32_eq)

def box12112_22_gram736 : Tree 12 := .close 33 0x61a5a19461539172653271329271532151baa6b8a8b57285a19486b375b372b3b583b183b8738673b563b2638163b372b3629162a15276326532b132713261329271
private theorem box12112_22_gram736_checked : box12112_22_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram734_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram736_run (by decide +kernel)

def box12112_22_gram734 : Tree 12 := .split 49 0xa2b8a8b5728572b3b873b263b372b532753272b3b263b372b362a3b67285b263a6b2b3727532a2b8a8b572b3b873b563b263b372b3627285b263b3727532728572b3b263b372b36275327285b263b3727532728572837563b2638152653251322130 3 6 (77677080496701) box12112_22_gram735 box12112_22_gram736
private theorem box12112_22_gram734_checked : box12112_22_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram732_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram734_run box12112_22_gram734_left_eq box12112_22_gram734_right_eq box12112_22_gram735_checked box12112_22_gram736_checked

def box12112_22_gram732 : Tree 12 := .split 28 0x516351b2b132b563b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263b372b362 2 3 (38569662837059) box12112_22_gram733 box12112_22_gram734
private theorem box12112_22_gram732_checked : box12112_22_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram731_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram732_run box12112_22_gram732_left_eq box12112_22_gram732_right_eq box12112_22_gram733_checked box12112_22_gram734_checked

private def box12112_22_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram731_right.bind (run row12112Orientation.signs 9 0x32b6b283b873b372b362b263b372b3627283))).map Grid.toRows)
private def box12112_22_gram737_run0 : Option (Grid 12) := box12112_22_gram737_run0Rows.map Grid.ofRows
private theorem box12112_22_gram737_run0_eq : (box12112_22_gram731_right.bind (run row12112Orientation.signs 9 0x32b6b283b873b372b362b263b372b3627283)) = box12112_22_gram737_run0 := by decide +kernel

private theorem box12112_22_gram737_run : box12112_22_gram731_right.bind (run row12112Orientation.signs 9 0x32b6b283b873b372b362b263b372b3627283) = box12112_22_gram737_run0 :=
  box12112_22_gram737_run0_eq

def box12112_22_gram737 : Tree 12 := .close 9 0x32b6b283b873b372b362b263b372b3627283
private theorem box12112_22_gram737_checked : box12112_22_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram731_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram737_run (by decide +kernel)

def box12112_22_gram731 : Tree 12 := .split 17 0xb263b372b263b372b263b372b173b263b372b36272857563b2637263768365326132 2 8 (-139583736444562) box12112_22_gram732 box12112_22_gram737
private theorem box12112_22_gram731_checked : box12112_22_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram730_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram731_run box12112_22_gram731_left_eq box12112_22_gram731_right_eq box12112_22_gram732_checked box12112_22_gram737_checked

private def box12112_22_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram730_right.bind (run row12112Orientation.signs 32 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b26351b2b372b362b532b13253b832b6728582b3b8737563b26376b2b372b36272b3b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532))).map Grid.toRows)
private def box12112_22_gram738_run0 : Option (Grid 12) := box12112_22_gram738_run0Rows.map Grid.ofRows
private theorem box12112_22_gram738_run0_eq : (box12112_22_gram730_right.bind (run row12112Orientation.signs 32 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b26351b2b372b362b532b13253b832b6728582b3b8737563b26376b2b372b36272b3b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532)) = box12112_22_gram738_run0 := by decide +kernel

private def box12112_22_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram738_run0.bind (run row12112Orientation.signs 18 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b263))).map Grid.toRows)
private def box12112_22_gram738_run32 : Option (Grid 12) := box12112_22_gram738_run32Rows.map Grid.ofRows
private theorem box12112_22_gram738_run32_eq : (box12112_22_gram738_run0.bind (run row12112Orientation.signs 18 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b263)) = box12112_22_gram738_run32 := by decide +kernel

private theorem box12112_22_gram738_run : box12112_22_gram730_right.bind (run row12112Orientation.signs 50 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b26351b2b372b362b532b13253b832b6728582b3b8737563b26376b2b372b36272b3b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532) = box12112_22_gram738_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b26351b2b372b362b532b13253b832b6728582b3b8737563b26376b2b372b36272b3b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532 box12112_22_gram738_run0_eq (box12112_22_gram738_run32_eq)

def box12112_22_gram738 : Tree 12 := .close 50 0x21a5a1949172a1527132513292712130a2b832b6a8b5728575b382b372b3b583b873b26351b2b372b362b532b13253b832b6728582b3b8737563b26376b2b372b36272b3b563b263b372b36272857563b2637263b362b3877683b873b173b263b3626532
private theorem box12112_22_gram738_checked : box12112_22_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram730_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram738_run (by decide +kernel)

def box12112_22_gram730 : Tree 12 := .split 5 0xb387b873b362b2632130 3 6 (89527927366841) box12112_22_gram731 box12112_22_gram738
theorem box12112_22_gram730_checked : box12112_22_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram729_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram730_run box12112_22_gram730_left_eq box12112_22_gram730_right_eq box12112_22_gram731_checked box12112_22_gram738_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
