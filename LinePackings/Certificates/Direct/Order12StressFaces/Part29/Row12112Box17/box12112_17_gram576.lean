module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram575_left.bind (run row12112Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box12112_17_gram576_run0 : Option (Grid 12) := box12112_17_gram576_run0Rows.map Grid.ofRows
private theorem box12112_17_gram576_run0_eq : (box12112_17_gram575_left.bind (run row12112Orientation.signs 2 0x65828652)) = box12112_17_gram576_run0 := by decide +kernel

private theorem box12112_17_gram576_run : box12112_17_gram575_left.bind (run row12112Orientation.signs 2 0x65828652) = box12112_17_gram576_run0 :=
  box12112_17_gram576_run0_eq

private def box12112_17_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram576_run0 0 0 2 3 (47652106818755) false).map Grid.toRows)
private def box12112_17_gram576_left : Option (Grid 12) := box12112_17_gram576_leftRows.map Grid.ofRows
private theorem box12112_17_gram576_left_eq : splitChild? row12112Orientation.signs box12112_17_gram576_run0 0 0 2 3 (47652106818755) false = box12112_17_gram576_left := by decide +kernel

private def box12112_17_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram576_run0 0 0 2 3 (47652106818755) true).map Grid.toRows)
private def box12112_17_gram576_right : Option (Grid 12) := box12112_17_gram576_rightRows.map Grid.ofRows
private theorem box12112_17_gram576_right_eq : splitChild? row12112Orientation.signs box12112_17_gram576_run0 0 0 2 3 (47652106818755) true = box12112_17_gram576_right := by decide +kernel

private def box12112_17_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram576_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_17_gram577_run0 : Option (Grid 12) := box12112_17_gram577_run0Rows.map Grid.ofRows
private theorem box12112_17_gram577_run0_eq : (box12112_17_gram576_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_17_gram577_run0 := by decide +kernel

private theorem box12112_17_gram577_run : box12112_17_gram576_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_17_gram577_run0 :=
  box12112_17_gram577_run0_eq

private def box12112_17_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram577_run0 0 0 3 6 (87880863369495) false).map Grid.toRows)
private def box12112_17_gram577_left : Option (Grid 12) := box12112_17_gram577_leftRows.map Grid.ofRows
private theorem box12112_17_gram577_left_eq : splitChild? row12112Orientation.signs box12112_17_gram577_run0 0 0 3 6 (87880863369495) false = box12112_17_gram577_left := by decide +kernel

private def box12112_17_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram577_run0 0 0 3 6 (87880863369495) true).map Grid.toRows)
private def box12112_17_gram577_right : Option (Grid 12) := box12112_17_gram577_rightRows.map Grid.ofRows
private theorem box12112_17_gram577_right_eq : splitChild? row12112Orientation.signs box12112_17_gram577_run0 0 0 3 6 (87880863369495) true = box12112_17_gram577_right := by decide +kernel

private def box12112_17_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram577_left.bind (run row12112Orientation.signs 9 0xb173b387b8737563b3627683b26365326132))).map Grid.toRows)
private def box12112_17_gram578_run0 : Option (Grid 12) := box12112_17_gram578_run0Rows.map Grid.ofRows
private theorem box12112_17_gram578_run0_eq : (box12112_17_gram577_left.bind (run row12112Orientation.signs 9 0xb173b387b8737563b3627683b26365326132)) = box12112_17_gram578_run0 := by decide +kernel

private theorem box12112_17_gram578_run : box12112_17_gram577_left.bind (run row12112Orientation.signs 9 0xb173b387b8737563b3627683b26365326132) = box12112_17_gram578_run0 :=
  box12112_17_gram578_run0_eq

private def box12112_17_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram578_run0 0 0 2 8 (-184070452786756) false).map Grid.toRows)
private def box12112_17_gram578_left : Option (Grid 12) := box12112_17_gram578_leftRows.map Grid.ofRows
private theorem box12112_17_gram578_left_eq : splitChild? row12112Orientation.signs box12112_17_gram578_run0 0 0 2 8 (-184070452786756) false = box12112_17_gram578_left := by decide +kernel

private def box12112_17_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram578_run0 0 0 2 8 (-184070452786756) true).map Grid.toRows)
private def box12112_17_gram578_right : Option (Grid 12) := box12112_17_gram578_rightRows.map Grid.ofRows
private theorem box12112_17_gram578_right_eq : splitChild? row12112Orientation.signs box12112_17_gram578_run0 0 0 2 8 (-184070452786756) true = box12112_17_gram578_right := by decide +kernel

private def box12112_17_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram578_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram579_run0 : Option (Grid 12) := box12112_17_gram579_run0Rows.map Grid.ofRows
private theorem box12112_17_gram579_run0_eq : (box12112_17_gram578_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram579_run0 := by decide +kernel

private theorem box12112_17_gram579_run : box12112_17_gram578_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram579_run0 :=
  box12112_17_gram579_run0_eq

def box12112_17_gram579 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram579_checked : box12112_17_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram578_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram579_run (by decide +kernel)

private def box12112_17_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram578_right.bind (run row12112Orientation.signs 32 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263b37275327285b263b37275327285b2635082))).map Grid.toRows)
private def box12112_17_gram580_run0 : Option (Grid 12) := box12112_17_gram580_run0Rows.map Grid.ofRows
private theorem box12112_17_gram580_run0_eq : (box12112_17_gram578_right.bind (run row12112Orientation.signs 32 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263b37275327285b263b37275327285b2635082)) = box12112_17_gram580_run0 := by decide +kernel

private def box12112_17_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram580_run0.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_17_gram580_run32 : Option (Grid 12) := box12112_17_gram580_run32Rows.map Grid.ofRows
private theorem box12112_17_gram580_run32_eq : (box12112_17_gram580_run0.bind (run row12112Orientation.signs 1 0x5163)) = box12112_17_gram580_run32 := by decide +kernel

private theorem box12112_17_gram580_run : box12112_17_gram578_right.bind (run row12112Orientation.signs 33 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263b37275327285b263b37275327285b2635082) = box12112_17_gram580_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263b37275327285b263b37275327285b2635082 box12112_17_gram580_run0_eq (box12112_17_gram580_run32_eq)

private def box12112_17_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram580_run32 0 0 2 3 (35213042503222) false).map Grid.toRows)
private def box12112_17_gram580_left : Option (Grid 12) := box12112_17_gram580_leftRows.map Grid.ofRows
private theorem box12112_17_gram580_left_eq : splitChild? row12112Orientation.signs box12112_17_gram580_run32 0 0 2 3 (35213042503222) false = box12112_17_gram580_left := by decide +kernel

private def box12112_17_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram580_run32 0 0 2 3 (35213042503222) true).map Grid.toRows)
private def box12112_17_gram580_right : Option (Grid 12) := box12112_17_gram580_rightRows.map Grid.ofRows
private theorem box12112_17_gram580_right_eq : splitChild? row12112Orientation.signs box12112_17_gram580_run32 0 0 2 3 (35213042503222) true = box12112_17_gram580_right := by decide +kernel

private def box12112_17_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram580_left.bind (run row12112Orientation.signs 32 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583b8737563b26376b2b372b362b532a3b853b8a3b7728572b3b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b26376b2b372b36265322130))).map Grid.toRows)
private def box12112_17_gram581_run0 : Option (Grid 12) := box12112_17_gram581_run0Rows.map Grid.ofRows
private theorem box12112_17_gram581_run0_eq : (box12112_17_gram580_left.bind (run row12112Orientation.signs 32 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583b8737563b26376b2b372b362b532a3b853b8a3b7728572b3b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b26376b2b372b36265322130)) = box12112_17_gram581_run0 := by decide +kernel

private def box12112_17_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram581_run0.bind (run row12112Orientation.signs 17 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583))).map Grid.toRows)
private def box12112_17_gram581_run32 : Option (Grid 12) := box12112_17_gram581_run32Rows.map Grid.ofRows
private theorem box12112_17_gram581_run32_eq : (box12112_17_gram581_run0.bind (run row12112Orientation.signs 17 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583)) = box12112_17_gram581_run32 := by decide +kernel

private theorem box12112_17_gram581_run : box12112_17_gram580_left.bind (run row12112Orientation.signs 49 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583b8737563b26376b2b372b362b532a3b853b8a3b7728572b3b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b26376b2b372b36265322130) = box12112_17_gram581_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583b8737563b26376b2b372b362b532a3b853b8a3b7728572b3b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b26376b2b372b36265322130 box12112_17_gram581_run0_eq (box12112_17_gram581_run32_eq)

def box12112_17_gram581 : Tree 12 := .close 49 0x325151bab583b873b372b362b132a1325132a3b853b8a2b8a8b5a3b5a2857285b583b8737563b26376b2b372b362b532a3b853b8a3b7728572b3b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b26376b2b372b36265322130
private theorem box12112_17_gram581_checked : box12112_17_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram581_run (by decide +kernel)

private def box12112_17_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram580_right.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a1729172b3627532b1329271a721a2857285a194b263b3729172b362753265325120a8b57285758372837183b873b563b2635382b372b36281526532813251322130))).map Grid.toRows)
private def box12112_17_gram582_run0 : Option (Grid 12) := box12112_17_gram582_run0Rows.map Grid.ofRows
private theorem box12112_17_gram582_run0_eq : (box12112_17_gram580_right.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a1729172b3627532b1329271a721a2857285a194b263b3729172b362753265325120a8b57285758372837183b873b563b2635382b372b36281526532813251322130)) = box12112_17_gram582_run0 := by decide +kernel

private def box12112_17_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram582_run0.bind (run row12112Orientation.signs 17 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a172))).map Grid.toRows)
private def box12112_17_gram582_run32 : Option (Grid 12) := box12112_17_gram582_run32Rows.map Grid.ofRows
private theorem box12112_17_gram582_run32_eq : (box12112_17_gram582_run0.bind (run row12112Orientation.signs 17 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a172)) = box12112_17_gram582_run32 := by decide +kernel

private theorem box12112_17_gram582_run : box12112_17_gram580_right.bind (run row12112Orientation.signs 49 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a1729172b3627532b1329271a721a2857285a194b263b3729172b362753265325120a8b57285758372837183b873b563b2635382b372b36281526532813251322130) = box12112_17_gram582_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a1729172b3627532b1329271a721a2857285a194b263b3729172b362753265325120a8b57285758372837183b873b563b2635382b372b36281526532813251322130 box12112_17_gram582_run0_eq (box12112_17_gram582_run32_eq)

def box12112_17_gram582 : Tree 12 := .close 49 0x8032325151bab1a5a194b563b3729172a152a2b1b1a57285a194b563b263b372a1729172b3627532b1329271a721a2857285a194b263b3729172b362753265325120a8b57285758372837183b873b563b2635382b372b36281526532813251322130
private theorem box12112_17_gram582_checked : box12112_17_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram582_run (by decide +kernel)

def box12112_17_gram580 : Tree 12 := .split 33 0x516351b2b132b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263b37275327285b263b37275327285b2635082 2 3 (35213042503222) box12112_17_gram581 box12112_17_gram582
private theorem box12112_17_gram580_checked : box12112_17_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram580_run box12112_17_gram580_left_eq box12112_17_gram580_right_eq box12112_17_gram581_checked box12112_17_gram582_checked

def box12112_17_gram578 : Tree 12 := .split 9 0xb173b387b8737563b3627683b26365326132 2 8 (-184070452786756) box12112_17_gram579 box12112_17_gram580
private theorem box12112_17_gram578_checked : box12112_17_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram578_run box12112_17_gram578_left_eq box12112_17_gram578_right_eq box12112_17_gram579_checked box12112_17_gram580_checked

private def box12112_17_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram577_right.bind (run row12112Orientation.signs 32 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3626532))).map Grid.toRows)
private def box12112_17_gram583_run0 : Option (Grid 12) := box12112_17_gram583_run0Rows.map Grid.ofRows
private theorem box12112_17_gram583_run0_eq : (box12112_17_gram577_right.bind (run row12112Orientation.signs 32 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3626532)) = box12112_17_gram583_run0 := by decide +kernel

private def box12112_17_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram583_run0.bind (run row12112Orientation.signs 14 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263))).map Grid.toRows)
private def box12112_17_gram583_run32 : Option (Grid 12) := box12112_17_gram583_run32Rows.map Grid.ofRows
private theorem box12112_17_gram583_run32_eq : (box12112_17_gram583_run0.bind (run row12112Orientation.signs 14 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263)) = box12112_17_gram583_run32 := by decide +kernel

private theorem box12112_17_gram583_run : box12112_17_gram577_right.bind (run row12112Orientation.signs 46 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3626532) = box12112_17_gram583_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3626532 box12112_17_gram583_run0_eq (box12112_17_gram583_run32_eq)

private def box12112_17_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram583_run32 0 0 2 8 (-184070452786756) false).map Grid.toRows)
private def box12112_17_gram583_left : Option (Grid 12) := box12112_17_gram583_leftRows.map Grid.ofRows
private theorem box12112_17_gram583_left_eq : splitChild? row12112Orientation.signs box12112_17_gram583_run32 0 0 2 8 (-184070452786756) false = box12112_17_gram583_left := by decide +kernel

private def box12112_17_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram583_run32 0 0 2 8 (-184070452786756) true).map Grid.toRows)
private def box12112_17_gram583_right : Option (Grid 12) := box12112_17_gram583_rightRows.map Grid.ofRows
private theorem box12112_17_gram583_right_eq : splitChild? row12112Orientation.signs box12112_17_gram583_run32 0 0 2 8 (-184070452786756) true = box12112_17_gram583_right := by decide +kernel

private def box12112_17_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram583_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_17_gram584_run0 : Option (Grid 12) := box12112_17_gram584_run0Rows.map Grid.ofRows
private theorem box12112_17_gram584_run0_eq : (box12112_17_gram583_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_17_gram584_run0 := by decide +kernel

private theorem box12112_17_gram584_run : box12112_17_gram583_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_17_gram584_run0 :=
  box12112_17_gram584_run0_eq

def box12112_17_gram584 : Tree 12 := .close 1 0x8120
private theorem box12112_17_gram584_checked : box12112_17_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram584_run (by decide +kernel)

private def box12112_17_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram583_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2b372b3625162b532653261322130a3b853b832b6a8b5a3b5728572b3b583b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b3626532))).map Grid.toRows)
private def box12112_17_gram585_run0 : Option (Grid 12) := box12112_17_gram585_run0Rows.map Grid.ofRows
private theorem box12112_17_gram585_run0_eq : (box12112_17_gram583_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2b372b3625162b532653261322130a3b853b832b6a8b5a3b5728572b3b583b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b3626532)) = box12112_17_gram585_run0 := by decide +kernel

private def box12112_17_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram585_run0.bind (run row12112Orientation.signs 26 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2))).map Grid.toRows)
private def box12112_17_gram585_run32 : Option (Grid 12) := box12112_17_gram585_run32Rows.map Grid.ofRows
private theorem box12112_17_gram585_run32_eq : (box12112_17_gram585_run0.bind (run row12112Orientation.signs 26 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2)) = box12112_17_gram585_run32 := by decide +kernel

private theorem box12112_17_gram585_run : box12112_17_gram583_right.bind (run row12112Orientation.signs 58 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2b372b3625162b532653261322130a3b853b832b6a8b5a3b5728572b3b583b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b3626532) = box12112_17_gram585_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2b372b3625162b532653261322130a3b853b832b6a8b5a3b5728572b3b583b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b3626532 box12112_17_gram585_run0_eq (box12112_17_gram585_run32_eq)

def box12112_17_gram585 : Tree 12 := .close 58 0x80323251213051ba32b6a194b3729172b532b132a13271325132213053b832b69286728572b3b8737563b26351638653a25376b2b372b3625162b532653261322130a3b853b832b6a8b5a3b5728572b3b583b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b3626532
private theorem box12112_17_gram585_checked : box12112_17_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram585_run (by decide +kernel)

def box12112_17_gram583 : Tree 12 := .split 46 0xa7b853b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3626532 2 8 (-184070452786756) box12112_17_gram584 box12112_17_gram585
private theorem box12112_17_gram583_checked : box12112_17_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram583_run box12112_17_gram583_left_eq box12112_17_gram583_right_eq box12112_17_gram584_checked box12112_17_gram585_checked

def box12112_17_gram577 : Tree 12 := .split 2 0x72832130 3 6 (87880863369495) box12112_17_gram578 box12112_17_gram583
private theorem box12112_17_gram577_checked : box12112_17_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram577_run box12112_17_gram577_left_eq box12112_17_gram577_right_eq box12112_17_gram578_checked box12112_17_gram583_checked

private def box12112_17_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram576_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram586_run0 : Option (Grid 12) := box12112_17_gram586_run0Rows.map Grid.ofRows
private theorem box12112_17_gram586_run0_eq : (box12112_17_gram576_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram586_run0 := by decide +kernel

private theorem box12112_17_gram586_run : box12112_17_gram576_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram586_run0 :=
  box12112_17_gram586_run0_eq

def box12112_17_gram586 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram586_checked : box12112_17_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram576_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram586_run (by decide +kernel)

def box12112_17_gram576 : Tree 12 := .split 2 0x65828652 2 3 (47652106818755) box12112_17_gram577 box12112_17_gram586
theorem box12112_17_gram576_checked : box12112_17_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram575_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram576_run box12112_17_gram576_left_eq box12112_17_gram576_right_eq box12112_17_gram577_checked box12112_17_gram586_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
