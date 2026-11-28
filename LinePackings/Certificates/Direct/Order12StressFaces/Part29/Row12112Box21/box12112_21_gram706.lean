module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram705_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130))).map Grid.toRows)
private def box12112_21_gram706_run0 : Option (Grid 12) := box12112_21_gram706_run0Rows.map Grid.ofRows
private theorem box12112_21_gram706_run0_eq : (box12112_21_gram705_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130)) = box12112_21_gram706_run0 := by decide +kernel

private theorem box12112_21_gram706_run : box12112_21_gram705_left.bind (run row12112Orientation.signs 5 0xb387b873b362b2632130) = box12112_21_gram706_run0 :=
  box12112_21_gram706_run0_eq

private def box12112_21_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram706_run0 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram706_left : Option (Grid 12) := box12112_21_gram706_leftRows.map Grid.ofRows
private theorem box12112_21_gram706_left_eq : splitChild? row12112Orientation.signs box12112_21_gram706_run0 0 0 3 6 (89197175071735) false = box12112_21_gram706_left := by decide +kernel

private def box12112_21_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram706_run0 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram706_right : Option (Grid 12) := box12112_21_gram706_rightRows.map Grid.ofRows
private theorem box12112_21_gram706_right_eq : splitChild? row12112Orientation.signs box12112_21_gram706_run0 0 0 3 6 (89197175071735) true = box12112_21_gram706_right := by decide +kernel

private def box12112_21_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram706_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b173b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_21_gram707_run0 : Option (Grid 12) := box12112_21_gram707_run0Rows.map Grid.ofRows
private theorem box12112_21_gram707_run0_eq : (box12112_21_gram706_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b173b263b37272857563b2637263768365326132)) = box12112_21_gram707_run0 := by decide +kernel

private theorem box12112_21_gram707_run : box12112_21_gram706_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b362b173b263b37272857563b2637263768365326132) = box12112_21_gram707_run0 :=
  box12112_21_gram707_run0_eq

private def box12112_21_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram707_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram707_left : Option (Grid 12) := box12112_21_gram707_leftRows.map Grid.ofRows
private theorem box12112_21_gram707_left_eq : splitChild? row12112Orientation.signs box12112_21_gram707_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram707_left := by decide +kernel

private def box12112_21_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram707_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram707_right : Option (Grid 12) := box12112_21_gram707_rightRows.map Grid.ofRows
private theorem box12112_21_gram707_right_eq : splitChild? row12112Orientation.signs box12112_21_gram707_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram707_right := by decide +kernel

private def box12112_21_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram707_left.bind (run row12112Orientation.signs 19 0x516351b2b132b563b263b372b362b263b372b362b263b372b362a28572857283b263b372b362))).map Grid.toRows)
private def box12112_21_gram708_run0 : Option (Grid 12) := box12112_21_gram708_run0Rows.map Grid.ofRows
private theorem box12112_21_gram708_run0_eq : (box12112_21_gram707_left.bind (run row12112Orientation.signs 19 0x516351b2b132b563b263b372b362b263b372b362b263b372b362a28572857283b263b372b362)) = box12112_21_gram708_run0 := by decide +kernel

private theorem box12112_21_gram708_run : box12112_21_gram707_left.bind (run row12112Orientation.signs 19 0x516351b2b132b563b263b372b362b263b372b362b263b372b362a28572857283b263b372b362) = box12112_21_gram708_run0 :=
  box12112_21_gram708_run0_eq

private def box12112_21_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram708_run0 0 0 2 3 (38160245881322) false).map Grid.toRows)
private def box12112_21_gram708_left : Option (Grid 12) := box12112_21_gram708_leftRows.map Grid.ofRows
private theorem box12112_21_gram708_left_eq : splitChild? row12112Orientation.signs box12112_21_gram708_run0 0 0 2 3 (38160245881322) false = box12112_21_gram708_left := by decide +kernel

private def box12112_21_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram708_run0 0 0 2 3 (38160245881322) true).map Grid.toRows)
private def box12112_21_gram708_right : Option (Grid 12) := box12112_21_gram708_rightRows.map Grid.ofRows
private theorem box12112_21_gram708_right_eq : splitChild? row12112Orientation.signs box12112_21_gram708_run0 0 0 2 3 (38160245881322) true = box12112_21_gram708_right := by decide +kernel

private def box12112_21_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram708_left.bind (run row12112Orientation.signs 32 0x5321213051ba32b6a165a6b3b583b873b372a352a152a632b532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b362653261322130))).map Grid.toRows)
private def box12112_21_gram709_run0 : Option (Grid 12) := box12112_21_gram709_run0Rows.map Grid.ofRows
private theorem box12112_21_gram709_run0_eq : (box12112_21_gram708_left.bind (run row12112Orientation.signs 32 0x5321213051ba32b6a165a6b3b583b873b372a352a152a632b532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b362653261322130)) = box12112_21_gram709_run0 := by decide +kernel

private def box12112_21_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram709_run0.bind (run row12112Orientation.signs 5 0x5321213051ba32b6a165))).map Grid.toRows)
private def box12112_21_gram709_run32 : Option (Grid 12) := box12112_21_gram709_run32Rows.map Grid.ofRows
private theorem box12112_21_gram709_run32_eq : (box12112_21_gram709_run0.bind (run row12112Orientation.signs 5 0x5321213051ba32b6a165)) = box12112_21_gram709_run32 := by decide +kernel

private theorem box12112_21_gram709_run : box12112_21_gram708_left.bind (run row12112Orientation.signs 37 0x5321213051ba32b6a165a6b3b583b873b372a352a152a632b532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b362653261322130) = box12112_21_gram709_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x5321213051ba32b6a165a6b3b583b873b372a352a152a632b532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b362653261322130 box12112_21_gram709_run0_eq (box12112_21_gram709_run32_eq)

def box12112_21_gram709 : Tree 12 := .close 37 0x5321213051ba32b6a165a6b3b583b873b372a352a152a632b532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b362653261322130
private theorem box12112_21_gram709_checked : box12112_21_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram708_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram709_run (by decide +kernel)

private def box12112_21_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram708_right.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172b362a152b5327532728572b3b263b372b36275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327283b263b362613251322130))).map Grid.toRows)
private def box12112_21_gram710_run0 : Option (Grid 12) := box12112_21_gram710_run0Rows.map Grid.ofRows
private theorem box12112_21_gram710_run0_eq : (box12112_21_gram708_right.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172b362a152b5327532728572b3b263b372b36275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327283b263b362613251322130)) = box12112_21_gram710_run0 := by decide +kernel

private def box12112_21_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram710_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172))).map Grid.toRows)
private def box12112_21_gram710_run32 : Option (Grid 12) := box12112_21_gram710_run32Rows.map Grid.ofRows
private theorem box12112_21_gram710_run32_eq : (box12112_21_gram710_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172)) = box12112_21_gram710_run32 := by decide +kernel

private def box12112_21_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram710_run32.bind (run row12112Orientation.signs 10 0x51bab1a5a165a194a6b3b3729172a632b5326532))).map Grid.toRows)
private def box12112_21_gram710_run64 : Option (Grid 12) := box12112_21_gram710_run64Rows.map Grid.ofRows
private theorem box12112_21_gram710_run64_eq : (box12112_21_gram710_run32.bind (run row12112Orientation.signs 10 0x51bab1a5a165a194a6b3b3729172a632b5326532)) = box12112_21_gram710_run64 := by decide +kernel

private theorem box12112_21_gram710_run : box12112_21_gram708_right.bind (run row12112Orientation.signs 74 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172b362a152b5327532728572b3b263b372b36275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327283b263b362613251322130) = box12112_21_gram710_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172b362a152b5327532728572b3b263b372b36275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327283b263b362613251322130 box12112_21_gram710_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172 box12112_21_gram710_run32_eq (box12112_21_gram710_run64_eq))

def box12112_21_gram710 : Tree 12 := .close 74 0x51bab1a5a165a194a6b3b3729172a632b5326532a251a321532151baa3b8a2b8a3b7a8b57285a19472b3b873b263b3729172b362a152b5327532b1327132a721a2b8a8b57285a19472b3b873b563b263b3729172b362a152b5327532728572b3b263b372b36275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327283b263b362613251322130
private theorem box12112_21_gram710_checked : box12112_21_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram708_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram710_run (by decide +kernel)

def box12112_21_gram708 : Tree 12 := .split 19 0x516351b2b132b563b263b372b362b263b372b362b263b372b362a28572857283b263b372b362 2 3 (38160245881322) box12112_21_gram709 box12112_21_gram710
private theorem box12112_21_gram708_checked : box12112_21_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram707_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram708_run box12112_21_gram708_left_eq box12112_21_gram708_right_eq box12112_21_gram709_checked box12112_21_gram710_checked

private def box12112_21_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram707_right.bind (run row12112Orientation.signs 7 0x32b6b283b873b362b263b3727283))).map Grid.toRows)
private def box12112_21_gram711_run0 : Option (Grid 12) := box12112_21_gram711_run0Rows.map Grid.ofRows
private theorem box12112_21_gram711_run0_eq : (box12112_21_gram707_right.bind (run row12112Orientation.signs 7 0x32b6b283b873b362b263b3727283)) = box12112_21_gram711_run0 := by decide +kernel

private theorem box12112_21_gram711_run : box12112_21_gram707_right.bind (run row12112Orientation.signs 7 0x32b6b283b873b362b263b3727283) = box12112_21_gram711_run0 :=
  box12112_21_gram711_run0_eq

def box12112_21_gram711 : Tree 12 := .close 7 0x32b6b283b873b362b263b3727283
private theorem box12112_21_gram711_checked : box12112_21_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram707_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram711_run (by decide +kernel)

def box12112_21_gram707 : Tree 12 := .split 19 0xb263b372b362b263b372b362b263b372b362b173b263b37272857563b2637263768365326132 2 8 (-139263774643869) box12112_21_gram708 box12112_21_gram711
private theorem box12112_21_gram707_checked : box12112_21_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram706_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram707_run box12112_21_gram707_left_eq box12112_21_gram707_right_eq box12112_21_gram708_checked box12112_21_gram711_checked

private def box12112_21_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram706_right.bind (run row12112Orientation.signs 30 0x32b6b273b372b36232b6728575b382b3b583b873b5637563b263b372b36276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_21_gram712_run0 : Option (Grid 12) := box12112_21_gram712_run0Rows.map Grid.ofRows
private theorem box12112_21_gram712_run0_eq : (box12112_21_gram706_right.bind (run row12112Orientation.signs 30 0x32b6b273b372b36232b6728575b382b3b583b873b5637563b263b372b36276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_21_gram712_run0 := by decide +kernel

private theorem box12112_21_gram712_run : box12112_21_gram706_right.bind (run row12112Orientation.signs 30 0x32b6b273b372b36232b6728575b382b3b583b873b5637563b263b372b36276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_21_gram712_run0 :=
  box12112_21_gram712_run0_eq

def box12112_21_gram712 : Tree 12 := .close 30 0x32b6b273b372b36232b6728575b382b3b583b873b5637563b263b372b36276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_21_gram712_checked : box12112_21_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram706_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram712_run (by decide +kernel)

def box12112_21_gram706 : Tree 12 := .split 5 0xb387b873b362b2632130 3 6 (89197175071735) box12112_21_gram707 box12112_21_gram712
theorem box12112_21_gram706_checked : box12112_21_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram705_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram706_run box12112_21_gram706_left_eq box12112_21_gram706_right_eq box12112_21_gram707_checked box12112_21_gram712_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
