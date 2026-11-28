module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram350_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_8_gram351_run0 : Option (Grid 12) := box12112_8_gram351_run0Rows.map Grid.ofRows
private theorem box12112_8_gram351_run0_eq : (box12112_8_gram350_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_8_gram351_run0 := by decide +kernel

private theorem box12112_8_gram351_run : box12112_8_gram350_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_8_gram351_run0 :=
  box12112_8_gram351_run0_eq

private def box12112_8_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram351_run0 0 0 3 6 (36761313329966) false).map Grid.toRows)
private def box12112_8_gram351_left : Option (Grid 12) := box12112_8_gram351_leftRows.map Grid.ofRows
private theorem box12112_8_gram351_left_eq : splitChild? row12112Orientation.signs box12112_8_gram351_run0 0 0 3 6 (36761313329966) false = box12112_8_gram351_left := by decide +kernel

private def box12112_8_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram351_run0 0 0 3 6 (36761313329966) true).map Grid.toRows)
private def box12112_8_gram351_right : Option (Grid 12) := box12112_8_gram351_rightRows.map Grid.ofRows
private theorem box12112_8_gram351_right_eq : splitChild? row12112Orientation.signs box12112_8_gram351_run0 0 0 3 6 (36761313329966) true = box12112_8_gram351_right := by decide +kernel

private def box12112_8_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram351_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132))).map Grid.toRows)
private def box12112_8_gram352_run0 : Option (Grid 12) := box12112_8_gram352_run0Rows.map Grid.ofRows
private theorem box12112_8_gram352_run0_eq : (box12112_8_gram351_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132)) = box12112_8_gram352_run0 := by decide +kernel

private theorem box12112_8_gram352_run : box12112_8_gram351_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132) = box12112_8_gram352_run0 :=
  box12112_8_gram352_run0_eq

private def box12112_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram352_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram352_left : Option (Grid 12) := box12112_8_gram352_leftRows.map Grid.ofRows
private theorem box12112_8_gram352_left_eq : splitChild? row12112Orientation.signs box12112_8_gram352_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram352_left := by decide +kernel

private def box12112_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram352_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram352_right : Option (Grid 12) := box12112_8_gram352_rightRows.map Grid.ofRows
private theorem box12112_8_gram352_right_eq : splitChild? row12112Orientation.signs box12112_8_gram352_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram352_right := by decide +kernel

private def box12112_8_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram352_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_8_gram353_run0 : Option (Grid 12) := box12112_8_gram353_run0Rows.map Grid.ofRows
private theorem box12112_8_gram353_run0_eq : (box12112_8_gram352_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_8_gram353_run0 := by decide +kernel

private theorem box12112_8_gram353_run : box12112_8_gram352_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_8_gram353_run0 :=
  box12112_8_gram353_run0_eq

private def box12112_8_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram353_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram353_left : Option (Grid 12) := box12112_8_gram353_leftRows.map Grid.ofRows
private theorem box12112_8_gram353_left_eq : splitChild? row12112Orientation.signs box12112_8_gram353_run0 0 0 2 3 (32817281340740) false = box12112_8_gram353_left := by decide +kernel

private def box12112_8_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram353_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram353_right : Option (Grid 12) := box12112_8_gram353_rightRows.map Grid.ofRows
private theorem box12112_8_gram353_right_eq : splitChild? row12112Orientation.signs box12112_8_gram353_run0 0 0 2 3 (32817281340740) true = box12112_8_gram353_right := by decide +kernel

private def box12112_8_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram353_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132425154ba42a5b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b163b3727283b263b3724210728572837563b263653251322130))).map Grid.toRows)
private def box12112_8_gram354_run0 : Option (Grid 12) := box12112_8_gram354_run0Rows.map Grid.ofRows
private theorem box12112_8_gram354_run0_eq : (box12112_8_gram353_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132425154ba42a5b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b163b3727283b263b3724210728572837563b263653251322130)) = box12112_8_gram354_run0 := by decide +kernel

private theorem box12112_8_gram354_run : box12112_8_gram353_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132425154ba42a5b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b163b3727283b263b3724210728572837563b263653251322130) = box12112_8_gram354_run0 :=
  box12112_8_gram354_run0_eq

def box12112_8_gram354 : Tree 12 := .close 32 0xb1a4b432b132425154ba42a5b372a152b432425154baa2b8a8b5b873b563b263b372b832b263b163b3727283b263b3724210728572837563b263653251322130
private theorem box12112_8_gram354_checked : box12112_8_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram354_run (by decide +kernel)

private def box12112_8_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram353_right.bind (run row12112Orientation.signs 32 0x728576b3b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b263b3727285753272857521728572837563b162813251322130))).map Grid.toRows)
private def box12112_8_gram355_run0 : Option (Grid 12) := box12112_8_gram355_run0Rows.map Grid.ofRows
private theorem box12112_8_gram355_run0_eq : (box12112_8_gram353_right.bind (run row12112Orientation.signs 32 0x728576b3b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b263b3727285753272857521728572837563b162813251322130)) = box12112_8_gram355_run0 := by decide +kernel

private theorem box12112_8_gram355_run : box12112_8_gram353_right.bind (run row12112Orientation.signs 32 0x728576b3b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b263b3727285753272857521728572837563b162813251322130) = box12112_8_gram355_run0 :=
  box12112_8_gram355_run0_eq

private def box12112_8_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram355_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram355_left : Option (Grid 12) := box12112_8_gram355_leftRows.map Grid.ofRows
private theorem box12112_8_gram355_left_eq : splitChild? row12112Orientation.signs box12112_8_gram355_run0 0 0 3 6 (24712096802127) false = box12112_8_gram355_left := by decide +kernel

private def box12112_8_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram355_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram355_right : Option (Grid 12) := box12112_8_gram355_rightRows.map Grid.ofRows
private theorem box12112_8_gram355_right_eq : splitChild? row12112Orientation.signs box12112_8_gram355_run0 0 0 3 6 (24712096802127) true = box12112_8_gram355_right := by decide +kernel

private def box12112_8_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram355_left.bind (run row12112Orientation.signs 32 0x43626452435242b1546142513251532154ba51bab1a5a1949183b563b263b3729362a152a2b19271b1a5a1949183b563b263b37293626532b132713261329271))).map Grid.toRows)
private def box12112_8_gram356_run0 : Option (Grid 12) := box12112_8_gram356_run0Rows.map Grid.ofRows
private theorem box12112_8_gram356_run0_eq : (box12112_8_gram355_left.bind (run row12112Orientation.signs 32 0x43626452435242b1546142513251532154ba51bab1a5a1949183b563b263b3729362a152a2b19271b1a5a1949183b563b263b37293626532b132713261329271)) = box12112_8_gram356_run0 := by decide +kernel

private theorem box12112_8_gram356_run : box12112_8_gram355_left.bind (run row12112Orientation.signs 32 0x43626452435242b1546142513251532154ba51bab1a5a1949183b563b263b3729362a152a2b19271b1a5a1949183b563b263b37293626532b132713261329271) = box12112_8_gram356_run0 :=
  box12112_8_gram356_run0_eq

def box12112_8_gram356 : Tree 12 := .close 32 0x43626452435242b1546142513251532154ba51bab1a5a1949183b563b263b3729362a152a2b19271b1a5a1949183b563b263b37293626532b132713261329271
private theorem box12112_8_gram356_checked : box12112_8_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram355_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram356_run (by decide +kernel)

private def box12112_8_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram355_right.bind (run row12112Orientation.signs 32 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563b263b3729172a152a2b1b1a57285a19476b3b5637563b263b3729172b1327132728576b37563b263b372728576b37563b263b372728576b37563b263b3726532))).map Grid.toRows)
private def box12112_8_gram357_run0 : Option (Grid 12) := box12112_8_gram357_run0Rows.map Grid.ofRows
private theorem box12112_8_gram357_run0_eq : (box12112_8_gram355_right.bind (run row12112Orientation.signs 32 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563b263b3729172a152a2b1b1a57285a19476b3b5637563b263b3729172b1327132728576b37563b263b372728576b37563b263b372728576b37563b263b3726532)) = box12112_8_gram357_run0 := by decide +kernel

private def box12112_8_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram357_run0.bind (run row12112Orientation.signs 13 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563))).map Grid.toRows)
private def box12112_8_gram357_run32 : Option (Grid 12) := box12112_8_gram357_run32Rows.map Grid.ofRows
private theorem box12112_8_gram357_run32_eq : (box12112_8_gram357_run0.bind (run row12112Orientation.signs 13 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563)) = box12112_8_gram357_run32 := by decide +kernel

private theorem box12112_8_gram357_run : box12112_8_gram355_right.bind (run row12112Orientation.signs 45 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563b263b3729172a152a2b1b1a57285a19476b3b5637563b263b3729172b1327132728576b37563b263b372728576b37563b263b372728576b37563b263b3726532) = box12112_8_gram357_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563b263b3729172a152a2b1b1a57285a19476b3b5637563b263b3729172b1327132728576b37563b263b372728576b37563b263b372728576b37563b263b3726532 box12112_8_gram357_run0_eq (box12112_8_gram357_run32_eq)

def box12112_8_gram357 : Tree 12 := .close 45 0xb231b1a5a194b563b3729172a152a2b1b1a57285a194b5637563b263b3729172a152a2b1b1a57285a19476b3b5637563b263b3729172b1327132728576b37563b263b372728576b37563b263b372728576b37563b263b3726532
private theorem box12112_8_gram357_checked : box12112_8_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram357_run (by decide +kernel)

def box12112_8_gram355 : Tree 12 := .split 32 0x728576b3b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532b263b3727285753272857521728572837563b162813251322130 3 6 (24712096802127) box12112_8_gram356 box12112_8_gram357
private theorem box12112_8_gram355_checked : box12112_8_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram355_run box12112_8_gram355_left_eq box12112_8_gram355_right_eq box12112_8_gram356_checked box12112_8_gram357_checked

def box12112_8_gram353 : Tree 12 := .split 1 0xa285 2 3 (32817281340740) box12112_8_gram354 box12112_8_gram355
private theorem box12112_8_gram353_checked : box12112_8_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram353_run box12112_8_gram353_left_eq box12112_8_gram353_right_eq box12112_8_gram354_checked box12112_8_gram355_checked

private def box12112_8_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram352_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5a265b873b563b263b8326532b387b873b263b832b387b873b173b863b263b3725132429853869286728372638163863276838652))).map Grid.toRows)
private def box12112_8_gram358_run0 : Option (Grid 12) := box12112_8_gram358_run0Rows.map Grid.ofRows
private theorem box12112_8_gram358_run0_eq : (box12112_8_gram352_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5a265b873b563b263b8326532b387b873b263b832b387b873b173b863b263b3725132429853869286728372638163863276838652)) = box12112_8_gram358_run0 := by decide +kernel

private def box12112_8_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram358_run0.bind (run row12112Orientation.signs 18 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263))).map Grid.toRows)
private def box12112_8_gram358_run32 : Option (Grid 12) := box12112_8_gram358_run32Rows.map Grid.ofRows
private theorem box12112_8_gram358_run32_eq : (box12112_8_gram358_run0.bind (run row12112Orientation.signs 18 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263)) = box12112_8_gram358_run32 := by decide +kernel

private theorem box12112_8_gram358_run : box12112_8_gram352_right.bind (run row12112Orientation.signs 50 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5a265b873b563b263b8326532b387b873b263b832b387b873b173b863b263b3725132429853869286728372638163863276838652) = box12112_8_gram358_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5a265b873b563b263b8326532b387b873b263b832b387b873b173b863b263b3725132429853869286728372638163863276838652 box12112_8_gram358_run0_eq (box12112_8_gram358_run32_eq)

def box12112_8_gram358 : Tree 12 := .close 50 0xb1a4b45343b2b132425154bab387b563b263b832b432b387a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5a265b873b563b263b8326532b387b873b263b832b387b873b173b863b263b3725132429853869286728372638163863276838652
private theorem box12112_8_gram358_checked : box12112_8_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram352_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram358_run (by decide +kernel)

def box12112_8_gram352 : Tree 12 := .split 6 0x7683b2635163516265326132 2 8 (-135120817922786) box12112_8_gram353 box12112_8_gram358
private theorem box12112_8_gram352_checked : box12112_8_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram352_run box12112_8_gram352_left_eq box12112_8_gram352_right_eq box12112_8_gram353_checked box12112_8_gram358_checked

private def box12112_8_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram351_right.bind (run row12112Orientation.signs 18 0xb263b372b173b263b372b263b372b263b3727285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_8_gram359_run0 : Option (Grid 12) := box12112_8_gram359_run0Rows.map Grid.ofRows
private theorem box12112_8_gram359_run0_eq : (box12112_8_gram351_right.bind (run row12112Orientation.signs 18 0xb263b372b173b263b372b263b372b263b3727285756372637683b2635163516265326132)) = box12112_8_gram359_run0 := by decide +kernel

private theorem box12112_8_gram359_run : box12112_8_gram351_right.bind (run row12112Orientation.signs 18 0xb263b372b173b263b372b263b372b263b3727285756372637683b2635163516265326132) = box12112_8_gram359_run0 :=
  box12112_8_gram359_run0_eq

private def box12112_8_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram359_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram359_left : Option (Grid 12) := box12112_8_gram359_leftRows.map Grid.ofRows
private theorem box12112_8_gram359_left_eq : splitChild? row12112Orientation.signs box12112_8_gram359_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram359_left := by decide +kernel

private def box12112_8_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram359_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram359_right : Option (Grid 12) := box12112_8_gram359_rightRows.map Grid.ofRows
private theorem box12112_8_gram359_right_eq : splitChild? row12112Orientation.signs box12112_8_gram359_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram359_right := by decide +kernel

private def box12112_8_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram359_left.bind (run row12112Orientation.signs 6 0xb263b37272857283b263b372))).map Grid.toRows)
private def box12112_8_gram360_run0 : Option (Grid 12) := box12112_8_gram360_run0Rows.map Grid.ofRows
private theorem box12112_8_gram360_run0_eq : (box12112_8_gram359_left.bind (run row12112Orientation.signs 6 0xb263b37272857283b263b372)) = box12112_8_gram360_run0 := by decide +kernel

private theorem box12112_8_gram360_run : box12112_8_gram359_left.bind (run row12112Orientation.signs 6 0xb263b37272857283b263b372) = box12112_8_gram360_run0 :=
  box12112_8_gram360_run0_eq

private def box12112_8_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram360_run0 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram360_left : Option (Grid 12) := box12112_8_gram360_leftRows.map Grid.ofRows
private theorem box12112_8_gram360_left_eq : splitChild? row12112Orientation.signs box12112_8_gram360_run0 0 0 2 3 (32817281340740) false = box12112_8_gram360_left := by decide +kernel

private def box12112_8_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram360_run0 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram360_right : Option (Grid 12) := box12112_8_gram360_rightRows.map Grid.ofRows
private theorem box12112_8_gram360_right_eq : splitChild? row12112Orientation.signs box12112_8_gram360_run0 0 0 2 3 (32817281340740) true = box12112_8_gram360_right := by decide +kernel

private def box12112_8_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram360_left.bind (run row12112Orientation.signs 32 0x51baa1b8a865b1a48163a152a6328632b432b132425154baa2b8a8b5a3b542a586b3b873b263b372b362b832b532b432425154baa2b8a3b6a8b5b873b563b263b372b83242107283b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_8_gram361_run0 : Option (Grid 12) := box12112_8_gram361_run0Rows.map Grid.ofRows
private theorem box12112_8_gram361_run0_eq : (box12112_8_gram360_left.bind (run row12112Orientation.signs 32 0x51baa1b8a865b1a48163a152a6328632b432b132425154baa2b8a8b5a3b542a586b3b873b263b372b362b832b532b432425154baa2b8a3b6a8b5b873b563b263b372b83242107283b2635163b3726532613251322130)) = box12112_8_gram361_run0 := by decide +kernel

private def box12112_8_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram361_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a865b1a48163a152a6328632b432b1324251))).map Grid.toRows)
private def box12112_8_gram361_run32 : Option (Grid 12) := box12112_8_gram361_run32Rows.map Grid.ofRows
private theorem box12112_8_gram361_run32_eq : (box12112_8_gram361_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a865b1a48163a152a6328632b432b1324251)) = box12112_8_gram361_run32 := by decide +kernel

private theorem box12112_8_gram361_run : box12112_8_gram360_left.bind (run row12112Orientation.signs 43 0x51baa1b8a865b1a48163a152a6328632b432b132425154baa2b8a8b5a3b542a586b3b873b263b372b362b832b532b432425154baa2b8a3b6a8b5b873b563b263b372b83242107283b2635163b3726532613251322130) = box12112_8_gram361_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b8a865b1a48163a152a6328632b432b132425154baa2b8a8b5a3b542a586b3b873b263b372b362b832b532b432425154baa2b8a3b6a8b5b873b563b263b372b83242107283b2635163b3726532613251322130 box12112_8_gram361_run0_eq (box12112_8_gram361_run32_eq)

def box12112_8_gram361 : Tree 12 := .close 43 0x51baa1b8a865b1a48163a152a6328632b432b132425154baa2b8a8b5a3b542a586b3b873b263b372b362b832b532b432425154baa2b8a3b6a8b5b873b563b263b372b83242107283b2635163b3726532613251322130
private theorem box12112_8_gram361_checked : box12112_8_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram360_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram361_run (by decide +kernel)

private def box12112_8_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram360_right.bind (run row12112Orientation.signs 14 0x92717285b263b37275327285b263b372753272857532728351322130))).map Grid.toRows)
private def box12112_8_gram362_run0 : Option (Grid 12) := box12112_8_gram362_run0Rows.map Grid.ofRows
private theorem box12112_8_gram362_run0_eq : (box12112_8_gram360_right.bind (run row12112Orientation.signs 14 0x92717285b263b37275327285b263b372753272857532728351322130)) = box12112_8_gram362_run0 := by decide +kernel

private theorem box12112_8_gram362_run : box12112_8_gram360_right.bind (run row12112Orientation.signs 14 0x92717285b263b37275327285b263b372753272857532728351322130) = box12112_8_gram362_run0 :=
  box12112_8_gram362_run0_eq

private def box12112_8_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram362_run0 0 0 3 6 (48810529857805) false).map Grid.toRows)
private def box12112_8_gram362_left : Option (Grid 12) := box12112_8_gram362_leftRows.map Grid.ofRows
private theorem box12112_8_gram362_left_eq : splitChild? row12112Orientation.signs box12112_8_gram362_run0 0 0 3 6 (48810529857805) false = box12112_8_gram362_left := by decide +kernel

private def box12112_8_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram362_run0 0 0 3 6 (48810529857805) true).map Grid.toRows)
private def box12112_8_gram362_right : Option (Grid 12) := box12112_8_gram362_rightRows.map Grid.ofRows
private theorem box12112_8_gram362_right_eq : splitChild? row12112Orientation.signs box12112_8_gram362_run0 0 0 3 6 (48810529857805) true = box12112_8_gram362_right := by decide +kernel

private def box12112_8_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram362_left.bind (run row12112Orientation.signs 32 0xb1a4a194b4a29172a152b1327132a2b142b1b1a5a194b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132425154ba728576b3b5637563b263b37276b3b263b3726532))).map Grid.toRows)
private def box12112_8_gram363_run0 : Option (Grid 12) := box12112_8_gram363_run0Rows.map Grid.ofRows
private theorem box12112_8_gram363_run0_eq : (box12112_8_gram362_left.bind (run row12112Orientation.signs 32 0xb1a4a194b4a29172a152b1327132a2b142b1b1a5a194b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132425154ba728576b3b5637563b263b37276b3b263b3726532)) = box12112_8_gram363_run0 := by decide +kernel

private def box12112_8_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram363_run0.bind (run row12112Orientation.signs 6 0xb1a4a194b4a29172a152b132))).map Grid.toRows)
private def box12112_8_gram363_run32 : Option (Grid 12) := box12112_8_gram363_run32Rows.map Grid.ofRows
private theorem box12112_8_gram363_run32_eq : (box12112_8_gram363_run0.bind (run row12112Orientation.signs 6 0xb1a4a194b4a29172a152b132)) = box12112_8_gram363_run32 := by decide +kernel

private theorem box12112_8_gram363_run : box12112_8_gram362_left.bind (run row12112Orientation.signs 38 0xb1a4a194b4a29172a152b1327132a2b142b1b1a5a194b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132425154ba728576b3b5637563b263b37276b3b263b3726532) = box12112_8_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a194b4a29172a152b1327132a2b142b1b1a5a194b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132425154ba728576b3b5637563b263b37276b3b263b3726532 box12112_8_gram363_run0_eq (box12112_8_gram363_run32_eq)

def box12112_8_gram363 : Tree 12 := .close 38 0xb1a4a194b4a29172a152b1327132a2b142b1b1a5a194b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132425154ba728576b3b5637563b263b37276b3b263b3726532
private theorem box12112_8_gram363_checked : box12112_8_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram363_run (by decide +kernel)

private def box12112_8_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram362_right.bind (run row12112Orientation.signs 13 0xb1a5a152b132a2b1b1a5a194b563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_8_gram364_run0 : Option (Grid 12) := box12112_8_gram364_run0Rows.map Grid.ofRows
private theorem box12112_8_gram364_run0_eq : (box12112_8_gram362_right.bind (run row12112Orientation.signs 13 0xb1a5a152b132a2b1b1a5a194b563b263b37291626532b1326132)) = box12112_8_gram364_run0 := by decide +kernel

private theorem box12112_8_gram364_run : box12112_8_gram362_right.bind (run row12112Orientation.signs 13 0xb1a5a152b132a2b1b1a5a194b563b263b37291626532b1326132) = box12112_8_gram364_run0 :=
  box12112_8_gram364_run0_eq

def box12112_8_gram364 : Tree 12 := .close 13 0xb1a5a152b132a2b1b1a5a194b563b263b37291626532b1326132
private theorem box12112_8_gram364_checked : box12112_8_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram362_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram364_run (by decide +kernel)

def box12112_8_gram362 : Tree 12 := .split 14 0x92717285b263b37275327285b263b372753272857532728351322130 3 6 (48810529857805) box12112_8_gram363 box12112_8_gram364
private theorem box12112_8_gram362_checked : box12112_8_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram362_run box12112_8_gram362_left_eq box12112_8_gram362_right_eq box12112_8_gram363_checked box12112_8_gram364_checked

def box12112_8_gram360 : Tree 12 := .split 6 0xb263b37272857283b263b372 2 3 (32817281340740) box12112_8_gram361 box12112_8_gram362
private theorem box12112_8_gram360_checked : box12112_8_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram359_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram360_run box12112_8_gram360_left_eq box12112_8_gram360_right_eq box12112_8_gram361_checked box12112_8_gram362_checked

private def box12112_8_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram359_right.bind (run row12112Orientation.signs 32 0x51baa186a865b5638132613251322130a6b8b38753863286a8b5b873b563a6b2b83286326532b132a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652))).map Grid.toRows)
private def box12112_8_gram365_run0 : Option (Grid 12) := box12112_8_gram365_run0Rows.map Grid.ofRows
private theorem box12112_8_gram365_run0_eq : (box12112_8_gram359_right.bind (run row12112Orientation.signs 32 0x51baa186a865b5638132613251322130a6b8b38753863286a8b5b873b563a6b2b83286326532b132a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652)) = box12112_8_gram365_run0 := by decide +kernel

private def box12112_8_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram365_run0.bind (run row12112Orientation.signs 4 0x51baa186a865b563))).map Grid.toRows)
private def box12112_8_gram365_run32 : Option (Grid 12) := box12112_8_gram365_run32Rows.map Grid.ofRows
private theorem box12112_8_gram365_run32_eq : (box12112_8_gram365_run0.bind (run row12112Orientation.signs 4 0x51baa186a865b563)) = box12112_8_gram365_run32 := by decide +kernel

private theorem box12112_8_gram365_run : box12112_8_gram359_right.bind (run row12112Orientation.signs 36 0x51baa186a865b5638132613251322130a6b8b38753863286a8b5b873b563a6b2b83286326532b132a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652) = box12112_8_gram365_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa186a865b5638132613251322130a6b8b38753863286a8b5b873b563a6b2b83286326532b132a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652 box12112_8_gram365_run0_eq (box12112_8_gram365_run32_eq)

def box12112_8_gram365 : Tree 12 := .close 36 0x51baa186a865b5638132613251322130a6b8b38753863286a8b5b873b563a6b2b83286326532b132a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652
private theorem box12112_8_gram365_checked : box12112_8_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram365_run (by decide +kernel)

def box12112_8_gram359 : Tree 12 := .split 18 0xb263b372b173b263b372b263b372b263b3727285756372637683b2635163516265326132 2 8 (-135120817922786) box12112_8_gram360 box12112_8_gram365
private theorem box12112_8_gram359_checked : box12112_8_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram359_run box12112_8_gram359_left_eq box12112_8_gram359_right_eq box12112_8_gram360_checked box12112_8_gram365_checked

def box12112_8_gram351 : Tree 12 := .split 1 0x2130 3 6 (36761313329966) box12112_8_gram352 box12112_8_gram359
theorem box12112_8_gram351_checked : box12112_8_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram351_run box12112_8_gram351_left_eq box12112_8_gram351_right_eq box12112_8_gram352_checked box12112_8_gram359_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
