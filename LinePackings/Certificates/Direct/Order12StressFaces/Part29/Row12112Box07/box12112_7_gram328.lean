module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_7_gram328_run : box12112_7_gram308_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram308_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram308_right

private def box12112_7_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram308_right 0 0 2 3 (47444141232409) false).map Grid.toRows)
private def box12112_7_gram328_left : Option (Grid 12) := box12112_7_gram328_leftRows.map Grid.ofRows
private theorem box12112_7_gram328_left_eq : splitChild? row12112Orientation.signs box12112_7_gram308_right 0 0 2 3 (47444141232409) false = box12112_7_gram328_left := by decide +kernel

private def box12112_7_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram308_right 0 0 2 3 (47444141232409) true).map Grid.toRows)
private def box12112_7_gram328_right : Option (Grid 12) := box12112_7_gram328_rightRows.map Grid.ofRows
private theorem box12112_7_gram328_right_eq : splitChild? row12112Orientation.signs box12112_7_gram308_right 0 0 2 3 (47444141232409) true = box12112_7_gram328_right := by decide +kernel

private def box12112_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram328_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_7_gram329_run0 : Option (Grid 12) := box12112_7_gram329_run0Rows.map Grid.ofRows
private theorem box12112_7_gram329_run0_eq : (box12112_7_gram328_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_7_gram329_run0 := by decide +kernel

private theorem box12112_7_gram329_run : box12112_7_gram328_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_7_gram329_run0 :=
  box12112_7_gram329_run0_eq

private def box12112_7_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram329_run0 0 0 3 6 (36385210052191) false).map Grid.toRows)
private def box12112_7_gram329_left : Option (Grid 12) := box12112_7_gram329_leftRows.map Grid.ofRows
private theorem box12112_7_gram329_left_eq : splitChild? row12112Orientation.signs box12112_7_gram329_run0 0 0 3 6 (36385210052191) false = box12112_7_gram329_left := by decide +kernel

private def box12112_7_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram329_run0 0 0 3 6 (36385210052191) true).map Grid.toRows)
private def box12112_7_gram329_right : Option (Grid 12) := box12112_7_gram329_rightRows.map Grid.ofRows
private theorem box12112_7_gram329_right_eq : splitChild? row12112Orientation.signs box12112_7_gram329_run0 0 0 3 6 (36385210052191) true = box12112_7_gram329_right := by decide +kernel

private def box12112_7_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram329_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132))).map Grid.toRows)
private def box12112_7_gram330_run0 : Option (Grid 12) := box12112_7_gram330_run0Rows.map Grid.ofRows
private theorem box12112_7_gram330_run0_eq : (box12112_7_gram329_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132)) = box12112_7_gram330_run0 := by decide +kernel

private theorem box12112_7_gram330_run : box12112_7_gram329_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132) = box12112_7_gram330_run0 :=
  box12112_7_gram330_run0_eq

private def box12112_7_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram330_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram330_left : Option (Grid 12) := box12112_7_gram330_leftRows.map Grid.ofRows
private theorem box12112_7_gram330_left_eq : splitChild? row12112Orientation.signs box12112_7_gram330_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram330_left := by decide +kernel

private def box12112_7_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram330_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram330_right : Option (Grid 12) := box12112_7_gram330_rightRows.map Grid.ofRows
private theorem box12112_7_gram330_right_eq : splitChild? row12112Orientation.signs box12112_7_gram330_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram330_right := by decide +kernel

private theorem box12112_7_gram331_run : box12112_7_gram330_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram330_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram330_left

private def box12112_7_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram330_left 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram331_left : Option (Grid 12) := box12112_7_gram331_leftRows.map Grid.ofRows
private theorem box12112_7_gram331_left_eq : splitChild? row12112Orientation.signs box12112_7_gram330_left 0 0 2 3 (32405250666184) false = box12112_7_gram331_left := by decide +kernel

private def box12112_7_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram330_left 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram331_right : Option (Grid 12) := box12112_7_gram331_rightRows.map Grid.ofRows
private theorem box12112_7_gram331_right_eq : splitChild? row12112Orientation.signs box12112_7_gram330_left 0 0 2 3 (32405250666184) true = box12112_7_gram331_right := by decide +kernel

private def box12112_7_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram331_left.bind (run row12112Orientation.signs 24 0xb1a4b432b132425142a5b372a15254baa2b8a8b5b873b563b263b372b832b263b163b372728372857563653251322130))).map Grid.toRows)
private def box12112_7_gram332_run0 : Option (Grid 12) := box12112_7_gram332_run0Rows.map Grid.ofRows
private theorem box12112_7_gram332_run0_eq : (box12112_7_gram331_left.bind (run row12112Orientation.signs 24 0xb1a4b432b132425142a5b372a15254baa2b8a8b5b873b563b263b372b832b263b163b372728372857563653251322130)) = box12112_7_gram332_run0 := by decide +kernel

private theorem box12112_7_gram332_run : box12112_7_gram331_left.bind (run row12112Orientation.signs 24 0xb1a4b432b132425142a5b372a15254baa2b8a8b5b873b563b263b372b832b263b163b372728372857563653251322130) = box12112_7_gram332_run0 :=
  box12112_7_gram332_run0_eq

def box12112_7_gram332 : Tree 12 := .close 24 0xb1a4b432b132425142a5b372a15254baa2b8a8b5b873b563b263b372b832b263b163b372728372857563653251322130
private theorem box12112_7_gram332_checked : box12112_7_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram331_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram332_run (by decide +kernel)

private def box12112_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram331_right.bind (run row12112Orientation.signs 25 0xb263b3729172b263b3727285b263b37275327285b263b372753271327285753272857521728572837563b162813251322130))).map Grid.toRows)
private def box12112_7_gram333_run0 : Option (Grid 12) := box12112_7_gram333_run0Rows.map Grid.ofRows
private theorem box12112_7_gram333_run0_eq : (box12112_7_gram331_right.bind (run row12112Orientation.signs 25 0xb263b3729172b263b3727285b263b37275327285b263b372753271327285753272857521728572837563b162813251322130)) = box12112_7_gram333_run0 := by decide +kernel

private theorem box12112_7_gram333_run : box12112_7_gram331_right.bind (run row12112Orientation.signs 25 0xb263b3729172b263b3727285b263b37275327285b263b372753271327285753272857521728572837563b162813251322130) = box12112_7_gram333_run0 :=
  box12112_7_gram333_run0_eq

private def box12112_7_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram333_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram333_left : Option (Grid 12) := box12112_7_gram333_leftRows.map Grid.ofRows
private theorem box12112_7_gram333_left_eq : splitChild? row12112Orientation.signs box12112_7_gram333_run0 0 0 3 6 (24322323144044) false = box12112_7_gram333_left := by decide +kernel

private def box12112_7_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram333_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram333_right : Option (Grid 12) := box12112_7_gram333_rightRows.map Grid.ofRows
private theorem box12112_7_gram333_right_eq : splitChild? row12112Orientation.signs box12112_7_gram333_run0 0 0 3 6 (24322323144044) true = box12112_7_gram333_right := by decide +kernel

private def box12112_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram333_left.bind (run row12112Orientation.signs 14 0x51bab1a5a152a2b1b1a5a1949183b563b263b37293626532b1329271))).map Grid.toRows)
private def box12112_7_gram334_run0 : Option (Grid 12) := box12112_7_gram334_run0Rows.map Grid.ofRows
private theorem box12112_7_gram334_run0_eq : (box12112_7_gram333_left.bind (run row12112Orientation.signs 14 0x51bab1a5a152a2b1b1a5a1949183b563b263b37293626532b1329271)) = box12112_7_gram334_run0 := by decide +kernel

private theorem box12112_7_gram334_run : box12112_7_gram333_left.bind (run row12112Orientation.signs 14 0x51bab1a5a152a2b1b1a5a1949183b563b263b37293626532b1329271) = box12112_7_gram334_run0 :=
  box12112_7_gram334_run0_eq

def box12112_7_gram334 : Tree 12 := .close 14 0x51bab1a5a152a2b1b1a5a1949183b563b263b37293626532b1329271
private theorem box12112_7_gram334_checked : box12112_7_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram334_run (by decide +kernel)

private def box12112_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram333_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b372728576b3b263b37275326532))).map Grid.toRows)
private def box12112_7_gram335_run0 : Option (Grid 12) := box12112_7_gram335_run0Rows.map Grid.ofRows
private theorem box12112_7_gram335_run0_eq : (box12112_7_gram333_right.bind (run row12112Orientation.signs 32 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b372728576b3b263b37275326532)) = box12112_7_gram335_run0 := by decide +kernel

private def box12112_7_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram335_run0.bind (run row12112Orientation.signs 6 0xb1a4b4a2a152b132a2b142b1))).map Grid.toRows)
private def box12112_7_gram335_run32 : Option (Grid 12) := box12112_7_gram335_run32Rows.map Grid.ofRows
private theorem box12112_7_gram335_run32_eq : (box12112_7_gram335_run0.bind (run row12112Orientation.signs 6 0xb1a4b4a2a152b132a2b142b1)) = box12112_7_gram335_run32 := by decide +kernel

private theorem box12112_7_gram335_run : box12112_7_gram333_right.bind (run row12112Orientation.signs 38 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b372728576b3b263b37275326532) = box12112_7_gram335_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b372728576b3b263b37275326532 box12112_7_gram335_run0_eq (box12112_7_gram335_run32_eq)

def box12112_7_gram335 : Tree 12 := .close 38 0xb1a4b4a2a152b132a2b142b1425154bab1a5a194b563b263b3729172a152b132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b372728576b3b263b37275326532
private theorem box12112_7_gram335_checked : box12112_7_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram335_run (by decide +kernel)

def box12112_7_gram333 : Tree 12 := .split 25 0xb263b3729172b263b3727285b263b37275327285b263b372753271327285753272857521728572837563b162813251322130 3 6 (24322323144044) box12112_7_gram334 box12112_7_gram335
private theorem box12112_7_gram333_checked : box12112_7_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram333_run box12112_7_gram333_left_eq box12112_7_gram333_right_eq box12112_7_gram334_checked box12112_7_gram335_checked

def box12112_7_gram331 : Tree 12 := .split 0 0x0 2 3 (32405250666184) box12112_7_gram332 box12112_7_gram333
private theorem box12112_7_gram331_checked : box12112_7_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram330_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram331_run box12112_7_gram331_left_eq box12112_7_gram331_right_eq box12112_7_gram332_checked box12112_7_gram333_checked

private def box12112_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram330_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5b873b563b263b832b387b873b263b832b387b873b173b863b263b372728372638163863276838652))).map Grid.toRows)
private def box12112_7_gram336_run0 : Option (Grid 12) := box12112_7_gram336_run0Rows.map Grid.ofRows
private theorem box12112_7_gram336_run0_eq : (box12112_7_gram330_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5b873b563b263b832b387b873b263b832b387b873b173b863b263b372728372638163863276838652)) = box12112_7_gram336_run0 := by decide +kernel

private def box12112_7_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram336_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286))).map Grid.toRows)
private def box12112_7_gram336_run32 : Option (Grid 12) := box12112_7_gram336_run32Rows.map Grid.ofRows
private theorem box12112_7_gram336_run32_eq : (box12112_7_gram336_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286)) = box12112_7_gram336_run32 := by decide +kernel

private theorem box12112_7_gram336_run : box12112_7_gram330_right.bind (run row12112Orientation.signs 46 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5b873b563b263b832b387b873b263b832b387b873b173b863b263b372728372638163863276838652) = box12112_7_gram336_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5b873b563b263b832b387b873b263b832b387b873b173b863b263b372728372638163863276838652 box12112_7_gram336_run0_eq (box12112_7_gram336_run32_eq)

def box12112_7_gram336 : Tree 12 := .close 46 0x51baa1b8a186a865b1a4b8736532b432b1325132a6b84298b3879286a186a8b542a5b873b563b263a6b2b832a2b8b3875386a8b5b873b563b263b832b387b873b263b832b387b873b173b863b263b372728372638163863276838652
private theorem box12112_7_gram336_checked : box12112_7_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram330_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram336_run (by decide +kernel)

def box12112_7_gram330 : Tree 12 := .split 6 0x7683b2635163516265326132 2 8 (-134803401766389) box12112_7_gram331 box12112_7_gram336
private theorem box12112_7_gram330_checked : box12112_7_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram329_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram330_run box12112_7_gram330_left_eq box12112_7_gram330_right_eq box12112_7_gram331_checked box12112_7_gram336_checked

private def box12112_7_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram329_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b173b263b372b263b3727285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_7_gram337_run0 : Option (Grid 12) := box12112_7_gram337_run0Rows.map Grid.ofRows
private theorem box12112_7_gram337_run0_eq : (box12112_7_gram329_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b173b263b372b263b3727285756372637683b2635163516265326132)) = box12112_7_gram337_run0 := by decide +kernel

private theorem box12112_7_gram337_run : box12112_7_gram329_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b173b263b372b263b3727285756372637683b2635163516265326132) = box12112_7_gram337_run0 :=
  box12112_7_gram337_run0_eq

private def box12112_7_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram337_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram337_left : Option (Grid 12) := box12112_7_gram337_leftRows.map Grid.ofRows
private theorem box12112_7_gram337_left_eq : splitChild? row12112Orientation.signs box12112_7_gram337_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram337_left := by decide +kernel

private def box12112_7_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram337_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram337_right : Option (Grid 12) := box12112_7_gram337_rightRows.map Grid.ofRows
private theorem box12112_7_gram337_right_eq : splitChild? row12112Orientation.signs box12112_7_gram337_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram337_right := by decide +kernel

private def box12112_7_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram337_left.bind (run row12112Orientation.signs 6 0xb263b372b263b37272857283))).map Grid.toRows)
private def box12112_7_gram338_run0 : Option (Grid 12) := box12112_7_gram338_run0Rows.map Grid.ofRows
private theorem box12112_7_gram338_run0_eq : (box12112_7_gram337_left.bind (run row12112Orientation.signs 6 0xb263b372b263b37272857283)) = box12112_7_gram338_run0 := by decide +kernel

private theorem box12112_7_gram338_run : box12112_7_gram337_left.bind (run row12112Orientation.signs 6 0xb263b372b263b37272857283) = box12112_7_gram338_run0 :=
  box12112_7_gram338_run0_eq

private def box12112_7_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram338_run0 0 0 2 3 (32405250666184) false).map Grid.toRows)
private def box12112_7_gram338_left : Option (Grid 12) := box12112_7_gram338_leftRows.map Grid.ofRows
private theorem box12112_7_gram338_left_eq : splitChild? row12112Orientation.signs box12112_7_gram338_run0 0 0 2 3 (32405250666184) false = box12112_7_gram338_left := by decide +kernel

private def box12112_7_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram338_run0 0 0 2 3 (32405250666184) true).map Grid.toRows)
private def box12112_7_gram338_right : Option (Grid 12) := box12112_7_gram338_rightRows.map Grid.ofRows
private theorem box12112_7_gram338_right_eq : splitChild? row12112Orientation.signs box12112_7_gram338_run0 0 0 2 3 (32405250666184) true = box12112_7_gram338_right := by decide +kernel

private def box12112_7_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram338_left.bind (run row12112Orientation.signs 32 0xb1a4b43242969286a186a8b542a582b3b873b2638163a6b2b372b362b8328632b532b132a2b8a8b5b8738673b563b263b372b362b83276327283b263b372653261322130))).map Grid.toRows)
private def box12112_7_gram339_run0 : Option (Grid 12) := box12112_7_gram339_run0Rows.map Grid.ofRows
private theorem box12112_7_gram339_run0_eq : (box12112_7_gram338_left.bind (run row12112Orientation.signs 32 0xb1a4b43242969286a186a8b542a582b3b873b2638163a6b2b372b362b8328632b532b132a2b8a8b5b8738673b563b263b372b362b83276327283b263b372653261322130)) = box12112_7_gram339_run0 := by decide +kernel

private def box12112_7_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram339_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_7_gram339_run32 : Option (Grid 12) := box12112_7_gram339_run32Rows.map Grid.ofRows
private theorem box12112_7_gram339_run32_eq : (box12112_7_gram339_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_7_gram339_run32 := by decide +kernel

private theorem box12112_7_gram339_run : box12112_7_gram338_left.bind (run row12112Orientation.signs 34 0xb1a4b43242969286a186a8b542a582b3b873b2638163a6b2b372b362b8328632b532b132a2b8a8b5b8738673b563b263b372b362b83276327283b263b372653261322130) = box12112_7_gram339_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b43242969286a186a8b542a582b3b873b2638163a6b2b372b362b8328632b532b132a2b8a8b5b8738673b563b263b372b362b83276327283b263b372653261322130 box12112_7_gram339_run0_eq (box12112_7_gram339_run32_eq)

def box12112_7_gram339 : Tree 12 := .close 34 0xb1a4b43242969286a186a8b542a582b3b873b2638163a6b2b372b362b8328632b532b132a2b8a8b5b8738673b563b263b372b362b83276327283b263b372653261322130
private theorem box12112_7_gram339_checked : box12112_7_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram339_run (by decide +kernel)

private def box12112_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram338_right.bind (run row12112Orientation.signs 23 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285753272857532728351322130))).map Grid.toRows)
private def box12112_7_gram340_run0 : Option (Grid 12) := box12112_7_gram340_run0Rows.map Grid.ofRows
private theorem box12112_7_gram340_run0_eq : (box12112_7_gram338_right.bind (run row12112Orientation.signs 23 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285753272857532728351322130)) = box12112_7_gram340_run0 := by decide +kernel

private theorem box12112_7_gram340_run : box12112_7_gram338_right.bind (run row12112Orientation.signs 23 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285753272857532728351322130) = box12112_7_gram340_run0 :=
  box12112_7_gram340_run0_eq

private def box12112_7_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram340_run0 0 0 3 6 (48448096960337) false).map Grid.toRows)
private def box12112_7_gram340_left : Option (Grid 12) := box12112_7_gram340_leftRows.map Grid.ofRows
private theorem box12112_7_gram340_left_eq : splitChild? row12112Orientation.signs box12112_7_gram340_run0 0 0 3 6 (48448096960337) false = box12112_7_gram340_left := by decide +kernel

private def box12112_7_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram340_run0 0 0 3 6 (48448096960337) true).map Grid.toRows)
private def box12112_7_gram340_right : Option (Grid 12) := box12112_7_gram340_rightRows.map Grid.ofRows
private theorem box12112_7_gram340_right_eq : splitChild? row12112Orientation.signs box12112_7_gram340_run0 0 0 3 6 (48448096960337) true = box12112_7_gram340_right := by decide +kernel

private def box12112_7_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram340_left.bind (run row12112Orientation.signs 31 0xb1a4a194b4a29172a152b1327132a2b142b14251b32154bab1a57285b5637563b263b372a152b132a2b1b1a5a19476b3b563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_7_gram341_run0 : Option (Grid 12) := box12112_7_gram341_run0Rows.map Grid.ofRows
private theorem box12112_7_gram341_run0_eq : (box12112_7_gram340_left.bind (run row12112Orientation.signs 31 0xb1a4a194b4a29172a152b1327132a2b142b14251b32154bab1a57285b5637563b263b372a152b132a2b1b1a5a19476b3b563b263b37291626532b1326132)) = box12112_7_gram341_run0 := by decide +kernel

private theorem box12112_7_gram341_run : box12112_7_gram340_left.bind (run row12112Orientation.signs 31 0xb1a4a194b4a29172a152b1327132a2b142b14251b32154bab1a57285b5637563b263b372a152b132a2b1b1a5a19476b3b563b263b37291626532b1326132) = box12112_7_gram341_run0 :=
  box12112_7_gram341_run0_eq

def box12112_7_gram341 : Tree 12 := .close 31 0xb1a4a194b4a29172a152b1327132a2b142b14251b32154bab1a57285b5637563b263b372a152b132a2b1b1a5a19476b3b563b263b37291626532b1326132
private theorem box12112_7_gram341_checked : box12112_7_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram341_run (by decide +kernel)

private def box12112_7_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram340_right.bind (run row12112Orientation.signs 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b26391626532b1326132))).map Grid.toRows)
private def box12112_7_gram342_run0 : Option (Grid 12) := box12112_7_gram342_run0Rows.map Grid.ofRows
private theorem box12112_7_gram342_run0_eq : (box12112_7_gram340_right.bind (run row12112Orientation.signs 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b26391626532b1326132)) = box12112_7_gram342_run0 := by decide +kernel

private theorem box12112_7_gram342_run : box12112_7_gram340_right.bind (run row12112Orientation.signs 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b26391626532b1326132) = box12112_7_gram342_run0 :=
  box12112_7_gram342_run0_eq

def box12112_7_gram342 : Tree 12 := .close 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b26391626532b1326132
private theorem box12112_7_gram342_checked : box12112_7_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram342_run (by decide +kernel)

def box12112_7_gram340 : Tree 12 := .split 23 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285753272857532728351322130 3 6 (48448096960337) box12112_7_gram341 box12112_7_gram342
private theorem box12112_7_gram340_checked : box12112_7_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram340_run box12112_7_gram340_left_eq box12112_7_gram340_right_eq box12112_7_gram341_checked box12112_7_gram342_checked

def box12112_7_gram338 : Tree 12 := .split 6 0xb263b372b263b37272857283 2 3 (32405250666184) box12112_7_gram339 box12112_7_gram340
private theorem box12112_7_gram338_checked : box12112_7_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram338_run box12112_7_gram338_left_eq box12112_7_gram338_right_eq box12112_7_gram339_checked box12112_7_gram340_checked

private def box12112_7_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram337_right.bind (run row12112Orientation.signs 32 0x21a5a165a1525132a2312130a6b8a38653863286a186a8b5a3b5a385a265b873b563a6b286326532813261322130a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652))).map Grid.toRows)
private def box12112_7_gram343_run0 : Option (Grid 12) := box12112_7_gram343_run0Rows.map Grid.ofRows
private theorem box12112_7_gram343_run0_eq : (box12112_7_gram337_right.bind (run row12112Orientation.signs 32 0x21a5a165a1525132a2312130a6b8a38653863286a186a8b5a3b5a385a265b873b563a6b286326532813261322130a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652)) = box12112_7_gram343_run0 := by decide +kernel

private def box12112_7_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram343_run0.bind (run row12112Orientation.signs 7 0x21a5a165a1525132a2312130a6b8))).map Grid.toRows)
private def box12112_7_gram343_run32 : Option (Grid 12) := box12112_7_gram343_run32Rows.map Grid.ofRows
private theorem box12112_7_gram343_run32_eq : (box12112_7_gram343_run0.bind (run row12112Orientation.signs 7 0x21a5a165a1525132a2312130a6b8)) = box12112_7_gram343_run32 := by decide +kernel

private theorem box12112_7_gram343_run : box12112_7_gram337_right.bind (run row12112Orientation.signs 39 0x21a5a165a1525132a2312130a6b8a38653863286a186a8b5a3b5a385a265b873b563a6b286326532813261322130a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652) = box12112_7_gram343_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x21a5a165a1525132a2312130a6b8a38653863286a186a8b5a3b5a385a265b873b563a6b286326532813261322130a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652 box12112_7_gram343_run0_eq (box12112_7_gram343_run32_eq)

def box12112_7_gram343 : Tree 12 := .close 39 0x21a5a165a1525132a2312130a6b8a38653863286a186a8b5a3b5a385a265b873b563a6b286326532813261322130a2b8b38753863286a8b5b873b863b563b2638163b37286327283b263b3728652
private theorem box12112_7_gram343_checked : box12112_7_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram343_run (by decide +kernel)

def box12112_7_gram337 : Tree 12 := .split 18 0xb263b372b263b372b173b263b372b263b3727285756372637683b2635163516265326132 2 8 (-134803401766389) box12112_7_gram338 box12112_7_gram343
private theorem box12112_7_gram337_checked : box12112_7_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram337_run box12112_7_gram337_left_eq box12112_7_gram337_right_eq box12112_7_gram338_checked box12112_7_gram343_checked

def box12112_7_gram329 : Tree 12 := .split 1 0x2130 3 6 (36385210052191) box12112_7_gram330 box12112_7_gram337
private theorem box12112_7_gram329_checked : box12112_7_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram328_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram329_run box12112_7_gram329_left_eq box12112_7_gram329_right_eq box12112_7_gram330_checked box12112_7_gram337_checked

private def box12112_7_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram328_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_7_gram344_run0 : Option (Grid 12) := box12112_7_gram344_run0Rows.map Grid.ofRows
private theorem box12112_7_gram344_run0_eq : (box12112_7_gram328_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_7_gram344_run0 := by decide +kernel

private theorem box12112_7_gram344_run : box12112_7_gram328_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_7_gram344_run0 :=
  box12112_7_gram344_run0_eq

private def box12112_7_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram344_run0 0 0 3 6 (36385210052191) false).map Grid.toRows)
private def box12112_7_gram344_left : Option (Grid 12) := box12112_7_gram344_leftRows.map Grid.ofRows
private theorem box12112_7_gram344_left_eq : splitChild? row12112Orientation.signs box12112_7_gram344_run0 0 0 3 6 (36385210052191) false = box12112_7_gram344_left := by decide +kernel

private def box12112_7_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram344_run0 0 0 3 6 (36385210052191) true).map Grid.toRows)
private def box12112_7_gram344_right : Option (Grid 12) := box12112_7_gram344_rightRows.map Grid.ofRows
private theorem box12112_7_gram344_right_eq : splitChild? row12112Orientation.signs box12112_7_gram344_run0 0 0 3 6 (36385210052191) true = box12112_7_gram344_right := by decide +kernel

private def box12112_7_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram344_left.bind (run row12112Orientation.signs 2 0xb162b263))).map Grid.toRows)
private def box12112_7_gram345_run0 : Option (Grid 12) := box12112_7_gram345_run0Rows.map Grid.ofRows
private theorem box12112_7_gram345_run0_eq : (box12112_7_gram344_left.bind (run row12112Orientation.signs 2 0xb162b263)) = box12112_7_gram345_run0 := by decide +kernel

private theorem box12112_7_gram345_run : box12112_7_gram344_left.bind (run row12112Orientation.signs 2 0xb162b263) = box12112_7_gram345_run0 :=
  box12112_7_gram345_run0_eq

private def box12112_7_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram345_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram345_left : Option (Grid 12) := box12112_7_gram345_leftRows.map Grid.ofRows
private theorem box12112_7_gram345_left_eq : splitChild? row12112Orientation.signs box12112_7_gram345_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram345_left := by decide +kernel

private def box12112_7_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram345_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram345_right : Option (Grid 12) := box12112_7_gram345_rightRows.map Grid.ofRows
private theorem box12112_7_gram345_right_eq : splitChild? row12112Orientation.signs box12112_7_gram345_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram345_right := by decide +kernel

private def box12112_7_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram345_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728575217283))).map Grid.toRows)
private def box12112_7_gram346_run0 : Option (Grid 12) := box12112_7_gram346_run0Rows.map Grid.ofRows
private theorem box12112_7_gram346_run0_eq : (box12112_7_gram345_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728575217283)) = box12112_7_gram346_run0 := by decide +kernel

private theorem box12112_7_gram346_run : box12112_7_gram345_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728575217283) = box12112_7_gram346_run0 :=
  box12112_7_gram346_run0_eq

private def box12112_7_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram346_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram346_left : Option (Grid 12) := box12112_7_gram346_leftRows.map Grid.ofRows
private theorem box12112_7_gram346_left_eq : splitChild? row12112Orientation.signs box12112_7_gram346_run0 0 0 2 3 (62483031798634) false = box12112_7_gram346_left := by decide +kernel

private def box12112_7_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram346_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram346_right : Option (Grid 12) := box12112_7_gram346_rightRows.map Grid.ofRows
private theorem box12112_7_gram346_right_eq : splitChild? row12112Orientation.signs box12112_7_gram346_run0 0 0 2 3 (62483031798634) true = box12112_7_gram346_right := by decide +kernel

private def box12112_7_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram346_left.bind (run row12112Orientation.signs 32 0xb196b1a5b983b873b563b3729362a152a2b172b19271b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b26393627532653281326132513292712130))).map Grid.toRows)
private def box12112_7_gram347_run0 : Option (Grid 12) := box12112_7_gram347_run0Rows.map Grid.ofRows
private theorem box12112_7_gram347_run0_eq : (box12112_7_gram346_left.bind (run row12112Orientation.signs 32 0xb196b1a5b983b873b563b3729362a152a2b172b19271b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b26393627532653281326132513292712130)) = box12112_7_gram347_run0 := by decide +kernel

private def box12112_7_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram347_run0.bind (run row12112Orientation.signs 5 0xb196b1a5b983b873b563))).map Grid.toRows)
private def box12112_7_gram347_run32 : Option (Grid 12) := box12112_7_gram347_run32Rows.map Grid.ofRows
private theorem box12112_7_gram347_run32_eq : (box12112_7_gram347_run0.bind (run row12112Orientation.signs 5 0xb196b1a5b983b873b563)) = box12112_7_gram347_run32 := by decide +kernel

private theorem box12112_7_gram347_run : box12112_7_gram346_left.bind (run row12112Orientation.signs 37 0xb196b1a5b983b873b563b3729362a152a2b172b19271b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b26393627532653281326132513292712130) = box12112_7_gram347_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb196b1a5b983b873b563b3729362a152a2b172b19271b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b26393627532653281326132513292712130 box12112_7_gram347_run0_eq (box12112_7_gram347_run32_eq)

def box12112_7_gram347 : Tree 12 := .close 37 0xb196b1a5b983b873b563b3729362a152a2b172b19271b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b26393627532653281326132513292712130
private theorem box12112_7_gram347_checked : box12112_7_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram347_run (by decide +kernel)

private def box12112_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram346_right.bind (run row12112Orientation.signs 16 0x8032829692868692927172857283918371839362815286328132927175212130))).map Grid.toRows)
private def box12112_7_gram348_run0 : Option (Grid 12) := box12112_7_gram348_run0Rows.map Grid.ofRows
private theorem box12112_7_gram348_run0_eq : (box12112_7_gram346_right.bind (run row12112Orientation.signs 16 0x8032829692868692927172857283918371839362815286328132927175212130)) = box12112_7_gram348_run0 := by decide +kernel

private theorem box12112_7_gram348_run : box12112_7_gram346_right.bind (run row12112Orientation.signs 16 0x8032829692868692927172857283918371839362815286328132927175212130) = box12112_7_gram348_run0 :=
  box12112_7_gram348_run0_eq

def box12112_7_gram348 : Tree 12 := .close 16 0x8032829692868692927172857283918371839362815286328132927175212130
private theorem box12112_7_gram348_checked : box12112_7_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram348_run (by decide +kernel)

def box12112_7_gram346 : Tree 12 := .split 9 0x728575217285752172857521728575217283 2 3 (62483031798634) box12112_7_gram347 box12112_7_gram348
private theorem box12112_7_gram346_checked : box12112_7_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram346_run box12112_7_gram346_left_eq box12112_7_gram346_right_eq box12112_7_gram347_checked box12112_7_gram348_checked

private theorem box12112_7_gram349_run : box12112_7_gram345_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram345_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram345_right

private def box12112_7_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram345_right 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram349_left : Option (Grid 12) := box12112_7_gram349_leftRows.map Grid.ofRows
private theorem box12112_7_gram349_left_eq : splitChild? row12112Orientation.signs box12112_7_gram345_right 0 0 2 3 (62483031798634) false = box12112_7_gram349_left := by decide +kernel

private def box12112_7_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram345_right 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram349_right : Option (Grid 12) := box12112_7_gram349_rightRows.map Grid.ofRows
private theorem box12112_7_gram349_right_eq : splitChild? row12112Orientation.signs box12112_7_gram345_right 0 0 2 3 (62483031798634) true = box12112_7_gram349_right := by decide +kernel

private def box12112_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram349_left.bind (run row12112Orientation.signs 7 0x9271728576837283865265322130))).map Grid.toRows)
private def box12112_7_gram350_run0 : Option (Grid 12) := box12112_7_gram350_run0Rows.map Grid.ofRows
private theorem box12112_7_gram350_run0_eq : (box12112_7_gram349_left.bind (run row12112Orientation.signs 7 0x9271728576837283865265322130)) = box12112_7_gram350_run0 := by decide +kernel

private theorem box12112_7_gram350_run : box12112_7_gram349_left.bind (run row12112Orientation.signs 7 0x9271728576837283865265322130) = box12112_7_gram350_run0 :=
  box12112_7_gram350_run0_eq

private def box12112_7_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram350_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram350_left : Option (Grid 12) := box12112_7_gram350_leftRows.map Grid.ofRows
private theorem box12112_7_gram350_left_eq : splitChild? row12112Orientation.signs box12112_7_gram350_run0 0 0 3 6 (24322323144044) false = box12112_7_gram350_left := by decide +kernel

private def box12112_7_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram350_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram350_right : Option (Grid 12) := box12112_7_gram350_rightRows.map Grid.ofRows
private theorem box12112_7_gram350_right_eq : splitChild? row12112Orientation.signs box12112_7_gram350_run0 0 0 3 6 (24322323144044) true = box12112_7_gram350_right := by decide +kernel

private def box12112_7_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram350_left.bind (run row12112Orientation.signs 23 0x217371b2b271b1a5b563b263b372b1727132513253867283b263726365325386b376a19476839163936286326132))).map Grid.toRows)
private def box12112_7_gram351_run0 : Option (Grid 12) := box12112_7_gram351_run0Rows.map Grid.ofRows
private theorem box12112_7_gram351_run0_eq : (box12112_7_gram350_left.bind (run row12112Orientation.signs 23 0x217371b2b271b1a5b563b263b372b1727132513253867283b263726365325386b376a19476839163936286326132)) = box12112_7_gram351_run0 := by decide +kernel

private theorem box12112_7_gram351_run : box12112_7_gram350_left.bind (run row12112Orientation.signs 23 0x217371b2b271b1a5b563b263b372b1727132513253867283b263726365325386b376a19476839163936286326132) = box12112_7_gram351_run0 :=
  box12112_7_gram351_run0_eq

def box12112_7_gram351 : Tree 12 := .close 23 0x217371b2b271b1a5b563b263b372b1727132513253867283b263726365325386b376a19476839163936286326132
private theorem box12112_7_gram351_checked : box12112_7_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram350_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram351_run (by decide +kernel)

private def box12112_7_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram350_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b2639163b372936265327132513253867283b263b372863272857563b263865265326132))).map Grid.toRows)
private def box12112_7_gram352_run0 : Option (Grid 12) := box12112_7_gram352_run0Rows.map Grid.ofRows
private theorem box12112_7_gram352_run0_eq : (box12112_7_gram350_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b2639163b372936265327132513253867283b263b372863272857563b263865265326132)) = box12112_7_gram352_run0 := by decide +kernel

private theorem box12112_7_gram352_run : box12112_7_gram350_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b2639163b372936265327132513253867283b263b372863272857563b263865265326132) = box12112_7_gram352_run0 :=
  box12112_7_gram352_run0_eq

def box12112_7_gram352 : Tree 12 := .close 22 0x21b7b1a5a194b563b2639163b372936265327132513253867283b263b372863272857563b263865265326132
private theorem box12112_7_gram352_checked : box12112_7_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram350_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram352_run (by decide +kernel)

def box12112_7_gram350 : Tree 12 := .split 7 0x9271728576837283865265322130 3 6 (24322323144044) box12112_7_gram351 box12112_7_gram352
private theorem box12112_7_gram350_checked : box12112_7_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram350_run box12112_7_gram350_left_eq box12112_7_gram350_right_eq box12112_7_gram351_checked box12112_7_gram352_checked

private def box12112_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram349_right.bind (run row12112Orientation.signs 17 0x92719071728591839362703275217285752190217283865281325132927172302130))).map Grid.toRows)
private def box12112_7_gram353_run0 : Option (Grid 12) := box12112_7_gram353_run0Rows.map Grid.ofRows
private theorem box12112_7_gram353_run0_eq : (box12112_7_gram349_right.bind (run row12112Orientation.signs 17 0x92719071728591839362703275217285752190217283865281325132927172302130)) = box12112_7_gram353_run0 := by decide +kernel

private theorem box12112_7_gram353_run : box12112_7_gram349_right.bind (run row12112Orientation.signs 17 0x92719071728591839362703275217285752190217283865281325132927172302130) = box12112_7_gram353_run0 :=
  box12112_7_gram353_run0_eq

private def box12112_7_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram353_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram353_left : Option (Grid 12) := box12112_7_gram353_leftRows.map Grid.ofRows
private theorem box12112_7_gram353_left_eq : splitChild? row12112Orientation.signs box12112_7_gram353_run0 0 0 3 6 (24322323144044) false = box12112_7_gram353_left := by decide +kernel

private def box12112_7_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram353_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram353_right : Option (Grid 12) := box12112_7_gram353_rightRows.map Grid.ofRows
private theorem box12112_7_gram353_right_eq : splitChild? row12112Orientation.signs box12112_7_gram353_run0 0 0 3 6 (24322323144044) true = box12112_7_gram353_right := by decide +kernel

private def box12112_7_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram353_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b2637263b3727683b26372638690b3767683806386908063907186908063706390718690a194768391837063936290628632763265326032))).map Grid.toRows)
private def box12112_7_gram354_run0 : Option (Grid 12) := box12112_7_gram354_run0Rows.map Grid.ofRows
private theorem box12112_7_gram354_run0_eq : (box12112_7_gram353_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b2637263b3727683b26372638690b3767683806386908063907186908063706390718690a194768391837063936290628632763265326032)) = box12112_7_gram354_run0 := by decide +kernel

private def box12112_7_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram354_run0.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563))).map Grid.toRows)
private def box12112_7_gram354_run32 : Option (Grid 12) := box12112_7_gram354_run32Rows.map Grid.ofRows
private theorem box12112_7_gram354_run32_eq : (box12112_7_gram354_run0.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563)) = box12112_7_gram354_run32 := by decide +kernel

private theorem box12112_7_gram354_run : box12112_7_gram353_left.bind (run row12112Orientation.signs 46 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b2637263b3727683b26372638690b3767683806386908063907186908063706390718690a194768391837063936290628632763265326032) = box12112_7_gram354_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b2637263b3727683b26372638690b3767683806386908063907186908063706390718690a194768391837063936290628632763265326032 box12112_7_gram354_run0_eq (box12112_7_gram354_run32_eq)

def box12112_7_gram354 : Tree 12 := .close 46 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b1727132b2637263b3727683b26372638690b3767683806386908063907186908063706390718690a194768391837063936290628632763265326032
private theorem box12112_7_gram354_checked : box12112_7_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram354_run (by decide +kernel)

private def box12112_7_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram353_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b172b263b37275bab563b263b372a721b263b372a251a1949183b263b3729362b2636532))).map Grid.toRows)
private def box12112_7_gram355_run0 : Option (Grid 12) := box12112_7_gram355_run0Rows.map Grid.ofRows
private theorem box12112_7_gram355_run0_eq : (box12112_7_gram353_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b172b263b37275bab563b263b372a721b263b372a251a1949183b263b3729362b2636532)) = box12112_7_gram355_run0 := by decide +kernel

private def box12112_7_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram355_run0.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251))).map Grid.toRows)
private def box12112_7_gram355_run32 : Option (Grid 12) := box12112_7_gram355_run32Rows.map Grid.ofRows
private theorem box12112_7_gram355_run32_eq : (box12112_7_gram355_run0.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251)) = box12112_7_gram355_run32 := by decide +kernel

private theorem box12112_7_gram355_run : box12112_7_gram353_right.bind (run row12112Orientation.signs 36 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b172b263b37275bab563b263b372a721b263b372a251a1949183b263b3729362b2636532) = box12112_7_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b172b263b37275bab563b263b372a721b263b372a251a1949183b263b3729362b2636532 box12112_7_gram355_run0_eq (box12112_7_gram355_run32_eq)

def box12112_7_gram355 : Tree 12 := .close 36 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b172b263b37275bab563b263b372a721b263b372a251a1949183b263b3729362b2636532
private theorem box12112_7_gram355_checked : box12112_7_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram355_run (by decide +kernel)

def box12112_7_gram353 : Tree 12 := .split 17 0x92719071728591839362703275217285752190217283865281325132927172302130 3 6 (24322323144044) box12112_7_gram354 box12112_7_gram355
private theorem box12112_7_gram353_checked : box12112_7_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram353_run box12112_7_gram353_left_eq box12112_7_gram353_right_eq box12112_7_gram354_checked box12112_7_gram355_checked

def box12112_7_gram349 : Tree 12 := .split 0 0x0 2 3 (62483031798634) box12112_7_gram350 box12112_7_gram353
private theorem box12112_7_gram349_checked : box12112_7_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram349_run box12112_7_gram349_left_eq box12112_7_gram349_right_eq box12112_7_gram350_checked box12112_7_gram353_checked

def box12112_7_gram345 : Tree 12 := .split 2 0xb162b263 2 8 (-134803401766389) box12112_7_gram346 box12112_7_gram349
private theorem box12112_7_gram345_checked : box12112_7_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram344_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram345_run box12112_7_gram345_left_eq box12112_7_gram345_right_eq box12112_7_gram346_checked box12112_7_gram349_checked

private def box12112_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram344_right.bind (run row12112Orientation.signs 4 0x7563b1627683b263))).map Grid.toRows)
private def box12112_7_gram356_run0 : Option (Grid 12) := box12112_7_gram356_run0Rows.map Grid.ofRows
private theorem box12112_7_gram356_run0_eq : (box12112_7_gram344_right.bind (run row12112Orientation.signs 4 0x7563b1627683b263)) = box12112_7_gram356_run0 := by decide +kernel

private theorem box12112_7_gram356_run : box12112_7_gram344_right.bind (run row12112Orientation.signs 4 0x7563b1627683b263) = box12112_7_gram356_run0 :=
  box12112_7_gram356_run0_eq

private def box12112_7_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram356_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram356_left : Option (Grid 12) := box12112_7_gram356_leftRows.map Grid.ofRows
private theorem box12112_7_gram356_left_eq : splitChild? row12112Orientation.signs box12112_7_gram356_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram356_left := by decide +kernel

private def box12112_7_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram356_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram356_right : Option (Grid 12) := box12112_7_gram356_rightRows.map Grid.ofRows
private theorem box12112_7_gram356_right_eq : splitChild? row12112Orientation.signs box12112_7_gram356_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram356_right := by decide +kernel

private def box12112_7_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram356_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857521728575217285752172857283))).map Grid.toRows)
private def box12112_7_gram357_run0 : Option (Grid 12) := box12112_7_gram357_run0Rows.map Grid.ofRows
private theorem box12112_7_gram357_run0_eq : (box12112_7_gram356_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857521728575217285752172857283)) = box12112_7_gram357_run0 := by decide +kernel

private theorem box12112_7_gram357_run : box12112_7_gram356_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857521728575217285752172857283) = box12112_7_gram357_run0 :=
  box12112_7_gram357_run0_eq

private def box12112_7_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram357_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram357_left : Option (Grid 12) := box12112_7_gram357_leftRows.map Grid.ofRows
private theorem box12112_7_gram357_left_eq : splitChild? row12112Orientation.signs box12112_7_gram357_run0 0 0 2 3 (62483031798634) false = box12112_7_gram357_left := by decide +kernel

private def box12112_7_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram357_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram357_right : Option (Grid 12) := box12112_7_gram357_rightRows.map Grid.ofRows
private theorem box12112_7_gram357_right_eq : splitChild? row12112Orientation.signs box12112_7_gram357_run0 0 0 2 3 (62483031798634) true = box12112_7_gram357_right := by decide +kernel

private def box12112_7_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram357_left.bind (run row12112Orientation.signs 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_7_gram358_run0 : Option (Grid 12) := box12112_7_gram358_run0Rows.map Grid.ofRows
private theorem box12112_7_gram358_run0_eq : (box12112_7_gram357_left.bind (run row12112Orientation.signs 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130)) = box12112_7_gram358_run0 := by decide +kernel

private theorem box12112_7_gram358_run : box12112_7_gram357_left.bind (run row12112Orientation.signs 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130) = box12112_7_gram358_run0 :=
  box12112_7_gram358_run0_eq

def box12112_7_gram358 : Tree 12 := .close 31 0xb1a5a194b583b873b563b372b1729172a1527132a2b172b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130
private theorem box12112_7_gram358_checked : box12112_7_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram358_run (by decide +kernel)

private def box12112_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram357_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130))).map Grid.toRows)
private def box12112_7_gram359_run0 : Option (Grid 12) := box12112_7_gram359_run0Rows.map Grid.ofRows
private theorem box12112_7_gram359_run0_eq : (box12112_7_gram357_right.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130)) = box12112_7_gram359_run0 := by decide +kernel

private def box12112_7_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram359_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563))).map Grid.toRows)
private def box12112_7_gram359_run32 : Option (Grid 12) := box12112_7_gram359_run32Rows.map Grid.ofRows
private theorem box12112_7_gram359_run32_eq : (box12112_7_gram359_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563)) = box12112_7_gram359_run32 := by decide +kernel

private theorem box12112_7_gram359_run : box12112_7_gram357_right.bind (run row12112Orientation.signs 35 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130) = box12112_7_gram359_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130 box12112_7_gram359_run0_eq (box12112_7_gram359_run32_eq)

def box12112_7_gram359 : Tree 12 := .close 35 0xb1a5a194b563b372b172a941b321b1a572859183b563b263b372b172a17293629271a25175217285a194728391837183b263b372936281527532653281325132927175212130
private theorem box12112_7_gram359_checked : box12112_7_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram359_run (by decide +kernel)

def box12112_7_gram357 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857521728575217285752172857283 2 3 (62483031798634) box12112_7_gram358 box12112_7_gram359
private theorem box12112_7_gram357_checked : box12112_7_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram357_run box12112_7_gram357_left_eq box12112_7_gram357_right_eq box12112_7_gram358_checked box12112_7_gram359_checked

private def box12112_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram356_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_7_gram360_run0 : Option (Grid 12) := box12112_7_gram360_run0Rows.map Grid.ofRows
private theorem box12112_7_gram360_run0_eq : (box12112_7_gram356_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_7_gram360_run0 := by decide +kernel

private theorem box12112_7_gram360_run : box12112_7_gram356_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_7_gram360_run0 :=
  box12112_7_gram360_run0_eq

private def box12112_7_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram360_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram360_left : Option (Grid 12) := box12112_7_gram360_leftRows.map Grid.ofRows
private theorem box12112_7_gram360_left_eq : splitChild? row12112Orientation.signs box12112_7_gram360_run0 0 0 2 3 (62483031798634) false = box12112_7_gram360_left := by decide +kernel

private def box12112_7_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram360_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram360_right : Option (Grid 12) := box12112_7_gram360_rightRows.map Grid.ofRows
private theorem box12112_7_gram360_right_eq : splitChild? row12112Orientation.signs box12112_7_gram360_run0 0 0 2 3 (62483031798634) true = box12112_7_gram360_right := by decide +kernel

private def box12112_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram360_left.bind (run row12112Orientation.signs 21 0xb362b271b1a5b563b372b17271327283b263b3727285a19472837563b263916265326132513292712130))).map Grid.toRows)
private def box12112_7_gram361_run0 : Option (Grid 12) := box12112_7_gram361_run0Rows.map Grid.ofRows
private theorem box12112_7_gram361_run0_eq : (box12112_7_gram360_left.bind (run row12112Orientation.signs 21 0xb362b271b1a5b563b372b17271327283b263b3727285a19472837563b263916265326132513292712130)) = box12112_7_gram361_run0 := by decide +kernel

private theorem box12112_7_gram361_run : box12112_7_gram360_left.bind (run row12112Orientation.signs 21 0xb362b271b1a5b563b372b17271327283b263b3727285a19472837563b263916265326132513292712130) = box12112_7_gram361_run0 :=
  box12112_7_gram361_run0_eq

def box12112_7_gram361 : Tree 12 := .close 21 0xb362b271b1a5b563b372b17271327283b263b3727285a19472837563b263916265326132513292712130
private theorem box12112_7_gram361_checked : box12112_7_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram360_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram361_run (by decide +kernel)

private def box12112_7_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram360_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b37272857521728572837563815265328132513292712130))).map Grid.toRows)
private def box12112_7_gram362_run0 : Option (Grid 12) := box12112_7_gram362_run0Rows.map Grid.ofRows
private theorem box12112_7_gram362_run0_eq : (box12112_7_gram360_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b37272857521728572837563815265328132513292712130)) = box12112_7_gram362_run0 := by decide +kernel

private theorem box12112_7_gram362_run : box12112_7_gram360_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b37272857521728572837563815265328132513292712130) = box12112_7_gram362_run0 :=
  box12112_7_gram362_run0_eq

private def box12112_7_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram362_run0 0 0 3 6 (48448096960337) false).map Grid.toRows)
private def box12112_7_gram362_left : Option (Grid 12) := box12112_7_gram362_leftRows.map Grid.ofRows
private theorem box12112_7_gram362_left_eq : splitChild? row12112Orientation.signs box12112_7_gram362_run0 0 0 3 6 (48448096960337) false = box12112_7_gram362_left := by decide +kernel

private def box12112_7_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram362_run0 0 0 3 6 (48448096960337) true).map Grid.toRows)
private def box12112_7_gram362_right : Option (Grid 12) := box12112_7_gram362_rightRows.map Grid.ofRows
private theorem box12112_7_gram362_right_eq : splitChild? row12112Orientation.signs box12112_7_gram362_run0 0 0 3 6 (48448096960337) true = box12112_7_gram362_right := by decide +kernel

private def box12112_7_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram362_left.bind (run row12112Orientation.signs 17 0x51a4a1b2a152a2b15461a25151baa152a2b1b1a5a194b563b263b372b17291626132))).map Grid.toRows)
private def box12112_7_gram363_run0 : Option (Grid 12) := box12112_7_gram363_run0Rows.map Grid.ofRows
private theorem box12112_7_gram363_run0_eq : (box12112_7_gram362_left.bind (run row12112Orientation.signs 17 0x51a4a1b2a152a2b15461a25151baa152a2b1b1a5a194b563b263b372b17291626132)) = box12112_7_gram363_run0 := by decide +kernel

private theorem box12112_7_gram363_run : box12112_7_gram362_left.bind (run row12112Orientation.signs 17 0x51a4a1b2a152a2b15461a25151baa152a2b1b1a5a194b563b263b372b17291626132) = box12112_7_gram363_run0 :=
  box12112_7_gram363_run0_eq

def box12112_7_gram363 : Tree 12 := .close 17 0x51a4a1b2a152a2b15461a25151baa152a2b1b1a5a194b563b263b372b17291626132
private theorem box12112_7_gram363_checked : box12112_7_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram363_run (by decide +kernel)

private def box12112_7_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram362_right.bind (run row12112Orientation.signs 16 0x91a49183817371b2a152a2b1b1a5a194b563b263b372b1729362916265326132))).map Grid.toRows)
private def box12112_7_gram364_run0 : Option (Grid 12) := box12112_7_gram364_run0Rows.map Grid.ofRows
private theorem box12112_7_gram364_run0_eq : (box12112_7_gram362_right.bind (run row12112Orientation.signs 16 0x91a49183817371b2a152a2b1b1a5a194b563b263b372b1729362916265326132)) = box12112_7_gram364_run0 := by decide +kernel

private theorem box12112_7_gram364_run : box12112_7_gram362_right.bind (run row12112Orientation.signs 16 0x91a49183817371b2a152a2b1b1a5a194b563b263b372b1729362916265326132) = box12112_7_gram364_run0 :=
  box12112_7_gram364_run0_eq

def box12112_7_gram364 : Tree 12 := .close 16 0x91a49183817371b2a152a2b1b1a5a194b563b263b372b1729362916265326132
private theorem box12112_7_gram364_checked : box12112_7_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram362_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram364_run (by decide +kernel)

def box12112_7_gram362 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b37272857521728572837563815265328132513292712130 3 6 (48448096960337) box12112_7_gram363 box12112_7_gram364
private theorem box12112_7_gram362_checked : box12112_7_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram362_run box12112_7_gram362_left_eq box12112_7_gram362_right_eq box12112_7_gram363_checked box12112_7_gram364_checked

def box12112_7_gram360 : Tree 12 := .split 2 0x91727285 2 3 (62483031798634) box12112_7_gram361 box12112_7_gram362
private theorem box12112_7_gram360_checked : box12112_7_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram356_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram360_run box12112_7_gram360_left_eq box12112_7_gram360_right_eq box12112_7_gram361_checked box12112_7_gram362_checked

def box12112_7_gram356 : Tree 12 := .split 4 0x7563b1627683b263 2 8 (-134803401766389) box12112_7_gram357 box12112_7_gram360
private theorem box12112_7_gram356_checked : box12112_7_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram344_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram356_run box12112_7_gram356_left_eq box12112_7_gram356_right_eq box12112_7_gram357_checked box12112_7_gram360_checked

def box12112_7_gram344 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (36385210052191) box12112_7_gram345 box12112_7_gram356
private theorem box12112_7_gram344_checked : box12112_7_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram328_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram344_run box12112_7_gram344_left_eq box12112_7_gram344_right_eq box12112_7_gram345_checked box12112_7_gram356_checked

def box12112_7_gram328 : Tree 12 := .split 0 0x0 2 3 (47444141232409) box12112_7_gram329 box12112_7_gram344
theorem box12112_7_gram328_checked : box12112_7_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram308_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram328_run box12112_7_gram328_left_eq box12112_7_gram328_right_eq box12112_7_gram329_checked box12112_7_gram344_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
