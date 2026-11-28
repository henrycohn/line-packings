module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_6_gram310_run : box12112_6_gram292_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram292_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram292_right

private def box12112_6_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram292_right 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram310_left : Option (Grid 12) := box12112_6_gram310_leftRows.map Grid.ofRows
private theorem box12112_6_gram310_left_eq : splitChild? row12112Orientation.signs box12112_6_gram292_right 0 0 2 3 (47158011418269) false = box12112_6_gram310_left := by decide +kernel

private def box12112_6_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram292_right 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram310_right : Option (Grid 12) := box12112_6_gram310_rightRows.map Grid.ofRows
private theorem box12112_6_gram310_right_eq : splitChild? row12112Orientation.signs box12112_6_gram292_right 0 0 2 3 (47158011418269) true = box12112_6_gram310_right := by decide +kernel

private def box12112_6_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram310_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_6_gram311_run0 : Option (Grid 12) := box12112_6_gram311_run0Rows.map Grid.ofRows
private theorem box12112_6_gram311_run0_eq : (box12112_6_gram310_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_6_gram311_run0 := by decide +kernel

private theorem box12112_6_gram311_run : box12112_6_gram310_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_6_gram311_run0 :=
  box12112_6_gram311_run0_eq

private def box12112_6_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram311_run0 0 0 3 6 (36010033564924) false).map Grid.toRows)
private def box12112_6_gram311_left : Option (Grid 12) := box12112_6_gram311_leftRows.map Grid.ofRows
private theorem box12112_6_gram311_left_eq : splitChild? row12112Orientation.signs box12112_6_gram311_run0 0 0 3 6 (36010033564924) false = box12112_6_gram311_left := by decide +kernel

private def box12112_6_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram311_run0 0 0 3 6 (36010033564924) true).map Grid.toRows)
private def box12112_6_gram311_right : Option (Grid 12) := box12112_6_gram311_rightRows.map Grid.ofRows
private theorem box12112_6_gram311_right_eq : splitChild? row12112Orientation.signs box12112_6_gram311_run0 0 0 3 6 (36010033564924) true = box12112_6_gram311_right := by decide +kernel

private def box12112_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram311_left.bind (run row12112Orientation.signs 5 0x7683b263516265326132))).map Grid.toRows)
private def box12112_6_gram312_run0 : Option (Grid 12) := box12112_6_gram312_run0Rows.map Grid.ofRows
private theorem box12112_6_gram312_run0_eq : (box12112_6_gram311_left.bind (run row12112Orientation.signs 5 0x7683b263516265326132)) = box12112_6_gram312_run0 := by decide +kernel

private theorem box12112_6_gram312_run : box12112_6_gram311_left.bind (run row12112Orientation.signs 5 0x7683b263516265326132) = box12112_6_gram312_run0 :=
  box12112_6_gram312_run0_eq

private def box12112_6_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram312_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram312_left : Option (Grid 12) := box12112_6_gram312_leftRows.map Grid.ofRows
private theorem box12112_6_gram312_left_eq : splitChild? row12112Orientation.signs box12112_6_gram312_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram312_left := by decide +kernel

private def box12112_6_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram312_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram312_right : Option (Grid 12) := box12112_6_gram312_rightRows.map Grid.ofRows
private theorem box12112_6_gram312_right_eq : splitChild? row12112Orientation.signs box12112_6_gram312_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram312_right := by decide +kernel

private def box12112_6_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram312_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_6_gram313_run0 : Option (Grid 12) := box12112_6_gram313_run0Rows.map Grid.ofRows
private theorem box12112_6_gram313_run0_eq : (box12112_6_gram312_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_6_gram313_run0 := by decide +kernel

private theorem box12112_6_gram313_run : box12112_6_gram312_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_6_gram313_run0 :=
  box12112_6_gram313_run0_eq

private def box12112_6_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram313_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram313_left : Option (Grid 12) := box12112_6_gram313_leftRows.map Grid.ofRows
private theorem box12112_6_gram313_left_eq : splitChild? row12112Orientation.signs box12112_6_gram313_run0 0 0 2 3 (31993138287455) false = box12112_6_gram313_left := by decide +kernel

private def box12112_6_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram313_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram313_right : Option (Grid 12) := box12112_6_gram313_rightRows.map Grid.ofRows
private theorem box12112_6_gram313_right_eq : splitChild? row12112Orientation.signs box12112_6_gram313_run0 0 0 2 3 (31993138287455) true = box12112_6_gram313_right := by decide +kernel

private def box12112_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram313_left.bind (run row12112Orientation.signs 32 0xba63a653a3414310a3b5a6b243b2a152b5324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b6b563b263b372513253867283b263b37286324210728572837563b26351638652a632653261322130))).map Grid.toRows)
private def box12112_6_gram314_run0 : Option (Grid 12) := box12112_6_gram314_run0Rows.map Grid.ofRows
private theorem box12112_6_gram314_run0_eq : (box12112_6_gram313_left.bind (run row12112Orientation.signs 32 0xba63a653a3414310a3b5a6b243b2a152b5324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b6b563b263b372513253867283b263b37286324210728572837563b26351638652a632653261322130)) = box12112_6_gram314_run0 := by decide +kernel

private def box12112_6_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram314_run0.bind (run row12112Orientation.signs 11 0xba63a653a3414310a3b5a6b243b2a152b53242514031))).map Grid.toRows)
private def box12112_6_gram314_run32 : Option (Grid 12) := box12112_6_gram314_run32Rows.map Grid.ofRows
private theorem box12112_6_gram314_run32_eq : (box12112_6_gram314_run0.bind (run row12112Orientation.signs 11 0xba63a653a3414310a3b5a6b243b2a152b53242514031)) = box12112_6_gram314_run32 := by decide +kernel

private theorem box12112_6_gram314_run : box12112_6_gram313_left.bind (run row12112Orientation.signs 43 0xba63a653a3414310a3b5a6b243b2a152b5324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b6b563b263b372513253867283b263b37286324210728572837563b26351638652a632653261322130) = box12112_6_gram314_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xba63a653a3414310a3b5a6b243b2a152b5324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b6b563b263b372513253867283b263b37286324210728572837563b26351638652a632653261322130 box12112_6_gram314_run0_eq (box12112_6_gram314_run32_eq)

def box12112_6_gram314 : Tree 12 := .close 43 0xba63a653a3414310a3b5a6b243b2a152b5324251403154baa2b8a8b5b873b563b26343b2b372b832425154baa3b6b563b263b372513253867283b263b37286324210728572837563b26351638652a632653261322130
private theorem box12112_6_gram314_checked : box12112_6_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram314_run (by decide +kernel)

private def box12112_6_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram313_right.bind (run row12112Orientation.signs 32 0x76b3b263b3727285b263b37275327285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532728575327285753272857521728572837563b162813251322130))).map Grid.toRows)
private def box12112_6_gram315_run0 : Option (Grid 12) := box12112_6_gram315_run0Rows.map Grid.ofRows
private theorem box12112_6_gram315_run0_eq : (box12112_6_gram313_right.bind (run row12112Orientation.signs 32 0x76b3b263b3727285b263b37275327285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532728575327285753272857521728572837563b162813251322130)) = box12112_6_gram315_run0 := by decide +kernel

private def box12112_6_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram315_run0.bind (run row12112Orientation.signs 6 0x76b3b263b3727285b263b372))).map Grid.toRows)
private def box12112_6_gram315_run32 : Option (Grid 12) := box12112_6_gram315_run32Rows.map Grid.ofRows
private theorem box12112_6_gram315_run32_eq : (box12112_6_gram315_run0.bind (run row12112Orientation.signs 6 0x76b3b263b3727285b263b372)) = box12112_6_gram315_run32 := by decide +kernel

private theorem box12112_6_gram315_run : box12112_6_gram313_right.bind (run row12112Orientation.signs 38 0x76b3b263b3727285b263b37275327285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532728575327285753272857521728572837563b162813251322130) = box12112_6_gram315_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x76b3b263b3727285b263b37275327285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532728575327285753272857521728572837563b162813251322130 box12112_6_gram315_run0_eq (box12112_6_gram315_run32_eq)

private def box12112_6_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram315_run32 0 0 3 6 (23933542475792) false).map Grid.toRows)
private def box12112_6_gram315_left : Option (Grid 12) := box12112_6_gram315_leftRows.map Grid.ofRows
private theorem box12112_6_gram315_left_eq : splitChild? row12112Orientation.signs box12112_6_gram315_run32 0 0 3 6 (23933542475792) false = box12112_6_gram315_left := by decide +kernel

private def box12112_6_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram315_run32 0 0 3 6 (23933542475792) true).map Grid.toRows)
private def box12112_6_gram315_right : Option (Grid 12) := box12112_6_gram315_rightRows.map Grid.ofRows
private theorem box12112_6_gram315_right_eq : splitChild? row12112Orientation.signs box12112_6_gram315_run32 0 0 3 6 (23933542475792) true = box12112_6_gram315_right := by decide +kernel

private def box12112_6_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram315_left.bind (run row12112Orientation.signs 11 0x51bab1a5a152a2b1b1a5a1949183b5639362b1329271))).map Grid.toRows)
private def box12112_6_gram316_run0 : Option (Grid 12) := box12112_6_gram316_run0Rows.map Grid.ofRows
private theorem box12112_6_gram316_run0_eq : (box12112_6_gram315_left.bind (run row12112Orientation.signs 11 0x51bab1a5a152a2b1b1a5a1949183b5639362b1329271)) = box12112_6_gram316_run0 := by decide +kernel

private theorem box12112_6_gram316_run : box12112_6_gram315_left.bind (run row12112Orientation.signs 11 0x51bab1a5a152a2b1b1a5a1949183b5639362b1329271) = box12112_6_gram316_run0 :=
  box12112_6_gram316_run0_eq

def box12112_6_gram316 : Tree 12 := .close 11 0x51bab1a5a152a2b1b1a5a1949183b5639362b1329271
private theorem box12112_6_gram316_checked : box12112_6_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram316_run (by decide +kernel)

private def box12112_6_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram315_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b3726532))).map Grid.toRows)
private def box12112_6_gram317_run0 : Option (Grid 12) := box12112_6_gram317_run0Rows.map Grid.ofRows
private theorem box12112_6_gram317_run0_eq : (box12112_6_gram315_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b3726532)) = box12112_6_gram317_run0 := by decide +kernel

private theorem box12112_6_gram317_run : box12112_6_gram315_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b3726532) = box12112_6_gram317_run0 :=
  box12112_6_gram317_run0_eq

def box12112_6_gram317 : Tree 12 := .close 25 0xb1a5a194b563b3729172a152b1327132a2b1b1a57285a194b5637563b263b3729172b1327132728576b37563b263b3726532
private theorem box12112_6_gram317_checked : box12112_6_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram317_run (by decide +kernel)

def box12112_6_gram315 : Tree 12 := .split 38 0x76b3b263b3727285b263b37275327285b263b372b263b37275327285b263b37275327285b263b37275327285b263b3727532728575327285753272857521728572837563b162813251322130 3 6 (23933542475792) box12112_6_gram316 box12112_6_gram317
private theorem box12112_6_gram315_checked : box12112_6_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram313_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram315_run box12112_6_gram315_left_eq box12112_6_gram315_right_eq box12112_6_gram316_checked box12112_6_gram317_checked

def box12112_6_gram313 : Tree 12 := .split 1 0xa285 2 3 (31993138287455) box12112_6_gram314 box12112_6_gram315
private theorem box12112_6_gram313_checked : box12112_6_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram313_run box12112_6_gram313_left_eq box12112_6_gram313_right_eq box12112_6_gram314_checked box12112_6_gram315_checked

private def box12112_6_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram312_right.bind (run row12112Orientation.signs 32 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8a2b8b387a8b5b873b563b263a653b832b3875386a3b5a385b873b563b263b832b387a8b5b873b173b863b563b263b37265325386728372638163863276838652))).map Grid.toRows)
private def box12112_6_gram318_run0 : Option (Grid 12) := box12112_6_gram318_run0Rows.map Grid.ofRows
private theorem box12112_6_gram318_run0_eq : (box12112_6_gram312_right.bind (run row12112Orientation.signs 32 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8a2b8b387a8b5b873b563b263a653b832b3875386a3b5a385b873b563b263b832b387a8b5b873b173b863b563b263b37265325386728372638163863276838652)) = box12112_6_gram318_run0 := by decide +kernel

private def box12112_6_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram318_run0.bind (run row12112Orientation.signs 13 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8))).map Grid.toRows)
private def box12112_6_gram318_run32 : Option (Grid 12) := box12112_6_gram318_run32Rows.map Grid.ofRows
private theorem box12112_6_gram318_run32_eq : (box12112_6_gram318_run0.bind (run row12112Orientation.signs 13 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8)) = box12112_6_gram318_run32 := by decide +kernel

private theorem box12112_6_gram318_run : box12112_6_gram312_right.bind (run row12112Orientation.signs 45 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8a2b8b387a8b5b873b563b263a653b832b3875386a3b5a385b873b563b263b832b387a8b5b873b173b863b563b263b37265325386728372638163863276838652) = box12112_6_gram318_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8a2b8b387a8b5b873b563b263a653b832b3875386a3b5a385b873b563b263b832b387a8b5b873b173b863b563b263b37265325386728372638163863276838652 box12112_6_gram318_run0_eq (box12112_6_gram318_run32_eq)

def box12112_6_gram318 : Tree 12 := .close 45 0xb1a4b432b1324298b3879286a186a8b542a5b873b263b832a6b8a2b8b387a8b5b873b563b263a653b832b3875386a3b5a385b873b563b263b832b387a8b5b873b173b863b563b263b37265325386728372638163863276838652
private theorem box12112_6_gram318_checked : box12112_6_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram318_run (by decide +kernel)

def box12112_6_gram312 : Tree 12 := .split 5 0x7683b263516265326132 2 8 (-134486167441727) box12112_6_gram313 box12112_6_gram318
private theorem box12112_6_gram312_checked : box12112_6_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram312_run box12112_6_gram312_left_eq box12112_6_gram312_right_eq box12112_6_gram313_checked box12112_6_gram318_checked

private def box12112_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram311_right.bind (run row12112Orientation.signs 13 0xb173b263b372b263b3727285756372637683b263516265326132))).map Grid.toRows)
private def box12112_6_gram319_run0 : Option (Grid 12) := box12112_6_gram319_run0Rows.map Grid.ofRows
private theorem box12112_6_gram319_run0_eq : (box12112_6_gram311_right.bind (run row12112Orientation.signs 13 0xb173b263b372b263b3727285756372637683b263516265326132)) = box12112_6_gram319_run0 := by decide +kernel

private theorem box12112_6_gram319_run : box12112_6_gram311_right.bind (run row12112Orientation.signs 13 0xb173b263b372b263b3727285756372637683b263516265326132) = box12112_6_gram319_run0 :=
  box12112_6_gram319_run0_eq

private def box12112_6_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram319_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram319_left : Option (Grid 12) := box12112_6_gram319_leftRows.map Grid.ofRows
private theorem box12112_6_gram319_left_eq : splitChild? row12112Orientation.signs box12112_6_gram319_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram319_left := by decide +kernel

private def box12112_6_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram319_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram319_right : Option (Grid 12) := box12112_6_gram319_rightRows.map Grid.ofRows
private theorem box12112_6_gram319_right_eq : splitChild? row12112Orientation.signs box12112_6_gram319_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram319_right := by decide +kernel

private def box12112_6_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram319_left.bind (run row12112Orientation.signs 5 0xb263b372a28572857283))).map Grid.toRows)
private def box12112_6_gram320_run0 : Option (Grid 12) := box12112_6_gram320_run0Rows.map Grid.ofRows
private theorem box12112_6_gram320_run0_eq : (box12112_6_gram319_left.bind (run row12112Orientation.signs 5 0xb263b372a28572857283)) = box12112_6_gram320_run0 := by decide +kernel

private theorem box12112_6_gram320_run : box12112_6_gram319_left.bind (run row12112Orientation.signs 5 0xb263b372a28572857283) = box12112_6_gram320_run0 :=
  box12112_6_gram320_run0_eq

private def box12112_6_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram320_run0 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram320_left : Option (Grid 12) := box12112_6_gram320_leftRows.map Grid.ofRows
private theorem box12112_6_gram320_left_eq : splitChild? row12112Orientation.signs box12112_6_gram320_run0 0 0 2 3 (31993138287455) false = box12112_6_gram320_left := by decide +kernel

private def box12112_6_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram320_run0 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram320_right : Option (Grid 12) := box12112_6_gram320_rightRows.map Grid.ofRows
private theorem box12112_6_gram320_right_eq : splitChild? row12112Orientation.signs box12112_6_gram320_run0 0 0 2 3 (31993138287455) true = box12112_6_gram320_right := by decide +kernel

private def box12112_6_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram320_left.bind (run row12112Orientation.signs 30 0xb1a4b43242969286a186a8b542a58163b372b832a6328632b532b132a2b8a3b6a8b5b8738673b563b263b372b362b83276327283b263b37261322130))).map Grid.toRows)
private def box12112_6_gram321_run0 : Option (Grid 12) := box12112_6_gram321_run0Rows.map Grid.ofRows
private theorem box12112_6_gram321_run0_eq : (box12112_6_gram320_left.bind (run row12112Orientation.signs 30 0xb1a4b43242969286a186a8b542a58163b372b832a6328632b532b132a2b8a3b6a8b5b8738673b563b263b372b362b83276327283b263b37261322130)) = box12112_6_gram321_run0 := by decide +kernel

private theorem box12112_6_gram321_run : box12112_6_gram320_left.bind (run row12112Orientation.signs 30 0xb1a4b43242969286a186a8b542a58163b372b832a6328632b532b132a2b8a3b6a8b5b8738673b563b263b372b362b83276327283b263b37261322130) = box12112_6_gram321_run0 :=
  box12112_6_gram321_run0_eq

def box12112_6_gram321 : Tree 12 := .close 30 0xb1a4b43242969286a186a8b542a58163b372b832a6328632b532b132a2b8a3b6a8b5b8738673b563b263b372b362b83276327283b263b37261322130
private theorem box12112_6_gram321_checked : box12112_6_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram320_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram321_run (by decide +kernel)

private def box12112_6_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram320_right.bind (run row12112Orientation.signs 29 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130))).map Grid.toRows)
private def box12112_6_gram322_run0 : Option (Grid 12) := box12112_6_gram322_run0Rows.map Grid.ofRows
private theorem box12112_6_gram322_run0_eq : (box12112_6_gram320_right.bind (run row12112Orientation.signs 29 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130)) = box12112_6_gram322_run0 := by decide +kernel

private theorem box12112_6_gram322_run : box12112_6_gram320_right.bind (run row12112Orientation.signs 29 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130) = box12112_6_gram322_run0 :=
  box12112_6_gram322_run0_eq

private def box12112_6_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram322_run0 0 0 3 6 (48086524654056) false).map Grid.toRows)
private def box12112_6_gram322_left : Option (Grid 12) := box12112_6_gram322_leftRows.map Grid.ofRows
private theorem box12112_6_gram322_left_eq : splitChild? row12112Orientation.signs box12112_6_gram322_run0 0 0 3 6 (48086524654056) false = box12112_6_gram322_left := by decide +kernel

private def box12112_6_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram322_run0 0 0 3 6 (48086524654056) true).map Grid.toRows)
private def box12112_6_gram322_right : Option (Grid 12) := box12112_6_gram322_rightRows.map Grid.ofRows
private theorem box12112_6_gram322_right_eq : splitChild? row12112Orientation.signs box12112_6_gram322_run0 0 0 3 6 (48086524654056) true = box12112_6_gram322_right := by decide +kernel

private def box12112_6_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram322_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_6_gram323_run0 : Option (Grid 12) := box12112_6_gram323_run0Rows.map Grid.ofRows
private theorem box12112_6_gram323_run0_eq : (box12112_6_gram322_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132)) = box12112_6_gram323_run0 := by decide +kernel

private theorem box12112_6_gram323_run : box12112_6_gram322_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132) = box12112_6_gram323_run0 :=
  box12112_6_gram323_run0_eq

def box12112_6_gram323 : Tree 12 := .close 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132
private theorem box12112_6_gram323_checked : box12112_6_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram322_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram323_run (by decide +kernel)

private def box12112_6_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram322_right.bind (run row12112Orientation.signs 13 0xb1a4b4a2a152a2b142b1425154bab1a5a194b5639162b1326132))).map Grid.toRows)
private def box12112_6_gram324_run0 : Option (Grid 12) := box12112_6_gram324_run0Rows.map Grid.ofRows
private theorem box12112_6_gram324_run0_eq : (box12112_6_gram322_right.bind (run row12112Orientation.signs 13 0xb1a4b4a2a152a2b142b1425154bab1a5a194b5639162b1326132)) = box12112_6_gram324_run0 := by decide +kernel

private theorem box12112_6_gram324_run : box12112_6_gram322_right.bind (run row12112Orientation.signs 13 0xb1a4b4a2a152a2b142b1425154bab1a5a194b5639162b1326132) = box12112_6_gram324_run0 :=
  box12112_6_gram324_run0_eq

def box12112_6_gram324 : Tree 12 := .close 13 0xb1a4b4a2a152a2b142b1425154bab1a5a194b5639162b1326132
private theorem box12112_6_gram324_checked : box12112_6_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram324_run (by decide +kernel)

def box12112_6_gram322 : Tree 12 := .split 29 0xb263b37292717285b263b372917275327285b263b37275327285b263b37275327285b263b37275327285b263b372753272857532728351322130 3 6 (48086524654056) box12112_6_gram323 box12112_6_gram324
private theorem box12112_6_gram322_checked : box12112_6_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram322_run box12112_6_gram322_left_eq box12112_6_gram322_right_eq box12112_6_gram323_checked box12112_6_gram324_checked

def box12112_6_gram320 : Tree 12 := .split 5 0xb263b372a28572857283 2 3 (31993138287455) box12112_6_gram321 box12112_6_gram322
private theorem box12112_6_gram320_checked : box12112_6_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram319_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram320_run box12112_6_gram320_left_eq box12112_6_gram320_right_eq box12112_6_gram321_checked box12112_6_gram322_checked

private def box12112_6_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram319_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a6b2a152b1328132613251322130a2b8b38753863286a8b5b873b863b563b263816351636382b37286327283b263b3728652))).map Grid.toRows)
private def box12112_6_gram325_run0 : Option (Grid 12) := box12112_6_gram325_run0Rows.map Grid.ofRows
private theorem box12112_6_gram325_run0_eq : (box12112_6_gram319_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a6b2a152b1328132613251322130a2b8b38753863286a8b5b873b863b563b263816351636382b37286327283b263b3728652)) = box12112_6_gram325_run0 := by decide +kernel

private theorem box12112_6_gram325_run : box12112_6_gram319_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b563a6b2a152b1328132613251322130a2b8b38753863286a8b5b873b863b563b263816351636382b37286327283b263b3728652) = box12112_6_gram325_run0 :=
  box12112_6_gram325_run0_eq

def box12112_6_gram325 : Tree 12 := .close 32 0x51baa1b8a186a8b5b1a5b873b563a6b2a152b1328132613251322130a2b8b38753863286a8b5b873b863b563b263816351636382b37286327283b263b3728652
private theorem box12112_6_gram325_checked : box12112_6_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram325_run (by decide +kernel)

def box12112_6_gram319 : Tree 12 := .split 13 0xb173b263b372b263b3727285756372637683b263516265326132 2 8 (-134486167441727) box12112_6_gram320 box12112_6_gram325
private theorem box12112_6_gram319_checked : box12112_6_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram319_run box12112_6_gram319_left_eq box12112_6_gram319_right_eq box12112_6_gram320_checked box12112_6_gram325_checked

def box12112_6_gram311 : Tree 12 := .split 1 0x2130 3 6 (36010033564924) box12112_6_gram312 box12112_6_gram319
private theorem box12112_6_gram311_checked : box12112_6_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram311_run box12112_6_gram311_left_eq box12112_6_gram311_right_eq box12112_6_gram312_checked box12112_6_gram319_checked

private def box12112_6_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram310_right.bind (run row12112Orientation.signs 8 0x51327283506351626532613260322130))).map Grid.toRows)
private def box12112_6_gram326_run0 : Option (Grid 12) := box12112_6_gram326_run0Rows.map Grid.ofRows
private theorem box12112_6_gram326_run0_eq : (box12112_6_gram310_right.bind (run row12112Orientation.signs 8 0x51327283506351626532613260322130)) = box12112_6_gram326_run0 := by decide +kernel

private theorem box12112_6_gram326_run : box12112_6_gram310_right.bind (run row12112Orientation.signs 8 0x51327283506351626532613260322130) = box12112_6_gram326_run0 :=
  box12112_6_gram326_run0_eq

private def box12112_6_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram326_run0 0 0 3 6 (36010033564924) false).map Grid.toRows)
private def box12112_6_gram326_left : Option (Grid 12) := box12112_6_gram326_leftRows.map Grid.ofRows
private theorem box12112_6_gram326_left_eq : splitChild? row12112Orientation.signs box12112_6_gram326_run0 0 0 3 6 (36010033564924) false = box12112_6_gram326_left := by decide +kernel

private def box12112_6_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram326_run0 0 0 3 6 (36010033564924) true).map Grid.toRows)
private def box12112_6_gram326_right : Option (Grid 12) := box12112_6_gram326_rightRows.map Grid.ofRows
private theorem box12112_6_gram326_right_eq : splitChild? row12112Orientation.signs box12112_6_gram326_run0 0 0 3 6 (36010033564924) true = box12112_6_gram326_right := by decide +kernel

private def box12112_6_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram326_left.bind (run row12112Orientation.signs 2 0xb162b263))).map Grid.toRows)
private def box12112_6_gram327_run0 : Option (Grid 12) := box12112_6_gram327_run0Rows.map Grid.ofRows
private theorem box12112_6_gram327_run0_eq : (box12112_6_gram326_left.bind (run row12112Orientation.signs 2 0xb162b263)) = box12112_6_gram327_run0 := by decide +kernel

private theorem box12112_6_gram327_run : box12112_6_gram326_left.bind (run row12112Orientation.signs 2 0xb162b263) = box12112_6_gram327_run0 :=
  box12112_6_gram327_run0_eq

private def box12112_6_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram327_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram327_left : Option (Grid 12) := box12112_6_gram327_leftRows.map Grid.ofRows
private theorem box12112_6_gram327_left_eq : splitChild? row12112Orientation.signs box12112_6_gram327_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram327_left := by decide +kernel

private def box12112_6_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram327_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram327_right : Option (Grid 12) := box12112_6_gram327_rightRows.map Grid.ofRows
private theorem box12112_6_gram327_right_eq : splitChild? row12112Orientation.signs box12112_6_gram327_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram327_right := by decide +kernel

private def box12112_6_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram327_left.bind (run row12112Orientation.signs 9 0x728591839362752172859271752172838132))).map Grid.toRows)
private def box12112_6_gram328_run0 : Option (Grid 12) := box12112_6_gram328_run0Rows.map Grid.ofRows
private theorem box12112_6_gram328_run0_eq : (box12112_6_gram327_left.bind (run row12112Orientation.signs 9 0x728591839362752172859271752172838132)) = box12112_6_gram328_run0 := by decide +kernel

private theorem box12112_6_gram328_run : box12112_6_gram327_left.bind (run row12112Orientation.signs 9 0x728591839362752172859271752172838132) = box12112_6_gram328_run0 :=
  box12112_6_gram328_run0_eq

private def box12112_6_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram328_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram328_left : Option (Grid 12) := box12112_6_gram328_leftRows.map Grid.ofRows
private theorem box12112_6_gram328_left_eq : splitChild? row12112Orientation.signs box12112_6_gram328_run0 0 0 2 3 (62322884549082) false = box12112_6_gram328_left := by decide +kernel

private def box12112_6_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram328_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram328_right : Option (Grid 12) := box12112_6_gram328_rightRows.map Grid.ofRows
private theorem box12112_6_gram328_right_eq : splitChild? row12112Orientation.signs box12112_6_gram328_run0 0 0 2 3 (62322884549082) true = box12112_6_gram328_right := by decide +kernel

private def box12112_6_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram328_left.bind (run row12112Orientation.signs 32 0xb1a5b583b873b563b372b172a1527132a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b263936275326532813251322130))).map Grid.toRows)
private def box12112_6_gram329_run0 : Option (Grid 12) := box12112_6_gram329_run0Rows.map Grid.ofRows
private theorem box12112_6_gram329_run0_eq : (box12112_6_gram328_left.bind (run row12112Orientation.signs 32 0xb1a5b583b873b563b372b172a1527132a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b263936275326532813251322130)) = box12112_6_gram329_run0 := by decide +kernel

private def box12112_6_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram329_run0.bind (run row12112Orientation.signs 2 0xb1a5b583))).map Grid.toRows)
private def box12112_6_gram329_run32 : Option (Grid 12) := box12112_6_gram329_run32Rows.map Grid.ofRows
private theorem box12112_6_gram329_run32_eq : (box12112_6_gram329_run0.bind (run row12112Orientation.signs 2 0xb1a5b583)) = box12112_6_gram329_run32 := by decide +kernel

private theorem box12112_6_gram329_run : box12112_6_gram328_left.bind (run row12112Orientation.signs 34 0xb1a5b583b873b563b372b172a1527132a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b263936275326532813251322130) = box12112_6_gram329_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5b583b873b563b372b172a1527132a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b263936275326532813251322130 box12112_6_gram329_run0_eq (box12112_6_gram329_run32_eq)

def box12112_6_gram329 : Tree 12 := .close 34 0xb1a5b583b873b563b372b172a1527132a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275327285a19472839183b263936275326532813251322130
private theorem box12112_6_gram329_checked : box12112_6_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram329_run (by decide +kernel)

private def box12112_6_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram328_right.bind (run row12112Orientation.signs 25 0x8632869082968096928686929271907190317021728572839183718393628152805286328132513260325032927175212130))).map Grid.toRows)
private def box12112_6_gram330_run0 : Option (Grid 12) := box12112_6_gram330_run0Rows.map Grid.ofRows
private theorem box12112_6_gram330_run0_eq : (box12112_6_gram328_right.bind (run row12112Orientation.signs 25 0x8632869082968096928686929271907190317021728572839183718393628152805286328132513260325032927175212130)) = box12112_6_gram330_run0 := by decide +kernel

private theorem box12112_6_gram330_run : box12112_6_gram328_right.bind (run row12112Orientation.signs 25 0x8632869082968096928686929271907190317021728572839183718393628152805286328132513260325032927175212130) = box12112_6_gram330_run0 :=
  box12112_6_gram330_run0_eq

def box12112_6_gram330 : Tree 12 := .close 25 0x8632869082968096928686929271907190317021728572839183718393628152805286328132513260325032927175212130
private theorem box12112_6_gram330_checked : box12112_6_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram330_run (by decide +kernel)

def box12112_6_gram328 : Tree 12 := .split 9 0x728591839362752172859271752172838132 2 3 (62322884549082) box12112_6_gram329 box12112_6_gram330
private theorem box12112_6_gram328_checked : box12112_6_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram328_run box12112_6_gram328_left_eq box12112_6_gram328_right_eq box12112_6_gram329_checked box12112_6_gram330_checked

private theorem box12112_6_gram331_run : box12112_6_gram327_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram327_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram327_right

private def box12112_6_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram327_right 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram331_left : Option (Grid 12) := box12112_6_gram331_leftRows.map Grid.ofRows
private theorem box12112_6_gram331_left_eq : splitChild? row12112Orientation.signs box12112_6_gram327_right 0 0 2 3 (62322884549082) false = box12112_6_gram331_left := by decide +kernel

private def box12112_6_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram327_right 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram331_right : Option (Grid 12) := box12112_6_gram331_rightRows.map Grid.ofRows
private theorem box12112_6_gram331_right_eq : splitChild? row12112Orientation.signs box12112_6_gram327_right 0 0 2 3 (62322884549082) true = box12112_6_gram331_right := by decide +kernel

private def box12112_6_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram331_left.bind (run row12112Orientation.signs 32 0xa1949183a1b29362a15281529271a251a94151bab1a591a4a152b132a2b1b563b263b372a152b132a2b1b1a5b563b263b372b17271327283b263b3727281a194918281327283b26381526532513292712130))).map Grid.toRows)
private def box12112_6_gram332_run0 : Option (Grid 12) := box12112_6_gram332_run0Rows.map Grid.ofRows
private theorem box12112_6_gram332_run0_eq : (box12112_6_gram331_left.bind (run row12112Orientation.signs 32 0xa1949183a1b29362a15281529271a251a94151bab1a591a4a152b132a2b1b563b263b372a152b132a2b1b1a5b563b263b372b17271327283b263b3727281a194918281327283b26381526532513292712130)) = box12112_6_gram332_run0 := by decide +kernel

private def box12112_6_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram332_run0.bind (run row12112Orientation.signs 9 0xa1949183a1b29362a15281529271a251a941))).map Grid.toRows)
private def box12112_6_gram332_run32 : Option (Grid 12) := box12112_6_gram332_run32Rows.map Grid.ofRows
private theorem box12112_6_gram332_run32_eq : (box12112_6_gram332_run0.bind (run row12112Orientation.signs 9 0xa1949183a1b29362a15281529271a251a941)) = box12112_6_gram332_run32 := by decide +kernel

private theorem box12112_6_gram332_run : box12112_6_gram331_left.bind (run row12112Orientation.signs 41 0xa1949183a1b29362a15281529271a251a94151bab1a591a4a152b132a2b1b563b263b372a152b132a2b1b1a5b563b263b372b17271327283b263b3727281a194918281327283b26381526532513292712130) = box12112_6_gram332_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa1949183a1b29362a15281529271a251a94151bab1a591a4a152b132a2b1b563b263b372a152b132a2b1b1a5b563b263b372b17271327283b263b3727281a194918281327283b26381526532513292712130 box12112_6_gram332_run0_eq (box12112_6_gram332_run32_eq)

def box12112_6_gram332 : Tree 12 := .close 41 0xa1949183a1b29362a15281529271a251a94151bab1a591a4a152b132a2b1b563b263b372a152b132a2b1b1a5b563b263b372b17271327283b263b3727281a194918281327283b26381526532513292712130
private theorem box12112_6_gram332_checked : box12112_6_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram331_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram332_run (by decide +kernel)

private def box12112_6_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram331_right.bind (run row12112Orientation.signs 13 0x7285927175217285918393629271752172838652813251322130))).map Grid.toRows)
private def box12112_6_gram333_run0 : Option (Grid 12) := box12112_6_gram333_run0Rows.map Grid.ofRows
private theorem box12112_6_gram333_run0_eq : (box12112_6_gram331_right.bind (run row12112Orientation.signs 13 0x7285927175217285918393629271752172838652813251322130)) = box12112_6_gram333_run0 := by decide +kernel

private theorem box12112_6_gram333_run : box12112_6_gram331_right.bind (run row12112Orientation.signs 13 0x7285927175217285918393629271752172838652813251322130) = box12112_6_gram333_run0 :=
  box12112_6_gram333_run0_eq

private def box12112_6_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram333_run0 0 0 3 6 (23933542475792) false).map Grid.toRows)
private def box12112_6_gram333_left : Option (Grid 12) := box12112_6_gram333_leftRows.map Grid.ofRows
private theorem box12112_6_gram333_left_eq : splitChild? row12112Orientation.signs box12112_6_gram333_run0 0 0 3 6 (23933542475792) false = box12112_6_gram333_left := by decide +kernel

private def box12112_6_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram333_run0 0 0 3 6 (23933542475792) true).map Grid.toRows)
private def box12112_6_gram333_right : Option (Grid 12) := box12112_6_gram333_rightRows.map Grid.ofRows
private theorem box12112_6_gram333_right_eq : splitChild? row12112Orientation.signs box12112_6_gram333_run0 0 0 3 6 (23933542475792) true = box12112_6_gram333_right := by decide +kernel

private def box12112_6_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram333_left.bind (run row12112Orientation.signs 32 0x719676b391838173816371b2b372b321b1a5b563b263b372b172b2637263b3727683b26372638690b37676838063869080639071869070639071a1947683918370639362906286327632653261326032))).map Grid.toRows)
private def box12112_6_gram334_run0 : Option (Grid 12) := box12112_6_gram334_run0Rows.map Grid.ofRows
private theorem box12112_6_gram334_run0_eq : (box12112_6_gram333_left.bind (run row12112Orientation.signs 32 0x719676b391838173816371b2b372b321b1a5b563b263b372b172b2637263b3727683b26372638690b37676838063869080639071869070639071a1947683918370639362906286327632653261326032)) = box12112_6_gram334_run0 := by decide +kernel

private def box12112_6_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram334_run0.bind (run row12112Orientation.signs 8 0x719676b391838173816371b2b372b321))).map Grid.toRows)
private def box12112_6_gram334_run32 : Option (Grid 12) := box12112_6_gram334_run32Rows.map Grid.ofRows
private theorem box12112_6_gram334_run32_eq : (box12112_6_gram334_run0.bind (run row12112Orientation.signs 8 0x719676b391838173816371b2b372b321)) = box12112_6_gram334_run32 := by decide +kernel

private theorem box12112_6_gram334_run : box12112_6_gram333_left.bind (run row12112Orientation.signs 40 0x719676b391838173816371b2b372b321b1a5b563b263b372b172b2637263b3727683b26372638690b37676838063869080639071869070639071a1947683918370639362906286327632653261326032) = box12112_6_gram334_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x719676b391838173816371b2b372b321b1a5b563b263b372b172b2637263b3727683b26372638690b37676838063869080639071869070639071a1947683918370639362906286327632653261326032 box12112_6_gram334_run0_eq (box12112_6_gram334_run32_eq)

def box12112_6_gram334 : Tree 12 := .close 40 0x719676b391838173816371b2b372b321b1a5b563b263b372b172b2637263b3727683b26372638690b37676838063869080639071869070639071a1947683918370639362906286327632653261326032
private theorem box12112_6_gram334_checked : box12112_6_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram334_run (by decide +kernel)

private def box12112_6_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram333_right.bind (run row12112Orientation.signs 32 0x91a49183817371b2a152a2b1b1a57285b563b263b372b1727132b32175bab1a57285b563b263b37275bab563b263b372b263b372a721b263b372a251a1949183b26393626532))).map Grid.toRows)
private def box12112_6_gram335_run0 : Option (Grid 12) := box12112_6_gram335_run0Rows.map Grid.ofRows
private theorem box12112_6_gram335_run0_eq : (box12112_6_gram333_right.bind (run row12112Orientation.signs 32 0x91a49183817371b2a152a2b1b1a57285b563b263b372b1727132b32175bab1a57285b563b263b37275bab563b263b372b263b372a721b263b372a251a1949183b26393626532)) = box12112_6_gram335_run0 := by decide +kernel

private def box12112_6_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram335_run0.bind (run row12112Orientation.signs 3 0x91a491838173))).map Grid.toRows)
private def box12112_6_gram335_run32 : Option (Grid 12) := box12112_6_gram335_run32Rows.map Grid.ofRows
private theorem box12112_6_gram335_run32_eq : (box12112_6_gram335_run0.bind (run row12112Orientation.signs 3 0x91a491838173)) = box12112_6_gram335_run32 := by decide +kernel

private theorem box12112_6_gram335_run : box12112_6_gram333_right.bind (run row12112Orientation.signs 35 0x91a49183817371b2a152a2b1b1a57285b563b263b372b1727132b32175bab1a57285b563b263b37275bab563b263b372b263b372a721b263b372a251a1949183b26393626532) = box12112_6_gram335_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x91a49183817371b2a152a2b1b1a57285b563b263b372b1727132b32175bab1a57285b563b263b37275bab563b263b372b263b372a721b263b372a251a1949183b26393626532 box12112_6_gram335_run0_eq (box12112_6_gram335_run32_eq)

def box12112_6_gram335 : Tree 12 := .close 35 0x91a49183817371b2a152a2b1b1a57285b563b263b372b1727132b32175bab1a57285b563b263b37275bab563b263b372b263b372a721b263b372a251a1949183b26393626532
private theorem box12112_6_gram335_checked : box12112_6_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram335_run (by decide +kernel)

def box12112_6_gram333 : Tree 12 := .split 13 0x7285927175217285918393629271752172838652813251322130 3 6 (23933542475792) box12112_6_gram334 box12112_6_gram335
private theorem box12112_6_gram333_checked : box12112_6_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram333_run box12112_6_gram333_left_eq box12112_6_gram333_right_eq box12112_6_gram334_checked box12112_6_gram335_checked

def box12112_6_gram331 : Tree 12 := .split 0 0x0 2 3 (62322884549082) box12112_6_gram332 box12112_6_gram333
private theorem box12112_6_gram331_checked : box12112_6_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram331_run box12112_6_gram331_left_eq box12112_6_gram331_right_eq box12112_6_gram332_checked box12112_6_gram333_checked

def box12112_6_gram327 : Tree 12 := .split 2 0xb162b263 2 8 (-134486167441727) box12112_6_gram328 box12112_6_gram331
private theorem box12112_6_gram327_checked : box12112_6_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram327_run box12112_6_gram327_left_eq box12112_6_gram327_right_eq box12112_6_gram328_checked box12112_6_gram331_checked

private def box12112_6_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram326_right.bind (run row12112Orientation.signs 4 0x7563b1627683b263))).map Grid.toRows)
private def box12112_6_gram336_run0 : Option (Grid 12) := box12112_6_gram336_run0Rows.map Grid.ofRows
private theorem box12112_6_gram336_run0_eq : (box12112_6_gram326_right.bind (run row12112Orientation.signs 4 0x7563b1627683b263)) = box12112_6_gram336_run0 := by decide +kernel

private theorem box12112_6_gram336_run : box12112_6_gram326_right.bind (run row12112Orientation.signs 4 0x7563b1627683b263) = box12112_6_gram336_run0 :=
  box12112_6_gram336_run0_eq

private def box12112_6_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram336_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram336_left : Option (Grid 12) := box12112_6_gram336_leftRows.map Grid.ofRows
private theorem box12112_6_gram336_left_eq : splitChild? row12112Orientation.signs box12112_6_gram336_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram336_left := by decide +kernel

private def box12112_6_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram336_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram336_right : Option (Grid 12) := box12112_6_gram336_rightRows.map Grid.ofRows
private theorem box12112_6_gram336_right_eq : splitChild? row12112Orientation.signs box12112_6_gram336_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram336_right := by decide +kernel

private def box12112_6_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram336_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752172857521728575217285752172857283))).map Grid.toRows)
private def box12112_6_gram337_run0 : Option (Grid 12) := box12112_6_gram337_run0Rows.map Grid.ofRows
private theorem box12112_6_gram337_run0_eq : (box12112_6_gram336_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752172857521728575217285752172857283)) = box12112_6_gram337_run0 := by decide +kernel

private theorem box12112_6_gram337_run : box12112_6_gram336_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752172857521728575217285752172857283) = box12112_6_gram337_run0 :=
  box12112_6_gram337_run0_eq

private def box12112_6_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram337_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram337_left : Option (Grid 12) := box12112_6_gram337_leftRows.map Grid.ofRows
private theorem box12112_6_gram337_left_eq : splitChild? row12112Orientation.signs box12112_6_gram337_run0 0 0 2 3 (62322884549082) false = box12112_6_gram337_left := by decide +kernel

private def box12112_6_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram337_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram337_right : Option (Grid 12) := box12112_6_gram337_rightRows.map Grid.ofRows
private theorem box12112_6_gram337_right_eq : splitChild? row12112Orientation.signs box12112_6_gram337_run0 0 0 2 3 (62322884549082) true = box12112_6_gram337_right := by decide +kernel

private def box12112_6_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram337_left.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b1729172a1527132a2b172b1b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_6_gram338_run0 : Option (Grid 12) := box12112_6_gram338_run0Rows.map Grid.ofRows
private theorem box12112_6_gram338_run0_eq : (box12112_6_gram337_left.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b1729172a1527132a2b172b1b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130)) = box12112_6_gram338_run0 := by decide +kernel

private theorem box12112_6_gram338_run : box12112_6_gram337_left.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b1729172a1527132a2b172b1b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130) = box12112_6_gram338_run0 :=
  box12112_6_gram338_run0_eq

def box12112_6_gram338 : Tree 12 := .close 28 0xb1a5a194b563b372b1729172a1527132a2b172b1b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130
private theorem box12112_6_gram338_checked : box12112_6_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram338_run (by decide +kernel)

private def box12112_6_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram337_right.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b263b372936281527532653281325132927175212130))).map Grid.toRows)
private def box12112_6_gram339_run0 : Option (Grid 12) := box12112_6_gram339_run0Rows.map Grid.ofRows
private theorem box12112_6_gram339_run0_eq : (box12112_6_gram337_right.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b263b372936281527532653281325132927175212130)) = box12112_6_gram339_run0 := by decide +kernel

private theorem box12112_6_gram339_run : box12112_6_gram337_right.bind (run row12112Orientation.signs 28 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b263b372936281527532653281325132927175212130) = box12112_6_gram339_run0 :=
  box12112_6_gram339_run0_eq

def box12112_6_gram339 : Tree 12 := .close 28 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b263b372936281527532653281325132927175212130
private theorem box12112_6_gram339_checked : box12112_6_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram339_run (by decide +kernel)

def box12112_6_gram337 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752172857521728575217285752172857283 2 3 (62322884549082) box12112_6_gram338 box12112_6_gram339
private theorem box12112_6_gram337_checked : box12112_6_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram337_run box12112_6_gram337_left_eq box12112_6_gram337_right_eq box12112_6_gram338_checked box12112_6_gram339_checked

private def box12112_6_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram336_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_6_gram340_run0 : Option (Grid 12) := box12112_6_gram340_run0Rows.map Grid.ofRows
private theorem box12112_6_gram340_run0_eq : (box12112_6_gram336_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_6_gram340_run0 := by decide +kernel

private theorem box12112_6_gram340_run : box12112_6_gram336_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_6_gram340_run0 :=
  box12112_6_gram340_run0_eq

private def box12112_6_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram340_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram340_left : Option (Grid 12) := box12112_6_gram340_leftRows.map Grid.ofRows
private theorem box12112_6_gram340_left_eq : splitChild? row12112Orientation.signs box12112_6_gram340_run0 0 0 2 3 (62322884549082) false = box12112_6_gram340_left := by decide +kernel

private def box12112_6_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram340_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram340_right : Option (Grid 12) := box12112_6_gram340_rightRows.map Grid.ofRows
private theorem box12112_6_gram340_right_eq : splitChild? row12112Orientation.signs box12112_6_gram340_run0 0 0 2 3 (62322884549082) true = box12112_6_gram340_right := by decide +kernel

private def box12112_6_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram340_left.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b37271327283b263b3727285a19472837563b263916265326132513292712130))).map Grid.toRows)
private def box12112_6_gram341_run0 : Option (Grid 12) := box12112_6_gram341_run0Rows.map Grid.ofRows
private theorem box12112_6_gram341_run0_eq : (box12112_6_gram340_left.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b37271327283b263b3727285a19472837563b263916265326132513292712130)) = box12112_6_gram341_run0 := by decide +kernel

private theorem box12112_6_gram341_run : box12112_6_gram340_left.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b37271327283b263b3727285a19472837563b263916265326132513292712130) = box12112_6_gram341_run0 :=
  box12112_6_gram341_run0_eq

def box12112_6_gram341 : Tree 12 := .close 20 0x21b7b1a5b563b263b37271327283b263b3727285a19472837563b263916265326132513292712130
private theorem box12112_6_gram341_checked : box12112_6_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram341_run (by decide +kernel)

private def box12112_6_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram340_right.bind (run row12112Orientation.signs 32 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b263b372b172b263b372b263b372b263b372b263b372728575217285a19472837563916265326132513292712130))).map Grid.toRows)
private def box12112_6_gram342_run0 : Option (Grid 12) := box12112_6_gram342_run0Rows.map Grid.ofRows
private theorem box12112_6_gram342_run0_eq : (box12112_6_gram340_right.bind (run row12112Orientation.signs 32 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b263b372b172b263b372b263b372b263b372b263b372728575217285a19472837563916265326132513292712130)) = box12112_6_gram342_run0 := by decide +kernel

private def box12112_6_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram342_run0.bind (run row12112Orientation.signs 11 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5))).map Grid.toRows)
private def box12112_6_gram342_run32 : Option (Grid 12) := box12112_6_gram342_run32Rows.map Grid.ofRows
private theorem box12112_6_gram342_run32_eq : (box12112_6_gram342_run0.bind (run row12112Orientation.signs 11 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5)) = box12112_6_gram342_run32 := by decide +kernel

private theorem box12112_6_gram342_run : box12112_6_gram340_right.bind (run row12112Orientation.signs 43 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b263b372b172b263b372b263b372b263b372b263b372728575217285a19472837563916265326132513292712130) = box12112_6_gram342_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b263b372b172b263b372b263b372b263b372b263b372728575217285a19472837563916265326132513292712130 box12112_6_gram342_run0_eq (box12112_6_gram342_run32_eq)

private def box12112_6_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram342_run32 0 0 3 6 (48086524654056) false).map Grid.toRows)
private def box12112_6_gram342_left : Option (Grid 12) := box12112_6_gram342_leftRows.map Grid.ofRows
private theorem box12112_6_gram342_left_eq : splitChild? row12112Orientation.signs box12112_6_gram342_run32 0 0 3 6 (48086524654056) false = box12112_6_gram342_left := by decide +kernel

private def box12112_6_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram342_run32 0 0 3 6 (48086524654056) true).map Grid.toRows)
private def box12112_6_gram342_right : Option (Grid 12) := box12112_6_gram342_rightRows.map Grid.ofRows
private theorem box12112_6_gram342_right_eq : splitChild? row12112Orientation.signs box12112_6_gram342_run32 0 0 3 6 (48086524654056) true = box12112_6_gram342_right := by decide +kernel

private def box12112_6_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram342_left.bind (run row12112Orientation.signs 16 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b372b1729162a1526132a2b1))).map Grid.toRows)
private def box12112_6_gram343_run0 : Option (Grid 12) := box12112_6_gram343_run0Rows.map Grid.ofRows
private theorem box12112_6_gram343_run0_eq : (box12112_6_gram342_left.bind (run row12112Orientation.signs 16 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b372b1729162a1526132a2b1)) = box12112_6_gram343_run0 := by decide +kernel

private theorem box12112_6_gram343_run : box12112_6_gram342_left.bind (run row12112Orientation.signs 16 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b372b1729162a1526132a2b1) = box12112_6_gram343_run0 :=
  box12112_6_gram343_run0_eq

def box12112_6_gram343 : Tree 12 := .close 16 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b372b1729162a1526132a2b1
private theorem box12112_6_gram343_checked : box12112_6_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram343_run (by decide +kernel)

private def box12112_6_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram342_right.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a25151bab1a5a194b56391626132))).map Grid.toRows)
private def box12112_6_gram344_run0 : Option (Grid 12) := box12112_6_gram344_run0Rows.map Grid.ofRows
private theorem box12112_6_gram344_run0_eq : (box12112_6_gram342_right.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a25151bab1a5a194b56391626132)) = box12112_6_gram344_run0 := by decide +kernel

private theorem box12112_6_gram344_run : box12112_6_gram342_right.bind (run row12112Orientation.signs 10 0xb1a2a152a2b1a25151bab1a5a194b56391626132) = box12112_6_gram344_run0 :=
  box12112_6_gram344_run0_eq

def box12112_6_gram344 : Tree 12 := .close 10 0xb1a2a152a2b1a25151bab1a5a194b56391626132
private theorem box12112_6_gram344_checked : box12112_6_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram344_run (by decide +kernel)

def box12112_6_gram342 : Tree 12 := .split 43 0xb1a5b563b263b372a152a2b1b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b263b372b172b263b372b263b372b263b372b263b372728575217285a19472837563916265326132513292712130 3 6 (48086524654056) box12112_6_gram343 box12112_6_gram344
private theorem box12112_6_gram342_checked : box12112_6_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram342_run box12112_6_gram342_left_eq box12112_6_gram342_right_eq box12112_6_gram343_checked box12112_6_gram344_checked

def box12112_6_gram340 : Tree 12 := .split 2 0x91727285 2 3 (62322884549082) box12112_6_gram341 box12112_6_gram342
private theorem box12112_6_gram340_checked : box12112_6_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram340_run box12112_6_gram340_left_eq box12112_6_gram340_right_eq box12112_6_gram341_checked box12112_6_gram342_checked

def box12112_6_gram336 : Tree 12 := .split 4 0x7563b1627683b263 2 8 (-134486167441727) box12112_6_gram337 box12112_6_gram340
private theorem box12112_6_gram336_checked : box12112_6_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram336_run box12112_6_gram336_left_eq box12112_6_gram336_right_eq box12112_6_gram337_checked box12112_6_gram340_checked

def box12112_6_gram326 : Tree 12 := .split 8 0x51327283506351626532613260322130 3 6 (36010033564924) box12112_6_gram327 box12112_6_gram336
private theorem box12112_6_gram326_checked : box12112_6_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram326_run box12112_6_gram326_left_eq box12112_6_gram326_right_eq box12112_6_gram327_checked box12112_6_gram336_checked

def box12112_6_gram310 : Tree 12 := .split 0 0x0 2 3 (47158011418269) box12112_6_gram311 box12112_6_gram326
theorem box12112_6_gram310_checked : box12112_6_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram310_run box12112_6_gram310_left_eq box12112_6_gram310_right_eq box12112_6_gram311_checked box12112_6_gram326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
