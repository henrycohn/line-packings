module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_5_gram300_run : box12112_5_gram282_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram282_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram282_right

private def box12112_5_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram282_right 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram300_left : Option (Grid 12) := box12112_5_gram300_leftRows.map Grid.ofRows
private theorem box12112_5_gram300_left_eq : splitChild? row12112Orientation.signs box12112_5_gram282_right 0 0 2 3 (46871255693952) false = box12112_5_gram300_left := by decide +kernel

private def box12112_5_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram282_right 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram300_right : Option (Grid 12) := box12112_5_gram300_rightRows.map Grid.ofRows
private theorem box12112_5_gram300_right_eq : splitChild? row12112Orientation.signs box12112_5_gram282_right 0 0 2 3 (46871255693952) true = box12112_5_gram300_right := by decide +kernel

private def box12112_5_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram300_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_5_gram301_run0 : Option (Grid 12) := box12112_5_gram301_run0Rows.map Grid.ofRows
private theorem box12112_5_gram301_run0_eq : (box12112_5_gram300_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_5_gram301_run0 := by decide +kernel

private theorem box12112_5_gram301_run : box12112_5_gram300_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_5_gram301_run0 :=
  box12112_5_gram301_run0_eq

private def box12112_5_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram301_run0 0 0 3 6 (35635783033026) false).map Grid.toRows)
private def box12112_5_gram301_left : Option (Grid 12) := box12112_5_gram301_leftRows.map Grid.ofRows
private theorem box12112_5_gram301_left_eq : splitChild? row12112Orientation.signs box12112_5_gram301_run0 0 0 3 6 (35635783033026) false = box12112_5_gram301_left := by decide +kernel

private def box12112_5_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram301_run0 0 0 3 6 (35635783033026) true).map Grid.toRows)
private def box12112_5_gram301_right : Option (Grid 12) := box12112_5_gram301_rightRows.map Grid.ofRows
private theorem box12112_5_gram301_right_eq : splitChild? row12112Orientation.signs box12112_5_gram301_run0 0 0 3 6 (35635783033026) true = box12112_5_gram301_right := by decide +kernel

private def box12112_5_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram301_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132))).map Grid.toRows)
private def box12112_5_gram302_run0 : Option (Grid 12) := box12112_5_gram302_run0Rows.map Grid.ofRows
private theorem box12112_5_gram302_run0_eq : (box12112_5_gram301_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132)) = box12112_5_gram302_run0 := by decide +kernel

private theorem box12112_5_gram302_run : box12112_5_gram301_left.bind (run row12112Orientation.signs 6 0x7683b2635163516265326132) = box12112_5_gram302_run0 :=
  box12112_5_gram302_run0_eq

private def box12112_5_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram302_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram302_left : Option (Grid 12) := box12112_5_gram302_leftRows.map Grid.ofRows
private theorem box12112_5_gram302_left_eq : splitChild? row12112Orientation.signs box12112_5_gram302_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram302_left := by decide +kernel

private def box12112_5_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram302_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram302_right : Option (Grid 12) := box12112_5_gram302_rightRows.map Grid.ofRows
private theorem box12112_5_gram302_right_eq : splitChild? row12112Orientation.signs box12112_5_gram302_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram302_right := by decide +kernel

private theorem box12112_5_gram303_run : box12112_5_gram302_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram302_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram302_left

private def box12112_5_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram302_left 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram303_left : Option (Grid 12) := box12112_5_gram303_leftRows.map Grid.ofRows
private theorem box12112_5_gram303_left_eq : splitChild? row12112Orientation.signs box12112_5_gram302_left 0 0 2 3 (31580955395950) false = box12112_5_gram303_left := by decide +kernel

private def box12112_5_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram302_left 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram303_right : Option (Grid 12) := box12112_5_gram303_rightRows.map Grid.ofRows
private theorem box12112_5_gram303_right_eq : splitChild? row12112Orientation.signs box12112_5_gram302_left 0 0 2 3 (31580955395950) true = box12112_5_gram303_right := by decide +kernel

private def box12112_5_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram303_left.bind (run row12112Orientation.signs 32 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372a152425154baa2b8a3b7a8b5a7b5b873b863b563b263b163b3726532513253867283b2638163b372863275324210728572837563b26351638652653261322130))).map Grid.toRows)
private def box12112_5_gram304_run0 : Option (Grid 12) := box12112_5_gram304_run0Rows.map Grid.ofRows
private theorem box12112_5_gram304_run0_eq : (box12112_5_gram303_left.bind (run row12112Orientation.signs 32 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372a152425154baa2b8a3b7a8b5a7b5b873b863b563b263b163b3726532513253867283b2638163b372863275324210728572837563b26351638652653261322130)) = box12112_5_gram304_run0 := by decide +kernel

private def box12112_5_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram304_run0.bind (run row12112Orientation.signs 17 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372))).map Grid.toRows)
private def box12112_5_gram304_run32 : Option (Grid 12) := box12112_5_gram304_run32Rows.map Grid.ofRows
private theorem box12112_5_gram304_run32_eq : (box12112_5_gram304_run0.bind (run row12112Orientation.signs 17 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372)) = box12112_5_gram304_run32 := by decide +kernel

private theorem box12112_5_gram304_run : box12112_5_gram303_left.bind (run row12112Orientation.signs 49 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372a152425154baa2b8a3b7a8b5a7b5b873b863b563b263b163b3726532513253867283b2638163b372863275324210728572837563b26351638652653261322130) = box12112_5_gram304_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372a152425154baa2b8a3b7a8b5a7b5b873b863b563b263b163b3726532513253867283b2638163b372863275324210728572837563b26351638652653261322130 box12112_5_gram304_run0_eq (box12112_5_gram304_run32_eq)

def box12112_5_gram304 : Tree 12 := .close 49 0x51baa186b1a5a865a6b3a6b2b372a152b132a341a2b8a3b5b873b563b26343b2b372a152425154baa2b8a3b7a8b5a7b5b873b863b563b263b163b3726532513253867283b2638163b372863275324210728572837563b26351638652653261322130
private theorem box12112_5_gram304_checked : box12112_5_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram303_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram304_run (by decide +kernel)

private def box12112_5_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram303_right.bind (run row12112Orientation.signs 22 0x728576b3b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130))).map Grid.toRows)
private def box12112_5_gram305_run0 : Option (Grid 12) := box12112_5_gram305_run0Rows.map Grid.ofRows
private theorem box12112_5_gram305_run0_eq : (box12112_5_gram303_right.bind (run row12112Orientation.signs 22 0x728576b3b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130)) = box12112_5_gram305_run0 := by decide +kernel

private theorem box12112_5_gram305_run : box12112_5_gram303_right.bind (run row12112Orientation.signs 22 0x728576b3b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130) = box12112_5_gram305_run0 :=
  box12112_5_gram305_run0_eq

private def box12112_5_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram305_run0 0 0 3 6 (23545753902577) false).map Grid.toRows)
private def box12112_5_gram305_left : Option (Grid 12) := box12112_5_gram305_leftRows.map Grid.ofRows
private theorem box12112_5_gram305_left_eq : splitChild? row12112Orientation.signs box12112_5_gram305_run0 0 0 3 6 (23545753902577) false = box12112_5_gram305_left := by decide +kernel

private def box12112_5_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram305_run0 0 0 3 6 (23545753902577) true).map Grid.toRows)
private def box12112_5_gram305_right : Option (Grid 12) := box12112_5_gram305_rightRows.map Grid.ofRows
private theorem box12112_5_gram305_right_eq : splitChild? row12112Orientation.signs box12112_5_gram305_run0 0 0 3 6 (23545753902577) true = box12112_5_gram305_right := by decide +kernel

private def box12112_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram305_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13271329271))).map Grid.toRows)
private def box12112_5_gram306_run0 : Option (Grid 12) := box12112_5_gram306_run0Rows.map Grid.ofRows
private theorem box12112_5_gram306_run0_eq : (box12112_5_gram305_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13271329271)) = box12112_5_gram306_run0 := by decide +kernel

private theorem box12112_5_gram306_run : box12112_5_gram305_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13271329271) = box12112_5_gram306_run0 :=
  box12112_5_gram306_run0_eq

def box12112_5_gram306 : Tree 12 := .close 21 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b37293626532b13271329271
private theorem box12112_5_gram306_checked : box12112_5_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram305_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram306_run (by decide +kernel)

private def box12112_5_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram305_right.bind (run row12112Orientation.signs 16 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b132713272857563b2636532))).map Grid.toRows)
private def box12112_5_gram307_run0 : Option (Grid 12) := box12112_5_gram307_run0Rows.map Grid.ofRows
private theorem box12112_5_gram307_run0_eq : (box12112_5_gram305_right.bind (run row12112Orientation.signs 16 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b132713272857563b2636532)) = box12112_5_gram307_run0 := by decide +kernel

private theorem box12112_5_gram307_run : box12112_5_gram305_right.bind (run row12112Orientation.signs 16 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b132713272857563b2636532) = box12112_5_gram307_run0 :=
  box12112_5_gram307_run0_eq

def box12112_5_gram307 : Tree 12 := .close 16 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b132713272857563b2636532
private theorem box12112_5_gram307_checked : box12112_5_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram307_run (by decide +kernel)

def box12112_5_gram305 : Tree 12 := .split 22 0x728576b3b263b372b263b37275327285b263b37275327285753272857521728572837563b162813251322130 3 6 (23545753902577) box12112_5_gram306 box12112_5_gram307
private theorem box12112_5_gram305_checked : box12112_5_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram303_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram305_run box12112_5_gram305_left_eq box12112_5_gram305_right_eq box12112_5_gram306_checked box12112_5_gram307_checked

def box12112_5_gram303 : Tree 12 := .split 0 0x0 2 3 (31580955395950) box12112_5_gram304 box12112_5_gram305
private theorem box12112_5_gram303_checked : box12112_5_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram302_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram303_run box12112_5_gram303_left_eq box12112_5_gram303_right_eq box12112_5_gram304_checked box12112_5_gram305_checked

private def box12112_5_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram302_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563b1325132b387a1875386a8b5a7b5b873b5637563b83275326532b38776b3b873b263b832b387b873b173b863b263b37281325386728372638163863276838652))).map Grid.toRows)
private def box12112_5_gram308_run0 : Option (Grid 12) := box12112_5_gram308_run0Rows.map Grid.ofRows
private theorem box12112_5_gram308_run0_eq : (box12112_5_gram302_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b563b1325132b387a1875386a8b5a7b5b873b5637563b83275326532b38776b3b873b263b832b387b873b173b863b263b37281325386728372638163863276838652)) = box12112_5_gram308_run0 := by decide +kernel

private def box12112_5_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram308_run0.bind (run row12112Orientation.signs 5 0x51baa1b8b1a5b873b563))).map Grid.toRows)
private def box12112_5_gram308_run32 : Option (Grid 12) := box12112_5_gram308_run32Rows.map Grid.ofRows
private theorem box12112_5_gram308_run32_eq : (box12112_5_gram308_run0.bind (run row12112Orientation.signs 5 0x51baa1b8b1a5b873b563)) = box12112_5_gram308_run32 := by decide +kernel

private theorem box12112_5_gram308_run : box12112_5_gram302_right.bind (run row12112Orientation.signs 37 0x51baa1b8b1a5b873b563b1325132b387a1875386a8b5a7b5b873b5637563b83275326532b38776b3b873b263b832b387b873b173b863b263b37281325386728372638163863276838652) = box12112_5_gram308_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8b1a5b873b563b1325132b387a1875386a8b5a7b5b873b5637563b83275326532b38776b3b873b263b832b387b873b173b863b263b37281325386728372638163863276838652 box12112_5_gram308_run0_eq (box12112_5_gram308_run32_eq)

def box12112_5_gram308 : Tree 12 := .close 37 0x51baa1b8b1a5b873b563b1325132b387a1875386a8b5a7b5b873b5637563b83275326532b38776b3b873b263b832b387b873b173b863b263b37281325386728372638163863276838652
private theorem box12112_5_gram308_checked : box12112_5_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram302_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram308_run (by decide +kernel)

def box12112_5_gram302 : Tree 12 := .split 6 0x7683b2635163516265326132 2 8 (-134169114948801) box12112_5_gram303 box12112_5_gram308
private theorem box12112_5_gram302_checked : box12112_5_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram301_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram302_run box12112_5_gram302_left_eq box12112_5_gram302_right_eq box12112_5_gram303_checked box12112_5_gram308_checked

private def box12112_5_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram301_right.bind (run row12112Orientation.signs 15 0xb263b372b263b3727285b165756372637683b563b2635163516265326132))).map Grid.toRows)
private def box12112_5_gram309_run0 : Option (Grid 12) := box12112_5_gram309_run0Rows.map Grid.ofRows
private theorem box12112_5_gram309_run0_eq : (box12112_5_gram301_right.bind (run row12112Orientation.signs 15 0xb263b372b263b3727285b165756372637683b563b2635163516265326132)) = box12112_5_gram309_run0 := by decide +kernel

private theorem box12112_5_gram309_run : box12112_5_gram301_right.bind (run row12112Orientation.signs 15 0xb263b372b263b3727285b165756372637683b563b2635163516265326132) = box12112_5_gram309_run0 :=
  box12112_5_gram309_run0_eq

private def box12112_5_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram309_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram309_left : Option (Grid 12) := box12112_5_gram309_leftRows.map Grid.ofRows
private theorem box12112_5_gram309_left_eq : splitChild? row12112Orientation.signs box12112_5_gram309_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram309_left := by decide +kernel

private def box12112_5_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram309_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram309_right : Option (Grid 12) := box12112_5_gram309_rightRows.map Grid.ofRows
private theorem box12112_5_gram309_right_eq : splitChild? row12112Orientation.signs box12112_5_gram309_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram309_right := by decide +kernel

private def box12112_5_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram309_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37272857283b263b372))).map Grid.toRows)
private def box12112_5_gram310_run0 : Option (Grid 12) := box12112_5_gram310_run0Rows.map Grid.ofRows
private theorem box12112_5_gram310_run0_eq : (box12112_5_gram309_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37272857283b263b372)) = box12112_5_gram310_run0 := by decide +kernel

private theorem box12112_5_gram310_run : box12112_5_gram309_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37272857283b263b372) = box12112_5_gram310_run0 :=
  box12112_5_gram310_run0_eq

private def box12112_5_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram310_run0 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram310_left : Option (Grid 12) := box12112_5_gram310_leftRows.map Grid.ofRows
private theorem box12112_5_gram310_left_eq : splitChild? row12112Orientation.signs box12112_5_gram310_run0 0 0 2 3 (31580955395950) false = box12112_5_gram310_left := by decide +kernel

private def box12112_5_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram310_run0 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram310_right : Option (Grid 12) := box12112_5_gram310_rightRows.map Grid.ofRows
private theorem box12112_5_gram310_right_eq : splitChild? row12112Orientation.signs box12112_5_gram310_run0 0 0 2 3 (31580955395950) true = box12112_5_gram310_right := by decide +kernel

private def box12112_5_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram310_left.bind (run row12112Orientation.signs 32 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a6328632b532425154baa3b8a2b8a3b6a8b5a28586b382b3b873b563b263b372b362b8324210b3877283b873b2635163b372b362b062b83265326132513260322130))).map Grid.toRows)
private def box12112_5_gram311_run0 : Option (Grid 12) := box12112_5_gram311_run0Rows.map Grid.ofRows
private theorem box12112_5_gram311_run0_eq : (box12112_5_gram310_left.bind (run row12112Orientation.signs 32 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a6328632b532425154baa3b8a2b8a3b6a8b5a28586b382b3b873b563b263b372b362b8324210b3877283b873b2635163b372b362b062b83265326132513260322130)) = box12112_5_gram311_run0 := by decide +kernel

private def box12112_5_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram311_run0.bind (run row12112Orientation.signs 30 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a632))).map Grid.toRows)
private def box12112_5_gram311_run32 : Option (Grid 12) := box12112_5_gram311_run32Rows.map Grid.ofRows
private theorem box12112_5_gram311_run32_eq : (box12112_5_gram311_run0.bind (run row12112Orientation.signs 30 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a632)) = box12112_5_gram311_run32 := by decide +kernel

private theorem box12112_5_gram311_run : box12112_5_gram310_left.bind (run row12112Orientation.signs 62 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a6328632b532425154baa3b8a2b8a3b6a8b5a28586b382b3b873b563b263b372b362b8324210b3877283b873b2635163b372b362b062b83265326132513260322130) = box12112_5_gram311_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a6328632b532425154baa3b8a2b8a3b6a8b5a28586b382b3b873b563b263b372b362b8324210b3877283b873b2635163b372b362b062b83265326132513260322130 box12112_5_gram311_run0_eq (box12112_5_gram311_run32_eq)

def box12112_5_gram311 : Tree 12 := .close 62 0x21a3a1b2a352b132a132a341a231a130a310a3b8a0b8b3875386a186b1a5a285a86586b382b380b3b8738163b06343b2b372b362a152a052b832a6328632b532425154baa3b8a2b8a3b6a8b5a28586b382b3b873b563b263b372b362b8324210b3877283b873b2635163b372b362b062b83265326132513260322130
private theorem box12112_5_gram311_checked : box12112_5_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram310_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram311_run (by decide +kernel)

private def box12112_5_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram310_right.bind (run row12112Orientation.signs 13 0xb263b37291727285b263b3727532728572837532513292712130))).map Grid.toRows)
private def box12112_5_gram312_run0 : Option (Grid 12) := box12112_5_gram312_run0Rows.map Grid.ofRows
private theorem box12112_5_gram312_run0_eq : (box12112_5_gram310_right.bind (run row12112Orientation.signs 13 0xb263b37291727285b263b3727532728572837532513292712130)) = box12112_5_gram312_run0 := by decide +kernel

private theorem box12112_5_gram312_run : box12112_5_gram310_right.bind (run row12112Orientation.signs 13 0xb263b37291727285b263b3727532728572837532513292712130) = box12112_5_gram312_run0 :=
  box12112_5_gram312_run0_eq

private def box12112_5_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram312_run0 0 0 3 6 (47725812163475) false).map Grid.toRows)
private def box12112_5_gram312_left : Option (Grid 12) := box12112_5_gram312_leftRows.map Grid.ofRows
private theorem box12112_5_gram312_left_eq : splitChild? row12112Orientation.signs box12112_5_gram312_run0 0 0 3 6 (47725812163475) false = box12112_5_gram312_left := by decide +kernel

private def box12112_5_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram312_run0 0 0 3 6 (47725812163475) true).map Grid.toRows)
private def box12112_5_gram312_right : Option (Grid 12) := box12112_5_gram312_rightRows.map Grid.ofRows
private theorem box12112_5_gram312_right_eq : splitChild? row12112Orientation.signs box12112_5_gram312_run0 0 0 3 6 (47725812163475) true = box12112_5_gram312_right := by decide +kernel

private def box12112_5_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram312_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_5_gram313_run0 : Option (Grid 12) := box12112_5_gram313_run0Rows.map Grid.ofRows
private theorem box12112_5_gram313_run0_eq : (box12112_5_gram312_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132)) = box12112_5_gram313_run0 := by decide +kernel

private theorem box12112_5_gram313_run : box12112_5_gram312_left.bind (run row12112Orientation.signs 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132) = box12112_5_gram313_run0 :=
  box12112_5_gram313_run0_eq

def box12112_5_gram313 : Tree 12 := .close 15 0xb1a5b563b372a152b132a2b1b1a5a194b563b263b37291626532b1326132
private theorem box12112_5_gram313_checked : box12112_5_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram313_run (by decide +kernel)

private def box12112_5_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram312_right.bind (run row12112Orientation.signs 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b3729162b1326132))).map Grid.toRows)
private def box12112_5_gram314_run0 : Option (Grid 12) := box12112_5_gram314_run0Rows.map Grid.ofRows
private theorem box12112_5_gram314_run0_eq : (box12112_5_gram312_right.bind (run row12112Orientation.signs 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b3729162b1326132)) = box12112_5_gram314_run0 := by decide +kernel

private theorem box12112_5_gram314_run : box12112_5_gram312_right.bind (run row12112Orientation.signs 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b3729162b1326132) = box12112_5_gram314_run0 :=
  box12112_5_gram314_run0_eq

def box12112_5_gram314 : Tree 12 := .close 15 0xb1a4b4a2a152a2b142b1425154bab1a5a194b563b263b3729162b1326132
private theorem box12112_5_gram314_checked : box12112_5_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram314_run (by decide +kernel)

def box12112_5_gram312 : Tree 12 := .split 13 0xb263b37291727285b263b3727532728572837532513292712130 3 6 (47725812163475) box12112_5_gram313 box12112_5_gram314
private theorem box12112_5_gram312_checked : box12112_5_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram312_run box12112_5_gram312_left_eq box12112_5_gram312_right_eq box12112_5_gram313_checked box12112_5_gram314_checked

def box12112_5_gram310 : Tree 12 := .split 10 0xb263b372b263b372b263b37272857283b263b372 2 3 (31580955395950) box12112_5_gram311 box12112_5_gram312
private theorem box12112_5_gram310_checked : box12112_5_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram309_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram310_run box12112_5_gram310_left_eq box12112_5_gram310_right_eq box12112_5_gram311_checked box12112_5_gram312_checked

private def box12112_5_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram309_right.bind (run row12112Orientation.signs 24 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5a285b873b863b563b2636382b37286327283b263b3728652))).map Grid.toRows)
private def box12112_5_gram315_run0 : Option (Grid 12) := box12112_5_gram315_run0Rows.map Grid.ofRows
private theorem box12112_5_gram315_run0_eq : (box12112_5_gram309_right.bind (run row12112Orientation.signs 24 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5a285b873b863b563b2636382b37286327283b263b3728652)) = box12112_5_gram315_run0 := by decide +kernel

private theorem box12112_5_gram315_run : box12112_5_gram309_right.bind (run row12112Orientation.signs 24 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5a285b873b863b563b2636382b37286327283b263b3728652) = box12112_5_gram315_run0 :=
  box12112_5_gram315_run0_eq

def box12112_5_gram315 : Tree 12 := .close 24 0xb1a5b563a1526532b13251322130a2b8b38753863286a8b5a285b873b863b563b2636382b37286327283b263b3728652
private theorem box12112_5_gram315_checked : box12112_5_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram315_run (by decide +kernel)

def box12112_5_gram309 : Tree 12 := .split 15 0xb263b372b263b3727285b165756372637683b563b2635163516265326132 2 8 (-134169114948801) box12112_5_gram310 box12112_5_gram315
private theorem box12112_5_gram309_checked : box12112_5_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram301_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram309_run box12112_5_gram309_left_eq box12112_5_gram309_right_eq box12112_5_gram310_checked box12112_5_gram315_checked

def box12112_5_gram301 : Tree 12 := .split 1 0x2130 3 6 (35635783033026) box12112_5_gram302 box12112_5_gram309
private theorem box12112_5_gram301_checked : box12112_5_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram300_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram301_run box12112_5_gram301_left_eq box12112_5_gram301_right_eq box12112_5_gram302_checked box12112_5_gram309_checked

private def box12112_5_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram300_right.bind (run row12112Orientation.signs 8 0x51327283506351626532613260322130))).map Grid.toRows)
private def box12112_5_gram316_run0 : Option (Grid 12) := box12112_5_gram316_run0Rows.map Grid.ofRows
private theorem box12112_5_gram316_run0_eq : (box12112_5_gram300_right.bind (run row12112Orientation.signs 8 0x51327283506351626532613260322130)) = box12112_5_gram316_run0 := by decide +kernel

private theorem box12112_5_gram316_run : box12112_5_gram300_right.bind (run row12112Orientation.signs 8 0x51327283506351626532613260322130) = box12112_5_gram316_run0 :=
  box12112_5_gram316_run0_eq

private def box12112_5_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram316_run0 0 0 3 6 (35635783033026) false).map Grid.toRows)
private def box12112_5_gram316_left : Option (Grid 12) := box12112_5_gram316_leftRows.map Grid.ofRows
private theorem box12112_5_gram316_left_eq : splitChild? row12112Orientation.signs box12112_5_gram316_run0 0 0 3 6 (35635783033026) false = box12112_5_gram316_left := by decide +kernel

private def box12112_5_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram316_run0 0 0 3 6 (35635783033026) true).map Grid.toRows)
private def box12112_5_gram316_right : Option (Grid 12) := box12112_5_gram316_rightRows.map Grid.ofRows
private theorem box12112_5_gram316_right_eq : splitChild? row12112Orientation.signs box12112_5_gram316_run0 0 0 3 6 (35635783033026) true = box12112_5_gram316_right := by decide +kernel

private def box12112_5_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram316_left.bind (run row12112Orientation.signs 2 0xb162b263))).map Grid.toRows)
private def box12112_5_gram317_run0 : Option (Grid 12) := box12112_5_gram317_run0Rows.map Grid.ofRows
private theorem box12112_5_gram317_run0_eq : (box12112_5_gram316_left.bind (run row12112Orientation.signs 2 0xb162b263)) = box12112_5_gram317_run0 := by decide +kernel

private theorem box12112_5_gram317_run : box12112_5_gram316_left.bind (run row12112Orientation.signs 2 0xb162b263) = box12112_5_gram317_run0 :=
  box12112_5_gram317_run0_eq

private def box12112_5_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram317_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram317_left : Option (Grid 12) := box12112_5_gram317_leftRows.map Grid.ofRows
private theorem box12112_5_gram317_left_eq : splitChild? row12112Orientation.signs box12112_5_gram317_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram317_left := by decide +kernel

private def box12112_5_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram317_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram317_right : Option (Grid 12) := box12112_5_gram317_rightRows.map Grid.ofRows
private theorem box12112_5_gram317_right_eq : splitChild? row12112Orientation.signs box12112_5_gram317_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram317_right := by decide +kernel

private def box12112_5_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram317_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_5_gram318_run0 : Option (Grid 12) := box12112_5_gram318_run0Rows.map Grid.ofRows
private theorem box12112_5_gram318_run0_eq : (box12112_5_gram317_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_5_gram318_run0 := by decide +kernel

private theorem box12112_5_gram318_run : box12112_5_gram317_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_5_gram318_run0 :=
  box12112_5_gram318_run0_eq

private def box12112_5_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram318_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram318_left : Option (Grid 12) := box12112_5_gram318_leftRows.map Grid.ofRows
private theorem box12112_5_gram318_left_eq : splitChild? row12112Orientation.signs box12112_5_gram318_run0 0 0 2 3 (62161555991954) false = box12112_5_gram318_left := by decide +kernel

private def box12112_5_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram318_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram318_right : Option (Grid 12) := box12112_5_gram318_rightRows.map Grid.ofRows
private theorem box12112_5_gram318_right_eq : splitChild? row12112Orientation.signs box12112_5_gram318_run0 0 0 2 3 (62161555991954) true = box12112_5_gram318_right := by decide +kernel

private def box12112_5_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram318_left.bind (run row12112Orientation.signs 32 0xb1a5b583b873b563b372b172a152a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275217285a19472839183b2639362753265328132513292712130))).map Grid.toRows)
private def box12112_5_gram319_run0 : Option (Grid 12) := box12112_5_gram319_run0Rows.map Grid.ofRows
private theorem box12112_5_gram319_run0_eq : (box12112_5_gram318_left.bind (run row12112Orientation.signs 32 0xb1a5b583b873b563b372b172a152a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275217285a19472839183b2639362753265328132513292712130)) = box12112_5_gram319_run0 := by decide +kernel

private def box12112_5_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram319_run0.bind (run row12112Orientation.signs 2 0xb1a5b583))).map Grid.toRows)
private def box12112_5_gram319_run32 : Option (Grid 12) := box12112_5_gram319_run32Rows.map Grid.ofRows
private theorem box12112_5_gram319_run32_eq : (box12112_5_gram319_run0.bind (run row12112Orientation.signs 2 0xb1a5b583)) = box12112_5_gram319_run32 := by decide +kernel

private theorem box12112_5_gram319_run : box12112_5_gram318_left.bind (run row12112Orientation.signs 34 0xb1a5b583b873b563b372b172a152a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275217285a19472839183b2639362753265328132513292712130) = box12112_5_gram319_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a5b583b873b563b372b172a152a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275217285a19472839183b2639362753265328132513292712130 box12112_5_gram319_run0_eq (box12112_5_gram319_run32_eq)

def box12112_5_gram319 : Tree 12 := .close 34 0xb1a5b583b873b563b372b172a152a2b172b1b321b1a57285b563b263b372b172753271327285b263b37275217285a19472839183b2639362753265328132513292712130
private theorem box12112_5_gram319_checked : box12112_5_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram319_run (by decide +kernel)

private def box12112_5_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram318_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130))).map Grid.toRows)
private def box12112_5_gram320_run0 : Option (Grid 12) := box12112_5_gram320_run0Rows.map Grid.ofRows
private theorem box12112_5_gram320_run0_eq : (box12112_5_gram318_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130)) = box12112_5_gram320_run0 := by decide +kernel

private theorem box12112_5_gram320_run : box12112_5_gram318_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130) = box12112_5_gram320_run0 :=
  box12112_5_gram320_run0_eq

def box12112_5_gram320 : Tree 12 := .close 27 0x916464916481869064806198918386929362849192719071903172839183718393628152805286328132613270326032503292712130
private theorem box12112_5_gram320_checked : box12112_5_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram320_run (by decide +kernel)

def box12112_5_gram318 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62161555991954) box12112_5_gram319 box12112_5_gram320
private theorem box12112_5_gram318_checked : box12112_5_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram318_run box12112_5_gram318_left_eq box12112_5_gram318_right_eq box12112_5_gram319_checked box12112_5_gram320_checked

private theorem box12112_5_gram321_run : box12112_5_gram317_right.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram317_right :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram317_right

private def box12112_5_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram317_right 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram321_left : Option (Grid 12) := box12112_5_gram321_leftRows.map Grid.ofRows
private theorem box12112_5_gram321_left_eq : splitChild? row12112Orientation.signs box12112_5_gram317_right 0 0 2 3 (62161555991954) false = box12112_5_gram321_left := by decide +kernel

private def box12112_5_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram317_right 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram321_right : Option (Grid 12) := box12112_5_gram321_rightRows.map Grid.ofRows
private theorem box12112_5_gram321_right_eq : splitChild? row12112Orientation.signs box12112_5_gram317_right 0 0 2 3 (62161555991954) true = box12112_5_gram321_right := by decide +kernel

private def box12112_5_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram321_left.bind (run row12112Orientation.signs 32 0xa154a1b25432b132a2b142b15461a2514251532154ba51bab387b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b1727283b263b37271327281a1949182813292717283b26381526532613251322130))).map Grid.toRows)
private def box12112_5_gram322_run0 : Option (Grid 12) := box12112_5_gram322_run0Rows.map Grid.ofRows
private theorem box12112_5_gram322_run0_eq : (box12112_5_gram321_left.bind (run row12112Orientation.signs 32 0xa154a1b25432b132a2b142b15461a2514251532154ba51bab387b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b1727283b263b37271327281a1949182813292717283b26381526532613251322130)) = box12112_5_gram322_run0 := by decide +kernel

private def box12112_5_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram322_run0.bind (run row12112Orientation.signs 12 0xa154a1b25432b132a2b142b15461a2514251532154ba51ba))).map Grid.toRows)
private def box12112_5_gram322_run32 : Option (Grid 12) := box12112_5_gram322_run32Rows.map Grid.ofRows
private theorem box12112_5_gram322_run32_eq : (box12112_5_gram322_run0.bind (run row12112Orientation.signs 12 0xa154a1b25432b132a2b142b15461a2514251532154ba51ba)) = box12112_5_gram322_run32 := by decide +kernel

private theorem box12112_5_gram322_run : box12112_5_gram321_left.bind (run row12112Orientation.signs 44 0xa154a1b25432b132a2b142b15461a2514251532154ba51bab387b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b1727283b263b37271327281a1949182813292717283b26381526532613251322130) = box12112_5_gram322_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa154a1b25432b132a2b142b15461a2514251532154ba51bab387b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b1727283b263b37271327281a1949182813292717283b26381526532613251322130 box12112_5_gram322_run0_eq (box12112_5_gram322_run32_eq)

def box12112_5_gram322 : Tree 12 := .close 44 0xa154a1b25432b132a2b142b15461a2514251532154ba51bab387b1a5b873b563b263b372a152b832b132a2b1b321b1a5b563b263b372b1727283b263b37271327281a1949182813292717283b26381526532613251322130
private theorem box12112_5_gram322_checked : box12112_5_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram322_run (by decide +kernel)

private def box12112_5_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram321_right.bind (run row12112Orientation.signs 18 0x927190717285918393627032752172857521902172838652815281325132927172302130))).map Grid.toRows)
private def box12112_5_gram323_run0 : Option (Grid 12) := box12112_5_gram323_run0Rows.map Grid.ofRows
private theorem box12112_5_gram323_run0_eq : (box12112_5_gram321_right.bind (run row12112Orientation.signs 18 0x927190717285918393627032752172857521902172838652815281325132927172302130)) = box12112_5_gram323_run0 := by decide +kernel

private theorem box12112_5_gram323_run : box12112_5_gram321_right.bind (run row12112Orientation.signs 18 0x927190717285918393627032752172857521902172838652815281325132927172302130) = box12112_5_gram323_run0 :=
  box12112_5_gram323_run0_eq

private def box12112_5_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram323_run0 0 0 3 6 (23545753902577) false).map Grid.toRows)
private def box12112_5_gram323_left : Option (Grid 12) := box12112_5_gram323_leftRows.map Grid.ofRows
private theorem box12112_5_gram323_left_eq : splitChild? row12112Orientation.signs box12112_5_gram323_run0 0 0 3 6 (23545753902577) false = box12112_5_gram323_left := by decide +kernel

private def box12112_5_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram323_run0 0 0 3 6 (23545753902577) true).map Grid.toRows)
private def box12112_5_gram323_right : Option (Grid 12) := box12112_5_gram323_rightRows.map Grid.ofRows
private theorem box12112_5_gram323_right_eq : splitChild? row12112Orientation.signs box12112_5_gram323_run0 0 0 3 6 (23545753902577) true = box12112_5_gram323_right := by decide +kernel

private def box12112_5_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram323_left.bind (run row12112Orientation.signs 32 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b2637263b372b17286907683b2637263806390718690b376768371838163806386908063907186908063706390718690a19476839183936290628632653261326032))).map Grid.toRows)
private def box12112_5_gram324_run0 : Option (Grid 12) := box12112_5_gram324_run0Rows.map Grid.ofRows
private theorem box12112_5_gram324_run0_eq : (box12112_5_gram323_left.bind (run row12112Orientation.signs 32 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b2637263b372b17286907683b2637263806390718690b376768371838163806386908063907186908063706390718690a19476839183936290628632653261326032)) = box12112_5_gram324_run0 := by decide +kernel

private def box12112_5_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram324_run0.bind (run row12112Orientation.signs 14 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b263))).map Grid.toRows)
private def box12112_5_gram324_run32 : Option (Grid 12) := box12112_5_gram324_run32Rows.map Grid.ofRows
private theorem box12112_5_gram324_run32_eq : (box12112_5_gram324_run0.bind (run row12112Orientation.signs 14 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b263)) = box12112_5_gram324_run32 := by decide +kernel

private theorem box12112_5_gram324_run : box12112_5_gram323_left.bind (run row12112Orientation.signs 46 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b2637263b372b17286907683b2637263806390718690b376768371838163806386908063907186908063706390718690a19476839183936290628632653261326032) = box12112_5_gram324_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b2637263b372b17286907683b2637263806390718690b376768371838163806386908063907186908063706390718690a19476839183936290628632653261326032 box12112_5_gram324_run0_eq (box12112_5_gram324_run32_eq)

def box12112_5_gram324 : Tree 12 := .close 46 0xb172713272b1b1a5b563b2637263b3727132b321b1a57683b563b2637263b372b17286907683b2637263806390718690b376768371838163806386908063907186908063706390718690a19476839183936290628632653261326032
private theorem box12112_5_gram324_checked : box12112_5_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram324_run (by decide +kernel)

private def box12112_5_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram323_right.bind (run row12112Orientation.signs 32 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b2638063b372869075bab563b263b3729071a721b2637063b372a251a19476839183b2639362906265326032))).map Grid.toRows)
private def box12112_5_gram325_run0 : Option (Grid 12) := box12112_5_gram325_run0Rows.map Grid.ofRows
private theorem box12112_5_gram325_run0_eq : (box12112_5_gram323_right.bind (run row12112Orientation.signs 32 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b2638063b372869075bab563b263b3729071a721b2637063b372a251a19476839183b2639362906265326032)) = box12112_5_gram325_run0 := by decide +kernel

private def box12112_5_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram325_run0.bind (run row12112Orientation.signs 26 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563))).map Grid.toRows)
private def box12112_5_gram325_run32 : Option (Grid 12) := box12112_5_gram325_run32Rows.map Grid.ofRows
private theorem box12112_5_gram325_run32_eq : (box12112_5_gram325_run0.bind (run row12112Orientation.signs 26 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563)) = box12112_5_gram325_run32 := by decide +kernel

private theorem box12112_5_gram325_run : box12112_5_gram323_right.bind (run row12112Orientation.signs 58 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b2638063b372869075bab563b263b3729071a721b2637063b372a251a19476839183b2639362906265326032) = box12112_5_gram325_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b2638063b372869075bab563b263b3729071a721b2637063b372a251a19476839183b2639362906265326032 box12112_5_gram325_run0_eq (box12112_5_gram325_run32_eq)

def box12112_5_gram325 : Tree 12 := .close 58 0xba32a2b1a351a251b321a321532151baa3b8a3b7b387b1a5b873b863b563b263b372b172a1527132a2b1b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b2638063b372869075bab563b263b3729071a721b2637063b372a251a19476839183b2639362906265326032
private theorem box12112_5_gram325_checked : box12112_5_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram325_run (by decide +kernel)

def box12112_5_gram323 : Tree 12 := .split 18 0x927190717285918393627032752172857521902172838652815281325132927172302130 3 6 (23545753902577) box12112_5_gram324 box12112_5_gram325
private theorem box12112_5_gram323_checked : box12112_5_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram323_run box12112_5_gram323_left_eq box12112_5_gram323_right_eq box12112_5_gram324_checked box12112_5_gram325_checked

def box12112_5_gram321 : Tree 12 := .split 0 0x0 2 3 (62161555991954) box12112_5_gram322 box12112_5_gram323
private theorem box12112_5_gram321_checked : box12112_5_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram317_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram321_run box12112_5_gram321_left_eq box12112_5_gram321_right_eq box12112_5_gram322_checked box12112_5_gram323_checked

def box12112_5_gram317 : Tree 12 := .split 2 0xb162b263 2 8 (-134169114948801) box12112_5_gram318 box12112_5_gram321
private theorem box12112_5_gram317_checked : box12112_5_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram317_run box12112_5_gram317_left_eq box12112_5_gram317_right_eq box12112_5_gram318_checked box12112_5_gram321_checked

private def box12112_5_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram316_right.bind (run row12112Orientation.signs 3 0x7563b1657683))).map Grid.toRows)
private def box12112_5_gram326_run0 : Option (Grid 12) := box12112_5_gram326_run0Rows.map Grid.ofRows
private theorem box12112_5_gram326_run0_eq : (box12112_5_gram316_right.bind (run row12112Orientation.signs 3 0x7563b1657683)) = box12112_5_gram326_run0 := by decide +kernel

private theorem box12112_5_gram326_run : box12112_5_gram316_right.bind (run row12112Orientation.signs 3 0x7563b1657683) = box12112_5_gram326_run0 :=
  box12112_5_gram326_run0_eq

private def box12112_5_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram326_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram326_left : Option (Grid 12) := box12112_5_gram326_leftRows.map Grid.ofRows
private theorem box12112_5_gram326_left_eq : splitChild? row12112Orientation.signs box12112_5_gram326_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram326_left := by decide +kernel

private def box12112_5_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram326_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram326_right : Option (Grid 12) := box12112_5_gram326_rightRows.map Grid.ofRows
private theorem box12112_5_gram326_right_eq : splitChild? row12112Orientation.signs box12112_5_gram326_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram326_right := by decide +kernel

private def box12112_5_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram326_left.bind (run row12112Orientation.signs 8 0xb162b263728575217285752172857283))).map Grid.toRows)
private def box12112_5_gram327_run0 : Option (Grid 12) := box12112_5_gram327_run0Rows.map Grid.ofRows
private theorem box12112_5_gram327_run0_eq : (box12112_5_gram326_left.bind (run row12112Orientation.signs 8 0xb162b263728575217285752172857283)) = box12112_5_gram327_run0 := by decide +kernel

private theorem box12112_5_gram327_run : box12112_5_gram326_left.bind (run row12112Orientation.signs 8 0xb162b263728575217285752172857283) = box12112_5_gram327_run0 :=
  box12112_5_gram327_run0_eq

private def box12112_5_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram327_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram327_left : Option (Grid 12) := box12112_5_gram327_leftRows.map Grid.ofRows
private theorem box12112_5_gram327_left_eq : splitChild? row12112Orientation.signs box12112_5_gram327_run0 0 0 2 3 (62161555991954) false = box12112_5_gram327_left := by decide +kernel

private def box12112_5_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram327_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram327_right : Option (Grid 12) := box12112_5_gram327_rightRows.map Grid.ofRows
private theorem box12112_5_gram327_right_eq : splitChild? row12112Orientation.signs box12112_5_gram327_run0 0 0 2 3 (62161555991954) true = box12112_5_gram327_right := by decide +kernel

private def box12112_5_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram327_left.bind (run row12112Orientation.signs 27 0x21b7b1a5b563b263b372a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_5_gram328_run0 : Option (Grid 12) := box12112_5_gram328_run0Rows.map Grid.ofRows
private theorem box12112_5_gram328_run0_eq : (box12112_5_gram327_left.bind (run row12112Orientation.signs 27 0x21b7b1a5b563b263b372a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130)) = box12112_5_gram328_run0 := by decide +kernel

private theorem box12112_5_gram328_run : box12112_5_gram327_left.bind (run row12112Orientation.signs 27 0x21b7b1a5b563b263b372a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130) = box12112_5_gram328_run0 :=
  box12112_5_gram328_run0_eq

def box12112_5_gram328 : Tree 12 := .close 27 0x21b7b1a5b563b263b372a1527132a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130
private theorem box12112_5_gram328_checked : box12112_5_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram328_run (by decide +kernel)

private def box12112_5_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram327_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263b372a9417285a172a25175217285a194728391837183b26393628152653281325132927175212130))).map Grid.toRows)
private def box12112_5_gram329_run0 : Option (Grid 12) := box12112_5_gram329_run0Rows.map Grid.ofRows
private theorem box12112_5_gram329_run0_eq : (box12112_5_gram327_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263b372a9417285a172a25175217285a194728391837183b26393628152653281325132927175212130)) = box12112_5_gram329_run0 := by decide +kernel

private theorem box12112_5_gram329_run : box12112_5_gram327_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263b372a9417285a172a25175217285a194728391837183b26393628152653281325132927175212130) = box12112_5_gram329_run0 :=
  box12112_5_gram329_run0_eq

def box12112_5_gram329 : Tree 12 := .close 25 0x21b7b1a5a194b563b263b372a9417285a172a25175217285a194728391837183b26393628152653281325132927175212130
private theorem box12112_5_gram329_checked : box12112_5_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram329_run (by decide +kernel)

def box12112_5_gram327 : Tree 12 := .split 8 0xb162b263728575217285752172857283 2 3 (62161555991954) box12112_5_gram328 box12112_5_gram329
private theorem box12112_5_gram327_checked : box12112_5_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram327_run box12112_5_gram327_left_eq box12112_5_gram327_right_eq box12112_5_gram328_checked box12112_5_gram329_checked

private def box12112_5_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram326_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_5_gram330_run0 : Option (Grid 12) := box12112_5_gram330_run0Rows.map Grid.ofRows
private theorem box12112_5_gram330_run0_eq : (box12112_5_gram326_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_5_gram330_run0 := by decide +kernel

private theorem box12112_5_gram330_run : box12112_5_gram326_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_5_gram330_run0 :=
  box12112_5_gram330_run0_eq

private def box12112_5_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram330_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram330_left : Option (Grid 12) := box12112_5_gram330_leftRows.map Grid.ofRows
private theorem box12112_5_gram330_left_eq : splitChild? row12112Orientation.signs box12112_5_gram330_run0 0 0 2 3 (62161555991954) false = box12112_5_gram330_left := by decide +kernel

private def box12112_5_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram330_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram330_right : Option (Grid 12) := box12112_5_gram330_rightRows.map Grid.ofRows
private theorem box12112_5_gram330_right_eq : splitChild? row12112Orientation.signs box12112_5_gram330_run0 0 0 2 3 (62161555991954) true = box12112_5_gram330_right := by decide +kernel

private def box12112_5_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram330_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372713272837285a1947563b263916265326132513292712130))).map Grid.toRows)
private def box12112_5_gram331_run0 : Option (Grid 12) := box12112_5_gram331_run0Rows.map Grid.ofRows
private theorem box12112_5_gram331_run0_eq : (box12112_5_gram330_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372713272837285a1947563b263916265326132513292712130)) = box12112_5_gram331_run0 := by decide +kernel

private theorem box12112_5_gram331_run : box12112_5_gram330_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372713272837285a1947563b263916265326132513292712130) = box12112_5_gram331_run0 :=
  box12112_5_gram331_run0_eq

def box12112_5_gram331 : Tree 12 := .close 17 0x21b7b1a5b563b263b372713272837285a1947563b263916265326132513292712130
private theorem box12112_5_gram331_checked : box12112_5_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram330_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram331_run (by decide +kernel)

private def box12112_5_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram330_right.bind (run row12112Orientation.signs 32 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b263b372b263b372728575217285a19472837563b263b162916265326132513292712130))).map Grid.toRows)
private def box12112_5_gram332_run0 : Option (Grid 12) := box12112_5_gram332_run0Rows.map Grid.ofRows
private theorem box12112_5_gram332_run0_eq : (box12112_5_gram330_right.bind (run row12112Orientation.signs 32 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b263b372b263b372728575217285a19472837563b263b162916265326132513292712130)) = box12112_5_gram332_run0 := by decide +kernel

private def box12112_5_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram332_run0.bind (run row12112Orientation.signs 22 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1))).map Grid.toRows)
private def box12112_5_gram332_run32 : Option (Grid 12) := box12112_5_gram332_run32Rows.map Grid.ofRows
private theorem box12112_5_gram332_run32_eq : (box12112_5_gram332_run0.bind (run row12112Orientation.signs 22 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1)) = box12112_5_gram332_run32 := by decide +kernel

private theorem box12112_5_gram332_run : box12112_5_gram330_right.bind (run row12112Orientation.signs 54 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b263b372b263b372728575217285a19472837563b263b162916265326132513292712130) = box12112_5_gram332_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b263b372b263b372728575217285a19472837563b263b162916265326132513292712130 box12112_5_gram332_run0_eq (box12112_5_gram332_run32_eq)

def box12112_5_gram332 : Tree 12 := .close 54 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b172b321b1a5b563b263b372b172b263b372b263b372b263b372728575217285a19472837563b263b162916265326132513292712130
private theorem box12112_5_gram332_checked : box12112_5_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram330_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram332_run (by decide +kernel)

def box12112_5_gram330 : Tree 12 := .split 2 0x91727285 2 3 (62161555991954) box12112_5_gram331 box12112_5_gram332
private theorem box12112_5_gram330_checked : box12112_5_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram330_run box12112_5_gram330_left_eq box12112_5_gram330_right_eq box12112_5_gram331_checked box12112_5_gram332_checked

def box12112_5_gram326 : Tree 12 := .split 3 0x7563b1657683 2 8 (-134169114948801) box12112_5_gram327 box12112_5_gram330
private theorem box12112_5_gram326_checked : box12112_5_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram326_run box12112_5_gram326_left_eq box12112_5_gram326_right_eq box12112_5_gram327_checked box12112_5_gram330_checked

def box12112_5_gram316 : Tree 12 := .split 8 0x51327283506351626532613260322130 3 6 (35635783033026) box12112_5_gram317 box12112_5_gram326
private theorem box12112_5_gram316_checked : box12112_5_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram300_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram316_run box12112_5_gram316_left_eq box12112_5_gram316_right_eq box12112_5_gram317_checked box12112_5_gram326_checked

def box12112_5_gram300 : Tree 12 := .split 0 0x0 2 3 (46871255693952) box12112_5_gram301 box12112_5_gram316
theorem box12112_5_gram300_checked : box12112_5_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram282_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram300_run box12112_5_gram300_left_eq box12112_5_gram300_right_eq box12112_5_gram301_checked box12112_5_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
