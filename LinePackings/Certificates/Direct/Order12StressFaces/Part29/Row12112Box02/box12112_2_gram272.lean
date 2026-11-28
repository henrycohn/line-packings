module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_2_gram272_run : box12112_2_gram254_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram254_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram254_right

private def box12112_2_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram254_right 0 0 2 3 (46007444856263) false).map Grid.toRows)
private def box12112_2_gram272_left : Option (Grid 12) := box12112_2_gram272_leftRows.map Grid.ofRows
private theorem box12112_2_gram272_left_eq : splitChild? row12112Orientation.signs box12112_2_gram254_right 0 0 2 3 (46007444856263) false = box12112_2_gram272_left := by decide +kernel

private def box12112_2_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram254_right 0 0 2 3 (46007444856263) true).map Grid.toRows)
private def box12112_2_gram272_right : Option (Grid 12) := box12112_2_gram272_rightRows.map Grid.ofRows
private theorem box12112_2_gram272_right_eq : splitChild? row12112Orientation.signs box12112_2_gram254_right 0 0 2 3 (46007444856263) true = box12112_2_gram272_right := by decide +kernel

private def box12112_2_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram272_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_2_gram273_run0 : Option (Grid 12) := box12112_2_gram273_run0Rows.map Grid.ofRows
private theorem box12112_2_gram273_run0_eq : (box12112_2_gram272_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_2_gram273_run0 := by decide +kernel

private theorem box12112_2_gram273_run : box12112_2_gram272_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_2_gram273_run0 :=
  box12112_2_gram273_run0_eq

private def box12112_2_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram273_run0 0 0 3 6 (34518578818362) false).map Grid.toRows)
private def box12112_2_gram273_left : Option (Grid 12) := box12112_2_gram273_leftRows.map Grid.ofRows
private theorem box12112_2_gram273_left_eq : splitChild? row12112Orientation.signs box12112_2_gram273_run0 0 0 3 6 (34518578818362) false = box12112_2_gram273_left := by decide +kernel

private def box12112_2_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram273_run0 0 0 3 6 (34518578818362) true).map Grid.toRows)
private def box12112_2_gram273_right : Option (Grid 12) := box12112_2_gram273_rightRows.map Grid.ofRows
private theorem box12112_2_gram273_right_eq : splitChild? row12112Orientation.signs box12112_2_gram273_run0 0 0 3 6 (34518578818362) true = box12112_2_gram273_right := by decide +kernel

private def box12112_2_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram273_left.bind (run row12112Orientation.signs 8 0x728575637683b2635163516265326132))).map Grid.toRows)
private def box12112_2_gram274_run0 : Option (Grid 12) := box12112_2_gram274_run0Rows.map Grid.ofRows
private theorem box12112_2_gram274_run0_eq : (box12112_2_gram273_left.bind (run row12112Orientation.signs 8 0x728575637683b2635163516265326132)) = box12112_2_gram274_run0 := by decide +kernel

private theorem box12112_2_gram274_run : box12112_2_gram273_left.bind (run row12112Orientation.signs 8 0x728575637683b2635163516265326132) = box12112_2_gram274_run0 :=
  box12112_2_gram274_run0_eq

private def box12112_2_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram274_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram274_left : Option (Grid 12) := box12112_2_gram274_leftRows.map Grid.ofRows
private theorem box12112_2_gram274_left_eq : splitChild? row12112Orientation.signs box12112_2_gram274_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram274_left := by decide +kernel

private def box12112_2_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram274_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram274_right : Option (Grid 12) := box12112_2_gram274_rightRows.map Grid.ofRows
private theorem box12112_2_gram274_right_eq : splitChild? row12112Orientation.signs box12112_2_gram274_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram274_right := by decide +kernel

private theorem box12112_2_gram275_run : box12112_2_gram274_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram274_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram274_left

private def box12112_2_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram274_left 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram275_left : Option (Grid 12) := box12112_2_gram275_leftRows.map Grid.ofRows
private theorem box12112_2_gram275_left_eq : splitChild? row12112Orientation.signs box12112_2_gram274_left 0 0 2 3 (30344089542951) false = box12112_2_gram275_left := by decide +kernel

private def box12112_2_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram274_left 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram275_right : Option (Grid 12) := box12112_2_gram275_rightRows.map Grid.ofRows
private theorem box12112_2_gram275_right_eq : splitChild? row12112Orientation.signs box12112_2_gram274_left 0 0 2 3 (30344089542951) true = box12112_2_gram275_right := by decide +kernel

private def box12112_2_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram275_left.bind (run row12112Orientation.signs 32 0xb1a5a165a6b3a6b2b132a132a341a2b8a187a8b5a7b5a3b5b873b56343b2b372b8327532653281324251b13054baa3b75386b563b2638163b063b372863242107283b263516386526532613251322130))).map Grid.toRows)
private def box12112_2_gram276_run0 : Option (Grid 12) := box12112_2_gram276_run0Rows.map Grid.ofRows
private theorem box12112_2_gram276_run0_eq : (box12112_2_gram275_left.bind (run row12112Orientation.signs 32 0xb1a5a165a6b3a6b2b132a132a341a2b8a187a8b5a7b5a3b5b873b56343b2b372b8327532653281324251b13054baa3b75386b563b2638163b063b372863242107283b263516386526532613251322130)) = box12112_2_gram276_run0 := by decide +kernel

private def box12112_2_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram276_run0.bind (run row12112Orientation.signs 8 0xb1a5a165a6b3a6b2b132a132a341a2b8))).map Grid.toRows)
private def box12112_2_gram276_run32 : Option (Grid 12) := box12112_2_gram276_run32Rows.map Grid.ofRows
private theorem box12112_2_gram276_run32_eq : (box12112_2_gram276_run0.bind (run row12112Orientation.signs 8 0xb1a5a165a6b3a6b2b132a132a341a2b8)) = box12112_2_gram276_run32 := by decide +kernel

private theorem box12112_2_gram276_run : box12112_2_gram275_left.bind (run row12112Orientation.signs 40 0xb1a5a165a6b3a6b2b132a132a341a2b8a187a8b5a7b5a3b5b873b56343b2b372b8327532653281324251b13054baa3b75386b563b2638163b063b372863242107283b263516386526532613251322130) = box12112_2_gram276_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a165a6b3a6b2b132a132a341a2b8a187a8b5a7b5a3b5b873b56343b2b372b8327532653281324251b13054baa3b75386b563b2638163b063b372863242107283b263516386526532613251322130 box12112_2_gram276_run0_eq (box12112_2_gram276_run32_eq)

def box12112_2_gram276 : Tree 12 := .close 40 0xb1a5a165a6b3a6b2b132a132a341a2b8a187a8b5a7b5a3b5b873b56343b2b372b8327532653281324251b13054baa3b75386b563b2638163b063b372863242107283b263516386526532613251322130
private theorem box12112_2_gram276_checked : box12112_2_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram276_run (by decide +kernel)

private def box12112_2_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram275_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b3727532b263b3727285b263b3727532728575327521728575217283b16251322130))).map Grid.toRows)
private def box12112_2_gram277_run0 : Option (Grid 12) := box12112_2_gram277_run0Rows.map Grid.ofRows
private theorem box12112_2_gram277_run0_eq : (box12112_2_gram275_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b3727532b263b3727285b263b3727532728575327521728575217283b16251322130)) = box12112_2_gram277_run0 := by decide +kernel

private def box12112_2_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram277_run0.bind (run row12112Orientation.signs 2 0x51bab1a5))).map Grid.toRows)
private def box12112_2_gram277_run32 : Option (Grid 12) := box12112_2_gram277_run32Rows.map Grid.ofRows
private theorem box12112_2_gram277_run32_eq : (box12112_2_gram277_run0.bind (run row12112Orientation.signs 2 0x51bab1a5)) = box12112_2_gram277_run32 := by decide +kernel

private theorem box12112_2_gram277_run : box12112_2_gram275_right.bind (run row12112Orientation.signs 34 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b3727532b263b3727285b263b3727532728575327521728575217283b16251322130) = box12112_2_gram277_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b3727532b263b3727285b263b3727532728575327521728575217283b16251322130 box12112_2_gram277_run0_eq (box12112_2_gram277_run32_eq)

def box12112_2_gram277 : Tree 12 := .close 34 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729172b13271327285b263b3727532b263b3727285b263b3727532728575327521728575217283b16251322130
private theorem box12112_2_gram277_checked : box12112_2_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram277_run (by decide +kernel)

def box12112_2_gram275 : Tree 12 := .split 0 0x0 2 3 (30344089542951) box12112_2_gram276 box12112_2_gram277
private theorem box12112_2_gram275_checked : box12112_2_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram274_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram275_run box12112_2_gram275_left_eq box12112_2_gram275_right_eq box12112_2_gram276_checked box12112_2_gram277_checked

private def box12112_2_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram274_right.bind (run row12112Orientation.signs 32 0x5321213051ba32b8a187a8b5a7b5b1a5b873b5637563b263b832b1325132b387a187a8b5a7b576b3b873b863b5637563b263753265328132b387538676b3b873b173b8638163b372863272838652))).map Grid.toRows)
private def box12112_2_gram278_run0 : Option (Grid 12) := box12112_2_gram278_run0Rows.map Grid.ofRows
private theorem box12112_2_gram278_run0_eq : (box12112_2_gram274_right.bind (run row12112Orientation.signs 32 0x5321213051ba32b8a187a8b5a7b5b1a5b873b5637563b263b832b1325132b387a187a8b5a7b576b3b873b863b5637563b263753265328132b387538676b3b873b173b8638163b372863272838652)) = box12112_2_gram278_run0 := by decide +kernel

private def box12112_2_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram278_run0.bind (run row12112Orientation.signs 7 0x5321213051ba32b8a187a8b5a7b5))).map Grid.toRows)
private def box12112_2_gram278_run32 : Option (Grid 12) := box12112_2_gram278_run32Rows.map Grid.ofRows
private theorem box12112_2_gram278_run32_eq : (box12112_2_gram278_run0.bind (run row12112Orientation.signs 7 0x5321213051ba32b8a187a8b5a7b5)) = box12112_2_gram278_run32 := by decide +kernel

private theorem box12112_2_gram278_run : box12112_2_gram274_right.bind (run row12112Orientation.signs 39 0x5321213051ba32b8a187a8b5a7b5b1a5b873b5637563b263b832b1325132b387a187a8b5a7b576b3b873b863b5637563b263753265328132b387538676b3b873b173b8638163b372863272838652) = box12112_2_gram278_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x5321213051ba32b8a187a8b5a7b5b1a5b873b5637563b263b832b1325132b387a187a8b5a7b576b3b873b863b5637563b263753265328132b387538676b3b873b173b8638163b372863272838652 box12112_2_gram278_run0_eq (box12112_2_gram278_run32_eq)

def box12112_2_gram278 : Tree 12 := .close 39 0x5321213051ba32b8a187a8b5a7b5b1a5b873b5637563b263b832b1325132b387a187a8b5a7b576b3b873b863b5637563b263753265328132b387538676b3b873b173b8638163b372863272838652
private theorem box12112_2_gram278_checked : box12112_2_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram278_run (by decide +kernel)

def box12112_2_gram274 : Tree 12 := .split 8 0x728575637683b2635163516265326132 2 8 (-133219048460435) box12112_2_gram275 box12112_2_gram278
private theorem box12112_2_gram274_checked : box12112_2_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram274_run box12112_2_gram274_left_eq box12112_2_gram274_right_eq box12112_2_gram275_checked box12112_2_gram278_checked

private def box12112_2_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram273_right.bind (run row12112Orientation.signs 7 0xb173728575637683516265326132))).map Grid.toRows)
private def box12112_2_gram279_run0 : Option (Grid 12) := box12112_2_gram279_run0Rows.map Grid.ofRows
private theorem box12112_2_gram279_run0_eq : (box12112_2_gram273_right.bind (run row12112Orientation.signs 7 0xb173728575637683516265326132)) = box12112_2_gram279_run0 := by decide +kernel

private theorem box12112_2_gram279_run : box12112_2_gram273_right.bind (run row12112Orientation.signs 7 0xb173728575637683516265326132) = box12112_2_gram279_run0 :=
  box12112_2_gram279_run0_eq

private def box12112_2_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram279_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram279_left : Option (Grid 12) := box12112_2_gram279_leftRows.map Grid.ofRows
private theorem box12112_2_gram279_left_eq : splitChild? row12112Orientation.signs box12112_2_gram279_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram279_left := by decide +kernel

private def box12112_2_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram279_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram279_right : Option (Grid 12) := box12112_2_gram279_rightRows.map Grid.ofRows
private theorem box12112_2_gram279_right_eq : splitChild? row12112Orientation.signs box12112_2_gram279_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram279_right := by decide +kernel

private def box12112_2_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram279_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372a28572857283b263))).map Grid.toRows)
private def box12112_2_gram280_run0 : Option (Grid 12) := box12112_2_gram280_run0Rows.map Grid.ofRows
private theorem box12112_2_gram280_run0_eq : (box12112_2_gram279_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372a28572857283b263)) = box12112_2_gram280_run0 := by decide +kernel

private theorem box12112_2_gram280_run : box12112_2_gram279_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372a28572857283b263) = box12112_2_gram280_run0 :=
  box12112_2_gram280_run0_eq

private def box12112_2_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram280_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram280_left : Option (Grid 12) := box12112_2_gram280_leftRows.map Grid.ofRows
private theorem box12112_2_gram280_left_eq : splitChild? row12112Orientation.signs box12112_2_gram280_run0 0 0 2 3 (30344089542951) false = box12112_2_gram280_left := by decide +kernel

private def box12112_2_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram280_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram280_right : Option (Grid 12) := box12112_2_gram280_rightRows.map Grid.ofRows
private theorem box12112_2_gram280_right_eq : splitChild? row12112Orientation.signs box12112_2_gram280_run0 0 0 2 3 (30344089542951) true = box12112_2_gram280_right := by decide +kernel

private def box12112_2_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram280_left.bind (run row12112Orientation.signs 28 0xb194b983b873b3729172b3629362b832b432b13272b8b3874296928682b3b873b263b372b362b832863242107283b263b372865265322130))).map Grid.toRows)
private def box12112_2_gram281_run0 : Option (Grid 12) := box12112_2_gram281_run0Rows.map Grid.ofRows
private theorem box12112_2_gram281_run0_eq : (box12112_2_gram280_left.bind (run row12112Orientation.signs 28 0xb194b983b873b3729172b3629362b832b432b13272b8b3874296928682b3b873b263b372b362b832863242107283b263b372865265322130)) = box12112_2_gram281_run0 := by decide +kernel

private theorem box12112_2_gram281_run : box12112_2_gram280_left.bind (run row12112Orientation.signs 28 0xb194b983b873b3729172b3629362b832b432b13272b8b3874296928682b3b873b263b372b362b832863242107283b263b372865265322130) = box12112_2_gram281_run0 :=
  box12112_2_gram281_run0_eq

def box12112_2_gram281 : Tree 12 := .close 28 0xb194b983b873b3729172b3629362b832b432b13272b8b3874296928682b3b873b263b372b362b832863242107283b263b372865265322130
private theorem box12112_2_gram281_checked : box12112_2_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram281_run (by decide +kernel)

private def box12112_2_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram280_right.bind (run row12112Orientation.signs 32 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b3729172a152b1327132a2b1b1a57285a194b563b263b37291727532b13271327285b263b372753272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_2_gram282_run0 : Option (Grid 12) := box12112_2_gram282_run0Rows.map Grid.ofRows
private theorem box12112_2_gram282_run0_eq : (box12112_2_gram280_right.bind (run row12112Orientation.signs 32 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b3729172a152b1327132a2b1b1a57285a194b563b263b37291727532b13271327285b263b372753272857283b263b3727532653251322130)) = box12112_2_gram282_run0 := by decide +kernel

private def box12112_2_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram282_run0.bind (run row12112Orientation.signs 12 0xb0a2a052b032a2b1a2513251b051a0515031b321532151ba))).map Grid.toRows)
private def box12112_2_gram282_run32 : Option (Grid 12) := box12112_2_gram282_run32Rows.map Grid.ofRows
private theorem box12112_2_gram282_run32_eq : (box12112_2_gram282_run0.bind (run row12112Orientation.signs 12 0xb0a2a052b032a2b1a2513251b051a0515031b321532151ba)) = box12112_2_gram282_run32 := by decide +kernel

private theorem box12112_2_gram282_run : box12112_2_gram280_right.bind (run row12112Orientation.signs 44 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b3729172a152b1327132a2b1b1a57285a194b563b263b37291727532b13271327285b263b372753272857283b263b3727532653251322130) = box12112_2_gram282_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b3729172a152b1327132a2b1b1a57285a194b563b263b37291727532b13271327285b263b372753272857283b263b3727532653251322130 box12112_2_gram282_run0_eq (box12112_2_gram282_run32_eq)

def box12112_2_gram282 : Tree 12 := .close 44 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b3729172a152b1327132a2b1b1a57285a194b563b263b37291727532b13271327285b263b372753272857283b263b3727532653251322130
private theorem box12112_2_gram282_checked : box12112_2_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram280_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram282_run (by decide +kernel)

def box12112_2_gram280 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372a28572857283b263 2 3 (30344089542951) box12112_2_gram281 box12112_2_gram282
private theorem box12112_2_gram280_checked : box12112_2_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram280_run box12112_2_gram280_left_eq box12112_2_gram280_right_eq box12112_2_gram281_checked box12112_2_gram282_checked

private def box12112_2_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram279_right.bind (run row12112Orientation.signs 18 0xb1a5b532b13251322130b38753863286b873b863b263b37286327283b263726363828652))).map Grid.toRows)
private def box12112_2_gram283_run0 : Option (Grid 12) := box12112_2_gram283_run0Rows.map Grid.ofRows
private theorem box12112_2_gram283_run0_eq : (box12112_2_gram279_right.bind (run row12112Orientation.signs 18 0xb1a5b532b13251322130b38753863286b873b863b263b37286327283b263726363828652)) = box12112_2_gram283_run0 := by decide +kernel

private theorem box12112_2_gram283_run : box12112_2_gram279_right.bind (run row12112Orientation.signs 18 0xb1a5b532b13251322130b38753863286b873b863b263b37286327283b263726363828652) = box12112_2_gram283_run0 :=
  box12112_2_gram283_run0_eq

def box12112_2_gram283 : Tree 12 := .close 18 0xb1a5b532b13251322130b38753863286b873b863b263b37286327283b263726363828652
private theorem box12112_2_gram283_checked : box12112_2_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram283_run (by decide +kernel)

def box12112_2_gram279 : Tree 12 := .split 7 0xb173728575637683516265326132 2 8 (-133219048460435) box12112_2_gram280 box12112_2_gram283
private theorem box12112_2_gram279_checked : box12112_2_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram279_run box12112_2_gram279_left_eq box12112_2_gram279_right_eq box12112_2_gram280_checked box12112_2_gram283_checked

def box12112_2_gram273 : Tree 12 := .split 1 0x2130 3 6 (34518578818362) box12112_2_gram274 box12112_2_gram279
private theorem box12112_2_gram273_checked : box12112_2_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram272_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram273_run box12112_2_gram273_left_eq box12112_2_gram273_right_eq box12112_2_gram274_checked box12112_2_gram279_checked

private def box12112_2_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram272_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130))).map Grid.toRows)
private def box12112_2_gram284_run0 : Option (Grid 12) := box12112_2_gram284_run0Rows.map Grid.ofRows
private theorem box12112_2_gram284_run0_eq : (box12112_2_gram272_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130)) = box12112_2_gram284_run0 := by decide +kernel

private theorem box12112_2_gram284_run : box12112_2_gram272_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130) = box12112_2_gram284_run0 :=
  box12112_2_gram284_run0_eq

private def box12112_2_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram284_run0 0 0 3 6 (34518578818362) false).map Grid.toRows)
private def box12112_2_gram284_left : Option (Grid 12) := box12112_2_gram284_leftRows.map Grid.ofRows
private theorem box12112_2_gram284_left_eq : splitChild? row12112Orientation.signs box12112_2_gram284_run0 0 0 3 6 (34518578818362) false = box12112_2_gram284_left := by decide +kernel

private def box12112_2_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram284_run0 0 0 3 6 (34518578818362) true).map Grid.toRows)
private def box12112_2_gram284_right : Option (Grid 12) := box12112_2_gram284_rightRows.map Grid.ofRows
private theorem box12112_2_gram284_right_eq : splitChild? row12112Orientation.signs box12112_2_gram284_run0 0 0 3 6 (34518578818362) true = box12112_2_gram284_right := by decide +kernel

private def box12112_2_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram284_left.bind (run row12112Orientation.signs 3 0xb263b1626132))).map Grid.toRows)
private def box12112_2_gram285_run0 : Option (Grid 12) := box12112_2_gram285_run0Rows.map Grid.ofRows
private theorem box12112_2_gram285_run0_eq : (box12112_2_gram284_left.bind (run row12112Orientation.signs 3 0xb263b1626132)) = box12112_2_gram285_run0 := by decide +kernel

private theorem box12112_2_gram285_run : box12112_2_gram284_left.bind (run row12112Orientation.signs 3 0xb263b1626132) = box12112_2_gram285_run0 :=
  box12112_2_gram285_run0_eq

private def box12112_2_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram285_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram285_left : Option (Grid 12) := box12112_2_gram285_leftRows.map Grid.ofRows
private theorem box12112_2_gram285_left_eq : splitChild? row12112Orientation.signs box12112_2_gram285_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram285_left := by decide +kernel

private def box12112_2_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram285_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram285_right : Option (Grid 12) := box12112_2_gram285_rightRows.map Grid.ofRows
private theorem box12112_2_gram285_right_eq : splitChild? row12112Orientation.signs box12112_2_gram285_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram285_right := by decide +kernel

private def box12112_2_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram285_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_2_gram286_run0 : Option (Grid 12) := box12112_2_gram286_run0Rows.map Grid.ofRows
private theorem box12112_2_gram286_run0_eq : (box12112_2_gram285_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_2_gram286_run0 := by decide +kernel

private theorem box12112_2_gram286_run : box12112_2_gram285_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_2_gram286_run0 :=
  box12112_2_gram286_run0_eq

private def box12112_2_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram286_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram286_left : Option (Grid 12) := box12112_2_gram286_leftRows.map Grid.ofRows
private theorem box12112_2_gram286_left_eq : splitChild? row12112Orientation.signs box12112_2_gram286_run0 0 0 2 3 (61670800169574) false = box12112_2_gram286_left := by decide +kernel

private def box12112_2_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram286_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram286_right : Option (Grid 12) := box12112_2_gram286_rightRows.map Grid.ofRows
private theorem box12112_2_gram286_right_eq : splitChild? row12112Orientation.signs box12112_2_gram286_run0 0 0 2 3 (61670800169574) true = box12112_2_gram286_right := by decide +kernel

private def box12112_2_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram286_left.bind (run row12112Orientation.signs 27 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275327285a19472839183b26393628152753265328132513292712130))).map Grid.toRows)
private def box12112_2_gram287_run0 : Option (Grid 12) := box12112_2_gram287_run0Rows.map Grid.ofRows
private theorem box12112_2_gram287_run0_eq : (box12112_2_gram286_left.bind (run row12112Orientation.signs 27 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275327285a19472839183b26393628152753265328132513292712130)) = box12112_2_gram287_run0 := by decide +kernel

private theorem box12112_2_gram287_run : box12112_2_gram286_left.bind (run row12112Orientation.signs 27 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275327285a19472839183b26393628152753265328132513292712130) = box12112_2_gram287_run0 :=
  box12112_2_gram287_run0_eq

def box12112_2_gram287 : Tree 12 := .close 27 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275327285a19472839183b26393628152753265328132513292712130
private theorem box12112_2_gram287_checked : box12112_2_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram286_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram287_run (by decide +kernel)

private def box12112_2_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram286_right.bind (run row12112Orientation.signs 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130))).map Grid.toRows)
private def box12112_2_gram288_run0 : Option (Grid 12) := box12112_2_gram288_run0Rows.map Grid.ofRows
private theorem box12112_2_gram288_run0_eq : (box12112_2_gram286_right.bind (run row12112Orientation.signs 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130)) = box12112_2_gram288_run0 := by decide +kernel

private theorem box12112_2_gram288_run : box12112_2_gram286_right.bind (run row12112Orientation.signs 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130) = box12112_2_gram288_run0 :=
  box12112_2_gram288_run0_eq

def box12112_2_gram288 : Tree 12 := .close 28 0x9164649164818690648061989183869293628491927190717283918371839362906281528052863281326132513270326032503292712130
private theorem box12112_2_gram288_checked : box12112_2_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram286_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram288_run (by decide +kernel)

def box12112_2_gram286 : Tree 12 := .split 5 0x72857521728575217283 2 3 (61670800169574) box12112_2_gram287 box12112_2_gram288
private theorem box12112_2_gram286_checked : box12112_2_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram285_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram286_run box12112_2_gram286_left_eq box12112_2_gram286_right_eq box12112_2_gram287_checked box12112_2_gram288_checked

private theorem box12112_2_gram289_run : box12112_2_gram285_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram285_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram285_right

private def box12112_2_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram285_right 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram289_left : Option (Grid 12) := box12112_2_gram289_leftRows.map Grid.ofRows
private theorem box12112_2_gram289_left_eq : splitChild? row12112Orientation.signs box12112_2_gram285_right 0 0 2 3 (61670800169574) false = box12112_2_gram289_left := by decide +kernel

private def box12112_2_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram285_right 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram289_right : Option (Grid 12) := box12112_2_gram289_rightRows.map Grid.ofRows
private theorem box12112_2_gram289_right_eq : splitChild? row12112Orientation.signs box12112_2_gram285_right 0 0 2 3 (61670800169574) true = box12112_2_gram289_right := by decide +kernel

private def box12112_2_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram289_left.bind (run row12112Orientation.signs 24 0x21b7b1a5b563b263b372b17265327132513253867283b263b3727281a194918286328132865281526532513292712130))).map Grid.toRows)
private def box12112_2_gram290_run0 : Option (Grid 12) := box12112_2_gram290_run0Rows.map Grid.ofRows
private theorem box12112_2_gram290_run0_eq : (box12112_2_gram289_left.bind (run row12112Orientation.signs 24 0x21b7b1a5b563b263b372b17265327132513253867283b263b3727281a194918286328132865281526532513292712130)) = box12112_2_gram290_run0 := by decide +kernel

private theorem box12112_2_gram290_run : box12112_2_gram289_left.bind (run row12112Orientation.signs 24 0x21b7b1a5b563b263b372b17265327132513253867283b263b3727281a194918286328132865281526532513292712130) = box12112_2_gram290_run0 :=
  box12112_2_gram290_run0_eq

def box12112_2_gram290 : Tree 12 := .close 24 0x21b7b1a5b563b263b372b17265327132513253867283b263b3727281a194918286328132865281526532513292712130
private theorem box12112_2_gram290_checked : box12112_2_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram290_run (by decide +kernel)

private def box12112_2_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram289_right.bind (run row12112Orientation.signs 23 0x76838690907191839362703292717285752172857521728391839362b16290628652813251326032927172302130))).map Grid.toRows)
private def box12112_2_gram291_run0 : Option (Grid 12) := box12112_2_gram291_run0Rows.map Grid.ofRows
private theorem box12112_2_gram291_run0_eq : (box12112_2_gram289_right.bind (run row12112Orientation.signs 23 0x76838690907191839362703292717285752172857521728391839362b16290628652813251326032927172302130)) = box12112_2_gram291_run0 := by decide +kernel

private theorem box12112_2_gram291_run : box12112_2_gram289_right.bind (run row12112Orientation.signs 23 0x76838690907191839362703292717285752172857521728391839362b16290628652813251326032927172302130) = box12112_2_gram291_run0 :=
  box12112_2_gram291_run0_eq

private def box12112_2_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram291_run0 0 0 3 6 (22388331805466) false).map Grid.toRows)
private def box12112_2_gram291_left : Option (Grid 12) := box12112_2_gram291_leftRows.map Grid.ofRows
private theorem box12112_2_gram291_left_eq : splitChild? row12112Orientation.signs box12112_2_gram291_run0 0 0 3 6 (22388331805466) false = box12112_2_gram291_left := by decide +kernel

private def box12112_2_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram291_run0 0 0 3 6 (22388331805466) true).map Grid.toRows)
private def box12112_2_gram291_right : Option (Grid 12) := box12112_2_gram291_rightRows.map Grid.ofRows
private theorem box12112_2_gram291_right_eq : splitChild? row12112Orientation.signs box12112_2_gram291_run0 0 0 3 6 (22388331805466) true = box12112_2_gram291_right := by decide +kernel

private def box12112_2_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram291_left.bind (run row12112Orientation.signs 32 0x7196917676b3b3727132b321b1a5b563b2637263b372b1727683b2637263b372713286907683b2637263806390718690b37676838063706390718690a194768391838063936290628632653261326032))).map Grid.toRows)
private def box12112_2_gram292_run0 : Option (Grid 12) := box12112_2_gram292_run0Rows.map Grid.ofRows
private theorem box12112_2_gram292_run0_eq : (box12112_2_gram291_left.bind (run row12112Orientation.signs 32 0x7196917676b3b3727132b321b1a5b563b2637263b372b1727683b2637263b372713286907683b2637263806390718690b37676838063706390718690a194768391838063936290628632653261326032)) = box12112_2_gram292_run0 := by decide +kernel

private def box12112_2_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram292_run0.bind (run row12112Orientation.signs 8 0x7196917676b3b3727132b321b1a5b563))).map Grid.toRows)
private def box12112_2_gram292_run32 : Option (Grid 12) := box12112_2_gram292_run32Rows.map Grid.ofRows
private theorem box12112_2_gram292_run32_eq : (box12112_2_gram292_run0.bind (run row12112Orientation.signs 8 0x7196917676b3b3727132b321b1a5b563)) = box12112_2_gram292_run32 := by decide +kernel

private theorem box12112_2_gram292_run : box12112_2_gram291_left.bind (run row12112Orientation.signs 40 0x7196917676b3b3727132b321b1a5b563b2637263b372b1727683b2637263b372713286907683b2637263806390718690b37676838063706390718690a194768391838063936290628632653261326032) = box12112_2_gram292_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x7196917676b3b3727132b321b1a5b563b2637263b372b1727683b2637263b372713286907683b2637263806390718690b37676838063706390718690a194768391838063936290628632653261326032 box12112_2_gram292_run0_eq (box12112_2_gram292_run32_eq)

def box12112_2_gram292 : Tree 12 := .close 40 0x7196917676b3b3727132b321b1a5b563b2637263b372b1727683b2637263b372713286907683b2637263806390718690b37676838063706390718690a194768391838063936290628632653261326032
private theorem box12112_2_gram292_checked : box12112_2_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram291_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram292_run (by decide +kernel)

private def box12112_2_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram291_right.bind (run row12112Orientation.signs 32 0x63b77683b3218690b1a5b563b2638063b372b172b3218690b1a5b563b2638063b372b17290718690b2637063b3729071a19476839183b26370639362906265326032))).map Grid.toRows)
private def box12112_2_gram293_run0 : Option (Grid 12) := box12112_2_gram293_run0Rows.map Grid.ofRows
private theorem box12112_2_gram293_run0_eq : (box12112_2_gram291_right.bind (run row12112Orientation.signs 32 0x63b77683b3218690b1a5b563b2638063b372b172b3218690b1a5b563b2638063b372b17290718690b2637063b3729071a19476839183b26370639362906265326032)) = box12112_2_gram293_run0 := by decide +kernel

private def box12112_2_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram293_run0.bind (run row12112Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box12112_2_gram293_run32 : Option (Grid 12) := box12112_2_gram293_run32Rows.map Grid.ofRows
private theorem box12112_2_gram293_run32_eq : (box12112_2_gram293_run0.bind (run row12112Orientation.signs 1 0x63b7)) = box12112_2_gram293_run32 := by decide +kernel

private theorem box12112_2_gram293_run : box12112_2_gram291_right.bind (run row12112Orientation.signs 33 0x63b77683b3218690b1a5b563b2638063b372b172b3218690b1a5b563b2638063b372b17290718690b2637063b3729071a19476839183b26370639362906265326032) = box12112_2_gram293_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x63b77683b3218690b1a5b563b2638063b372b172b3218690b1a5b563b2638063b372b17290718690b2637063b3729071a19476839183b26370639362906265326032 box12112_2_gram293_run0_eq (box12112_2_gram293_run32_eq)

def box12112_2_gram293 : Tree 12 := .close 33 0x63b77683b3218690b1a5b563b2638063b372b172b3218690b1a5b563b2638063b372b17290718690b2637063b3729071a19476839183b26370639362906265326032
private theorem box12112_2_gram293_checked : box12112_2_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram293_run (by decide +kernel)

def box12112_2_gram291 : Tree 12 := .split 23 0x76838690907191839362703292717285752172857521728391839362b16290628652813251326032927172302130 3 6 (22388331805466) box12112_2_gram292 box12112_2_gram293
private theorem box12112_2_gram291_checked : box12112_2_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram291_run box12112_2_gram291_left_eq box12112_2_gram291_right_eq box12112_2_gram292_checked box12112_2_gram293_checked

def box12112_2_gram289 : Tree 12 := .split 0 0x0 2 3 (61670800169574) box12112_2_gram290 box12112_2_gram291
private theorem box12112_2_gram289_checked : box12112_2_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram289_run box12112_2_gram289_left_eq box12112_2_gram289_right_eq box12112_2_gram290_checked box12112_2_gram291_checked

def box12112_2_gram285 : Tree 12 := .split 3 0xb263b1626132 2 8 (-133219048460435) box12112_2_gram286 box12112_2_gram289
private theorem box12112_2_gram285_checked : box12112_2_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram284_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram285_run box12112_2_gram285_left_eq box12112_2_gram285_right_eq box12112_2_gram286_checked box12112_2_gram289_checked

private def box12112_2_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram284_right.bind (run row12112Orientation.signs 6 0x7563b1657683b26365326132))).map Grid.toRows)
private def box12112_2_gram294_run0 : Option (Grid 12) := box12112_2_gram294_run0Rows.map Grid.ofRows
private theorem box12112_2_gram294_run0_eq : (box12112_2_gram284_right.bind (run row12112Orientation.signs 6 0x7563b1657683b26365326132)) = box12112_2_gram294_run0 := by decide +kernel

private theorem box12112_2_gram294_run : box12112_2_gram284_right.bind (run row12112Orientation.signs 6 0x7563b1657683b26365326132) = box12112_2_gram294_run0 :=
  box12112_2_gram294_run0_eq

private def box12112_2_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram294_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram294_left : Option (Grid 12) := box12112_2_gram294_leftRows.map Grid.ofRows
private theorem box12112_2_gram294_left_eq : splitChild? row12112Orientation.signs box12112_2_gram294_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram294_left := by decide +kernel

private def box12112_2_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram294_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram294_right : Option (Grid 12) := box12112_2_gram294_rightRows.map Grid.ofRows
private theorem box12112_2_gram294_right_eq : splitChild? row12112Orientation.signs box12112_2_gram294_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram294_right := by decide +kernel

private def box12112_2_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram294_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_2_gram295_run0 : Option (Grid 12) := box12112_2_gram295_run0Rows.map Grid.ofRows
private theorem box12112_2_gram295_run0_eq : (box12112_2_gram294_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_2_gram295_run0 := by decide +kernel

private theorem box12112_2_gram295_run : box12112_2_gram294_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_2_gram295_run0 :=
  box12112_2_gram295_run0_eq

private def box12112_2_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram295_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram295_left : Option (Grid 12) := box12112_2_gram295_leftRows.map Grid.ofRows
private theorem box12112_2_gram295_left_eq : splitChild? row12112Orientation.signs box12112_2_gram295_run0 0 0 2 3 (61670800169574) false = box12112_2_gram295_left := by decide +kernel

private def box12112_2_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram295_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram295_right : Option (Grid 12) := box12112_2_gram295_rightRows.map Grid.ofRows
private theorem box12112_2_gram295_right_eq : splitChild? row12112Orientation.signs box12112_2_gram295_run0 0 0 2 3 (61670800169574) true = box12112_2_gram295_right := by decide +kernel

private def box12112_2_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram295_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b1839183b8738173b56371b2b3727132b321b1a57285a194b563b263b372917293627532713272857283b263b372753265328132513292712130))).map Grid.toRows)
private def box12112_2_gram296_run0 : Option (Grid 12) := box12112_2_gram296_run0Rows.map Grid.ofRows
private theorem box12112_2_gram296_run0_eq : (box12112_2_gram295_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b1839183b8738173b56371b2b3727132b321b1a57285a194b563b263b372917293627532713272857283b263b372753265328132513292712130)) = box12112_2_gram296_run0 := by decide +kernel

private theorem box12112_2_gram296_run : box12112_2_gram295_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b1839183b8738173b56371b2b3727132b321b1a57285a194b563b263b372917293627532713272857283b263b372753265328132513292712130) = box12112_2_gram296_run0 :=
  box12112_2_gram296_run0_eq

def box12112_2_gram296 : Tree 12 := .close 32 0xb1a5a194b583b1839183b8738173b56371b2b3727132b321b1a57285a194b563b263b372917293627532713272857283b263b372753265328132513292712130
private theorem box12112_2_gram296_checked : box12112_2_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram296_run (by decide +kernel)

private def box12112_2_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram295_right.bind (run row12112Orientation.signs 26 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b26393628152653281325132927175212130))).map Grid.toRows)
private def box12112_2_gram297_run0 : Option (Grid 12) := box12112_2_gram297_run0Rows.map Grid.ofRows
private theorem box12112_2_gram297_run0_eq : (box12112_2_gram295_right.bind (run row12112Orientation.signs 26 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b26393628152653281325132927175212130)) = box12112_2_gram297_run0 := by decide +kernel

private theorem box12112_2_gram297_run : box12112_2_gram295_right.bind (run row12112Orientation.signs 26 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b26393628152653281325132927175212130) = box12112_2_gram297_run0 :=
  box12112_2_gram297_run0_eq

def box12112_2_gram297 : Tree 12 := .close 26 0xb1a5a194b563b372b172a9417285b263b372a172a25175217285a194728391837183b26393628152653281325132927175212130
private theorem box12112_2_gram297_checked : box12112_2_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram297_run (by decide +kernel)

def box12112_2_gram295 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (61670800169574) box12112_2_gram296 box12112_2_gram297
private theorem box12112_2_gram295_checked : box12112_2_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram295_run box12112_2_gram295_left_eq box12112_2_gram295_right_eq box12112_2_gram296_checked box12112_2_gram297_checked

private def box12112_2_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram294_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_2_gram298_run0 : Option (Grid 12) := box12112_2_gram298_run0Rows.map Grid.ofRows
private theorem box12112_2_gram298_run0_eq : (box12112_2_gram294_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_2_gram298_run0 := by decide +kernel

private theorem box12112_2_gram298_run : box12112_2_gram294_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_2_gram298_run0 :=
  box12112_2_gram298_run0_eq

private def box12112_2_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram298_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram298_left : Option (Grid 12) := box12112_2_gram298_leftRows.map Grid.ofRows
private theorem box12112_2_gram298_left_eq : splitChild? row12112Orientation.signs box12112_2_gram298_run0 0 0 2 3 (61670800169574) false = box12112_2_gram298_left := by decide +kernel

private def box12112_2_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram298_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram298_right : Option (Grid 12) := box12112_2_gram298_rightRows.map Grid.ofRows
private theorem box12112_2_gram298_right_eq : splitChild? row12112Orientation.signs box12112_2_gram298_run0 0 0 2 3 (61670800169574) true = box12112_2_gram298_right := by decide +kernel

private def box12112_2_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram298_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b1727132a1947283b26391626132513292712130))).map Grid.toRows)
private def box12112_2_gram299_run0 : Option (Grid 12) := box12112_2_gram299_run0Rows.map Grid.ofRows
private theorem box12112_2_gram299_run0_eq : (box12112_2_gram298_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b1727132a1947283b26391626132513292712130)) = box12112_2_gram299_run0 := by decide +kernel

private theorem box12112_2_gram299_run : box12112_2_gram298_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b1727132a1947283b26391626132513292712130) = box12112_2_gram299_run0 :=
  box12112_2_gram299_run0_eq

def box12112_2_gram299 : Tree 12 := .close 15 0x21b7b1a5b563b263b372b1727132a1947283b26391626132513292712130
private theorem box12112_2_gram299_checked : box12112_2_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram299_run (by decide +kernel)

private def box12112_2_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram298_right.bind (run row12112Orientation.signs 32 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b17275bab563b263b372b263b372a72172859271a2517521a1947283b263b1629162815265326132513292712130))).map Grid.toRows)
private def box12112_2_gram300_run0 : Option (Grid 12) := box12112_2_gram300_run0Rows.map Grid.ofRows
private theorem box12112_2_gram300_run0_eq : (box12112_2_gram298_right.bind (run row12112Orientation.signs 32 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b17275bab563b263b372b263b372a72172859271a2517521a1947283b263b1629162815265326132513292712130)) = box12112_2_gram300_run0 := by decide +kernel

private def box12112_2_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram300_run0.bind (run row12112Orientation.signs 16 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a152))).map Grid.toRows)
private def box12112_2_gram300_run32 : Option (Grid 12) := box12112_2_gram300_run32Rows.map Grid.ofRows
private theorem box12112_2_gram300_run32_eq : (box12112_2_gram300_run0.bind (run row12112Orientation.signs 16 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a152)) = box12112_2_gram300_run32 := by decide +kernel

private theorem box12112_2_gram300_run : box12112_2_gram298_right.bind (run row12112Orientation.signs 48 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b17275bab563b263b372b263b372a72172859271a2517521a1947283b263b1629162815265326132513292712130) = box12112_2_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b17275bab563b263b372b263b372a72172859271a2517521a1947283b263b1629162815265326132513292712130 box12112_2_gram300_run0_eq (box12112_2_gram300_run32_eq)

def box12112_2_gram300 : Tree 12 := .close 48 0x91a49183817381b271b29362a152a2b1b1a57285b873b563b263b372b172a1527132a2b1b32175bab1a57285b563b263b372b17275bab563b263b372b263b372a72172859271a2517521a1947283b263b1629162815265326132513292712130
private theorem box12112_2_gram300_checked : box12112_2_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram300_run (by decide +kernel)

def box12112_2_gram298 : Tree 12 := .split 2 0x91727285 2 3 (61670800169574) box12112_2_gram299 box12112_2_gram300
private theorem box12112_2_gram298_checked : box12112_2_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram298_run box12112_2_gram298_left_eq box12112_2_gram298_right_eq box12112_2_gram299_checked box12112_2_gram300_checked

def box12112_2_gram294 : Tree 12 := .split 6 0x7563b1657683b26365326132 2 8 (-133219048460435) box12112_2_gram295 box12112_2_gram298
private theorem box12112_2_gram294_checked : box12112_2_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram284_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram294_run box12112_2_gram294_left_eq box12112_2_gram294_right_eq box12112_2_gram295_checked box12112_2_gram298_checked

def box12112_2_gram284 : Tree 12 := .split 7 0x5132512072835063653260322130 3 6 (34518578818362) box12112_2_gram285 box12112_2_gram294
private theorem box12112_2_gram284_checked : box12112_2_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram284_run box12112_2_gram284_left_eq box12112_2_gram284_right_eq box12112_2_gram285_checked box12112_2_gram294_checked

def box12112_2_gram272 : Tree 12 := .split 0 0x0 2 3 (46007444856263) box12112_2_gram273 box12112_2_gram284
theorem box12112_2_gram272_checked : box12112_2_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram272_run box12112_2_gram272_left_eq box12112_2_gram272_right_eq box12112_2_gram273_checked box12112_2_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
