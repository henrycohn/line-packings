module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram270_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_4_gram271_run0 : Option (Grid 12) := box12112_4_gram271_run0Rows.map Grid.ofRows
private theorem box12112_4_gram271_run0_eq : (box12112_4_gram270_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_4_gram271_run0 := by decide +kernel

private theorem box12112_4_gram271_run : box12112_4_gram270_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_4_gram271_run0 :=
  box12112_4_gram271_run0_eq

private def box12112_4_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram271_run0 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram271_left : Option (Grid 12) := box12112_4_gram271_leftRows.map Grid.ofRows
private theorem box12112_4_gram271_left_eq : splitChild? row12112Orientation.signs box12112_4_gram271_run0 0 0 2 3 (46583895623567) false = box12112_4_gram271_left := by decide +kernel

private def box12112_4_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram271_run0 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram271_right : Option (Grid 12) := box12112_4_gram271_rightRows.map Grid.ofRows
private theorem box12112_4_gram271_right_eq : splitChild? row12112Orientation.signs box12112_4_gram271_run0 0 0 2 3 (46583895623567) true = box12112_4_gram271_right := by decide +kernel

private def box12112_4_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram271_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_4_gram272_run0 : Option (Grid 12) := box12112_4_gram272_run0Rows.map Grid.ofRows
private theorem box12112_4_gram272_run0_eq : (box12112_4_gram271_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_4_gram272_run0 := by decide +kernel

private theorem box12112_4_gram272_run : box12112_4_gram271_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_4_gram272_run0 :=
  box12112_4_gram272_run0_eq

private def box12112_4_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram272_run0 0 0 3 6 (35262457621391) false).map Grid.toRows)
private def box12112_4_gram272_left : Option (Grid 12) := box12112_4_gram272_leftRows.map Grid.ofRows
private theorem box12112_4_gram272_left_eq : splitChild? row12112Orientation.signs box12112_4_gram272_run0 0 0 3 6 (35262457621391) false = box12112_4_gram272_left := by decide +kernel

private def box12112_4_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram272_run0 0 0 3 6 (35262457621391) true).map Grid.toRows)
private def box12112_4_gram272_right : Option (Grid 12) := box12112_4_gram272_rightRows.map Grid.ofRows
private theorem box12112_4_gram272_right_eq : splitChild? row12112Orientation.signs box12112_4_gram272_run0 0 0 3 6 (35262457621391) true = box12112_4_gram272_right := by decide +kernel

private def box12112_4_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram272_left.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_4_gram273_run0 : Option (Grid 12) := box12112_4_gram273_run0Rows.map Grid.ofRows
private theorem box12112_4_gram273_run0_eq : (box12112_4_gram272_left.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_4_gram273_run0 := by decide +kernel

private theorem box12112_4_gram273_run : box12112_4_gram272_left.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_4_gram273_run0 :=
  box12112_4_gram273_run0_eq

private def box12112_4_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram273_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram273_left : Option (Grid 12) := box12112_4_gram273_leftRows.map Grid.ofRows
private theorem box12112_4_gram273_left_eq : splitChild? row12112Orientation.signs box12112_4_gram273_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram273_left := by decide +kernel

private def box12112_4_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram273_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram273_right : Option (Grid 12) := box12112_4_gram273_rightRows.map Grid.ofRows
private theorem box12112_4_gram273_right_eq : splitChild? row12112Orientation.signs box12112_4_gram273_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram273_right := by decide +kernel

private def box12112_4_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram273_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram274_run0 : Option (Grid 12) := box12112_4_gram274_run0Rows.map Grid.ofRows
private theorem box12112_4_gram274_run0_eq : (box12112_4_gram273_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram274_run0 := by decide +kernel

private theorem box12112_4_gram274_run : box12112_4_gram273_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram274_run0 :=
  box12112_4_gram274_run0_eq

def box12112_4_gram274 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram274_checked : box12112_4_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram274_run (by decide +kernel)

private def box12112_4_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram273_right.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_4_gram275_run0 : Option (Grid 12) := box12112_4_gram275_run0Rows.map Grid.ofRows
private theorem box12112_4_gram275_run0_eq : (box12112_4_gram273_right.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_4_gram275_run0 := by decide +kernel

private theorem box12112_4_gram275_run : box12112_4_gram273_right.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_4_gram275_run0 :=
  box12112_4_gram275_run0_eq

private def box12112_4_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram275_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram275_left : Option (Grid 12) := box12112_4_gram275_leftRows.map Grid.ofRows
private theorem box12112_4_gram275_left_eq : splitChild? row12112Orientation.signs box12112_4_gram275_run0 0 0 2 3 (31168712773726) false = box12112_4_gram275_left := by decide +kernel

private def box12112_4_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram275_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram275_right : Option (Grid 12) := box12112_4_gram275_rightRows.map Grid.ofRows
private theorem box12112_4_gram275_right_eq : splitChild? row12112Orientation.signs box12112_4_gram275_run0 0 0 2 3 (31168712773726) true = box12112_4_gram275_right := by decide +kernel

private def box12112_4_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram275_left.bind (run row12112Orientation.signs 19 0xb263b37275327285b263b372b173b263b3727532728575324210728572837563b26365322130))).map Grid.toRows)
private def box12112_4_gram276_run0 : Option (Grid 12) := box12112_4_gram276_run0Rows.map Grid.ofRows
private theorem box12112_4_gram276_run0_eq : (box12112_4_gram275_left.bind (run row12112Orientation.signs 19 0xb263b37275327285b263b372b173b263b3727532728575324210728572837563b26365322130)) = box12112_4_gram276_run0 := by decide +kernel

private theorem box12112_4_gram276_run : box12112_4_gram275_left.bind (run row12112Orientation.signs 19 0xb263b37275327285b263b372b173b263b3727532728575324210728572837563b26365322130) = box12112_4_gram276_run0 :=
  box12112_4_gram276_run0_eq

private def box12112_4_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram276_run0 0 0 3 6 (23158956529644) false).map Grid.toRows)
private def box12112_4_gram276_left : Option (Grid 12) := box12112_4_gram276_leftRows.map Grid.ofRows
private theorem box12112_4_gram276_left_eq : splitChild? row12112Orientation.signs box12112_4_gram276_run0 0 0 3 6 (23158956529644) false = box12112_4_gram276_left := by decide +kernel

private def box12112_4_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram276_run0 0 0 3 6 (23158956529644) true).map Grid.toRows)
private def box12112_4_gram276_right : Option (Grid 12) := box12112_4_gram276_rightRows.map Grid.ofRows
private theorem box12112_4_gram276_right_eq : splitChild? row12112Orientation.signs box12112_4_gram276_run0 0 0 3 6 (23158956529644) true = box12112_4_gram276_right := by decide +kernel

private def box12112_4_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram276_left.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a1724031a7b5a3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132))).map Grid.toRows)
private def box12112_4_gram277_run0 : Option (Grid 12) := box12112_4_gram277_run0Rows.map Grid.ofRows
private theorem box12112_4_gram277_run0_eq : (box12112_4_gram276_left.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a1724031a7b5a3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132)) = box12112_4_gram277_run0 := by decide +kernel

private theorem box12112_4_gram277_run : box12112_4_gram276_left.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310a1724031a7b5a3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132) = box12112_4_gram277_run0 :=
  box12112_4_gram277_run0_eq

def box12112_4_gram277 : Tree 12 := .close 26 0xb1a4b432b132a132a3414310a1724031a7b5a3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132
private theorem box12112_4_gram277_checked : box12112_4_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram276_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram277_run (by decide +kernel)

private def box12112_4_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram276_right.bind (run row12112Orientation.signs 29 0xb1a4b432b132a132a3414310a25343b2a1724251403154baa3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132))).map Grid.toRows)
private def box12112_4_gram278_run0 : Option (Grid 12) := box12112_4_gram278_run0Rows.map Grid.ofRows
private theorem box12112_4_gram278_run0_eq : (box12112_4_gram276_right.bind (run row12112Orientation.signs 29 0xb1a4b432b132a132a3414310a25343b2a1724251403154baa3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132)) = box12112_4_gram278_run0 := by decide +kernel

private theorem box12112_4_gram278_run : box12112_4_gram276_right.bind (run row12112Orientation.signs 29 0xb1a4b432b132a132a3414310a25343b2a1724251403154baa3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132) = box12112_4_gram278_run0 :=
  box12112_4_gram278_run0_eq

def box12112_4_gram278 : Tree 12 := .close 29 0xb1a4b432b132a132a3414310a25343b2a1724251403154baa3b5a285b56343b2b372425154baa3b7a8b5a7b5b873b563b2635163b37265326132
private theorem box12112_4_gram278_checked : box12112_4_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram276_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram278_run (by decide +kernel)

def box12112_4_gram276 : Tree 12 := .split 19 0xb263b37275327285b263b372b173b263b3727532728575324210728572837563b26365322130 3 6 (23158956529644) box12112_4_gram277 box12112_4_gram278
private theorem box12112_4_gram276_checked : box12112_4_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram275_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram276_run box12112_4_gram276_left_eq box12112_4_gram276_right_eq box12112_4_gram277_checked box12112_4_gram278_checked

private def box12112_4_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram275_right.bind (run row12112Orientation.signs 32 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5b563b263b372a721b321b1a57285b563b263b372a1727532713272857532a25175217285a194728391837563b2639362b1627632653281326132513292712130))).map Grid.toRows)
private def box12112_4_gram279_run0 : Option (Grid 12) := box12112_4_gram279_run0Rows.map Grid.ofRows
private theorem box12112_4_gram279_run0_eq : (box12112_4_gram275_right.bind (run row12112Orientation.signs 32 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5b563b263b372a721b321b1a57285b563b263b372a1727532713272857532a25175217285a194728391837563b2639362b1627632653281326132513292712130)) = box12112_4_gram279_run0 := by decide +kernel

private def box12112_4_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram279_run0.bind (run row12112Orientation.signs 12 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5))).map Grid.toRows)
private def box12112_4_gram279_run32 : Option (Grid 12) := box12112_4_gram279_run32Rows.map Grid.ofRows
private theorem box12112_4_gram279_run32_eq : (box12112_4_gram279_run0.bind (run row12112Orientation.signs 12 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5)) = box12112_4_gram279_run32 := by decide +kernel

private theorem box12112_4_gram279_run : box12112_4_gram275_right.bind (run row12112Orientation.signs 44 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5b563b263b372a721b321b1a57285b563b263b372a1727532713272857532a25175217285a194728391837563b2639362b1627632653281326132513292712130) = box12112_4_gram279_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5b563b263b372a721b321b1a57285b563b263b372a1727532713272857532a25175217285a194728391837563b2639362b1627632653281326132513292712130 box12112_4_gram279_run0_eq (box12112_4_gram279_run32_eq)

def box12112_4_gram279 : Tree 12 := .close 44 0xb1a5b583b873b563b372b172a152b1327132b321a2b7b1a5b563b263b372a721b321b1a57285b563b263b372a1727532713272857532a25175217285a194728391837563b2639362b1627632653281326132513292712130
private theorem box12112_4_gram279_checked : box12112_4_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram279_run (by decide +kernel)

def box12112_4_gram275 : Tree 12 := .split 3 0x728575637683 2 3 (31168712773726) box12112_4_gram276 box12112_4_gram279
private theorem box12112_4_gram275_checked : box12112_4_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram275_run box12112_4_gram275_left_eq box12112_4_gram275_right_eq box12112_4_gram276_checked box12112_4_gram279_checked

def box12112_4_gram273 : Tree 12 := .split 3 0x516265326132 2 8 (-181091730033101) box12112_4_gram274 box12112_4_gram275
private theorem box12112_4_gram273_checked : box12112_4_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram272_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram273_run box12112_4_gram273_left_eq box12112_4_gram273_right_eq box12112_4_gram274_checked box12112_4_gram275_checked

private def box12112_4_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram272_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_4_gram280_run0 : Option (Grid 12) := box12112_4_gram280_run0Rows.map Grid.ofRows
private theorem box12112_4_gram280_run0_eq : (box12112_4_gram272_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_4_gram280_run0 := by decide +kernel

private theorem box12112_4_gram280_run : box12112_4_gram272_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_4_gram280_run0 :=
  box12112_4_gram280_run0_eq

private def box12112_4_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram280_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram280_left : Option (Grid 12) := box12112_4_gram280_leftRows.map Grid.ofRows
private theorem box12112_4_gram280_left_eq : splitChild? row12112Orientation.signs box12112_4_gram280_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram280_left := by decide +kernel

private def box12112_4_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram280_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram280_right : Option (Grid 12) := box12112_4_gram280_rightRows.map Grid.ofRows
private theorem box12112_4_gram280_right_eq : splitChild? row12112Orientation.signs box12112_4_gram280_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram280_right := by decide +kernel

private def box12112_4_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram280_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram281_run0 : Option (Grid 12) := box12112_4_gram281_run0Rows.map Grid.ofRows
private theorem box12112_4_gram281_run0_eq : (box12112_4_gram280_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram281_run0 := by decide +kernel

private theorem box12112_4_gram281_run : box12112_4_gram280_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram281_run0 :=
  box12112_4_gram281_run0_eq

def box12112_4_gram281 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram281_checked : box12112_4_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram281_run (by decide +kernel)

private def box12112_4_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram280_right.bind (run row12112Orientation.signs 22 0x7285b263b3729172b263b37275327285b263b37275327285b263b3727532b263b372728575327285b173b263))).map Grid.toRows)
private def box12112_4_gram282_run0 : Option (Grid 12) := box12112_4_gram282_run0Rows.map Grid.ofRows
private theorem box12112_4_gram282_run0_eq : (box12112_4_gram280_right.bind (run row12112Orientation.signs 22 0x7285b263b3729172b263b37275327285b263b37275327285b263b3727532b263b372728575327285b173b263)) = box12112_4_gram282_run0 := by decide +kernel

private theorem box12112_4_gram282_run : box12112_4_gram280_right.bind (run row12112Orientation.signs 22 0x7285b263b3729172b263b37275327285b263b37275327285b263b3727532b263b372728575327285b173b263) = box12112_4_gram282_run0 :=
  box12112_4_gram282_run0_eq

private def box12112_4_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram282_run0 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram282_left : Option (Grid 12) := box12112_4_gram282_leftRows.map Grid.ofRows
private theorem box12112_4_gram282_left_eq : splitChild? row12112Orientation.signs box12112_4_gram282_run0 0 0 2 3 (31168712773726) false = box12112_4_gram282_left := by decide +kernel

private def box12112_4_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram282_run0 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram282_right : Option (Grid 12) := box12112_4_gram282_rightRows.map Grid.ofRows
private theorem box12112_4_gram282_right_eq : splitChild? row12112Orientation.signs box12112_4_gram282_run0 0 0 2 3 (31168712773726) true = box12112_4_gram282_right := by decide +kernel

private def box12112_4_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram282_left.bind (run row12112Orientation.signs 22 0xa3b6a285a6b2b372a8b57285b873b563b263b372b36275327285b263b3727532421072835063513260322130))).map Grid.toRows)
private def box12112_4_gram283_run0 : Option (Grid 12) := box12112_4_gram283_run0Rows.map Grid.ofRows
private theorem box12112_4_gram283_run0_eq : (box12112_4_gram282_left.bind (run row12112Orientation.signs 22 0xa3b6a285a6b2b372a8b57285b873b563b263b372b36275327285b263b3727532421072835063513260322130)) = box12112_4_gram283_run0 := by decide +kernel

private theorem box12112_4_gram283_run : box12112_4_gram282_left.bind (run row12112Orientation.signs 22 0xa3b6a285a6b2b372a8b57285b873b563b263b372b36275327285b263b3727532421072835063513260322130) = box12112_4_gram283_run0 :=
  box12112_4_gram283_run0_eq

private def box12112_4_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram283_run0 0 0 3 6 (47365958713137) false).map Grid.toRows)
private def box12112_4_gram283_left : Option (Grid 12) := box12112_4_gram283_leftRows.map Grid.ofRows
private theorem box12112_4_gram283_left_eq : splitChild? row12112Orientation.signs box12112_4_gram283_run0 0 0 3 6 (47365958713137) false = box12112_4_gram283_left := by decide +kernel

private def box12112_4_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram283_run0 0 0 3 6 (47365958713137) true).map Grid.toRows)
private def box12112_4_gram283_right : Option (Grid 12) := box12112_4_gram283_rightRows.map Grid.ofRows
private theorem box12112_4_gram283_right_eq : splitChild? row12112Orientation.signs box12112_4_gram283_run0 0 0 3 6 (47365958713137) true = box12112_4_gram283_right := by decide +kernel

private def box12112_4_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram283_left.bind (run row12112Orientation.signs 23 0xb1a4b432b132a132a3414310a1524031a253a3b243b2b372b362425154baa3b7a7b5b563b263516365326132a721))).map Grid.toRows)
private def box12112_4_gram284_run0 : Option (Grid 12) := box12112_4_gram284_run0Rows.map Grid.ofRows
private theorem box12112_4_gram284_run0_eq : (box12112_4_gram283_left.bind (run row12112Orientation.signs 23 0xb1a4b432b132a132a3414310a1524031a253a3b243b2b372b362425154baa3b7a7b5b563b263516365326132a721)) = box12112_4_gram284_run0 := by decide +kernel

private theorem box12112_4_gram284_run : box12112_4_gram283_left.bind (run row12112Orientation.signs 23 0xb1a4b432b132a132a3414310a1524031a253a3b243b2b372b362425154baa3b7a7b5b563b263516365326132a721) = box12112_4_gram284_run0 :=
  box12112_4_gram284_run0_eq

def box12112_4_gram284 : Tree 12 := .close 23 0xb1a4b432b132a132a3414310a1524031a253a3b243b2b372b362425154baa3b7a7b5b563b263516365326132a721
private theorem box12112_4_gram284_checked : box12112_4_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram284_run (by decide +kernel)

private def box12112_4_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram283_right.bind (run row12112Orientation.signs 30 0x21bab1a521a5a285a865a6b3a3b2a1b2b372a632b132a132a120a3b8a2b8a0b8a8b5a3b586b380b3b873b563b263b0638653b362b062a05265326032))).map Grid.toRows)
private def box12112_4_gram285_run0 : Option (Grid 12) := box12112_4_gram285_run0Rows.map Grid.ofRows
private theorem box12112_4_gram285_run0_eq : (box12112_4_gram283_right.bind (run row12112Orientation.signs 30 0x21bab1a521a5a285a865a6b3a3b2a1b2b372a632b132a132a120a3b8a2b8a0b8a8b5a3b586b380b3b873b563b263b0638653b362b062a05265326032)) = box12112_4_gram285_run0 := by decide +kernel

private theorem box12112_4_gram285_run : box12112_4_gram283_right.bind (run row12112Orientation.signs 30 0x21bab1a521a5a285a865a6b3a3b2a1b2b372a632b132a132a120a3b8a2b8a0b8a8b5a3b586b380b3b873b563b263b0638653b362b062a05265326032) = box12112_4_gram285_run0 :=
  box12112_4_gram285_run0_eq

def box12112_4_gram285 : Tree 12 := .close 30 0x21bab1a521a5a285a865a6b3a3b2a1b2b372a632b132a132a120a3b8a2b8a0b8a8b5a3b586b380b3b873b563b263b0638653b362b062a05265326032
private theorem box12112_4_gram285_checked : box12112_4_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram283_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram285_run (by decide +kernel)

def box12112_4_gram283 : Tree 12 := .split 22 0xa3b6a285a6b2b372a8b57285b873b563b263b372b36275327285b263b3727532421072835063513260322130 3 6 (47365958713137) box12112_4_gram284 box12112_4_gram285
private theorem box12112_4_gram283_checked : box12112_4_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram282_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram283_run box12112_4_gram283_left_eq box12112_4_gram283_right_eq box12112_4_gram284_checked box12112_4_gram285_checked

private def box12112_4_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram282_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263b3729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_4_gram286_run0 : Option (Grid 12) := box12112_4_gram286_run0Rows.map Grid.ofRows
private theorem box12112_4_gram286_run0_eq : (box12112_4_gram282_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263b3729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130)) = box12112_4_gram286_run0 := by decide +kernel

private def box12112_4_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram286_run0.bind (run row12112Orientation.signs 9 0x21b7b1a5a194b563b263b3729172a1527132))).map Grid.toRows)
private def box12112_4_gram286_run32 : Option (Grid 12) := box12112_4_gram286_run32Rows.map Grid.ofRows
private theorem box12112_4_gram286_run32_eq : (box12112_4_gram286_run0.bind (run row12112Orientation.signs 9 0x21b7b1a5a194b563b263b3729172a1527132)) = box12112_4_gram286_run32 := by decide +kernel

private theorem box12112_4_gram286_run : box12112_4_gram282_right.bind (run row12112Orientation.signs 41 0x21b7b1a5a194b563b263b3729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130) = box12112_4_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21b7b1a5a194b563b263b3729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130 box12112_4_gram286_run0_eq (box12112_4_gram286_run32_eq)

def box12112_4_gram286 : Tree 12 := .close 41 0x21b7b1a5a194b563b263b3729172a1527132a2b1b321b1a5a2857285a1949183b563b263b37293627532b1329271b321b1a57285a194728391837183b563b263b37293628152753265328132513292712130
private theorem box12112_4_gram286_checked : box12112_4_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram286_run (by decide +kernel)

def box12112_4_gram282 : Tree 12 := .split 22 0x7285b263b3729172b263b37275327285b263b37275327285b263b3727532b263b372728575327285b173b263 2 3 (31168712773726) box12112_4_gram283 box12112_4_gram286
private theorem box12112_4_gram282_checked : box12112_4_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram280_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram282_run box12112_4_gram282_left_eq box12112_4_gram282_right_eq box12112_4_gram283_checked box12112_4_gram286_checked

def box12112_4_gram280 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-181091730033101) box12112_4_gram281 box12112_4_gram282
private theorem box12112_4_gram280_checked : box12112_4_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram280_run box12112_4_gram280_left_eq box12112_4_gram280_right_eq box12112_4_gram281_checked box12112_4_gram282_checked

def box12112_4_gram272 : Tree 12 := .split 2 0x72832130 3 6 (35262457621391) box12112_4_gram273 box12112_4_gram280
private theorem box12112_4_gram272_checked : box12112_4_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram271_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram272_run box12112_4_gram272_left_eq box12112_4_gram272_right_eq box12112_4_gram273_checked box12112_4_gram280_checked

private def box12112_4_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram271_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram287_run0 : Option (Grid 12) := box12112_4_gram287_run0Rows.map Grid.ofRows
private theorem box12112_4_gram287_run0_eq : (box12112_4_gram271_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram287_run0 := by decide +kernel

private theorem box12112_4_gram287_run : box12112_4_gram271_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram287_run0 :=
  box12112_4_gram287_run0_eq

def box12112_4_gram287 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram287_checked : box12112_4_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram271_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram287_run (by decide +kernel)

def box12112_4_gram271 : Tree 12 := .split 1 0x8652 2 3 (46583895623567) box12112_4_gram272 box12112_4_gram287
theorem box12112_4_gram271_checked : box12112_4_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram270_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram271_run box12112_4_gram271_left_eq box12112_4_gram271_right_eq box12112_4_gram272_checked box12112_4_gram287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
