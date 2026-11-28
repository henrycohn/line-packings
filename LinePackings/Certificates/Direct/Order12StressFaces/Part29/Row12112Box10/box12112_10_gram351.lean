module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram350_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_10_gram351_run0 : Option (Grid 12) := box12112_10_gram351_run0Rows.map Grid.ofRows
private theorem box12112_10_gram351_run0_eq : (box12112_10_gram350_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_10_gram351_run0 := by decide +kernel

private theorem box12112_10_gram351_run : box12112_10_gram350_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_10_gram351_run0 :=
  box12112_10_gram351_run0_eq

private def box12112_10_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram351_run0 0 0 2 3 (47817726452701) false).map Grid.toRows)
private def box12112_10_gram351_left : Option (Grid 12) := box12112_10_gram351_leftRows.map Grid.ofRows
private theorem box12112_10_gram351_left_eq : splitChild? row12112Orientation.signs box12112_10_gram351_run0 0 0 2 3 (47817726452701) false = box12112_10_gram351_left := by decide +kernel

private def box12112_10_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram351_run0 0 0 2 3 (47817726452701) true).map Grid.toRows)
private def box12112_10_gram351_right : Option (Grid 12) := box12112_10_gram351_rightRows.map Grid.ofRows
private theorem box12112_10_gram351_right_eq : splitChild? row12112Orientation.signs box12112_10_gram351_run0 0 0 2 3 (47817726452701) true = box12112_10_gram351_right := by decide +kernel

private def box12112_10_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram351_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_10_gram352_run0 : Option (Grid 12) := box12112_10_gram352_run0Rows.map Grid.ofRows
private theorem box12112_10_gram352_run0_eq : (box12112_10_gram351_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_10_gram352_run0 := by decide +kernel

private theorem box12112_10_gram352_run : box12112_10_gram351_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_10_gram352_run0 :=
  box12112_10_gram352_run0_eq

private def box12112_10_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram352_run0 0 0 3 6 (37516303597493) false).map Grid.toRows)
private def box12112_10_gram352_left : Option (Grid 12) := box12112_10_gram352_leftRows.map Grid.ofRows
private theorem box12112_10_gram352_left_eq : splitChild? row12112Orientation.signs box12112_10_gram352_run0 0 0 3 6 (37516303597493) false = box12112_10_gram352_left := by decide +kernel

private def box12112_10_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram352_run0 0 0 3 6 (37516303597493) true).map Grid.toRows)
private def box12112_10_gram352_right : Option (Grid 12) := box12112_10_gram352_rightRows.map Grid.ofRows
private theorem box12112_10_gram352_right_eq : splitChild? row12112Orientation.signs box12112_10_gram352_run0 0 0 3 6 (37516303597493) true = box12112_10_gram352_right := by decide +kernel

private def box12112_10_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram352_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_10_gram353_run0 : Option (Grid 12) := box12112_10_gram353_run0Rows.map Grid.ofRows
private theorem box12112_10_gram353_run0_eq : (box12112_10_gram352_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_10_gram353_run0 := by decide +kernel

private theorem box12112_10_gram353_run : box12112_10_gram352_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_10_gram353_run0 :=
  box12112_10_gram353_run0_eq

private def box12112_10_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram353_run0 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram353_left : Option (Grid 12) := box12112_10_gram353_leftRows.map Grid.ofRows
private theorem box12112_10_gram353_left_eq : splitChild? row12112Orientation.signs box12112_10_gram353_run0 0 0 2 8 (-182465252328024) false = box12112_10_gram353_left := by decide +kernel

private def box12112_10_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram353_run0 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram353_right : Option (Grid 12) := box12112_10_gram353_rightRows.map Grid.ofRows
private theorem box12112_10_gram353_right_eq : splitChild? row12112Orientation.signs box12112_10_gram353_run0 0 0 2 8 (-182465252328024) true = box12112_10_gram353_right := by decide +kernel

private def box12112_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram353_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram354_run0 : Option (Grid 12) := box12112_10_gram354_run0Rows.map Grid.ofRows
private theorem box12112_10_gram354_run0_eq : (box12112_10_gram353_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram354_run0 := by decide +kernel

private theorem box12112_10_gram354_run : box12112_10_gram353_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram354_run0 :=
  box12112_10_gram354_run0_eq

def box12112_10_gram354 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram354_checked : box12112_10_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram354_run (by decide +kernel)

private def box12112_10_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram353_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_10_gram355_run0 : Option (Grid 12) := box12112_10_gram355_run0Rows.map Grid.ofRows
private theorem box12112_10_gram355_run0_eq : (box12112_10_gram353_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_10_gram355_run0 := by decide +kernel

private theorem box12112_10_gram355_run : box12112_10_gram353_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_10_gram355_run0 :=
  box12112_10_gram355_run0_eq

private def box12112_10_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram355_run0 0 0 2 3 (33400640345193) false).map Grid.toRows)
private def box12112_10_gram355_left : Option (Grid 12) := box12112_10_gram355_leftRows.map Grid.ofRows
private theorem box12112_10_gram355_left_eq : splitChild? row12112Orientation.signs box12112_10_gram355_run0 0 0 2 3 (33400640345193) false = box12112_10_gram355_left := by decide +kernel

private def box12112_10_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram355_run0 0 0 2 3 (33400640345193) true).map Grid.toRows)
private def box12112_10_gram355_right : Option (Grid 12) := box12112_10_gram355_rightRows.map Grid.ofRows
private theorem box12112_10_gram355_right_eq : splitChild? row12112Orientation.signs box12112_10_gram355_run0 0 0 2 3 (33400640345193) true = box12112_10_gram355_right := by decide +kernel

private def box12112_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram355_left.bind (run row12112Orientation.signs 9 0x728575327285b16575324210728351322130))).map Grid.toRows)
private def box12112_10_gram356_run0 : Option (Grid 12) := box12112_10_gram356_run0Rows.map Grid.ofRows
private theorem box12112_10_gram356_run0_eq : (box12112_10_gram355_left.bind (run row12112Orientation.signs 9 0x728575327285b16575324210728351322130)) = box12112_10_gram356_run0 := by decide +kernel

private theorem box12112_10_gram356_run : box12112_10_gram355_left.bind (run row12112Orientation.signs 9 0x728575327285b16575324210728351322130) = box12112_10_gram356_run0 :=
  box12112_10_gram356_run0_eq

private def box12112_10_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram356_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram356_left : Option (Grid 12) := box12112_10_gram356_leftRows.map Grid.ofRows
private theorem box12112_10_gram356_left_eq : splitChild? row12112Orientation.signs box12112_10_gram356_run0 0 0 3 6 (25494626666839) false = box12112_10_gram356_left := by decide +kernel

private def box12112_10_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram356_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram356_right : Option (Grid 12) := box12112_10_gram356_rightRows.map Grid.ofRows
private theorem box12112_10_gram356_right_eq : splitChild? row12112Orientation.signs box12112_10_gram356_run0 0 0 3 6 (25494626666839) true = box12112_10_gram356_right := by decide +kernel

private def box12112_10_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram356_left.bind (run row12112Orientation.signs 18 0xa8b5b832b563b263b372b263b372b263b372b263b372b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_10_gram357_run0 : Option (Grid 12) := box12112_10_gram357_run0Rows.map Grid.ofRows
private theorem box12112_10_gram357_run0_eq : (box12112_10_gram356_left.bind (run row12112Orientation.signs 18 0xa8b5b832b563b263b372b263b372b263b372b263b372b263b372b2635163b37265326132)) = box12112_10_gram357_run0 := by decide +kernel

private theorem box12112_10_gram357_run : box12112_10_gram356_left.bind (run row12112Orientation.signs 18 0xa8b5b832b563b263b372b263b372b263b372b263b372b263b372b2635163b37265326132) = box12112_10_gram357_run0 :=
  box12112_10_gram357_run0_eq

private def box12112_10_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram357_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram357_left : Option (Grid 12) := box12112_10_gram357_leftRows.map Grid.ofRows
private theorem box12112_10_gram357_left_eq : splitChild? row12112Orientation.signs box12112_10_gram357_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram357_left := by decide +kernel

private def box12112_10_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram357_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram357_right : Option (Grid 12) := box12112_10_gram357_rightRows.map Grid.ofRows
private theorem box12112_10_gram357_right_eq : splitChild? row12112Orientation.signs box12112_10_gram357_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram357_right := by decide +kernel

private def box12112_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram357_left.bind (run row12112Orientation.signs 26 0x51bab1a5b5635163b372a172b13271325386a285728575638653a7b2a2b8a8b5a7b5a2857285768375837283b5635382b8328632))).map Grid.toRows)
private def box12112_10_gram358_run0 : Option (Grid 12) := box12112_10_gram358_run0Rows.map Grid.ofRows
private theorem box12112_10_gram358_run0_eq : (box12112_10_gram357_left.bind (run row12112Orientation.signs 26 0x51bab1a5b5635163b372a172b13271325386a285728575638653a7b2a2b8a8b5a7b5a2857285768375837283b5635382b8328632)) = box12112_10_gram358_run0 := by decide +kernel

private theorem box12112_10_gram358_run : box12112_10_gram357_left.bind (run row12112Orientation.signs 26 0x51bab1a5b5635163b372a172b13271325386a285728575638653a7b2a2b8a8b5a7b5a2857285768375837283b5635382b8328632) = box12112_10_gram358_run0 :=
  box12112_10_gram358_run0_eq

def box12112_10_gram358 : Tree 12 := .close 26 0x51bab1a5b5635163b372a172b13271325386a285728575638653a7b2a2b8a8b5a7b5a2857285768375837283b5635382b8328632
private theorem box12112_10_gram358_checked : box12112_10_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram358_run (by decide +kernel)

private def box12112_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram357_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310b26340314310a3b543b2b372a1724251405154baa3b7a7b5a285b563b263b3727532713272855082))).map Grid.toRows)
private def box12112_10_gram359_run0 : Option (Grid 12) := box12112_10_gram359_run0Rows.map Grid.ofRows
private theorem box12112_10_gram359_run0_eq : (box12112_10_gram357_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310b26340314310a3b543b2b372a1724251405154baa3b7a7b5a285b563b263b3727532713272855082)) = box12112_10_gram359_run0 := by decide +kernel

private theorem box12112_10_gram359_run : box12112_10_gram357_right.bind (run row12112Orientation.signs 26 0xb1a4b432b132a132a3414310b26340314310a3b543b2b372a1724251405154baa3b7a7b5a285b563b263b3727532713272855082) = box12112_10_gram359_run0 :=
  box12112_10_gram359_run0_eq

def box12112_10_gram359 : Tree 12 := .close 26 0xb1a4b432b132a132a3414310b26340314310a3b543b2b372a1724251405154baa3b7a7b5a285b563b263b3727532713272855082
private theorem box12112_10_gram359_checked : box12112_10_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram359_run (by decide +kernel)

def box12112_10_gram357 : Tree 12 := .split 18 0xa8b5b832b563b263b372b263b372b263b372b263b372b263b372b2635163b37265326132 2 8 (-170787988178714) box12112_10_gram358 box12112_10_gram359
private theorem box12112_10_gram357_checked : box12112_10_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram357_run box12112_10_gram357_left_eq box12112_10_gram357_right_eq box12112_10_gram358_checked box12112_10_gram359_checked

private def box12112_10_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram356_right.bind (run row12112Orientation.signs 17 0xb563b263b372a8b5b563b263b372b263b372b832b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_10_gram360_run0 : Option (Grid 12) := box12112_10_gram360_run0Rows.map Grid.ofRows
private theorem box12112_10_gram360_run0_eq : (box12112_10_gram356_right.bind (run row12112Orientation.signs 17 0xb563b263b372a8b5b563b263b372b263b372b832b263b372b2635163b37265326132)) = box12112_10_gram360_run0 := by decide +kernel

private theorem box12112_10_gram360_run : box12112_10_gram356_right.bind (run row12112Orientation.signs 17 0xb563b263b372a8b5b563b263b372b263b372b832b263b372b2635163b37265326132) = box12112_10_gram360_run0 :=
  box12112_10_gram360_run0_eq

private def box12112_10_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram360_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram360_left : Option (Grid 12) := box12112_10_gram360_leftRows.map Grid.ofRows
private theorem box12112_10_gram360_left_eq : splitChild? row12112Orientation.signs box12112_10_gram360_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram360_left := by decide +kernel

private def box12112_10_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram360_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram360_right : Option (Grid 12) := box12112_10_gram360_rightRows.map Grid.ofRows
private theorem box12112_10_gram360_right_eq : splitChild? row12112Orientation.signs box12112_10_gram360_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram360_right := by decide +kernel

private def box12112_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram360_left.bind (run row12112Orientation.signs 23 0x51bab1a5a172b1327132a2857285b56375635163a7b276b2b3725386a8b5a7b5a2857283b56386535382b8328632))).map Grid.toRows)
private def box12112_10_gram361_run0 : Option (Grid 12) := box12112_10_gram361_run0Rows.map Grid.ofRows
private theorem box12112_10_gram361_run0_eq : (box12112_10_gram360_left.bind (run row12112Orientation.signs 23 0x51bab1a5a172b1327132a2857285b56375635163a7b276b2b3725386a8b5a7b5a2857283b56386535382b8328632)) = box12112_10_gram361_run0 := by decide +kernel

private theorem box12112_10_gram361_run : box12112_10_gram360_left.bind (run row12112Orientation.signs 23 0x51bab1a5a172b1327132a2857285b56375635163a7b276b2b3725386a8b5a7b5a2857283b56386535382b8328632) = box12112_10_gram361_run0 :=
  box12112_10_gram361_run0_eq

def box12112_10_gram361 : Tree 12 := .close 23 0x51bab1a5a172b1327132a2857285b56375635163a7b276b2b3725386a8b5a7b5a2857283b56386535382b8328632
private theorem box12112_10_gram361_checked : box12112_10_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram360_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram361_run (by decide +kernel)

private def box12112_10_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram360_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a172b1327132a2b8a8b5a285b563b263a7b2b372b832a8b5a7b5a2857285b873b563b263b3727532a8b57285b832))).map Grid.toRows)
private def box12112_10_gram362_run0 : Option (Grid 12) := box12112_10_gram362_run0Rows.map Grid.ofRows
private theorem box12112_10_gram362_run0_eq : (box12112_10_gram360_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a172b1327132a2b8a8b5a285b563b263a7b2b372b832a8b5a7b5a2857285b873b563b263b3727532a8b57285b832)) = box12112_10_gram362_run0 := by decide +kernel

private theorem box12112_10_gram362_run : box12112_10_gram360_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a172b1327132a2b8a8b5a285b563b263a7b2b372b832a8b5a7b5a2857285b873b563b263b3727532a8b57285b832) = box12112_10_gram362_run0 :=
  box12112_10_gram362_run0_eq

def box12112_10_gram362 : Tree 12 := .close 27 0x51bab1a5b563b372a172b1327132a2b8a8b5a285b563b263a7b2b372b832a8b5a7b5a2857285b873b563b263b3727532a8b57285b832
private theorem box12112_10_gram362_checked : box12112_10_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram360_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram362_run (by decide +kernel)

def box12112_10_gram360 : Tree 12 := .split 17 0xb563b263b372a8b5b563b263b372b263b372b832b263b372b2635163b37265326132 2 8 (-170787988178714) box12112_10_gram361 box12112_10_gram362
private theorem box12112_10_gram360_checked : box12112_10_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram356_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram360_run box12112_10_gram360_left_eq box12112_10_gram360_right_eq box12112_10_gram361_checked box12112_10_gram362_checked

def box12112_10_gram356 : Tree 12 := .split 9 0x728575327285b16575324210728351322130 3 6 (25494626666839) box12112_10_gram357 box12112_10_gram360
private theorem box12112_10_gram356_checked : box12112_10_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram356_run box12112_10_gram356_left_eq box12112_10_gram356_right_eq box12112_10_gram357_checked box12112_10_gram360_checked

private def box12112_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram355_right.bind (run row12112Orientation.signs 32 0x805151bab1a5a194b563b372b172a1727132a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130))).map Grid.toRows)
private def box12112_10_gram363_run0 : Option (Grid 12) := box12112_10_gram363_run0Rows.map Grid.ofRows
private theorem box12112_10_gram363_run0_eq : (box12112_10_gram355_right.bind (run row12112Orientation.signs 32 0x805151bab1a5a194b563b372b172a1727132a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130)) = box12112_10_gram363_run0 := by decide +kernel

private def box12112_10_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram363_run0.bind (run row12112Orientation.signs 11 0x805151bab1a5a194b563b372b172a1727132a251a941))).map Grid.toRows)
private def box12112_10_gram363_run32 : Option (Grid 12) := box12112_10_gram363_run32Rows.map Grid.ofRows
private theorem box12112_10_gram363_run32_eq : (box12112_10_gram363_run0.bind (run row12112Orientation.signs 11 0x805151bab1a5a194b563b372b172a1727132a251a941)) = box12112_10_gram363_run32 := by decide +kernel

private theorem box12112_10_gram363_run : box12112_10_gram355_right.bind (run row12112Orientation.signs 43 0x805151bab1a5a194b563b372b172a1727132a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130) = box12112_10_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x805151bab1a5a194b563b372b172a1727132a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130 box12112_10_gram363_run0_eq (box12112_10_gram363_run32_eq)

def box12112_10_gram363 : Tree 12 := .close 43 0x805151bab1a5a194b563b372b172a1727132a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b832763281326132513292712130
private theorem box12112_10_gram363_checked : box12112_10_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram363_run (by decide +kernel)

def box12112_10_gram355 : Tree 12 := .split 4 0x7285756376838632 2 3 (33400640345193) box12112_10_gram356 box12112_10_gram363
private theorem box12112_10_gram355_checked : box12112_10_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram355_run box12112_10_gram355_left_eq box12112_10_gram355_right_eq box12112_10_gram356_checked box12112_10_gram363_checked

def box12112_10_gram353 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-182465252328024) box12112_10_gram354 box12112_10_gram355
private theorem box12112_10_gram353_checked : box12112_10_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram353_run box12112_10_gram353_left_eq box12112_10_gram353_right_eq box12112_10_gram354_checked box12112_10_gram355_checked

private def box12112_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram352_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_10_gram364_run0 : Option (Grid 12) := box12112_10_gram364_run0Rows.map Grid.ofRows
private theorem box12112_10_gram364_run0_eq : (box12112_10_gram352_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_10_gram364_run0 := by decide +kernel

private theorem box12112_10_gram364_run : box12112_10_gram352_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_10_gram364_run0 :=
  box12112_10_gram364_run0_eq

private def box12112_10_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram364_run0 0 0 2 8 (-182465252328024) false).map Grid.toRows)
private def box12112_10_gram364_left : Option (Grid 12) := box12112_10_gram364_leftRows.map Grid.ofRows
private theorem box12112_10_gram364_left_eq : splitChild? row12112Orientation.signs box12112_10_gram364_run0 0 0 2 8 (-182465252328024) false = box12112_10_gram364_left := by decide +kernel

private def box12112_10_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram364_run0 0 0 2 8 (-182465252328024) true).map Grid.toRows)
private def box12112_10_gram364_right : Option (Grid 12) := box12112_10_gram364_rightRows.map Grid.ofRows
private theorem box12112_10_gram364_right_eq : splitChild? row12112Orientation.signs box12112_10_gram364_run0 0 0 2 8 (-182465252328024) true = box12112_10_gram364_right := by decide +kernel

private def box12112_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram364_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_10_gram365_run0 : Option (Grid 12) := box12112_10_gram365_run0Rows.map Grid.ofRows
private theorem box12112_10_gram365_run0_eq : (box12112_10_gram364_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_10_gram365_run0 := by decide +kernel

private theorem box12112_10_gram365_run : box12112_10_gram364_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_10_gram365_run0 :=
  box12112_10_gram365_run0_eq

def box12112_10_gram365 : Tree 12 := .close 1 0x8120
private theorem box12112_10_gram365_checked : box12112_10_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram365_run (by decide +kernel)

private def box12112_10_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram364_right.bind (run row12112Orientation.signs 16 0xb263b3727285b173b263b37275327285b263b37275327285b2637532a2857285))).map Grid.toRows)
private def box12112_10_gram366_run0 : Option (Grid 12) := box12112_10_gram366_run0Rows.map Grid.ofRows
private theorem box12112_10_gram366_run0_eq : (box12112_10_gram364_right.bind (run row12112Orientation.signs 16 0xb263b3727285b173b263b37275327285b263b37275327285b2637532a2857285)) = box12112_10_gram366_run0 := by decide +kernel

private theorem box12112_10_gram366_run : box12112_10_gram364_right.bind (run row12112Orientation.signs 16 0xb263b3727285b173b263b37275327285b263b37275327285b2637532a2857285) = box12112_10_gram366_run0 :=
  box12112_10_gram366_run0_eq

private def box12112_10_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram366_run0 0 0 2 3 (33400640345193) false).map Grid.toRows)
private def box12112_10_gram366_left : Option (Grid 12) := box12112_10_gram366_leftRows.map Grid.ofRows
private theorem box12112_10_gram366_left_eq : splitChild? row12112Orientation.signs box12112_10_gram366_run0 0 0 2 3 (33400640345193) false = box12112_10_gram366_left := by decide +kernel

private def box12112_10_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram366_run0 0 0 2 3 (33400640345193) true).map Grid.toRows)
private def box12112_10_gram366_right : Option (Grid 12) := box12112_10_gram366_rightRows.map Grid.ofRows
private theorem box12112_10_gram366_right_eq : splitChild? row12112Orientation.signs box12112_10_gram366_run0 0 0 2 3 (33400640345193) true = box12112_10_gram366_right := by decide +kernel

private def box12112_10_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram366_left.bind (run row12112Orientation.signs 20 0xa285b26376b2b372a8b57285b873b563b263b3727532421072857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_10_gram367_run0 : Option (Grid 12) := box12112_10_gram367_run0Rows.map Grid.ofRows
private theorem box12112_10_gram367_run0_eq : (box12112_10_gram366_left.bind (run row12112Orientation.signs 20 0xa285b26376b2b372a8b57285b873b563b263b3727532421072857283b263b3727532653251322130)) = box12112_10_gram367_run0 := by decide +kernel

private theorem box12112_10_gram367_run : box12112_10_gram366_left.bind (run row12112Orientation.signs 20 0xa285b26376b2b372a8b57285b873b563b263b3727532421072857283b263b3727532653251322130) = box12112_10_gram367_run0 :=
  box12112_10_gram367_run0_eq

private def box12112_10_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram367_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram367_left : Option (Grid 12) := box12112_10_gram367_leftRows.map Grid.ofRows
private theorem box12112_10_gram367_left_eq : splitChild? row12112Orientation.signs box12112_10_gram367_run0 0 0 3 6 (49537980528146) false = box12112_10_gram367_left := by decide +kernel

private def box12112_10_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram367_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram367_right : Option (Grid 12) := box12112_10_gram367_rightRows.map Grid.ofRows
private theorem box12112_10_gram367_right_eq : splitChild? row12112Orientation.signs box12112_10_gram367_run0 0 0 3 6 (49537980528146) true = box12112_10_gram367_right := by decide +kernel

private def box12112_10_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram367_left.bind (run row12112Orientation.signs 20 0xb263b372425154baa8b57285b5637563b26376b2b37272857563b26376b2b372b263516365326132))).map Grid.toRows)
private def box12112_10_gram368_run0 : Option (Grid 12) := box12112_10_gram368_run0Rows.map Grid.ofRows
private theorem box12112_10_gram368_run0_eq : (box12112_10_gram367_left.bind (run row12112Orientation.signs 20 0xb263b372425154baa8b57285b5637563b26376b2b37272857563b26376b2b372b263516365326132)) = box12112_10_gram368_run0 := by decide +kernel

private theorem box12112_10_gram368_run : box12112_10_gram367_left.bind (run row12112Orientation.signs 20 0xb263b372425154baa8b57285b5637563b26376b2b37272857563b26376b2b372b263516365326132) = box12112_10_gram368_run0 :=
  box12112_10_gram368_run0_eq

private def box12112_10_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram368_run0 0 0 2 8 (-170787988178714) false).map Grid.toRows)
private def box12112_10_gram368_left : Option (Grid 12) := box12112_10_gram368_leftRows.map Grid.ofRows
private theorem box12112_10_gram368_left_eq : splitChild? row12112Orientation.signs box12112_10_gram368_run0 0 0 2 8 (-170787988178714) false = box12112_10_gram368_left := by decide +kernel

private def box12112_10_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram368_run0 0 0 2 8 (-170787988178714) true).map Grid.toRows)
private def box12112_10_gram368_right : Option (Grid 12) := box12112_10_gram368_rightRows.map Grid.ofRows
private theorem box12112_10_gram368_right_eq : splitChild? row12112Orientation.signs box12112_10_gram368_run0 0 0 2 8 (-170787988178714) true = box12112_10_gram368_right := by decide +kernel

private def box12112_10_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram368_left.bind (run row12112Orientation.signs 20 0x51bab1a5b5635163a172b1327132a7b2a2b85386a8b5a7b5a28572857583728386535382b8328632))).map Grid.toRows)
private def box12112_10_gram369_run0 : Option (Grid 12) := box12112_10_gram369_run0Rows.map Grid.ofRows
private theorem box12112_10_gram369_run0_eq : (box12112_10_gram368_left.bind (run row12112Orientation.signs 20 0x51bab1a5b5635163a172b1327132a7b2a2b85386a8b5a7b5a28572857583728386535382b8328632)) = box12112_10_gram369_run0 := by decide +kernel

private theorem box12112_10_gram369_run : box12112_10_gram368_left.bind (run row12112Orientation.signs 20 0x51bab1a5b5635163a172b1327132a7b2a2b85386a8b5a7b5a28572857583728386535382b8328632) = box12112_10_gram369_run0 :=
  box12112_10_gram369_run0_eq

def box12112_10_gram369 : Tree 12 := .close 20 0x51bab1a5b5635163a172b1327132a7b2a2b85386a8b5a7b5a28572857583728386535382b8328632
private theorem box12112_10_gram369_checked : box12112_10_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram369_run (by decide +kernel)

private def box12112_10_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram368_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372a172b432b13271324251431054baa285b263a7b2b372b362b43240314310a8b5a7b5a2857285b5637563b26376b243b2b3724051a8b572855082b832))).map Grid.toRows)
private def box12112_10_gram370_run0 : Option (Grid 12) := box12112_10_gram370_run0Rows.map Grid.ofRows
private theorem box12112_10_gram370_run0_eq : (box12112_10_gram368_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372a172b432b13271324251431054baa285b263a7b2b372b362b43240314310a8b5a7b5a2857285b5637563b26376b243b2b3724051a8b572855082b832)) = box12112_10_gram370_run0 := by decide +kernel

private def box12112_10_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram370_run0.bind (run row12112Orientation.signs 2 0x51bab1a4))).map Grid.toRows)
private def box12112_10_gram370_run32 : Option (Grid 12) := box12112_10_gram370_run32Rows.map Grid.ofRows
private theorem box12112_10_gram370_run32_eq : (box12112_10_gram370_run0.bind (run row12112Orientation.signs 2 0x51bab1a4)) = box12112_10_gram370_run32 := by decide +kernel

private theorem box12112_10_gram370_run : box12112_10_gram368_right.bind (run row12112Orientation.signs 34 0x51bab1a4b563b372a172b432b13271324251431054baa285b263a7b2b372b362b43240314310a8b5a7b5a2857285b5637563b26376b243b2b3724051a8b572855082b832) = box12112_10_gram370_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51bab1a4b563b372a172b432b13271324251431054baa285b263a7b2b372b362b43240314310a8b5a7b5a2857285b5637563b26376b243b2b3724051a8b572855082b832 box12112_10_gram370_run0_eq (box12112_10_gram370_run32_eq)

def box12112_10_gram370 : Tree 12 := .close 34 0x51bab1a4b563b372a172b432b13271324251431054baa285b263a7b2b372b362b43240314310a8b5a7b5a2857285b5637563b26376b243b2b3724051a8b572855082b832
private theorem box12112_10_gram370_checked : box12112_10_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram370_run (by decide +kernel)

def box12112_10_gram368 : Tree 12 := .split 20 0xb263b372425154baa8b57285b5637563b26376b2b37272857563b26376b2b372b263516365326132 2 8 (-170787988178714) box12112_10_gram369 box12112_10_gram370
private theorem box12112_10_gram368_checked : box12112_10_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram368_run box12112_10_gram368_left_eq box12112_10_gram368_right_eq box12112_10_gram369_checked box12112_10_gram370_checked

private def box12112_10_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram367_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132))).map Grid.toRows)
private def box12112_10_gram371_run0 : Option (Grid 12) := box12112_10_gram371_run0Rows.map Grid.ofRows
private theorem box12112_10_gram371_run0_eq : (box12112_10_gram367_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132)) = box12112_10_gram371_run0 := by decide +kernel

private def box12112_10_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram371_run0.bind (run row12112Orientation.signs 3 0x51bab1a5b563))).map Grid.toRows)
private def box12112_10_gram371_run32 : Option (Grid 12) := box12112_10_gram371_run32Rows.map Grid.ofRows
private theorem box12112_10_gram371_run32_eq : (box12112_10_gram371_run0.bind (run row12112Orientation.signs 3 0x51bab1a5b563)) = box12112_10_gram371_run32 := by decide +kernel

private theorem box12112_10_gram371_run : box12112_10_gram367_right.bind (run row12112Orientation.signs 35 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132) = box12112_10_gram371_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132 box12112_10_gram371_run0_eq (box12112_10_gram371_run32_eq)

def box12112_10_gram371 : Tree 12 := .close 35 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132
private theorem box12112_10_gram371_checked : box12112_10_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram367_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram371_run (by decide +kernel)

def box12112_10_gram367 : Tree 12 := .split 20 0xa285b26376b2b372a8b57285b873b563b263b3727532421072857283b263b3727532653251322130 3 6 (49537980528146) box12112_10_gram368 box12112_10_gram371
private theorem box12112_10_gram367_checked : box12112_10_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram367_run box12112_10_gram367_left_eq box12112_10_gram367_right_eq box12112_10_gram368_checked box12112_10_gram371_checked

private def box12112_10_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram366_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b372a17275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_10_gram372_run0 : Option (Grid 12) := box12112_10_gram372_run0Rows.map Grid.ofRows
private theorem box12112_10_gram372_run0_eq : (box12112_10_gram366_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b372a17275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130)) = box12112_10_gram372_run0 := by decide +kernel

private def box12112_10_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram372_run0.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7))).map Grid.toRows)
private def box12112_10_gram372_run32 : Option (Grid 12) := box12112_10_gram372_run32Rows.map Grid.ofRows
private theorem box12112_10_gram372_run32_eq : (box12112_10_gram372_run0.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7)) = box12112_10_gram372_run32 := by decide +kernel

private theorem box12112_10_gram372_run : box12112_10_gram366_right.bind (run row12112Orientation.signs 44 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b372a17275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130) = box12112_10_gram372_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b372a17275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130 box12112_10_gram372_run0_eq (box12112_10_gram372_run32_eq)

def box12112_10_gram372 : Tree 12 := .close 44 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b372a17275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130
private theorem box12112_10_gram372_checked : box12112_10_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram372_run (by decide +kernel)

def box12112_10_gram366 : Tree 12 := .split 16 0xb263b3727285b173b263b37275327285b263b37275327285b2637532a2857285 2 3 (33400640345193) box12112_10_gram367 box12112_10_gram372
private theorem box12112_10_gram366_checked : box12112_10_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram366_run box12112_10_gram366_left_eq box12112_10_gram366_right_eq box12112_10_gram367_checked box12112_10_gram372_checked

def box12112_10_gram364 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182465252328024) box12112_10_gram365 box12112_10_gram366
private theorem box12112_10_gram364_checked : box12112_10_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram364_run box12112_10_gram364_left_eq box12112_10_gram364_right_eq box12112_10_gram365_checked box12112_10_gram366_checked

def box12112_10_gram352 : Tree 12 := .split 2 0x72832130 3 6 (37516303597493) box12112_10_gram353 box12112_10_gram364
private theorem box12112_10_gram352_checked : box12112_10_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram352_run box12112_10_gram352_left_eq box12112_10_gram352_right_eq box12112_10_gram353_checked box12112_10_gram364_checked

private def box12112_10_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram351_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram373_run0 : Option (Grid 12) := box12112_10_gram373_run0Rows.map Grid.ofRows
private theorem box12112_10_gram373_run0_eq : (box12112_10_gram351_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram373_run0 := by decide +kernel

private theorem box12112_10_gram373_run : box12112_10_gram351_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram373_run0 :=
  box12112_10_gram373_run0_eq

def box12112_10_gram373 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram373_checked : box12112_10_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram373_run (by decide +kernel)

def box12112_10_gram351 : Tree 12 := .split 1 0x8652 2 3 (47817726452701) box12112_10_gram352 box12112_10_gram373
theorem box12112_10_gram351_checked : box12112_10_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram351_run box12112_10_gram351_left_eq box12112_10_gram351_right_eq box12112_10_gram352_checked box12112_10_gram373_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
