module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_1_gram266_run : box12112_1_gram248_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram248_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram248_right

private def box12112_1_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram248_right 0 0 2 3 (45718393557831) false).map Grid.toRows)
private def box12112_1_gram266_left : Option (Grid 12) := box12112_1_gram266_leftRows.map Grid.ofRows
private theorem box12112_1_gram266_left_eq : splitChild? row12112Orientation.signs box12112_1_gram248_right 0 0 2 3 (45718393557831) false = box12112_1_gram266_left := by decide +kernel

private def box12112_1_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram248_right 0 0 2 3 (45718393557831) true).map Grid.toRows)
private def box12112_1_gram266_right : Option (Grid 12) := box12112_1_gram266_rightRows.map Grid.ofRows
private theorem box12112_1_gram266_right_eq : splitChild? row12112Orientation.signs box12112_1_gram248_right 0 0 2 3 (45718393557831) true = box12112_1_gram266_right := by decide +kernel

private def box12112_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram266_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_1_gram267_run0 : Option (Grid 12) := box12112_1_gram267_run0Rows.map Grid.ofRows
private theorem box12112_1_gram267_run0_eq : (box12112_1_gram266_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_1_gram267_run0 := by decide +kernel

private theorem box12112_1_gram267_run : box12112_1_gram266_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_1_gram267_run0 :=
  box12112_1_gram267_run0_eq

private def box12112_1_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram267_run0 0 0 3 6 (34148023756720) false).map Grid.toRows)
private def box12112_1_gram267_left : Option (Grid 12) := box12112_1_gram267_leftRows.map Grid.ofRows
private theorem box12112_1_gram267_left_eq : splitChild? row12112Orientation.signs box12112_1_gram267_run0 0 0 3 6 (34148023756720) false = box12112_1_gram267_left := by decide +kernel

private def box12112_1_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram267_run0 0 0 3 6 (34148023756720) true).map Grid.toRows)
private def box12112_1_gram267_right : Option (Grid 12) := box12112_1_gram267_rightRows.map Grid.ofRows
private theorem box12112_1_gram267_right_eq : splitChild? row12112Orientation.signs box12112_1_gram267_run0 0 0 3 6 (34148023756720) true = box12112_1_gram267_right := by decide +kernel

private def box12112_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram267_left.bind (run row12112Orientation.signs 8 0x728575637683b2635163516265326132))).map Grid.toRows)
private def box12112_1_gram268_run0 : Option (Grid 12) := box12112_1_gram268_run0Rows.map Grid.ofRows
private theorem box12112_1_gram268_run0_eq : (box12112_1_gram267_left.bind (run row12112Orientation.signs 8 0x728575637683b2635163516265326132)) = box12112_1_gram268_run0 := by decide +kernel

private theorem box12112_1_gram268_run : box12112_1_gram267_left.bind (run row12112Orientation.signs 8 0x728575637683b2635163516265326132) = box12112_1_gram268_run0 :=
  box12112_1_gram268_run0_eq

private def box12112_1_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram268_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram268_left : Option (Grid 12) := box12112_1_gram268_leftRows.map Grid.ofRows
private theorem box12112_1_gram268_left_eq : splitChild? row12112Orientation.signs box12112_1_gram268_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram268_left := by decide +kernel

private def box12112_1_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram268_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram268_right : Option (Grid 12) := box12112_1_gram268_rightRows.map Grid.ofRows
private theorem box12112_1_gram268_right_eq : splitChild? row12112Orientation.signs box12112_1_gram268_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram268_right := by decide +kernel

private theorem box12112_1_gram269_run : box12112_1_gram268_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram268_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram268_left

private def box12112_1_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram268_left 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram269_left : Option (Grid 12) := box12112_1_gram269_leftRows.map Grid.ofRows
private theorem box12112_1_gram269_left_eq : splitChild? row12112Orientation.signs box12112_1_gram268_left 0 0 2 3 (29931728633646) false = box12112_1_gram269_left := by decide +kernel

private def box12112_1_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram268_left 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram269_right : Option (Grid 12) := box12112_1_gram269_rightRows.map Grid.ofRows
private theorem box12112_1_gram269_right_eq : splitChild? row12112Orientation.signs box12112_1_gram268_left 0 0 2 3 (29931728633646) true = box12112_1_gram269_right := by decide +kernel

private def box12112_1_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram269_left.bind (run row12112Orientation.signs 32 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b5637563b0635063a6b243b2b372a052b832753265328132425154baa3b7538676b3b563b2638163b372863242107283b26351635063865265326132513260322130))).map Grid.toRows)
private def box12112_1_gram270_run0 : Option (Grid 12) := box12112_1_gram270_run0Rows.map Grid.ofRows
private theorem box12112_1_gram270_run0_eq : (box12112_1_gram269_left.bind (run row12112Orientation.signs 32 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b5637563b0635063a6b243b2b372a052b832753265328132425154baa3b7538676b3b563b2638163b372863242107283b26351635063865265326132513260322130)) = box12112_1_gram270_run0 := by decide +kernel

private def box12112_1_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram270_run0.bind (run row12112Orientation.signs 16 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b563))).map Grid.toRows)
private def box12112_1_gram270_run32 : Option (Grid 12) := box12112_1_gram270_run32Rows.map Grid.ofRows
private theorem box12112_1_gram270_run32_eq : (box12112_1_gram270_run0.bind (run row12112Orientation.signs 16 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b563)) = box12112_1_gram270_run32 := by decide +kernel

private theorem box12112_1_gram270_run : box12112_1_gram269_left.bind (run row12112Orientation.signs 48 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b5637563b0635063a6b243b2b372a052b832753265328132425154baa3b7538676b3b563b2638163b372863242107283b26351635063865265326132513260322130) = box12112_1_gram270_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b5637563b0635063a6b243b2b372a052b832753265328132425154baa3b7538676b3b563b2638163b372863242107283b26351635063865265326132513260322130 box12112_1_gram270_run0_eq (box12112_1_gram270_run32_eq)

def box12112_1_gram270 : Tree 12 := .close 48 0x10a3a352a052a132a341a231a310a2b8a0b8a187a086a8b5a7b5a3b5b873b5637563b0635063a6b243b2b372a052b832753265328132425154baa3b7538676b3b563b2638163b372863242107283b26351635063865265326132513260322130
private theorem box12112_1_gram270_checked : box12112_1_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram270_run (by decide +kernel)

private def box12112_1_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram269_right.bind (run row12112Orientation.signs 28 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b1327283b263b3727285b263b37275327132728575327521728575217283b16251322130))).map Grid.toRows)
private def box12112_1_gram271_run0 : Option (Grid 12) := box12112_1_gram271_run0Rows.map Grid.ofRows
private theorem box12112_1_gram271_run0_eq : (box12112_1_gram269_right.bind (run row12112Orientation.signs 28 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b1327283b263b3727285b263b37275327132728575327521728575217283b16251322130)) = box12112_1_gram271_run0 := by decide +kernel

private theorem box12112_1_gram271_run : box12112_1_gram269_right.bind (run row12112Orientation.signs 28 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b1327283b263b3727285b263b37275327132728575327521728575217283b16251322130) = box12112_1_gram271_run0 :=
  box12112_1_gram271_run0_eq

def box12112_1_gram271 : Tree 12 := .close 28 0xb1a5a152b132a2b1b1a5a194b563b263b3729172b1327283b263b3727285b263b37275327132728575327521728575217283b16251322130
private theorem box12112_1_gram271_checked : box12112_1_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram269_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram271_run (by decide +kernel)

def box12112_1_gram269 : Tree 12 := .split 0 0x0 2 3 (29931728633646) box12112_1_gram270 box12112_1_gram271
private theorem box12112_1_gram269_checked : box12112_1_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram268_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram269_run box12112_1_gram269_left_eq box12112_1_gram269_right_eq box12112_1_gram270_checked box12112_1_gram271_checked

private def box12112_1_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram268_right.bind (run row12112Orientation.signs 32 0x51baa187a7b5b1a5b5637563b387a187a8b5a7b576b3b873b863b563756375326532b13281325132b387538676b3b873b173b863b2638163b372863272838652))).map Grid.toRows)
private def box12112_1_gram272_run0 : Option (Grid 12) := box12112_1_gram272_run0Rows.map Grid.ofRows
private theorem box12112_1_gram272_run0_eq : (box12112_1_gram268_right.bind (run row12112Orientation.signs 32 0x51baa187a7b5b1a5b5637563b387a187a8b5a7b576b3b873b863b563756375326532b13281325132b387538676b3b873b173b863b2638163b372863272838652)) = box12112_1_gram272_run0 := by decide +kernel

private theorem box12112_1_gram272_run : box12112_1_gram268_right.bind (run row12112Orientation.signs 32 0x51baa187a7b5b1a5b5637563b387a187a8b5a7b576b3b873b863b563756375326532b13281325132b387538676b3b873b173b863b2638163b372863272838652) = box12112_1_gram272_run0 :=
  box12112_1_gram272_run0_eq

def box12112_1_gram272 : Tree 12 := .close 32 0x51baa187a7b5b1a5b5637563b387a187a8b5a7b576b3b873b863b563756375326532b13281325132b387538676b3b873b173b863b2638163b372863272838652
private theorem box12112_1_gram272_checked : box12112_1_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram272_run (by decide +kernel)

def box12112_1_gram268 : Tree 12 := .split 8 0x728575637683b2635163516265326132 2 8 (-132902723294452) box12112_1_gram269 box12112_1_gram272
private theorem box12112_1_gram268_checked : box12112_1_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram267_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram268_run box12112_1_gram268_left_eq box12112_1_gram268_right_eq box12112_1_gram269_checked box12112_1_gram272_checked

private def box12112_1_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram267_right.bind (run row12112Orientation.signs 8 0xb1737563728576837563516265326132))).map Grid.toRows)
private def box12112_1_gram273_run0 : Option (Grid 12) := box12112_1_gram273_run0Rows.map Grid.ofRows
private theorem box12112_1_gram273_run0_eq : (box12112_1_gram267_right.bind (run row12112Orientation.signs 8 0xb1737563728576837563516265326132)) = box12112_1_gram273_run0 := by decide +kernel

private theorem box12112_1_gram273_run : box12112_1_gram267_right.bind (run row12112Orientation.signs 8 0xb1737563728576837563516265326132) = box12112_1_gram273_run0 :=
  box12112_1_gram273_run0_eq

private def box12112_1_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram273_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram273_left : Option (Grid 12) := box12112_1_gram273_leftRows.map Grid.ofRows
private theorem box12112_1_gram273_left_eq : splitChild? row12112Orientation.signs box12112_1_gram273_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram273_left := by decide +kernel

private def box12112_1_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram273_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram273_right : Option (Grid 12) := box12112_1_gram273_rightRows.map Grid.ofRows
private theorem box12112_1_gram273_right_eq : splitChild? row12112Orientation.signs box12112_1_gram273_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram273_right := by decide +kernel

private def box12112_1_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram273_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b37272857283b263))).map Grid.toRows)
private def box12112_1_gram274_run0 : Option (Grid 12) := box12112_1_gram274_run0Rows.map Grid.ofRows
private theorem box12112_1_gram274_run0_eq : (box12112_1_gram273_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b37272857283b263)) = box12112_1_gram274_run0 := by decide +kernel

private theorem box12112_1_gram274_run : box12112_1_gram273_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b37272857283b263) = box12112_1_gram274_run0 :=
  box12112_1_gram274_run0_eq

private def box12112_1_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram274_run0 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram274_left : Option (Grid 12) := box12112_1_gram274_leftRows.map Grid.ofRows
private theorem box12112_1_gram274_left_eq : splitChild? row12112Orientation.signs box12112_1_gram274_run0 0 0 2 3 (29931728633646) false = box12112_1_gram274_left := by decide +kernel

private def box12112_1_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram274_run0 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram274_right : Option (Grid 12) := box12112_1_gram274_rightRows.map Grid.ofRows
private theorem box12112_1_gram274_right_eq : splitChild? row12112Orientation.signs box12112_1_gram274_run0 0 0 2 3 (29931728633646) true = box12112_1_gram274_right := by decide +kernel

private def box12112_1_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram274_left.bind (run row12112Orientation.signs 32 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a28586b382b380b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b263b372b362b0628652b83265326132603250322130))).map Grid.toRows)
private def box12112_1_gram275_run0 : Option (Grid 12) := box12112_1_gram275_run0Rows.map Grid.ofRows
private theorem box12112_1_gram275_run0_eq : (box12112_1_gram274_left.bind (run row12112Orientation.signs 32 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a28586b382b380b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b263b372b362b0628652b83265326132603250322130)) = box12112_1_gram275_run0 := by decide +kernel

private def box12112_1_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram275_run0.bind (run row12112Orientation.signs 14 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a285))).map Grid.toRows)
private def box12112_1_gram275_run32 : Option (Grid 12) := box12112_1_gram275_run32Rows.map Grid.ofRows
private theorem box12112_1_gram275_run32_eq : (box12112_1_gram275_run0.bind (run row12112Orientation.signs 14 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a285)) = box12112_1_gram275_run32 := by decide +kernel

private theorem box12112_1_gram275_run : box12112_1_gram274_left.bind (run row12112Orientation.signs 46 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a28586b382b380b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b263b372b362b0628652b83265326132603250322130) = box12112_1_gram275_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a28586b382b380b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b263b372b362b0628652b83265326132603250322130 box12112_1_gram275_run0_eq (box12112_1_gram275_run32_eq)

def box12112_1_gram275 : Tree 12 := .close 46 0x21a3a352a132a231a1802130a3b832b8a0b8a3865386a186a8b5a28586b382b380b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b263b372b362b0628652b83265326132603250322130
private theorem box12112_1_gram275_checked : box12112_1_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram275_run (by decide +kernel)

private def box12112_1_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram274_right.bind (run row12112Orientation.signs 27 0xb1a5a194b563b3729172a152b1327132a2b1b1a5a1947283b563b263b3729172b13271327285b263b372753272857283753251322130))).map Grid.toRows)
private def box12112_1_gram276_run0 : Option (Grid 12) := box12112_1_gram276_run0Rows.map Grid.ofRows
private theorem box12112_1_gram276_run0_eq : (box12112_1_gram274_right.bind (run row12112Orientation.signs 27 0xb1a5a194b563b3729172a152b1327132a2b1b1a5a1947283b563b263b3729172b13271327285b263b372753272857283753251322130)) = box12112_1_gram276_run0 := by decide +kernel

private theorem box12112_1_gram276_run : box12112_1_gram274_right.bind (run row12112Orientation.signs 27 0xb1a5a194b563b3729172a152b1327132a2b1b1a5a1947283b563b263b3729172b13271327285b263b372753272857283753251322130) = box12112_1_gram276_run0 :=
  box12112_1_gram276_run0_eq

def box12112_1_gram276 : Tree 12 := .close 27 0xb1a5a194b563b3729172a152b1327132a2b1b1a5a1947283b563b263b3729172b13271327285b263b372753272857283753251322130
private theorem box12112_1_gram276_checked : box12112_1_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram276_run (by decide +kernel)

def box12112_1_gram274 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b37272857283b263 2 3 (29931728633646) box12112_1_gram275 box12112_1_gram276
private theorem box12112_1_gram274_checked : box12112_1_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram274_run box12112_1_gram274_left_eq box12112_1_gram274_right_eq box12112_1_gram275_checked box12112_1_gram276_checked

private def box12112_1_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram273_right.bind (run row12112Orientation.signs 17 0xb1a5b532b13251322130b38753863286b863b263b37286327283b263726363828652))).map Grid.toRows)
private def box12112_1_gram277_run0 : Option (Grid 12) := box12112_1_gram277_run0Rows.map Grid.ofRows
private theorem box12112_1_gram277_run0_eq : (box12112_1_gram273_right.bind (run row12112Orientation.signs 17 0xb1a5b532b13251322130b38753863286b863b263b37286327283b263726363828652)) = box12112_1_gram277_run0 := by decide +kernel

private theorem box12112_1_gram277_run : box12112_1_gram273_right.bind (run row12112Orientation.signs 17 0xb1a5b532b13251322130b38753863286b863b263b37286327283b263726363828652) = box12112_1_gram277_run0 :=
  box12112_1_gram277_run0_eq

def box12112_1_gram277 : Tree 12 := .close 17 0xb1a5b532b13251322130b38753863286b863b263b37286327283b263726363828652
private theorem box12112_1_gram277_checked : box12112_1_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram277_run (by decide +kernel)

def box12112_1_gram273 : Tree 12 := .split 8 0xb1737563728576837563516265326132 2 8 (-132902723294452) box12112_1_gram274 box12112_1_gram277
private theorem box12112_1_gram273_checked : box12112_1_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram273_run box12112_1_gram273_left_eq box12112_1_gram273_right_eq box12112_1_gram274_checked box12112_1_gram277_checked

def box12112_1_gram267 : Tree 12 := .split 1 0x2130 3 6 (34148023756720) box12112_1_gram268 box12112_1_gram273
private theorem box12112_1_gram267_checked : box12112_1_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram267_run box12112_1_gram267_left_eq box12112_1_gram267_right_eq box12112_1_gram268_checked box12112_1_gram273_checked

private def box12112_1_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram266_right.bind (run row12112Orientation.signs 6 0x728351626532613251322130))).map Grid.toRows)
private def box12112_1_gram278_run0 : Option (Grid 12) := box12112_1_gram278_run0Rows.map Grid.ofRows
private theorem box12112_1_gram278_run0_eq : (box12112_1_gram266_right.bind (run row12112Orientation.signs 6 0x728351626532613251322130)) = box12112_1_gram278_run0 := by decide +kernel

private theorem box12112_1_gram278_run : box12112_1_gram266_right.bind (run row12112Orientation.signs 6 0x728351626532613251322130) = box12112_1_gram278_run0 :=
  box12112_1_gram278_run0_eq

private def box12112_1_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram278_run0 0 0 3 6 (34148023756720) false).map Grid.toRows)
private def box12112_1_gram278_left : Option (Grid 12) := box12112_1_gram278_leftRows.map Grid.ofRows
private theorem box12112_1_gram278_left_eq : splitChild? row12112Orientation.signs box12112_1_gram278_run0 0 0 3 6 (34148023756720) false = box12112_1_gram278_left := by decide +kernel

private def box12112_1_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram278_run0 0 0 3 6 (34148023756720) true).map Grid.toRows)
private def box12112_1_gram278_right : Option (Grid 12) := box12112_1_gram278_rightRows.map Grid.ofRows
private theorem box12112_1_gram278_right_eq : splitChild? row12112Orientation.signs box12112_1_gram278_run0 0 0 3 6 (34148023756720) true = box12112_1_gram278_right := by decide +kernel

private def box12112_1_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram278_left.bind (run row12112Orientation.signs 4 0x5063b16261326032))).map Grid.toRows)
private def box12112_1_gram279_run0 : Option (Grid 12) := box12112_1_gram279_run0Rows.map Grid.ofRows
private theorem box12112_1_gram279_run0_eq : (box12112_1_gram278_left.bind (run row12112Orientation.signs 4 0x5063b16261326032)) = box12112_1_gram279_run0 := by decide +kernel

private theorem box12112_1_gram279_run : box12112_1_gram278_left.bind (run row12112Orientation.signs 4 0x5063b16261326032) = box12112_1_gram279_run0 :=
  box12112_1_gram279_run0_eq

private def box12112_1_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram279_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram279_left : Option (Grid 12) := box12112_1_gram279_leftRows.map Grid.ofRows
private theorem box12112_1_gram279_left_eq : splitChild? row12112Orientation.signs box12112_1_gram279_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram279_left := by decide +kernel

private def box12112_1_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram279_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram279_right : Option (Grid 12) := box12112_1_gram279_rightRows.map Grid.ofRows
private theorem box12112_1_gram279_right_eq : splitChild? row12112Orientation.signs box12112_1_gram279_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram279_right := by decide +kernel

private def box12112_1_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram279_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_1_gram280_run0 : Option (Grid 12) := box12112_1_gram280_run0Rows.map Grid.ofRows
private theorem box12112_1_gram280_run0_eq : (box12112_1_gram279_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_1_gram280_run0 := by decide +kernel

private theorem box12112_1_gram280_run : box12112_1_gram279_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_1_gram280_run0 :=
  box12112_1_gram280_run0_eq

private def box12112_1_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram280_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram280_left : Option (Grid 12) := box12112_1_gram280_leftRows.map Grid.ofRows
private theorem box12112_1_gram280_left_eq : splitChild? row12112Orientation.signs box12112_1_gram280_run0 0 0 2 3 (61505058482015) false = box12112_1_gram280_left := by decide +kernel

private def box12112_1_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram280_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram280_right : Option (Grid 12) := box12112_1_gram280_rightRows.map Grid.ofRows
private theorem box12112_1_gram280_right_eq : splitChild? row12112Orientation.signs box12112_1_gram280_run0 0 0 2 3 (61505058482015) true = box12112_1_gram280_right := by decide +kernel

private def box12112_1_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram280_left.bind (run row12112Orientation.signs 29 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275217285a194728391837183b263936281527532653281325132927175212130))).map Grid.toRows)
private def box12112_1_gram281_run0 : Option (Grid 12) := box12112_1_gram281_run0Rows.map Grid.ofRows
private theorem box12112_1_gram281_run0_eq : (box12112_1_gram280_left.bind (run row12112Orientation.signs 29 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275217285a194728391837183b263936281527532653281325132927175212130)) = box12112_1_gram281_run0 := by decide +kernel

private theorem box12112_1_gram281_run : box12112_1_gram280_left.bind (run row12112Orientation.signs 29 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275217285a194728391837183b263936281527532653281325132927175212130) = box12112_1_gram281_run0 :=
  box12112_1_gram281_run0_eq

def box12112_1_gram281 : Tree 12 := .close 29 0x9183817371b2b172b1a57285b563b263b37275327285b263b37275217285a194728391837183b263936281527532653281325132927175212130
private theorem box12112_1_gram281_checked : box12112_1_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram280_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram281_run (by decide +kernel)

private def box12112_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram280_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198869284919271907170217285728391837183936281528052863281326132513260325032927175212130))).map Grid.toRows)
private def box12112_1_gram282_run0 : Option (Grid 12) := box12112_1_gram282_run0Rows.map Grid.ofRows
private theorem box12112_1_gram282_run0_eq : (box12112_1_gram280_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198869284919271907170217285728391837183936281528052863281326132513260325032927175212130)) = box12112_1_gram282_run0 := by decide +kernel

private theorem box12112_1_gram282_run : box12112_1_gram280_right.bind (run row12112Orientation.signs 27 0x916464916481869064806198869284919271907170217285728391837183936281528052863281326132513260325032927175212130) = box12112_1_gram282_run0 :=
  box12112_1_gram282_run0_eq

def box12112_1_gram282 : Tree 12 := .close 27 0x916464916481869064806198869284919271907170217285728391837183936281528052863281326132513260325032927175212130
private theorem box12112_1_gram282_checked : box12112_1_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram280_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram282_run (by decide +kernel)

def box12112_1_gram280 : Tree 12 := .split 5 0x72857521728575217283 2 3 (61505058482015) box12112_1_gram281 box12112_1_gram282
private theorem box12112_1_gram280_checked : box12112_1_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram279_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram280_run box12112_1_gram280_left_eq box12112_1_gram280_right_eq box12112_1_gram281_checked box12112_1_gram282_checked

private theorem box12112_1_gram283_run : box12112_1_gram279_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram279_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram279_right

private def box12112_1_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram279_right 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram283_left : Option (Grid 12) := box12112_1_gram283_leftRows.map Grid.ofRows
private theorem box12112_1_gram283_left_eq : splitChild? row12112Orientation.signs box12112_1_gram279_right 0 0 2 3 (61505058482015) false = box12112_1_gram283_left := by decide +kernel

private def box12112_1_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram279_right 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram283_right : Option (Grid 12) := box12112_1_gram283_rightRows.map Grid.ofRows
private theorem box12112_1_gram283_right_eq : splitChild? row12112Orientation.signs box12112_1_gram279_right 0 0 2 3 (61505058482015) true = box12112_1_gram283_right := by decide +kernel

private def box12112_1_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram283_left.bind (run row12112Orientation.signs 24 0xb273b263b372b321b1a5b563b263b37251325386a194728372639182863281327683b263865281526532513292712130))).map Grid.toRows)
private def box12112_1_gram284_run0 : Option (Grid 12) := box12112_1_gram284_run0Rows.map Grid.ofRows
private theorem box12112_1_gram284_run0_eq : (box12112_1_gram283_left.bind (run row12112Orientation.signs 24 0xb273b263b372b321b1a5b563b263b37251325386a194728372639182863281327683b263865281526532513292712130)) = box12112_1_gram284_run0 := by decide +kernel

private theorem box12112_1_gram284_run : box12112_1_gram283_left.bind (run row12112Orientation.signs 24 0xb273b263b372b321b1a5b563b263b37251325386a194728372639182863281327683b263865281526532513292712130) = box12112_1_gram284_run0 :=
  box12112_1_gram284_run0_eq

def box12112_1_gram284 : Tree 12 := .close 24 0xb273b263b372b321b1a5b563b263b37251325386a194728372639182863281327683b263865281526532513292712130
private theorem box12112_1_gram284_checked : box12112_1_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram284_run (by decide +kernel)

private def box12112_1_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram283_right.bind (run row12112Orientation.signs 20 0x8690927190719183936270329271728575217283b162906286528132613251326032927172302130))).map Grid.toRows)
private def box12112_1_gram285_run0 : Option (Grid 12) := box12112_1_gram285_run0Rows.map Grid.ofRows
private theorem box12112_1_gram285_run0_eq : (box12112_1_gram283_right.bind (run row12112Orientation.signs 20 0x8690927190719183936270329271728575217283b162906286528132613251326032927172302130)) = box12112_1_gram285_run0 := by decide +kernel

private theorem box12112_1_gram285_run : box12112_1_gram283_right.bind (run row12112Orientation.signs 20 0x8690927190719183936270329271728575217283b162906286528132613251326032927172302130) = box12112_1_gram285_run0 :=
  box12112_1_gram285_run0_eq

private def box12112_1_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram285_run0 0 0 3 6 (22004502664668) false).map Grid.toRows)
private def box12112_1_gram285_left : Option (Grid 12) := box12112_1_gram285_leftRows.map Grid.ofRows
private theorem box12112_1_gram285_left_eq : splitChild? row12112Orientation.signs box12112_1_gram285_run0 0 0 3 6 (22004502664668) false = box12112_1_gram285_left := by decide +kernel

private def box12112_1_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram285_run0 0 0 3 6 (22004502664668) true).map Grid.toRows)
private def box12112_1_gram285_right : Option (Grid 12) := box12112_1_gram285_rightRows.map Grid.ofRows
private theorem box12112_1_gram285_right_eq : splitChild? row12112Orientation.signs box12112_1_gram285_run0 0 0 3 6 (22004502664668) true = box12112_1_gram285_right := by decide +kernel

private def box12112_1_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram285_left.bind (run row12112Orientation.signs 32 0xb362b271b387b1a5b873b863b5637263b3727132b3218690b1a57683b563b26372638063b37286907683b2637263806390718690b37676838063706390718690a19476839183806393629062863265326032))).map Grid.toRows)
private def box12112_1_gram286_run0 : Option (Grid 12) := box12112_1_gram286_run0Rows.map Grid.ofRows
private theorem box12112_1_gram286_run0_eq : (box12112_1_gram285_left.bind (run row12112Orientation.signs 32 0xb362b271b387b1a5b873b863b5637263b3727132b3218690b1a57683b563b26372638063b37286907683b2637263806390718690b37676838063706390718690a19476839183806393629062863265326032)) = box12112_1_gram286_run0 := by decide +kernel

private def box12112_1_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram286_run0.bind (run row12112Orientation.signs 9 0xb362b271b387b1a5b873b863b5637263b372))).map Grid.toRows)
private def box12112_1_gram286_run32 : Option (Grid 12) := box12112_1_gram286_run32Rows.map Grid.ofRows
private theorem box12112_1_gram286_run32_eq : (box12112_1_gram286_run0.bind (run row12112Orientation.signs 9 0xb362b271b387b1a5b873b863b5637263b372)) = box12112_1_gram286_run32 := by decide +kernel

private theorem box12112_1_gram286_run : box12112_1_gram285_left.bind (run row12112Orientation.signs 41 0xb362b271b387b1a5b873b863b5637263b3727132b3218690b1a57683b563b26372638063b37286907683b2637263806390718690b37676838063706390718690a19476839183806393629062863265326032) = box12112_1_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb362b271b387b1a5b873b863b5637263b3727132b3218690b1a57683b563b26372638063b37286907683b2637263806390718690b37676838063706390718690a19476839183806393629062863265326032 box12112_1_gram286_run0_eq (box12112_1_gram286_run32_eq)

def box12112_1_gram286 : Tree 12 := .close 41 0xb362b271b387b1a5b873b863b5637263b3727132b3218690b1a57683b563b26372638063b37286907683b2637263806390718690b37676838063706390718690a19476839183806393629062863265326032
private theorem box12112_1_gram286_checked : box12112_1_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram286_run (by decide +kernel)

private def box12112_1_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram285_right.bind (run row12112Orientation.signs 32 0x61b771b6b1a576b37683b563b372b1727132b3218690b1a57285b563b2638063b372b172869075bab563b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032))).map Grid.toRows)
private def box12112_1_gram287_run0 : Option (Grid 12) := box12112_1_gram287_run0Rows.map Grid.ofRows
private theorem box12112_1_gram287_run0_eq : (box12112_1_gram285_right.bind (run row12112Orientation.signs 32 0x61b771b6b1a576b37683b563b372b1727132b3218690b1a57285b563b2638063b372b172869075bab563b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032)) = box12112_1_gram287_run0 := by decide +kernel

private def box12112_1_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram287_run0.bind (run row12112Orientation.signs 6 0x61b771b6b1a576b37683b563))).map Grid.toRows)
private def box12112_1_gram287_run32 : Option (Grid 12) := box12112_1_gram287_run32Rows.map Grid.ofRows
private theorem box12112_1_gram287_run32_eq : (box12112_1_gram287_run0.bind (run row12112Orientation.signs 6 0x61b771b6b1a576b37683b563)) = box12112_1_gram287_run32 := by decide +kernel

private theorem box12112_1_gram287_run : box12112_1_gram285_right.bind (run row12112Orientation.signs 38 0x61b771b6b1a576b37683b563b372b1727132b3218690b1a57285b563b2638063b372b172869075bab563b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032) = box12112_1_gram287_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61b771b6b1a576b37683b563b372b1727132b3218690b1a57285b563b2638063b372b172869075bab563b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032 box12112_1_gram287_run0_eq (box12112_1_gram287_run32_eq)

def box12112_1_gram287 : Tree 12 := .close 38 0x61b771b6b1a576b37683b563b372b1727132b3218690b1a57285b563b2638063b372b172869075bab563b263b3729071a721b2637063b372a251a19476839183b26393629062653261326032
private theorem box12112_1_gram287_checked : box12112_1_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram287_run (by decide +kernel)

def box12112_1_gram285 : Tree 12 := .split 20 0x8690927190719183936270329271728575217283b162906286528132613251326032927172302130 3 6 (22004502664668) box12112_1_gram286 box12112_1_gram287
private theorem box12112_1_gram285_checked : box12112_1_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram283_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram285_run box12112_1_gram285_left_eq box12112_1_gram285_right_eq box12112_1_gram286_checked box12112_1_gram287_checked

def box12112_1_gram283 : Tree 12 := .split 0 0x0 2 3 (61505058482015) box12112_1_gram284 box12112_1_gram285
private theorem box12112_1_gram283_checked : box12112_1_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram279_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram283_run box12112_1_gram283_left_eq box12112_1_gram283_right_eq box12112_1_gram284_checked box12112_1_gram285_checked

def box12112_1_gram279 : Tree 12 := .split 4 0x5063b16261326032 2 8 (-132902723294452) box12112_1_gram280 box12112_1_gram283
private theorem box12112_1_gram279_checked : box12112_1_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram279_run box12112_1_gram279_left_eq box12112_1_gram279_right_eq box12112_1_gram280_checked box12112_1_gram283_checked

private def box12112_1_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram278_right.bind (run row12112Orientation.signs 5 0x7563b1627683b2636532))).map Grid.toRows)
private def box12112_1_gram288_run0 : Option (Grid 12) := box12112_1_gram288_run0Rows.map Grid.ofRows
private theorem box12112_1_gram288_run0_eq : (box12112_1_gram278_right.bind (run row12112Orientation.signs 5 0x7563b1627683b2636532)) = box12112_1_gram288_run0 := by decide +kernel

private theorem box12112_1_gram288_run : box12112_1_gram278_right.bind (run row12112Orientation.signs 5 0x7563b1627683b2636532) = box12112_1_gram288_run0 :=
  box12112_1_gram288_run0_eq

private def box12112_1_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram288_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram288_left : Option (Grid 12) := box12112_1_gram288_leftRows.map Grid.ofRows
private theorem box12112_1_gram288_left_eq : splitChild? row12112Orientation.signs box12112_1_gram288_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram288_left := by decide +kernel

private def box12112_1_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram288_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram288_right : Option (Grid 12) := box12112_1_gram288_rightRows.map Grid.ofRows
private theorem box12112_1_gram288_right_eq : splitChild? row12112Orientation.signs box12112_1_gram288_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram288_right := by decide +kernel

private def box12112_1_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram288_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283))).map Grid.toRows)
private def box12112_1_gram289_run0 : Option (Grid 12) := box12112_1_gram289_run0Rows.map Grid.ofRows
private theorem box12112_1_gram289_run0_eq : (box12112_1_gram288_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283)) = box12112_1_gram289_run0 := by decide +kernel

private theorem box12112_1_gram289_run : box12112_1_gram288_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283) = box12112_1_gram289_run0 :=
  box12112_1_gram289_run0_eq

private def box12112_1_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram289_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram289_left : Option (Grid 12) := box12112_1_gram289_leftRows.map Grid.ofRows
private theorem box12112_1_gram289_left_eq : splitChild? row12112Orientation.signs box12112_1_gram289_run0 0 0 2 3 (61505058482015) false = box12112_1_gram289_left := by decide +kernel

private def box12112_1_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram289_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram289_right : Option (Grid 12) := box12112_1_gram289_rightRows.map Grid.ofRows
private theorem box12112_1_gram289_right_eq : splitChild? row12112Orientation.signs box12112_1_gram289_run0 0 0 2 3 (61505058482015) true = box12112_1_gram289_right := by decide +kernel

private def box12112_1_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram289_left.bind (run row12112Orientation.signs 29 0xb1a5a194b583b873b563b372b1729172a152a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_1_gram290_run0 : Option (Grid 12) := box12112_1_gram290_run0Rows.map Grid.ofRows
private theorem box12112_1_gram290_run0_eq : (box12112_1_gram289_left.bind (run row12112Orientation.signs 29 0xb1a5a194b583b873b563b372b1729172a152a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130)) = box12112_1_gram290_run0 := by decide +kernel

private theorem box12112_1_gram290_run : box12112_1_gram289_left.bind (run row12112Orientation.signs 29 0xb1a5a194b583b873b563b372b1729172a152a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130) = box12112_1_gram290_run0 :=
  box12112_1_gram290_run0_eq

def box12112_1_gram290 : Tree 12 := .close 29 0xb1a5a194b583b873b563b372b1729172a152a2b1b321b1a57285a194b563b263b372b17291727532713272857283b263b3727532653251322130
private theorem box12112_1_gram290_checked : box12112_1_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram289_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram290_run (by decide +kernel)

private def box12112_1_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram289_right.bind (run row12112Orientation.signs 29 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a25175217285a194728391837183b26393628152653281325132927175212130))).map Grid.toRows)
private def box12112_1_gram291_run0 : Option (Grid 12) := box12112_1_gram291_run0Rows.map Grid.ofRows
private theorem box12112_1_gram291_run0_eq : (box12112_1_gram289_right.bind (run row12112Orientation.signs 29 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a25175217285a194728391837183b26393628152653281325132927175212130)) = box12112_1_gram291_run0 := by decide +kernel

private theorem box12112_1_gram291_run : box12112_1_gram289_right.bind (run row12112Orientation.signs 29 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a25175217285a194728391837183b26393628152653281325132927175212130) = box12112_1_gram291_run0 :=
  box12112_1_gram291_run0_eq

def box12112_1_gram291 : Tree 12 := .close 29 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a25175217285a194728391837183b26393628152653281325132927175212130
private theorem box12112_1_gram291_checked : box12112_1_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram289_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram291_run (by decide +kernel)

def box12112_1_gram289 : Tree 12 := .split 6 0x728575217285752172857283 2 3 (61505058482015) box12112_1_gram290 box12112_1_gram291
private theorem box12112_1_gram289_checked : box12112_1_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram289_run box12112_1_gram289_left_eq box12112_1_gram289_right_eq box12112_1_gram290_checked box12112_1_gram291_checked

private def box12112_1_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram288_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_1_gram292_run0 : Option (Grid 12) := box12112_1_gram292_run0Rows.map Grid.ofRows
private theorem box12112_1_gram292_run0_eq : (box12112_1_gram288_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_1_gram292_run0 := by decide +kernel

private theorem box12112_1_gram292_run : box12112_1_gram288_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_1_gram292_run0 :=
  box12112_1_gram292_run0_eq

private def box12112_1_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram292_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram292_left : Option (Grid 12) := box12112_1_gram292_leftRows.map Grid.ofRows
private theorem box12112_1_gram292_left_eq : splitChild? row12112Orientation.signs box12112_1_gram292_run0 0 0 2 3 (61505058482015) false = box12112_1_gram292_left := by decide +kernel

private def box12112_1_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram292_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram292_right : Option (Grid 12) := box12112_1_gram292_rightRows.map Grid.ofRows
private theorem box12112_1_gram292_right_eq : splitChild? row12112Orientation.signs box12112_1_gram292_run0 0 0 2 3 (61505058482015) true = box12112_1_gram292_right := by decide +kernel

private def box12112_1_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram292_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130))).map Grid.toRows)
private def box12112_1_gram293_run0 : Option (Grid 12) := box12112_1_gram293_run0Rows.map Grid.ofRows
private theorem box12112_1_gram293_run0_eq : (box12112_1_gram292_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130)) = box12112_1_gram293_run0 := by decide +kernel

private theorem box12112_1_gram293_run : box12112_1_gram292_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130) = box12112_1_gram293_run0 :=
  box12112_1_gram293_run0_eq

def box12112_1_gram293 : Tree 12 := .close 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130
private theorem box12112_1_gram293_checked : box12112_1_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram293_run (by decide +kernel)

private def box12112_1_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram292_right.bind (run row12112Orientation.signs 31 0xb1a2b172a152a2b1a25151bab263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b37272857521a1947283b263916265326132513292712130))).map Grid.toRows)
private def box12112_1_gram294_run0 : Option (Grid 12) := box12112_1_gram294_run0Rows.map Grid.ofRows
private theorem box12112_1_gram294_run0_eq : (box12112_1_gram292_right.bind (run row12112Orientation.signs 31 0xb1a2b172a152a2b1a25151bab263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b37272857521a1947283b263916265326132513292712130)) = box12112_1_gram294_run0 := by decide +kernel

private theorem box12112_1_gram294_run : box12112_1_gram292_right.bind (run row12112Orientation.signs 31 0xb1a2b172a152a2b1a25151bab263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b37272857521a1947283b263916265326132513292712130) = box12112_1_gram294_run0 :=
  box12112_1_gram294_run0_eq

def box12112_1_gram294 : Tree 12 := .close 31 0xb1a2b172a152a2b1a25151bab263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b37272857521a1947283b263916265326132513292712130
private theorem box12112_1_gram294_checked : box12112_1_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram294_run (by decide +kernel)

def box12112_1_gram292 : Tree 12 := .split 2 0x91727285 2 3 (61505058482015) box12112_1_gram293 box12112_1_gram294
private theorem box12112_1_gram292_checked : box12112_1_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram292_run box12112_1_gram292_left_eq box12112_1_gram292_right_eq box12112_1_gram293_checked box12112_1_gram294_checked

def box12112_1_gram288 : Tree 12 := .split 5 0x7563b1627683b2636532 2 8 (-132902723294452) box12112_1_gram289 box12112_1_gram292
private theorem box12112_1_gram288_checked : box12112_1_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram288_run box12112_1_gram288_left_eq box12112_1_gram288_right_eq box12112_1_gram289_checked box12112_1_gram292_checked

def box12112_1_gram278 : Tree 12 := .split 6 0x728351626532613251322130 3 6 (34148023756720) box12112_1_gram279 box12112_1_gram288
private theorem box12112_1_gram278_checked : box12112_1_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram266_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram278_run box12112_1_gram278_left_eq box12112_1_gram278_right_eq box12112_1_gram279_checked box12112_1_gram288_checked

def box12112_1_gram266 : Tree 12 := .split 0 0x0 2 3 (45718393557831) box12112_1_gram267 box12112_1_gram278
theorem box12112_1_gram266_checked : box12112_1_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram266_run box12112_1_gram266_left_eq box12112_1_gram266_right_eq box12112_1_gram267_checked box12112_1_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
