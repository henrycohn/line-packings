module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram543_right.bind (run row12112Orientation.signs 8 0x72857563726376835163516265326132))).map Grid.toRows)
private def box12112_19_gram569_run0 : Option (Grid 12) := box12112_19_gram569_run0Rows.map Grid.ofRows
private theorem box12112_19_gram569_run0_eq : (box12112_19_gram543_right.bind (run row12112Orientation.signs 8 0x72857563726376835163516265326132)) = box12112_19_gram569_run0 := by decide +kernel

private theorem box12112_19_gram569_run : box12112_19_gram543_right.bind (run row12112Orientation.signs 8 0x72857563726376835163516265326132) = box12112_19_gram569_run0 :=
  box12112_19_gram569_run0_eq

private def box12112_19_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram569_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram569_left : Option (Grid 12) := box12112_19_gram569_leftRows.map Grid.ofRows
private theorem box12112_19_gram569_left_eq : splitChild? row12112Orientation.signs box12112_19_gram569_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram569_left := by decide +kernel

private def box12112_19_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram569_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram569_right : Option (Grid 12) := box12112_19_gram569_rightRows.map Grid.ofRows
private theorem box12112_19_gram569_right_eq : splitChild? row12112Orientation.signs box12112_19_gram569_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram569_right := by decide +kernel

private def box12112_19_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram569_left.bind (run row12112Orientation.signs 3 0xb173b2637283))).map Grid.toRows)
private def box12112_19_gram570_run0 : Option (Grid 12) := box12112_19_gram570_run0Rows.map Grid.ofRows
private theorem box12112_19_gram570_run0_eq : (box12112_19_gram569_left.bind (run row12112Orientation.signs 3 0xb173b2637283)) = box12112_19_gram570_run0 := by decide +kernel

private theorem box12112_19_gram570_run : box12112_19_gram569_left.bind (run row12112Orientation.signs 3 0xb173b2637283) = box12112_19_gram570_run0 :=
  box12112_19_gram570_run0_eq

private def box12112_19_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram570_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram570_left : Option (Grid 12) := box12112_19_gram570_leftRows.map Grid.ofRows
private theorem box12112_19_gram570_left_eq : splitChild? row12112Orientation.signs box12112_19_gram570_run0 0 0 2 3 (37340539293347) false = box12112_19_gram570_left := by decide +kernel

private def box12112_19_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram570_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram570_right : Option (Grid 12) := box12112_19_gram570_rightRows.map Grid.ofRows
private theorem box12112_19_gram570_right_eq : splitChild? row12112Orientation.signs box12112_19_gram570_run0 0 0 2 3 (37340539293347) true = box12112_19_gram570_right := by decide +kernel

private def box12112_19_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram570_left.bind (run row12112Orientation.signs 22 0x7285b263b37275327285b263b37275327285b263b372b263b3727532421072857283b263b372753251322130))).map Grid.toRows)
private def box12112_19_gram571_run0 : Option (Grid 12) := box12112_19_gram571_run0Rows.map Grid.ofRows
private theorem box12112_19_gram571_run0_eq : (box12112_19_gram570_left.bind (run row12112Orientation.signs 22 0x7285b263b37275327285b263b37275327285b263b372b263b3727532421072857283b263b372753251322130)) = box12112_19_gram571_run0 := by decide +kernel

private theorem box12112_19_gram571_run : box12112_19_gram570_left.bind (run row12112Orientation.signs 22 0x7285b263b37275327285b263b37275327285b263b372b263b3727532421072857283b263b372753251322130) = box12112_19_gram571_run0 :=
  box12112_19_gram571_run0_eq

private def box12112_19_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram571_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram571_left : Option (Grid 12) := box12112_19_gram571_leftRows.map Grid.ofRows
private theorem box12112_19_gram571_left_eq : splitChild? row12112Orientation.signs box12112_19_gram571_run0 0 0 3 6 (52854312531021) false = box12112_19_gram571_left := by decide +kernel

private def box12112_19_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram571_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram571_right : Option (Grid 12) := box12112_19_gram571_rightRows.map Grid.ofRows
private theorem box12112_19_gram571_right_eq : splitChild? row12112Orientation.signs box12112_19_gram571_run0 0 0 3 6 (52854312531021) true = box12112_19_gram571_right := by decide +kernel

private def box12112_19_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram571_left.bind (run row12112Orientation.signs 12 0xb873a3b6b37272857563b263a632a3b67683865265326132))).map Grid.toRows)
private def box12112_19_gram572_run0 : Option (Grid 12) := box12112_19_gram572_run0Rows.map Grid.ofRows
private theorem box12112_19_gram572_run0_eq : (box12112_19_gram571_left.bind (run row12112Orientation.signs 12 0xb873a3b6b37272857563b263a632a3b67683865265326132)) = box12112_19_gram572_run0 := by decide +kernel

private theorem box12112_19_gram572_run : box12112_19_gram571_left.bind (run row12112Orientation.signs 12 0xb873a3b6b37272857563b263a632a3b67683865265326132) = box12112_19_gram572_run0 :=
  box12112_19_gram572_run0_eq

private def box12112_19_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram572_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram572_left : Option (Grid 12) := box12112_19_gram572_leftRows.map Grid.ofRows
private theorem box12112_19_gram572_left_eq : splitChild? row12112Orientation.signs box12112_19_gram572_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram572_left := by decide +kernel

private def box12112_19_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram572_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram572_right : Option (Grid 12) := box12112_19_gram572_rightRows.map Grid.ofRows
private theorem box12112_19_gram572_right_eq : splitChild? row12112Orientation.signs box12112_19_gram572_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram572_right := by decide +kernel

private def box12112_19_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram572_left.bind (run row12112Orientation.signs 11 0xa253a3b5b563b372a3b6b263a6b2b372a28572857283))).map Grid.toRows)
private def box12112_19_gram573_run0 : Option (Grid 12) := box12112_19_gram573_run0Rows.map Grid.ofRows
private theorem box12112_19_gram573_run0_eq : (box12112_19_gram572_left.bind (run row12112Orientation.signs 11 0xa253a3b5b563b372a3b6b263a6b2b372a28572857283)) = box12112_19_gram573_run0 := by decide +kernel

private theorem box12112_19_gram573_run : box12112_19_gram572_left.bind (run row12112Orientation.signs 11 0xa253a3b5b563b372a3b6b263a6b2b372a28572857283) = box12112_19_gram573_run0 :=
  box12112_19_gram573_run0_eq

private def box12112_19_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram573_run0 0 0 2 3 (30600929857057) false).map Grid.toRows)
private def box12112_19_gram573_left : Option (Grid 12) := box12112_19_gram573_leftRows.map Grid.ofRows
private theorem box12112_19_gram573_left_eq : splitChild? row12112Orientation.signs box12112_19_gram573_run0 0 0 2 3 (30600929857057) false = box12112_19_gram573_left := by decide +kernel

private def box12112_19_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram573_run0 0 0 2 3 (30600929857057) true).map Grid.toRows)
private def box12112_19_gram573_right : Option (Grid 12) := box12112_19_gram573_rightRows.map Grid.ofRows
private theorem box12112_19_gram573_right_eq : splitChild? row12112Orientation.signs box12112_19_gram573_run0 0 0 2 3 (30600929857057) true = box12112_19_gram573_right := by decide +kernel

private def box12112_19_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram573_left.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a4b873b5638163b372a1528632b432b1324251421054baa2b8a8b57283b873b3628652653251322130))).map Grid.toRows)
private def box12112_19_gram574_run0 : Option (Grid 12) := box12112_19_gram574_run0Rows.map Grid.ofRows
private theorem box12112_19_gram574_run0_eq : (box12112_19_gram573_left.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a4b873b5638163b372a1528632b432b1324251421054baa2b8a8b57283b873b3628652653251322130)) = box12112_19_gram574_run0 := by decide +kernel

private theorem box12112_19_gram574_run : box12112_19_gram573_left.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a4b873b5638163b372a1528632b432b1324251421054baa2b8a8b57283b873b3628652653251322130) = box12112_19_gram574_run0 :=
  box12112_19_gram574_run0_eq

def box12112_19_gram574 : Tree 12 := .close 24 0x51baa1b8a8b5b1a4b873b5638163b372a1528632b432b1324251421054baa2b8a8b57283b873b3628652653251322130
private theorem box12112_19_gram574_checked : box12112_19_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram573_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram574_run (by decide +kernel)

private def box12112_19_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram573_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_19_gram575_run0 : Option (Grid 12) := box12112_19_gram575_run0Rows.map Grid.ofRows
private theorem box12112_19_gram575_run0_eq : (box12112_19_gram573_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_19_gram575_run0 := by decide +kernel

private theorem box12112_19_gram575_run : box12112_19_gram573_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_19_gram575_run0 :=
  box12112_19_gram575_run0_eq

def box12112_19_gram575 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_19_gram575_checked : box12112_19_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram573_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram575_run (by decide +kernel)

def box12112_19_gram573 : Tree 12 := .split 11 0xa253a3b5b563b372a3b6b263a6b2b372a28572857283 2 3 (30600929857057) box12112_19_gram574 box12112_19_gram575
private theorem box12112_19_gram573_checked : box12112_19_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram572_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram573_run box12112_19_gram573_left_eq box12112_19_gram573_right_eq box12112_19_gram574_checked box12112_19_gram575_checked

private def box12112_19_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram572_right.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a352a632a341a231a186a8b5a3b5a365b873b56343b2b372a63265328132a2b8429653869286a8b5a3b5a2857283b56381635382b8328632))).map Grid.toRows)
private def box12112_19_gram576_run0 : Option (Grid 12) := box12112_19_gram576_run0Rows.map Grid.ofRows
private theorem box12112_19_gram576_run0_eq : (box12112_19_gram572_right.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a352a632a341a231a186a8b5a3b5a365b873b56343b2b372a63265328132a2b8429653869286a8b5a3b5a2857283b56381635382b8328632)) = box12112_19_gram576_run0 := by decide +kernel

private theorem box12112_19_gram576_run : box12112_19_gram572_right.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a352a632a341a231a186a8b5a3b5a365b873b56343b2b372a63265328132a2b8429653869286a8b5a3b5a2857283b56381635382b8328632) = box12112_19_gram576_run0 :=
  box12112_19_gram576_run0_eq

def box12112_19_gram576 : Tree 12 := .close 32 0x21a3a163a653a253a352a632a341a231a186a8b5a3b5a365b873b56343b2b372a63265328132a2b8429653869286a8b5a3b5a2857283b56381635382b8328632
private theorem box12112_19_gram576_checked : box12112_19_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram576_run (by decide +kernel)

def box12112_19_gram572 : Tree 12 := .split 12 0xb873a3b6b37272857563b263a632a3b67683865265326132 2 8 (-150100704149381) box12112_19_gram573 box12112_19_gram576
private theorem box12112_19_gram572_checked : box12112_19_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram572_run box12112_19_gram572_left_eq box12112_19_gram572_right_eq box12112_19_gram573_checked box12112_19_gram576_checked

private def box12112_19_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram571_right.bind (run row12112Orientation.signs 32 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372b362a6327632a2b8a8b5a3b5a285728582b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_19_gram577_run0 : Option (Grid 12) := box12112_19_gram577_run0Rows.map Grid.ofRows
private theorem box12112_19_gram577_run0_eq : (box12112_19_gram571_right.bind (run row12112Orientation.signs 32 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372b362a6327632a2b8a8b5a3b5a285728582b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132)) = box12112_19_gram577_run0 := by decide +kernel

private def box12112_19_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram577_run0.bind (run row12112Orientation.signs 28 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372))).map Grid.toRows)
private def box12112_19_gram577_run32 : Option (Grid 12) := box12112_19_gram577_run32Rows.map Grid.ofRows
private theorem box12112_19_gram577_run32_eq : (box12112_19_gram577_run0.bind (run row12112Orientation.signs 28 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372)) = box12112_19_gram577_run32 := by decide +kernel

private theorem box12112_19_gram577_run : box12112_19_gram571_right.bind (run row12112Orientation.signs 60 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372b362a6327632a2b8a8b5a3b5a285728582b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132) = box12112_19_gram577_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372b362a6327632a2b8a8b5a3b5a285728582b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132 box12112_19_gram577_run0_eq (box12112_19_gram577_run32_eq)

def box12112_19_gram577 : Tree 12 := .close 60 0xb4324351425154ba51baa165b563a163b372b532b432b132425154baa6b8a3b842a57285a86586b382b3b8738673b5637563b26376b2b372b362a6327632a2b8a8b5a3b5a285728582b372b3b873b5637563b263b372b362a352a152a2b8a3b6a8b5728576b3b873b5637563b2635163b372b36265326132
private theorem box12112_19_gram577_checked : box12112_19_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram577_run (by decide +kernel)

def box12112_19_gram571 : Tree 12 := .split 22 0x7285b263b37275327285b263b37275327285b263b372b263b3727532421072857283b263b372753251322130 3 6 (52854312531021) box12112_19_gram572 box12112_19_gram577
private theorem box12112_19_gram571_checked : box12112_19_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram570_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram571_run box12112_19_gram571_left_eq box12112_19_gram571_right_eq box12112_19_gram572_checked box12112_19_gram577_checked

private def box12112_19_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram570_right.bind (run row12112Orientation.signs 21 0x7285753292717285b063b3729172753271327285b263b372753272857283b263b3727532513260322130))).map Grid.toRows)
private def box12112_19_gram578_run0 : Option (Grid 12) := box12112_19_gram578_run0Rows.map Grid.ofRows
private theorem box12112_19_gram578_run0_eq : (box12112_19_gram570_right.bind (run row12112Orientation.signs 21 0x7285753292717285b063b3729172753271327285b263b372753272857283b263b3727532513260322130)) = box12112_19_gram578_run0 := by decide +kernel

private theorem box12112_19_gram578_run : box12112_19_gram570_right.bind (run row12112Orientation.signs 21 0x7285753292717285b063b3729172753271327285b263b372753272857283b263b3727532513260322130) = box12112_19_gram578_run0 :=
  box12112_19_gram578_run0_eq

private def box12112_19_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram578_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram578_left : Option (Grid 12) := box12112_19_gram578_leftRows.map Grid.ofRows
private theorem box12112_19_gram578_left_eq : splitChild? row12112Orientation.signs box12112_19_gram578_run0 0 0 3 6 (52854312531021) false = box12112_19_gram578_left := by decide +kernel

private def box12112_19_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram578_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram578_right : Option (Grid 12) := box12112_19_gram578_rightRows.map Grid.ofRows
private theorem box12112_19_gram578_right_eq : splitChild? row12112Orientation.signs box12112_19_gram578_run0 0 0 3 6 (52854312531021) true = box12112_19_gram578_right := by decide +kernel

private def box12112_19_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram578_left.bind (run row12112Orientation.signs 18 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b2635063b37293626532))).map Grid.toRows)
private def box12112_19_gram579_run0 : Option (Grid 12) := box12112_19_gram579_run0Rows.map Grid.ofRows
private theorem box12112_19_gram579_run0_eq : (box12112_19_gram578_left.bind (run row12112Orientation.signs 18 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b2635063b37293626532)) = box12112_19_gram579_run0 := by decide +kernel

private theorem box12112_19_gram579_run : box12112_19_gram578_left.bind (run row12112Orientation.signs 18 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b2635063b37293626532) = box12112_19_gram579_run0 :=
  box12112_19_gram579_run0_eq

private def box12112_19_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram579_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram579_left : Option (Grid 12) := box12112_19_gram579_leftRows.map Grid.ofRows
private theorem box12112_19_gram579_left_eq : splitChild? row12112Orientation.signs box12112_19_gram579_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram579_left := by decide +kernel

private def box12112_19_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram579_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram579_right : Option (Grid 12) := box12112_19_gram579_rightRows.map Grid.ofRows
private theorem box12112_19_gram579_right_eq : splitChild? row12112Orientation.signs box12112_19_gram579_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram579_right := by decide +kernel

private def box12112_19_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram579_left.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132))).map Grid.toRows)
private def box12112_19_gram580_run0 : Option (Grid 12) := box12112_19_gram580_run0Rows.map Grid.ofRows
private theorem box12112_19_gram580_run0_eq : (box12112_19_gram579_left.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132)) = box12112_19_gram580_run0 := by decide +kernel

private theorem box12112_19_gram580_run : box12112_19_gram579_left.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132) = box12112_19_gram580_run0 :=
  box12112_19_gram580_run0_eq

def box12112_19_gram580 : Tree 12 := .close 28 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132
private theorem box12112_19_gram580_checked : box12112_19_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram579_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram580_run (by decide +kernel)

private def box12112_19_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram579_right.bind (run row12112Orientation.signs 17 0xa285a8b5b873b563b263b3727285b263b3727532b263b3727285b263b37275327285))).map Grid.toRows)
private def box12112_19_gram581_run0 : Option (Grid 12) := box12112_19_gram581_run0Rows.map Grid.ofRows
private theorem box12112_19_gram581_run0_eq : (box12112_19_gram579_right.bind (run row12112Orientation.signs 17 0xa285a8b5b873b563b263b3727285b263b3727532b263b3727285b263b37275327285)) = box12112_19_gram581_run0 := by decide +kernel

private theorem box12112_19_gram581_run : box12112_19_gram579_right.bind (run row12112Orientation.signs 17 0xa285a8b5b873b563b263b3727285b263b3727532b263b3727285b263b37275327285) = box12112_19_gram581_run0 :=
  box12112_19_gram581_run0_eq

private def box12112_19_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram581_run0 0 0 2 3 (44080148729637) false).map Grid.toRows)
private def box12112_19_gram581_left : Option (Grid 12) := box12112_19_gram581_leftRows.map Grid.ofRows
private theorem box12112_19_gram581_left_eq : splitChild? row12112Orientation.signs box12112_19_gram581_run0 0 0 2 3 (44080148729637) false = box12112_19_gram581_left := by decide +kernel

private def box12112_19_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram581_run0 0 0 2 3 (44080148729637) true).map Grid.toRows)
private def box12112_19_gram581_right : Option (Grid 12) := box12112_19_gram581_rightRows.map Grid.ofRows
private theorem box12112_19_gram581_right_eq : splitChild? row12112Orientation.signs box12112_19_gram581_run0 0 0 2 3 (44080148729637) true = box12112_19_gram581_right := by decide +kernel

private def box12112_19_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram581_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382b3729162a1526532b132613251322130))).map Grid.toRows)
private def box12112_19_gram582_run0 : Option (Grid 12) := box12112_19_gram582_run0Rows.map Grid.ofRows
private theorem box12112_19_gram582_run0_eq : (box12112_19_gram581_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382b3729162a1526532b132613251322130)) = box12112_19_gram582_run0 := by decide +kernel

private theorem box12112_19_gram582_run : box12112_19_gram581_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382b3729162a1526532b132613251322130) = box12112_19_gram582_run0 :=
  box12112_19_gram582_run0_eq

def box12112_19_gram582 : Tree 12 := .close 12 0xb1a5a194b5635382b3729162a1526532b132613251322130
private theorem box12112_19_gram582_checked : box12112_19_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram581_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram582_run (by decide +kernel)

private def box12112_19_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram581_right.bind (run row12112Orientation.signs 6 0xb1a5a1949162613251322130))).map Grid.toRows)
private def box12112_19_gram583_run0 : Option (Grid 12) := box12112_19_gram583_run0Rows.map Grid.ofRows
private theorem box12112_19_gram583_run0_eq : (box12112_19_gram581_right.bind (run row12112Orientation.signs 6 0xb1a5a1949162613251322130)) = box12112_19_gram583_run0 := by decide +kernel

private theorem box12112_19_gram583_run : box12112_19_gram581_right.bind (run row12112Orientation.signs 6 0xb1a5a1949162613251322130) = box12112_19_gram583_run0 :=
  box12112_19_gram583_run0_eq

def box12112_19_gram583 : Tree 12 := .close 6 0xb1a5a1949162613251322130
private theorem box12112_19_gram583_checked : box12112_19_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram581_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram583_run (by decide +kernel)

def box12112_19_gram581 : Tree 12 := .split 17 0xa285a8b5b873b563b263b3727285b263b3727532b263b3727285b263b37275327285 2 3 (44080148729637) box12112_19_gram582 box12112_19_gram583
private theorem box12112_19_gram581_checked : box12112_19_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram579_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram581_run box12112_19_gram581_left_eq box12112_19_gram581_right_eq box12112_19_gram582_checked box12112_19_gram583_checked

def box12112_19_gram579 : Tree 12 := .split 18 0xb132b032b263b372b563b263b372b263b372b263b372a0525032b2635063b37293626532 2 8 (-150100704149381) box12112_19_gram580 box12112_19_gram581
private theorem box12112_19_gram579_checked : box12112_19_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram579_run box12112_19_gram579_left_eq box12112_19_gram579_right_eq box12112_19_gram580_checked box12112_19_gram581_checked

private def box12112_19_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram578_right.bind (run row12112Orientation.signs 23 0xb132b563b263b372b362b263b372b362b03272857563b263b372a0525032a3657683b2635063b372b06265326032))).map Grid.toRows)
private def box12112_19_gram584_run0 : Option (Grid 12) := box12112_19_gram584_run0Rows.map Grid.ofRows
private theorem box12112_19_gram584_run0_eq : (box12112_19_gram578_right.bind (run row12112Orientation.signs 23 0xb132b563b263b372b362b263b372b362b03272857563b263b372a0525032a3657683b2635063b372b06265326032)) = box12112_19_gram584_run0 := by decide +kernel

private theorem box12112_19_gram584_run : box12112_19_gram578_right.bind (run row12112Orientation.signs 23 0xb132b563b263b372b362b263b372b362b03272857563b263b372a0525032a3657683b2635063b372b06265326032) = box12112_19_gram584_run0 :=
  box12112_19_gram584_run0_eq

private def box12112_19_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram584_run0 0 0 2 8 (-150100704149381) false).map Grid.toRows)
private def box12112_19_gram584_left : Option (Grid 12) := box12112_19_gram584_leftRows.map Grid.ofRows
private theorem box12112_19_gram584_left_eq : splitChild? row12112Orientation.signs box12112_19_gram584_run0 0 0 2 8 (-150100704149381) false = box12112_19_gram584_left := by decide +kernel

private def box12112_19_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram584_run0 0 0 2 8 (-150100704149381) true).map Grid.toRows)
private def box12112_19_gram584_right : Option (Grid 12) := box12112_19_gram584_rightRows.map Grid.ofRows
private theorem box12112_19_gram584_right_eq : splitChild? row12112Orientation.signs box12112_19_gram584_run0 0 0 2 8 (-150100704149381) true = box12112_19_gram584_right := by decide +kernel

private def box12112_19_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram584_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832))).map Grid.toRows)
private def box12112_19_gram585_run0 : Option (Grid 12) := box12112_19_gram585_run0Rows.map Grid.ofRows
private theorem box12112_19_gram585_run0_eq : (box12112_19_gram584_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832)) = box12112_19_gram585_run0 := by decide +kernel

private theorem box12112_19_gram585_run : box12112_19_gram584_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832) = box12112_19_gram585_run0 :=
  box12112_19_gram585_run0_eq

def box12112_19_gram585 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832
private theorem box12112_19_gram585_checked : box12112_19_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram584_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram585_run (by decide +kernel)

private def box12112_19_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram584_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5a132a152a2b1a3b5b1a5a194b132a150a0b8a3b6a8b5b873b563b263a6b2b3729172b3629362b263b063b3727132a285728550828052))).map Grid.toRows)
private def box12112_19_gram586_run0 : Option (Grid 12) := box12112_19_gram586_run0Rows.map Grid.ofRows
private theorem box12112_19_gram586_run0_eq : (box12112_19_gram584_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5a132a152a2b1a3b5b1a5a194b132a150a0b8a3b6a8b5b873b563b263a6b2b3729172b3629362b263b063b3727132a285728550828052)) = box12112_19_gram586_run0 := by decide +kernel

private def box12112_19_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram586_run0.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_19_gram586_run32 : Option (Grid 12) := box12112_19_gram586_run32Rows.map Grid.ofRows
private theorem box12112_19_gram586_run32_eq : (box12112_19_gram586_run0.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_19_gram586_run32 := by decide +kernel

private theorem box12112_19_gram586_run : box12112_19_gram584_right.bind (run row12112Orientation.signs 33 0xb1a5a1949183815251bab1a5a132a152a2b1a3b5b1a5a194b132a150a0b8a3b6a8b5b873b563b263a6b2b3729172b3629362b263b063b3727132a285728550828052) = box12112_19_gram586_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a5a1949183815251bab1a5a132a152a2b1a3b5b1a5a194b132a150a0b8a3b6a8b5b873b563b263a6b2b3729172b3629362b263b063b3727132a285728550828052 box12112_19_gram586_run0_eq (box12112_19_gram586_run32_eq)

def box12112_19_gram586 : Tree 12 := .close 33 0xb1a5a1949183815251bab1a5a132a152a2b1a3b5b1a5a194b132a150a0b8a3b6a8b5b873b563b263a6b2b3729172b3629362b263b063b3727132a285728550828052
private theorem box12112_19_gram586_checked : box12112_19_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram584_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram586_run (by decide +kernel)

def box12112_19_gram584 : Tree 12 := .split 23 0xb132b563b263b372b362b263b372b362b03272857563b263b372a0525032a3657683b2635063b372b06265326032 2 8 (-150100704149381) box12112_19_gram585 box12112_19_gram586
private theorem box12112_19_gram584_checked : box12112_19_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram584_run box12112_19_gram584_left_eq box12112_19_gram584_right_eq box12112_19_gram585_checked box12112_19_gram586_checked

def box12112_19_gram578 : Tree 12 := .split 21 0x7285753292717285b063b3729172753271327285b263b372753272857283b263b3727532513260322130 3 6 (52854312531021) box12112_19_gram579 box12112_19_gram584
private theorem box12112_19_gram578_checked : box12112_19_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram578_run box12112_19_gram578_left_eq box12112_19_gram578_right_eq box12112_19_gram579_checked box12112_19_gram584_checked

def box12112_19_gram570 : Tree 12 := .split 3 0xb173b2637283 2 3 (37340539293347) box12112_19_gram571 box12112_19_gram578
private theorem box12112_19_gram570_checked : box12112_19_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram569_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram570_run box12112_19_gram570_left_eq box12112_19_gram570_right_eq box12112_19_gram571_checked box12112_19_gram578_checked

private def box12112_19_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram569_right.bind (run row12112Orientation.signs 7 0xb372b263b372b173b26372838652))).map Grid.toRows)
private def box12112_19_gram587_run0 : Option (Grid 12) := box12112_19_gram587_run0Rows.map Grid.ofRows
private theorem box12112_19_gram587_run0_eq : (box12112_19_gram569_right.bind (run row12112Orientation.signs 7 0xb372b263b372b173b26372838652)) = box12112_19_gram587_run0 := by decide +kernel

private theorem box12112_19_gram587_run : box12112_19_gram569_right.bind (run row12112Orientation.signs 7 0xb372b263b372b173b26372838652) = box12112_19_gram587_run0 :=
  box12112_19_gram587_run0_eq

private def box12112_19_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram587_run0 0 0 2 3 (37340539293347) false).map Grid.toRows)
private def box12112_19_gram587_left : Option (Grid 12) := box12112_19_gram587_leftRows.map Grid.ofRows
private theorem box12112_19_gram587_left_eq : splitChild? row12112Orientation.signs box12112_19_gram587_run0 0 0 2 3 (37340539293347) false = box12112_19_gram587_left := by decide +kernel

private def box12112_19_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram587_run0 0 0 2 3 (37340539293347) true).map Grid.toRows)
private def box12112_19_gram587_right : Option (Grid 12) := box12112_19_gram587_rightRows.map Grid.ofRows
private theorem box12112_19_gram587_right_eq : splitChild? row12112Orientation.signs box12112_19_gram587_run0 0 0 2 3 (37340539293347) true = box12112_19_gram587_right := by decide +kernel

private def box12112_19_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram587_left.bind (run row12112Orientation.signs 16 0xb194b96391639362b13261322130b387b98692863286b863b263826363828632))).map Grid.toRows)
private def box12112_19_gram588_run0 : Option (Grid 12) := box12112_19_gram588_run0Rows.map Grid.ofRows
private theorem box12112_19_gram588_run0_eq : (box12112_19_gram587_left.bind (run row12112Orientation.signs 16 0xb194b96391639362b13261322130b387b98692863286b863b263826363828632)) = box12112_19_gram588_run0 := by decide +kernel

private theorem box12112_19_gram588_run : box12112_19_gram587_left.bind (run row12112Orientation.signs 16 0xb194b96391639362b13261322130b387b98692863286b863b263826363828632) = box12112_19_gram588_run0 :=
  box12112_19_gram588_run0_eq

def box12112_19_gram588 : Tree 12 := .close 16 0xb194b96391639362b13261322130b387b98692863286b863b263826363828632
private theorem box12112_19_gram588_checked : box12112_19_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram588_run (by decide +kernel)

private def box12112_19_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram587_right.bind (run row12112Orientation.signs 22 0x51baa1b5b1a5a152b532b1325132a2b85386a8b5b873b563b263b372b832863272838673b263763265322130))).map Grid.toRows)
private def box12112_19_gram589_run0 : Option (Grid 12) := box12112_19_gram589_run0Rows.map Grid.ofRows
private theorem box12112_19_gram589_run0_eq : (box12112_19_gram587_right.bind (run row12112Orientation.signs 22 0x51baa1b5b1a5a152b532b1325132a2b85386a8b5b873b563b263b372b832863272838673b263763265322130)) = box12112_19_gram589_run0 := by decide +kernel

private theorem box12112_19_gram589_run : box12112_19_gram587_right.bind (run row12112Orientation.signs 22 0x51baa1b5b1a5a152b532b1325132a2b85386a8b5b873b563b263b372b832863272838673b263763265322130) = box12112_19_gram589_run0 :=
  box12112_19_gram589_run0_eq

def box12112_19_gram589 : Tree 12 := .close 22 0x51baa1b5b1a5a152b532b1325132a2b85386a8b5b873b563b263b372b832863272838673b263763265322130
private theorem box12112_19_gram589_checked : box12112_19_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram589_run (by decide +kernel)

def box12112_19_gram587 : Tree 12 := .split 7 0xb372b263b372b173b26372838652 2 3 (37340539293347) box12112_19_gram588 box12112_19_gram589
private theorem box12112_19_gram587_checked : box12112_19_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram569_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram587_run box12112_19_gram587_left_eq box12112_19_gram587_right_eq box12112_19_gram588_checked box12112_19_gram589_checked

def box12112_19_gram569 : Tree 12 := .split 8 0x72857563726376835163516265326132 2 8 (-138624396537689) box12112_19_gram570 box12112_19_gram587
theorem box12112_19_gram569_checked : box12112_19_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram543_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram569_run box12112_19_gram569_left_eq box12112_19_gram569_right_eq box12112_19_gram570_checked box12112_19_gram587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
