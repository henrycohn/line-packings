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
private def box12112_19_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram641_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_19_gram642_run0 : Option (Grid 12) := box12112_19_gram642_run0Rows.map Grid.ofRows
private theorem box12112_19_gram642_run0_eq : (box12112_19_gram641_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_19_gram642_run0 := by decide +kernel

private theorem box12112_19_gram642_run : box12112_19_gram641_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_19_gram642_run0 :=
  box12112_19_gram642_run0_eq

private def box12112_19_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram642_run0 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram642_left : Option (Grid 12) := box12112_19_gram642_leftRows.map Grid.ofRows
private theorem box12112_19_gram642_left_eq : splitChild? row12112Orientation.signs box12112_19_gram642_run0 0 0 3 6 (88537680917979) false = box12112_19_gram642_left := by decide +kernel

private def box12112_19_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram642_run0 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram642_right : Option (Grid 12) := box12112_19_gram642_rightRows.map Grid.ofRows
private theorem box12112_19_gram642_right_eq : splitChild? row12112Orientation.signs box12112_19_gram642_run0 0 0 3 6 (88537680917979) true = box12112_19_gram642_right := by decide +kernel

private theorem box12112_19_gram643_run : box12112_19_gram642_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram642_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram642_left

private def box12112_19_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram642_left 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram643_left : Option (Grid 12) := box12112_19_gram643_leftRows.map Grid.ofRows
private theorem box12112_19_gram643_left_eq : splitChild? row12112Orientation.signs box12112_19_gram642_left 0 0 2 3 (47601019977216) false = box12112_19_gram643_left := by decide +kernel

private def box12112_19_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram642_left 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram643_right : Option (Grid 12) := box12112_19_gram643_rightRows.map Grid.ofRows
private theorem box12112_19_gram643_right_eq : splitChild? row12112Orientation.signs box12112_19_gram642_left 0 0 2 3 (47601019977216) true = box12112_19_gram643_right := by decide +kernel

private def box12112_19_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram643_left.bind (run row12112Orientation.signs 13 0xb387b873b387b873b173b36272837563b2635162653261322130))).map Grid.toRows)
private def box12112_19_gram644_run0 : Option (Grid 12) := box12112_19_gram644_run0Rows.map Grid.ofRows
private theorem box12112_19_gram644_run0_eq : (box12112_19_gram643_left.bind (run row12112Orientation.signs 13 0xb387b873b387b873b173b36272837563b2635162653261322130)) = box12112_19_gram644_run0 := by decide +kernel

private theorem box12112_19_gram644_run : box12112_19_gram643_left.bind (run row12112Orientation.signs 13 0xb387b873b387b873b173b36272837563b2635162653261322130) = box12112_19_gram644_run0 :=
  box12112_19_gram644_run0_eq

private def box12112_19_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram644_run0 0 0 2 8 (-184529626984457) false).map Grid.toRows)
private def box12112_19_gram644_left : Option (Grid 12) := box12112_19_gram644_leftRows.map Grid.ofRows
private theorem box12112_19_gram644_left_eq : splitChild? row12112Orientation.signs box12112_19_gram644_run0 0 0 2 8 (-184529626984457) false = box12112_19_gram644_left := by decide +kernel

private def box12112_19_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram644_run0 0 0 2 8 (-184529626984457) true).map Grid.toRows)
private def box12112_19_gram644_right : Option (Grid 12) := box12112_19_gram644_rightRows.map Grid.ofRows
private theorem box12112_19_gram644_right_eq : splitChild? row12112Orientation.signs box12112_19_gram644_run0 0 0 2 8 (-184529626984457) true = box12112_19_gram644_right := by decide +kernel

private def box12112_19_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram644_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram645_run0 : Option (Grid 12) := box12112_19_gram645_run0Rows.map Grid.ofRows
private theorem box12112_19_gram645_run0_eq : (box12112_19_gram644_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram645_run0 := by decide +kernel

private theorem box12112_19_gram645_run : box12112_19_gram644_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram645_run0 :=
  box12112_19_gram645_run0_eq

def box12112_19_gram645 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram645_checked : box12112_19_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram644_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram645_run (by decide +kernel)

private def box12112_19_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram644_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b36272857563b26376b2b3877285b873b2635082))).map Grid.toRows)
private def box12112_19_gram646_run0 : Option (Grid 12) := box12112_19_gram646_run0Rows.map Grid.ofRows
private theorem box12112_19_gram646_run0_eq : (box12112_19_gram644_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b36272857563b26376b2b3877285b873b2635082)) = box12112_19_gram646_run0 := by decide +kernel

private def box12112_19_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram646_run0.bind (run row12112Orientation.signs 15 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b263))).map Grid.toRows)
private def box12112_19_gram646_run32 : Option (Grid 12) := box12112_19_gram646_run32Rows.map Grid.ofRows
private theorem box12112_19_gram646_run32_eq : (box12112_19_gram646_run0.bind (run row12112Orientation.signs 15 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b263)) = box12112_19_gram646_run32 := by decide +kernel

private theorem box12112_19_gram646_run : box12112_19_gram644_right.bind (run row12112Orientation.signs 47 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b36272857563b26376b2b3877285b873b2635082) = box12112_19_gram646_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b36272857563b26376b2b3877285b873b2635082 box12112_19_gram646_run0_eq (box12112_19_gram646_run32_eq)

private def box12112_19_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram646_run32 0 0 3 6 (76643224788993) false).map Grid.toRows)
private def box12112_19_gram646_left : Option (Grid 12) := box12112_19_gram646_leftRows.map Grid.ofRows
private theorem box12112_19_gram646_left_eq : splitChild? row12112Orientation.signs box12112_19_gram646_run32 0 0 3 6 (76643224788993) false = box12112_19_gram646_left := by decide +kernel

private def box12112_19_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram646_run32 0 0 3 6 (76643224788993) true).map Grid.toRows)
private def box12112_19_gram646_right : Option (Grid 12) := box12112_19_gram646_rightRows.map Grid.ofRows
private theorem box12112_19_gram646_right_eq : splitChild? row12112Orientation.signs box12112_19_gram646_run32 0 0 3 6 (76643224788993) true = box12112_19_gram646_right := by decide +kernel

private def box12112_19_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram646_left.bind (run row12112Orientation.signs 19 0x72857563b26376b2b372b36272857563b26376b2b37272857563b2635163865376b2b3726532))).map Grid.toRows)
private def box12112_19_gram647_run0 : Option (Grid 12) := box12112_19_gram647_run0Rows.map Grid.ofRows
private theorem box12112_19_gram647_run0_eq : (box12112_19_gram646_left.bind (run row12112Orientation.signs 19 0x72857563b26376b2b372b36272857563b26376b2b37272857563b2635163865376b2b3726532)) = box12112_19_gram647_run0 := by decide +kernel

private theorem box12112_19_gram647_run : box12112_19_gram646_left.bind (run row12112Orientation.signs 19 0x72857563b26376b2b372b36272857563b26376b2b37272857563b2635163865376b2b3726532) = box12112_19_gram647_run0 :=
  box12112_19_gram647_run0_eq

private def box12112_19_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram647_run0 0 0 2 3 (35731170198992) false).map Grid.toRows)
private def box12112_19_gram647_left : Option (Grid 12) := box12112_19_gram647_leftRows.map Grid.ofRows
private theorem box12112_19_gram647_left_eq : splitChild? row12112Orientation.signs box12112_19_gram647_run0 0 0 2 3 (35731170198992) false = box12112_19_gram647_left := by decide +kernel

private def box12112_19_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram647_run0 0 0 2 3 (35731170198992) true).map Grid.toRows)
private def box12112_19_gram647_right : Option (Grid 12) := box12112_19_gram647_rightRows.map Grid.ofRows
private theorem box12112_19_gram647_right_eq : splitChild? row12112Orientation.signs box12112_19_gram647_run0 0 0 2 3 (35731170198992) true = box12112_19_gram647_right := by decide +kernel

private def box12112_19_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram647_left.bind (run row12112Orientation.signs 32 0x51bab1a5b583b873b5635163b372b3626532b132a132a3b853b8a2b8a8b5a2857285b583b873b5637563b26376b2b372b362653253b8a3b6a8b5728572b3b873b5637563b26376b2b372b3626532613251322130))).map Grid.toRows)
private def box12112_19_gram648_run0 : Option (Grid 12) := box12112_19_gram648_run0Rows.map Grid.ofRows
private theorem box12112_19_gram648_run0_eq : (box12112_19_gram647_left.bind (run row12112Orientation.signs 32 0x51bab1a5b583b873b5635163b372b3626532b132a132a3b853b8a2b8a8b5a2857285b583b873b5637563b26376b2b372b362653253b8a3b6a8b5728572b3b873b5637563b26376b2b372b3626532613251322130)) = box12112_19_gram648_run0 := by decide +kernel

private def box12112_19_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram648_run0.bind (run row12112Orientation.signs 10 0x51bab1a5b583b873b5635163b372b3626532b132))).map Grid.toRows)
private def box12112_19_gram648_run32 : Option (Grid 12) := box12112_19_gram648_run32Rows.map Grid.ofRows
private theorem box12112_19_gram648_run32_eq : (box12112_19_gram648_run0.bind (run row12112Orientation.signs 10 0x51bab1a5b583b873b5635163b372b3626532b132)) = box12112_19_gram648_run32 := by decide +kernel

private theorem box12112_19_gram648_run : box12112_19_gram647_left.bind (run row12112Orientation.signs 42 0x51bab1a5b583b873b5635163b372b3626532b132a132a3b853b8a2b8a8b5a2857285b583b873b5637563b26376b2b372b362653253b8a3b6a8b5728572b3b873b5637563b26376b2b372b3626532613251322130) = box12112_19_gram648_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5b583b873b5635163b372b3626532b132a132a3b853b8a2b8a8b5a2857285b583b873b5637563b26376b2b372b362653253b8a3b6a8b5728572b3b873b5637563b26376b2b372b3626532613251322130 box12112_19_gram648_run0_eq (box12112_19_gram648_run32_eq)

def box12112_19_gram648 : Tree 12 := .close 42 0x51bab1a5b583b873b5635163b372b3626532b132a132a3b853b8a2b8a8b5a2857285b583b873b5637563b26376b2b372b362653253b8a3b6a8b5728572b3b873b5637563b26376b2b372b3626532613251322130
private theorem box12112_19_gram648_checked : box12112_19_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram647_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram648_run (by decide +kernel)

private def box12112_19_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram647_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172b3626532b13251329271a1505120a0b85386a8b57285758372837183b873b563b263b063506386535382b372b3629162b062806281528632653281326132513260329271a0212130))).map Grid.toRows)
private def box12112_19_gram649_run0 : Option (Grid 12) := box12112_19_gram649_run0Rows.map Grid.ofRows
private theorem box12112_19_gram649_run0_eq : (box12112_19_gram647_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172b3626532b13251329271a1505120a0b85386a8b57285758372837183b873b563b263b063506386535382b372b3629162b062806281528632653281326132513260329271a0212130)) = box12112_19_gram649_run0 := by decide +kernel

private def box12112_19_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram649_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a194b563b3729172b3626532b1325132))).map Grid.toRows)
private def box12112_19_gram649_run32 : Option (Grid 12) := box12112_19_gram649_run32Rows.map Grid.ofRows
private theorem box12112_19_gram649_run32_eq : (box12112_19_gram649_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a194b563b3729172b3626532b1325132)) = box12112_19_gram649_run32 := by decide +kernel

private theorem box12112_19_gram649_run : box12112_19_gram647_right.bind (run row12112Orientation.signs 42 0x51bab1a5a194b563b3729172b3626532b13251329271a1505120a0b85386a8b57285758372837183b873b563b263b063506386535382b372b3629162b062806281528632653281326132513260329271a0212130) = box12112_19_gram649_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5a194b563b3729172b3626532b13251329271a1505120a0b85386a8b57285758372837183b873b563b263b063506386535382b372b3629162b062806281528632653281326132513260329271a0212130 box12112_19_gram649_run0_eq (box12112_19_gram649_run32_eq)

def box12112_19_gram649 : Tree 12 := .close 42 0x51bab1a5a194b563b3729172b3626532b13251329271a1505120a0b85386a8b57285758372837183b873b563b263b063506386535382b372b3629162b062806281528632653281326132513260329271a0212130
private theorem box12112_19_gram649_checked : box12112_19_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram647_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram649_run (by decide +kernel)

def box12112_19_gram647 : Tree 12 := .split 19 0x72857563b26376b2b372b36272857563b26376b2b37272857563b2635163865376b2b3726532 2 3 (35731170198992) box12112_19_gram648 box12112_19_gram649
private theorem box12112_19_gram647_checked : box12112_19_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram646_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram647_run box12112_19_gram647_left_eq box12112_19_gram647_right_eq box12112_19_gram648_checked box12112_19_gram649_checked

private def box12112_19_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram646_right.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b2635163b372b3626532a7b853b8728576b3b873b5637563b263b372b362728576b37563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_19_gram650_run0 : Option (Grid 12) := box12112_19_gram650_run0Rows.map Grid.ofRows
private theorem box12112_19_gram650_run0_eq : (box12112_19_gram646_right.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b2635163b372b3626532a7b853b8728576b3b873b5637563b263b372b362728576b37563b26376b2b372b3626532)) = box12112_19_gram650_run0 := by decide +kernel

private def box12112_19_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram650_run0.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372))).map Grid.toRows)
private def box12112_19_gram650_run32 : Option (Grid 12) := box12112_19_gram650_run32Rows.map Grid.ofRows
private theorem box12112_19_gram650_run32_eq : (box12112_19_gram650_run0.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372)) = box12112_19_gram650_run32 := by decide +kernel

private def box12112_19_gram650_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram650_run32.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b873))).map Grid.toRows)
private def box12112_19_gram650_run64 : Option (Grid 12) := box12112_19_gram650_run64Rows.map Grid.ofRows
private theorem box12112_19_gram650_run64_eq : (box12112_19_gram650_run32.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b873)) = box12112_19_gram650_run64 := by decide +kernel

private def box12112_19_gram650_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram650_run64.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372))).map Grid.toRows)
private def box12112_19_gram650_run96 : Option (Grid 12) := box12112_19_gram650_run96Rows.map Grid.ofRows
private theorem box12112_19_gram650_run96_eq : (box12112_19_gram650_run64.bind (run row12112Orientation.signs 32 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372)) = box12112_19_gram650_run96 := by decide +kernel

private def box12112_19_gram650_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram650_run96.bind (run row12112Orientation.signs 11 0x43b2b372b342b43242514321213054ba51ba32b642a5))).map Grid.toRows)
private def box12112_19_gram650_run128 : Option (Grid 12) := box12112_19_gram650_run128Rows.map Grid.ofRows
private theorem box12112_19_gram650_run128_eq : (box12112_19_gram650_run96.bind (run row12112Orientation.signs 11 0x43b2b372b342b43242514321213054ba51ba32b642a5)) = box12112_19_gram650_run128 := by decide +kernel

private theorem box12112_19_gram650_run : box12112_19_gram646_right.bind (run row12112Orientation.signs 139 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b2635163b372b3626532a7b853b8728576b3b873b5637563b263b372b362728576b37563b26376b2b372b3626532) = box12112_19_gram650_run128 :=
  run_from_eq row12112Orientation.signs 32 107 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b2635163b372b3626532a7b853b8728576b3b873b5637563b263b372b362728576b37563b26376b2b372b3626532 box12112_19_gram650_run0_eq (run_from_eq row12112Orientation.signs 32 75 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372 box12112_19_gram650_run32_eq (run_from_eq row12112Orientation.signs 32 43 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b873 box12112_19_gram650_run64_eq (run_from_eq row12112Orientation.signs 32 11 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372 box12112_19_gram650_run96_eq (box12112_19_gram650_run128_eq))))

def box12112_19_gram650 : Tree 12 := .close 139 0x43b2b372b342b43242514321213054ba51ba32b642a57285a165b5637563b2632153b372b3626532b432b13251324251213054ba51ba53b8a2b832b642a57285a86576b3b583b8738673b5637563b26351638653b372b36276326532b132a1325132a6b8a3b853b8a2b87285a86576b372b3b8738673b5637563b2638653b372b36276326532a6b853b8a8b5a285728576b3b583b8738673b5637563b2638653b372b362a6326532a3b853b8a2b8a8b5a285728576b3b583b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b2635163b372b3626532a7b853b8728576b3b873b5637563b263b372b362728576b37563b26376b2b372b3626532
private theorem box12112_19_gram650_checked : box12112_19_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram646_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram650_run (by decide +kernel)

def box12112_19_gram646 : Tree 12 := .split 47 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b37272857563b26376b2b37272857563b26376b2b36272857563b26376b2b3877285b873b2635082 3 6 (76643224788993) box12112_19_gram647 box12112_19_gram650
private theorem box12112_19_gram646_checked : box12112_19_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram644_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram646_run box12112_19_gram646_left_eq box12112_19_gram646_right_eq box12112_19_gram647_checked box12112_19_gram650_checked

def box12112_19_gram644 : Tree 12 := .split 13 0xb387b873b387b873b173b36272837563b2635162653261322130 2 8 (-184529626984457) box12112_19_gram645 box12112_19_gram646
private theorem box12112_19_gram644_checked : box12112_19_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram643_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram644_run box12112_19_gram644_left_eq box12112_19_gram644_right_eq box12112_19_gram645_checked box12112_19_gram646_checked

private def box12112_19_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram643_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram651_run0 : Option (Grid 12) := box12112_19_gram651_run0Rows.map Grid.ofRows
private theorem box12112_19_gram651_run0_eq : (box12112_19_gram643_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram651_run0 := by decide +kernel

private theorem box12112_19_gram651_run : box12112_19_gram643_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram651_run0 :=
  box12112_19_gram651_run0_eq

def box12112_19_gram651 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram651_checked : box12112_19_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram643_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram651_run (by decide +kernel)

def box12112_19_gram643 : Tree 12 := .split 0 0x0 2 3 (47601019977216) box12112_19_gram644 box12112_19_gram651
private theorem box12112_19_gram643_checked : box12112_19_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram642_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram643_run box12112_19_gram643_left_eq box12112_19_gram643_right_eq box12112_19_gram644_checked box12112_19_gram651_checked

private theorem box12112_19_gram652_run : box12112_19_gram642_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram642_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram642_right

private def box12112_19_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram642_right 0 0 2 3 (47601019977216) false).map Grid.toRows)
private def box12112_19_gram652_left : Option (Grid 12) := box12112_19_gram652_leftRows.map Grid.ofRows
private theorem box12112_19_gram652_left_eq : splitChild? row12112Orientation.signs box12112_19_gram642_right 0 0 2 3 (47601019977216) false = box12112_19_gram652_left := by decide +kernel

private def box12112_19_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram642_right 0 0 2 3 (47601019977216) true).map Grid.toRows)
private def box12112_19_gram652_right : Option (Grid 12) := box12112_19_gram652_rightRows.map Grid.ofRows
private theorem box12112_19_gram652_right_eq : splitChild? row12112Orientation.signs box12112_19_gram642_right 0 0 2 3 (47601019977216) true = box12112_19_gram652_right := by decide +kernel

private def box12112_19_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram652_left.bind (run row12112Orientation.signs 32 0xa7b853b8b387a8b576b3b873b263b362b53253b8b387b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b263b387b873b362b387a285b873b263b362b26360322130))).map Grid.toRows)
private def box12112_19_gram653_run0 : Option (Grid 12) := box12112_19_gram653_run0Rows.map Grid.ofRows
private theorem box12112_19_gram653_run0_eq : (box12112_19_gram652_left.bind (run row12112Orientation.signs 32 0xa7b853b8b387a8b576b3b873b263b362b53253b8b387b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b263b387b873b362b387a285b873b263b362b26360322130)) = box12112_19_gram653_run0 := by decide +kernel

private def box12112_19_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram653_run0.bind (run row12112Orientation.signs 7 0xa7b853b8b387a8b576b3b873b263))).map Grid.toRows)
private def box12112_19_gram653_run32 : Option (Grid 12) := box12112_19_gram653_run32Rows.map Grid.ofRows
private theorem box12112_19_gram653_run32_eq : (box12112_19_gram653_run0.bind (run row12112Orientation.signs 7 0xa7b853b8b387a8b576b3b873b263)) = box12112_19_gram653_run32 := by decide +kernel

private theorem box12112_19_gram653_run : box12112_19_gram652_left.bind (run row12112Orientation.signs 39 0xa7b853b8b387a8b576b3b873b263b362b53253b8b387b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b263b387b873b362b387a285b873b263b362b26360322130) = box12112_19_gram653_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa7b853b8b387a8b576b3b873b263b362b53253b8b387b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b263b387b873b362b387a285b873b263b362b26360322130 box12112_19_gram653_run0_eq (box12112_19_gram653_run32_eq)

private def box12112_19_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram653_run32 0 0 2 8 (-184529626984457) false).map Grid.toRows)
private def box12112_19_gram653_left : Option (Grid 12) := box12112_19_gram653_leftRows.map Grid.ofRows
private theorem box12112_19_gram653_left_eq : splitChild? row12112Orientation.signs box12112_19_gram653_run32 0 0 2 8 (-184529626984457) false = box12112_19_gram653_left := by decide +kernel

private def box12112_19_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram653_run32 0 0 2 8 (-184529626984457) true).map Grid.toRows)
private def box12112_19_gram653_right : Option (Grid 12) := box12112_19_gram653_rightRows.map Grid.ofRows
private theorem box12112_19_gram653_right_eq : splitChild? row12112Orientation.signs box12112_19_gram653_run32 0 0 2 8 (-184529626984457) true = box12112_19_gram653_right := by decide +kernel

private def box12112_19_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram653_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_19_gram654_run0 : Option (Grid 12) := box12112_19_gram654_run0Rows.map Grid.ofRows
private theorem box12112_19_gram654_run0_eq : (box12112_19_gram653_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_19_gram654_run0 := by decide +kernel

private theorem box12112_19_gram654_run : box12112_19_gram653_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_19_gram654_run0 :=
  box12112_19_gram654_run0_eq

def box12112_19_gram654 : Tree 12 := .close 1 0x8120
private theorem box12112_19_gram654_checked : box12112_19_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram654_run (by decide +kernel)

private def box12112_19_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram653_right.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b5326532a1326132a3b853b8a2b8a8b5a3b5728572b3b583b873b5637563b263a253b372b36265325120a3b853b8a3b7728576b3b8737563b2635063b362b5326532))).map Grid.toRows)
private def box12112_19_gram655_run0 : Option (Grid 12) := box12112_19_gram655_run0Rows.map Grid.ofRows
private theorem box12112_19_gram655_run0_eq : (box12112_19_gram653_right.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b5326532a1326132a3b853b8a2b8a8b5a3b5728572b3b583b873b5637563b263a253b372b36265325120a3b853b8a3b7728576b3b8737563b2635063b362b5326532)) = box12112_19_gram655_run0 := by decide +kernel

private def box12112_19_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram655_run0.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b532))).map Grid.toRows)
private def box12112_19_gram655_run32 : Option (Grid 12) := box12112_19_gram655_run32Rows.map Grid.ofRows
private theorem box12112_19_gram655_run32_eq : (box12112_19_gram655_run0.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b532)) = box12112_19_gram655_run32 := by decide +kernel

private def box12112_19_gram655_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram655_run32.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563))).map Grid.toRows)
private def box12112_19_gram655_run64 : Option (Grid 12) := box12112_19_gram655_run64Rows.map Grid.ofRows
private theorem box12112_19_gram655_run64_eq : (box12112_19_gram655_run32.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563)) = box12112_19_gram655_run64 := by decide +kernel

private def box12112_19_gram655_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram655_run64.bind (run row12112Orientation.signs 13 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba))).map Grid.toRows)
private def box12112_19_gram655_run96 : Option (Grid 12) := box12112_19_gram655_run96Rows.map Grid.ofRows
private theorem box12112_19_gram655_run96_eq : (box12112_19_gram655_run64.bind (run row12112Orientation.signs 13 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba)) = box12112_19_gram655_run96 := by decide +kernel

private theorem box12112_19_gram655_run : box12112_19_gram653_right.bind (run row12112Orientation.signs 109 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b5326532a1326132a3b853b8a2b8a8b5a3b5728572b3b583b873b5637563b263a253b372b36265325120a3b853b8a3b7728576b3b8737563b2635063b362b5326532) = box12112_19_gram655_run96 :=
  run_from_eq row12112Orientation.signs 32 77 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b5326532a1326132a3b853b8a2b8a8b5a3b5728572b3b583b873b5637563b263a253b372b36265325120a3b853b8a3b7728576b3b8737563b2635063b362b5326532 box12112_19_gram655_run0_eq (run_from_eq row12112Orientation.signs 32 45 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b532 box12112_19_gram655_run32_eq (run_from_eq row12112Orientation.signs 32 13 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563 box12112_19_gram655_run64_eq (box12112_19_gram655_run96_eq)))

def box12112_19_gram655 : Tree 12 := .close 109 0xa4b3b4a3a3b243b2b372b362b43242a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b8737563b263a25376b2b372b362b5326532b13261325132a3212130a6b853b8a2b832b67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b642969286a8b5728572b3b583b8737563b26351638653a25376b2b372b362a632b5326532a1326132a3b853b8a2b8a8b5a3b5728572b3b583b873b5637563b263a253b372b36265325120a3b853b8a3b7728576b3b8737563b2635063b362b5326532
private theorem box12112_19_gram655_checked : box12112_19_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram655_run (by decide +kernel)

def box12112_19_gram653 : Tree 12 := .split 39 0xa7b853b8b387a8b576b3b873b263b362b53253b8b387b873b263b362b387b873b263b362b532b387b873b263b362b387b873b263b362b263b387b873b362b387a285b873b263b362b26360322130 2 8 (-184529626984457) box12112_19_gram654 box12112_19_gram655
private theorem box12112_19_gram653_checked : box12112_19_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram652_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram653_run box12112_19_gram653_left_eq box12112_19_gram653_right_eq box12112_19_gram654_checked box12112_19_gram655_checked

private def box12112_19_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram652_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram656_run0 : Option (Grid 12) := box12112_19_gram656_run0Rows.map Grid.ofRows
private theorem box12112_19_gram656_run0_eq : (box12112_19_gram652_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram656_run0 := by decide +kernel

private theorem box12112_19_gram656_run : box12112_19_gram652_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram656_run0 :=
  box12112_19_gram656_run0_eq

def box12112_19_gram656 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram656_checked : box12112_19_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram652_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram656_run (by decide +kernel)

def box12112_19_gram652 : Tree 12 := .split 0 0x0 2 3 (47601019977216) box12112_19_gram653 box12112_19_gram656
private theorem box12112_19_gram652_checked : box12112_19_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram642_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram652_run box12112_19_gram652_left_eq box12112_19_gram652_right_eq box12112_19_gram653_checked box12112_19_gram656_checked

def box12112_19_gram642 : Tree 12 := .split 1 0x6582 3 6 (88537680917979) box12112_19_gram643 box12112_19_gram652
theorem box12112_19_gram642_checked : box12112_19_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram641_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram642_run box12112_19_gram642_left_eq box12112_19_gram642_right_eq box12112_19_gram643_checked box12112_19_gram652_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
