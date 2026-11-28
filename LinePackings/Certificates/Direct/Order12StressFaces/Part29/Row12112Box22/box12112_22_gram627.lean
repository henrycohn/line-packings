module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram599_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132))).map Grid.toRows)
private def box12112_22_gram627_run0 : Option (Grid 12) := box12112_22_gram627_run0Rows.map Grid.ofRows
private theorem box12112_22_gram627_run0_eq : (box12112_22_gram599_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132)) = box12112_22_gram627_run0 := by decide +kernel

private theorem box12112_22_gram627_run : box12112_22_gram599_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132) = box12112_22_gram627_run0 :=
  box12112_22_gram627_run0_eq

private def box12112_22_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram627_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram627_left : Option (Grid 12) := box12112_22_gram627_leftRows.map Grid.ofRows
private theorem box12112_22_gram627_left_eq : splitChild? row12112Orientation.signs box12112_22_gram627_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram627_left := by decide +kernel

private def box12112_22_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram627_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram627_right : Option (Grid 12) := box12112_22_gram627_rightRows.map Grid.ofRows
private theorem box12112_22_gram627_right_eq : splitChild? row12112Orientation.signs box12112_22_gram627_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram627_right := by decide +kernel

private def box12112_22_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram627_left.bind (run row12112Orientation.signs 6 0xb173b263b372b26372857283))).map Grid.toRows)
private def box12112_22_gram628_run0 : Option (Grid 12) := box12112_22_gram628_run0Rows.map Grid.ofRows
private theorem box12112_22_gram628_run0_eq : (box12112_22_gram627_left.bind (run row12112Orientation.signs 6 0xb173b263b372b26372857283)) = box12112_22_gram628_run0 := by decide +kernel

private theorem box12112_22_gram628_run : box12112_22_gram627_left.bind (run row12112Orientation.signs 6 0xb173b263b372b26372857283) = box12112_22_gram628_run0 :=
  box12112_22_gram628_run0_eq

private def box12112_22_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram628_run0 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram628_left : Option (Grid 12) := box12112_22_gram628_leftRows.map Grid.ofRows
private theorem box12112_22_gram628_left_eq : splitChild? row12112Orientation.signs box12112_22_gram628_run0 0 0 2 3 (38569662837059) false = box12112_22_gram628_left := by decide +kernel

private def box12112_22_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram628_run0 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram628_right : Option (Grid 12) := box12112_22_gram628_rightRows.map Grid.ofRows
private theorem box12112_22_gram628_right_eq : splitChild? row12112Orientation.signs box12112_22_gram628_run0 0 0 2 3 (38569662837059) true = box12112_22_gram628_right := by decide +kernel

private def box12112_22_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram628_left.bind (run row12112Orientation.signs 19 0x7285b263b37275327285b263b37275327285b263b37275327285b2637283b372753251322130))).map Grid.toRows)
private def box12112_22_gram629_run0 : Option (Grid 12) := box12112_22_gram629_run0Rows.map Grid.ofRows
private theorem box12112_22_gram629_run0_eq : (box12112_22_gram628_left.bind (run row12112Orientation.signs 19 0x7285b263b37275327285b263b37275327285b263b37275327285b2637283b372753251322130)) = box12112_22_gram629_run0 := by decide +kernel

private theorem box12112_22_gram629_run : box12112_22_gram628_left.bind (run row12112Orientation.signs 19 0x7285b263b37275327285b263b37275327285b263b37275327285b2637283b372753251322130) = box12112_22_gram629_run0 :=
  box12112_22_gram629_run0_eq

private def box12112_22_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram629_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram629_left : Option (Grid 12) := box12112_22_gram629_leftRows.map Grid.ofRows
private theorem box12112_22_gram629_left_eq : splitChild? row12112Orientation.signs box12112_22_gram629_run0 0 0 3 6 (53975386756422) false = box12112_22_gram629_left := by decide +kernel

private def box12112_22_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram629_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram629_right : Option (Grid 12) := box12112_22_gram629_rightRows.map Grid.ofRows
private theorem box12112_22_gram629_right_eq : splitChild? row12112Orientation.signs box12112_22_gram629_run0 0 0 3 6 (53975386756422) true = box12112_22_gram629_right := by decide +kernel

private def box12112_22_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram629_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b2637683516365326132))).map Grid.toRows)
private def box12112_22_gram630_run0 : Option (Grid 12) := box12112_22_gram630_run0Rows.map Grid.ofRows
private theorem box12112_22_gram630_run0_eq : (box12112_22_gram629_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b2637683516365326132)) = box12112_22_gram630_run0 := by decide +kernel

private theorem box12112_22_gram630_run : box12112_22_gram629_left.bind (run row12112Orientation.signs 9 0xb263b37272857563b2637683516365326132) = box12112_22_gram630_run0 :=
  box12112_22_gram630_run0_eq

private def box12112_22_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram630_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram630_left : Option (Grid 12) := box12112_22_gram630_leftRows.map Grid.ofRows
private theorem box12112_22_gram630_left_eq : splitChild? row12112Orientation.signs box12112_22_gram630_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram630_left := by decide +kernel

private def box12112_22_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram630_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram630_right : Option (Grid 12) := box12112_22_gram630_rightRows.map Grid.ofRows
private theorem box12112_22_gram630_right_eq : splitChild? row12112Orientation.signs box12112_22_gram630_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram630_right := by decide +kernel

private def box12112_22_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram630_left.bind (run row12112Orientation.signs 18 0xa3b5b372a3b6b563b263a6b2b3727285b263b37275327285b263b3727532a28572835082))).map Grid.toRows)
private def box12112_22_gram631_run0 : Option (Grid 12) := box12112_22_gram631_run0Rows.map Grid.ofRows
private theorem box12112_22_gram631_run0_eq : (box12112_22_gram630_left.bind (run row12112Orientation.signs 18 0xa3b5b372a3b6b563b263a6b2b3727285b263b37275327285b263b3727532a28572835082)) = box12112_22_gram631_run0 := by decide +kernel

private theorem box12112_22_gram631_run : box12112_22_gram630_left.bind (run row12112Orientation.signs 18 0xa3b5b372a3b6b563b263a6b2b3727285b263b37275327285b263b3727532a28572835082) = box12112_22_gram631_run0 :=
  box12112_22_gram631_run0_eq

private def box12112_22_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram631_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram631_left : Option (Grid 12) := box12112_22_gram631_leftRows.map Grid.ofRows
private theorem box12112_22_gram631_left_eq : splitChild? row12112Orientation.signs box12112_22_gram631_run0 0 0 2 3 (32032816621078) false = box12112_22_gram631_left := by decide +kernel

private def box12112_22_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram631_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram631_right : Option (Grid 12) := box12112_22_gram631_rightRows.map Grid.ofRows
private theorem box12112_22_gram631_right_eq : splitChild? row12112Orientation.signs box12112_22_gram631_run0 0 0 2 3 (32032816621078) true = box12112_22_gram631_right := by decide +kernel

private def box12112_22_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram631_left.bind (run row12112Orientation.signs 21 0xb1a4b432b132a1324310b372a15242514051421054baa2b8a8b5a3657283b873b263b372b36251322130))).map Grid.toRows)
private def box12112_22_gram632_run0 : Option (Grid 12) := box12112_22_gram632_run0Rows.map Grid.ofRows
private theorem box12112_22_gram632_run0_eq : (box12112_22_gram631_left.bind (run row12112Orientation.signs 21 0xb1a4b432b132a1324310b372a15242514051421054baa2b8a8b5a3657283b873b263b372b36251322130)) = box12112_22_gram632_run0 := by decide +kernel

private theorem box12112_22_gram632_run : box12112_22_gram631_left.bind (run row12112Orientation.signs 21 0xb1a4b432b132a1324310b372a15242514051421054baa2b8a8b5a3657283b873b263b372b36251322130) = box12112_22_gram632_run0 :=
  box12112_22_gram632_run0_eq

def box12112_22_gram632 : Tree 12 := .close 21 0xb1a4b432b132a1324310b372a15242514051421054baa2b8a8b5a3657283b873b263b372b36251322130
private theorem box12112_22_gram632_checked : box12112_22_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram632_run (by decide +kernel)

private def box12112_22_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram631_right.bind (run row12112Orientation.signs 17 0x51bab1a5a194b563b3729172a152b132713272857283b263a2537532653251322130))).map Grid.toRows)
private def box12112_22_gram633_run0 : Option (Grid 12) := box12112_22_gram633_run0Rows.map Grid.ofRows
private theorem box12112_22_gram633_run0_eq : (box12112_22_gram631_right.bind (run row12112Orientation.signs 17 0x51bab1a5a194b563b3729172a152b132713272857283b263a2537532653251322130)) = box12112_22_gram633_run0 := by decide +kernel

private theorem box12112_22_gram633_run : box12112_22_gram631_right.bind (run row12112Orientation.signs 17 0x51bab1a5a194b563b3729172a152b132713272857283b263a2537532653251322130) = box12112_22_gram633_run0 :=
  box12112_22_gram633_run0_eq

def box12112_22_gram633 : Tree 12 := .close 17 0x51bab1a5a194b563b3729172a152b132713272857283b263a2537532653251322130
private theorem box12112_22_gram633_checked : box12112_22_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram631_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram633_run (by decide +kernel)

def box12112_22_gram631 : Tree 12 := .split 18 0xa3b5b372a3b6b563b263a6b2b3727285b263b37275327285b263b3727532a28572835082 2 3 (32032816621078) box12112_22_gram632 box12112_22_gram633
private theorem box12112_22_gram631_checked : box12112_22_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram631_run box12112_22_gram631_left_eq box12112_22_gram631_right_eq box12112_22_gram632_checked box12112_22_gram633_checked

private def box12112_22_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram630_right.bind (run row12112Orientation.signs 29 0x51baa186a8b5b1a5b873b563a6b2b372a152b832b532b13281325132a2b85386a8b5a285b873b563b2638163b37286326532728353828652b832))).map Grid.toRows)
private def box12112_22_gram634_run0 : Option (Grid 12) := box12112_22_gram634_run0Rows.map Grid.ofRows
private theorem box12112_22_gram634_run0_eq : (box12112_22_gram630_right.bind (run row12112Orientation.signs 29 0x51baa186a8b5b1a5b873b563a6b2b372a152b832b532b13281325132a2b85386a8b5a285b873b563b2638163b37286326532728353828652b832)) = box12112_22_gram634_run0 := by decide +kernel

private theorem box12112_22_gram634_run : box12112_22_gram630_right.bind (run row12112Orientation.signs 29 0x51baa186a8b5b1a5b873b563a6b2b372a152b832b532b13281325132a2b85386a8b5a285b873b563b2638163b37286326532728353828652b832) = box12112_22_gram634_run0 :=
  box12112_22_gram634_run0_eq

def box12112_22_gram634 : Tree 12 := .close 29 0x51baa186a8b5b1a5b873b563a6b2b372a152b832b532b13281325132a2b85386a8b5a285b873b563b2638163b37286326532728353828652b832
private theorem box12112_22_gram634_checked : box12112_22_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram634_run (by decide +kernel)

def box12112_22_gram630 : Tree 12 := .split 9 0xb263b37272857563b2637683516365326132 2 8 (-150992513048509) box12112_22_gram631 box12112_22_gram634
private theorem box12112_22_gram630_checked : box12112_22_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram630_run box12112_22_gram630_left_eq box12112_22_gram630_right_eq box12112_22_gram631_checked box12112_22_gram634_checked

private def box12112_22_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram629_right.bind (run row12112Orientation.signs 32 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632b532a3b8a2b8a8b572b3b873b563b263b372b362728572b37563b263b372b362a152a2b8a3b6a8b5728576b3b8737563b2635163a6b2b372b362b53265326132))).map Grid.toRows)
private def box12112_22_gram635_run0 : Option (Grid 12) := box12112_22_gram635_run0Rows.map Grid.ofRows
private theorem box12112_22_gram635_run0_eq : (box12112_22_gram629_right.bind (run row12112Orientation.signs 32 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632b532a3b8a2b8a8b572b3b873b563b263b372b362728572b37563b263b372b362a152a2b8a3b6a8b5728576b3b8737563b2635163a6b2b372b362b53265326132)) = box12112_22_gram635_run0 := by decide +kernel

private def box12112_22_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram635_run0.bind (run row12112Orientation.signs 32 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632))).map Grid.toRows)
private def box12112_22_gram635_run32 : Option (Grid 12) := box12112_22_gram635_run32Rows.map Grid.ofRows
private theorem box12112_22_gram635_run32_eq : (box12112_22_gram635_run0.bind (run row12112Orientation.signs 32 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632)) = box12112_22_gram635_run32 := by decide +kernel

private def box12112_22_gram635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram635_run32.bind (run row12112Orientation.signs 4 0x31b6b1a5b5636153))).map Grid.toRows)
private def box12112_22_gram635_run64 : Option (Grid 12) := box12112_22_gram635_run64Rows.map Grid.ofRows
private theorem box12112_22_gram635_run64_eq : (box12112_22_gram635_run32.bind (run row12112Orientation.signs 4 0x31b6b1a5b5636153)) = box12112_22_gram635_run64 := by decide +kernel

private theorem box12112_22_gram635_run : box12112_22_gram629_right.bind (run row12112Orientation.signs 68 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632b532a3b8a2b8a8b572b3b873b563b263b372b362728572b37563b263b372b362a152a2b8a3b6a8b5728576b3b8737563b2635163a6b2b372b362b53265326132) = box12112_22_gram635_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632b532a3b8a2b8a8b572b3b873b563b263b372b362728572b37563b263b372b362a152a2b8a3b6a8b5728576b3b8737563b2635163a6b2b372b362b53265326132 box12112_22_gram635_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632 box12112_22_gram635_run32_eq (box12112_22_gram635_run64_eq))

def box12112_22_gram635 : Tree 12 := .close 68 0x31b6b1a5b5636153532151baa165b132a132a6b8a3b8a2b8a285a86582b3b873867376b2b372b362a3527632a6b8a2b8a8b57285b8738673b5637563b26376b2b372b362a6327632b532a3b8a2b8a8b572b3b873b563b263b372b362728572b37563b263b372b362a152a2b8a3b6a8b5728576b3b8737563b2635163a6b2b372b362b53265326132
private theorem box12112_22_gram635_checked : box12112_22_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram635_run (by decide +kernel)

def box12112_22_gram629 : Tree 12 := .split 19 0x7285b263b37275327285b263b37275327285b263b37275327285b2637283b372753251322130 3 6 (53975386756422) box12112_22_gram630 box12112_22_gram635
private theorem box12112_22_gram629_checked : box12112_22_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram629_run box12112_22_gram629_left_eq box12112_22_gram629_right_eq box12112_22_gram630_checked box12112_22_gram635_checked

private def box12112_22_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram628_right.bind (run row12112Orientation.signs 18 0x7285b063b3727532713292717285b263b372753272857283b263b3727532513260322130))).map Grid.toRows)
private def box12112_22_gram636_run0 : Option (Grid 12) := box12112_22_gram636_run0Rows.map Grid.ofRows
private theorem box12112_22_gram636_run0_eq : (box12112_22_gram628_right.bind (run row12112Orientation.signs 18 0x7285b063b3727532713292717285b263b372753272857283b263b3727532513260322130)) = box12112_22_gram636_run0 := by decide +kernel

private theorem box12112_22_gram636_run : box12112_22_gram628_right.bind (run row12112Orientation.signs 18 0x7285b063b3727532713292717285b263b372753272857283b263b3727532513260322130) = box12112_22_gram636_run0 :=
  box12112_22_gram636_run0_eq

private def box12112_22_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram636_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram636_left : Option (Grid 12) := box12112_22_gram636_leftRows.map Grid.ofRows
private theorem box12112_22_gram636_left_eq : splitChild? row12112Orientation.signs box12112_22_gram636_run0 0 0 3 6 (53975386756422) false = box12112_22_gram636_left := by decide +kernel

private def box12112_22_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram636_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram636_right : Option (Grid 12) := box12112_22_gram636_rightRows.map Grid.ofRows
private theorem box12112_22_gram636_right_eq : splitChild? row12112Orientation.signs box12112_22_gram636_run0 0 0 3 6 (53975386756422) true = box12112_22_gram636_right := by decide +kernel

private def box12112_22_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram636_left.bind (run row12112Orientation.signs 17 0xb132b032b372b563b263b372b263b372b263b372a0525032b2635063936265326032))).map Grid.toRows)
private def box12112_22_gram637_run0 : Option (Grid 12) := box12112_22_gram637_run0Rows.map Grid.ofRows
private theorem box12112_22_gram637_run0_eq : (box12112_22_gram636_left.bind (run row12112Orientation.signs 17 0xb132b032b372b563b263b372b263b372b263b372a0525032b2635063936265326032)) = box12112_22_gram637_run0 := by decide +kernel

private theorem box12112_22_gram637_run : box12112_22_gram636_left.bind (run row12112Orientation.signs 17 0xb132b032b372b563b263b372b263b372b263b372a0525032b2635063936265326032) = box12112_22_gram637_run0 :=
  box12112_22_gram637_run0_eq

private def box12112_22_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram637_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram637_left : Option (Grid 12) := box12112_22_gram637_leftRows.map Grid.ofRows
private theorem box12112_22_gram637_left_eq : splitChild? row12112Orientation.signs box12112_22_gram637_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram637_left := by decide +kernel

private def box12112_22_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram637_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram637_right : Option (Grid 12) := box12112_22_gram637_rightRows.map Grid.ofRows
private theorem box12112_22_gram637_right_eq : splitChild? row12112Orientation.signs box12112_22_gram637_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram637_right := by decide +kernel

private def box12112_22_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram637_left.bind (run row12112Orientation.signs 32 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293628052753271329271a1505120a0b8a8b57285728391835082b8328132))).map Grid.toRows)
private def box12112_22_gram638_run0 : Option (Grid 12) := box12112_22_gram638_run0Rows.map Grid.ofRows
private theorem box12112_22_gram638_run0_eq : (box12112_22_gram637_left.bind (run row12112Orientation.signs 32 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293628052753271329271a1505120a0b8a8b57285728391835082b8328132)) = box12112_22_gram638_run0 := by decide +kernel

private def box12112_22_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram638_run0.bind (run row12112Orientation.signs 12 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263))).map Grid.toRows)
private def box12112_22_gram638_run32 : Option (Grid 12) := box12112_22_gram638_run32Rows.map Grid.ofRows
private theorem box12112_22_gram638_run32_eq : (box12112_22_gram638_run0.bind (run row12112Orientation.signs 12 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263)) = box12112_22_gram638_run32 := by decide +kernel

private theorem box12112_22_gram638_run : box12112_22_gram637_left.bind (run row12112Orientation.signs 44 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293628052753271329271a1505120a0b8a8b57285728391835082b8328132) = box12112_22_gram638_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293628052753271329271a1505120a0b8a8b57285728391835082b8328132 box12112_22_gram638_run0_eq (box12112_22_gram638_run32_eq)

def box12112_22_gram638 : Tree 12 := .close 44 0xb1a2a1525132a2b1a251325151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293628052753271329271a1505120a0b8a8b57285728391835082b8328132
private theorem box12112_22_gram638_checked : box12112_22_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram638_run (by decide +kernel)

private def box12112_22_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram637_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_22_gram639_run0 : Option (Grid 12) := box12112_22_gram639_run0Rows.map Grid.ofRows
private theorem box12112_22_gram639_run0_eq : (box12112_22_gram637_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_22_gram639_run0 := by decide +kernel

private theorem box12112_22_gram639_run : box12112_22_gram637_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_22_gram639_run0 :=
  box12112_22_gram639_run0_eq

private def box12112_22_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram639_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram639_left : Option (Grid 12) := box12112_22_gram639_leftRows.map Grid.ofRows
private theorem box12112_22_gram639_left_eq : splitChild? row12112Orientation.signs box12112_22_gram639_run0 0 0 2 3 (45106509053039) false = box12112_22_gram639_left := by decide +kernel

private def box12112_22_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram639_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram639_right : Option (Grid 12) := box12112_22_gram639_rightRows.map Grid.ofRows
private theorem box12112_22_gram639_right_eq : splitChild? row12112Orientation.signs box12112_22_gram639_run0 0 0 2 3 (45106509053039) true = box12112_22_gram639_right := by decide +kernel

private def box12112_22_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram639_left.bind (run row12112Orientation.signs 21 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b03250322130))).map Grid.toRows)
private def box12112_22_gram640_run0 : Option (Grid 12) := box12112_22_gram640_run0Rows.map Grid.ofRows
private theorem box12112_22_gram640_run0_eq : (box12112_22_gram639_left.bind (run row12112Orientation.signs 21 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b03250322130)) = box12112_22_gram640_run0 := by decide +kernel

private theorem box12112_22_gram640_run : box12112_22_gram639_left.bind (run row12112Orientation.signs 21 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b03250322130) = box12112_22_gram640_run0 :=
  box12112_22_gram640_run0_eq

def box12112_22_gram640 : Tree 12 := .close 21 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b03250322130
private theorem box12112_22_gram640_checked : box12112_22_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram639_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram640_run (by decide +kernel)

private def box12112_22_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram639_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5639362b132813251322130))).map Grid.toRows)
private def box12112_22_gram641_run0 : Option (Grid 12) := box12112_22_gram641_run0Rows.map Grid.ofRows
private theorem box12112_22_gram641_run0_eq : (box12112_22_gram639_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5639362b132813251322130)) = box12112_22_gram641_run0 := by decide +kernel

private theorem box12112_22_gram641_run : box12112_22_gram639_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5639362b132813251322130) = box12112_22_gram641_run0 :=
  box12112_22_gram641_run0_eq

def box12112_22_gram641 : Tree 12 := .close 9 0xb1a5a1949183b5639362b132813251322130
private theorem box12112_22_gram641_checked : box12112_22_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram639_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram641_run (by decide +kernel)

def box12112_22_gram639 : Tree 12 := .split 3 0xb263b3727285 2 3 (45106509053039) box12112_22_gram640 box12112_22_gram641
private theorem box12112_22_gram639_checked : box12112_22_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram637_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram639_run box12112_22_gram639_left_eq box12112_22_gram639_right_eq box12112_22_gram640_checked box12112_22_gram641_checked

def box12112_22_gram637 : Tree 12 := .split 17 0xb132b032b372b563b263b372b263b372b263b372a0525032b2635063936265326032 2 8 (-150992513048509) box12112_22_gram638 box12112_22_gram639
private theorem box12112_22_gram637_checked : box12112_22_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram636_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram637_run box12112_22_gram637_left_eq box12112_22_gram637_right_eq box12112_22_gram638_checked box12112_22_gram639_checked

private def box12112_22_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram636_right.bind (run row12112Orientation.signs 14 0xb132b032b563b263b3727563b263b372a05250327683b26350636532))).map Grid.toRows)
private def box12112_22_gram642_run0 : Option (Grid 12) := box12112_22_gram642_run0Rows.map Grid.ofRows
private theorem box12112_22_gram642_run0_eq : (box12112_22_gram636_right.bind (run row12112Orientation.signs 14 0xb132b032b563b263b3727563b263b372a05250327683b26350636532)) = box12112_22_gram642_run0 := by decide +kernel

private theorem box12112_22_gram642_run : box12112_22_gram636_right.bind (run row12112Orientation.signs 14 0xb132b032b563b263b3727563b263b372a05250327683b26350636532) = box12112_22_gram642_run0 :=
  box12112_22_gram642_run0_eq

private def box12112_22_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram642_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram642_left : Option (Grid 12) := box12112_22_gram642_leftRows.map Grid.ofRows
private theorem box12112_22_gram642_left_eq : splitChild? row12112Orientation.signs box12112_22_gram642_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram642_left := by decide +kernel

private def box12112_22_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram642_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram642_right : Option (Grid 12) := box12112_22_gram642_rightRows.map Grid.ofRows
private theorem box12112_22_gram642_right_eq : splitChild? row12112Orientation.signs box12112_22_gram642_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram642_right := by decide +kernel

private def box12112_22_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram642_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5a194b563b37291729362a152b1327132a2b1a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a1505120a0b8a8b57285728350828052b832))).map Grid.toRows)
private def box12112_22_gram643_run0 : Option (Grid 12) := box12112_22_gram643_run0Rows.map Grid.ofRows
private theorem box12112_22_gram643_run0_eq : (box12112_22_gram642_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5a194b563b37291729362a152b1327132a2b1a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a1505120a0b8a8b57285728350828052b832)) = box12112_22_gram643_run0 := by decide +kernel

private def box12112_22_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram643_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba))).map Grid.toRows)
private def box12112_22_gram643_run32 : Option (Grid 12) := box12112_22_gram643_run32Rows.map Grid.ofRows
private theorem box12112_22_gram643_run32_eq : (box12112_22_gram643_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba)) = box12112_22_gram643_run32 := by decide +kernel

private theorem box12112_22_gram643_run : box12112_22_gram642_left.bind (run row12112Orientation.signs 37 0xb1a5a1949183815251bab1a5a194b563b37291729362a152b1327132a2b1a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a1505120a0b8a8b57285728350828052b832) = box12112_22_gram643_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a1949183815251bab1a5a194b563b37291729362a152b1327132a2b1a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a1505120a0b8a8b57285728350828052b832 box12112_22_gram643_run0_eq (box12112_22_gram643_run32_eq)

def box12112_22_gram643 : Tree 12 := .close 37 0xb1a5a1949183815251bab1a5a194b563b37291729362a152b1327132a2b1a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a1505120a0b8a8b57285728350828052b832
private theorem box12112_22_gram643_checked : box12112_22_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram642_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram643_run (by decide +kernel)

private def box12112_22_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram642_right.bind (run row12112Orientation.signs 18 0xa150a0b88062a052a285b032a8b58673b863b563b3727285b263b3727632753272855082))).map Grid.toRows)
private def box12112_22_gram644_run0 : Option (Grid 12) := box12112_22_gram644_run0Rows.map Grid.ofRows
private theorem box12112_22_gram644_run0_eq : (box12112_22_gram642_right.bind (run row12112Orientation.signs 18 0xa150a0b88062a052a285b032a8b58673b863b563b3727285b263b3727632753272855082)) = box12112_22_gram644_run0 := by decide +kernel

private theorem box12112_22_gram644_run : box12112_22_gram642_right.bind (run row12112Orientation.signs 18 0xa150a0b88062a052a285b032a8b58673b863b563b3727285b263b3727632753272855082) = box12112_22_gram644_run0 :=
  box12112_22_gram644_run0_eq

private def box12112_22_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram644_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram644_left : Option (Grid 12) := box12112_22_gram644_leftRows.map Grid.ofRows
private theorem box12112_22_gram644_left_eq : splitChild? row12112Orientation.signs box12112_22_gram644_run0 0 0 2 3 (45106509053039) false = box12112_22_gram644_left := by decide +kernel

private def box12112_22_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram644_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram644_right : Option (Grid 12) := box12112_22_gram644_rightRows.map Grid.ofRows
private theorem box12112_22_gram644_right_eq : splitChild? row12112Orientation.signs box12112_22_gram644_run0 0 0 2 3 (45106509053039) true = box12112_22_gram644_right := by decide +kernel

private def box12112_22_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram644_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_22_gram645_run0 : Option (Grid 12) := box12112_22_gram645_run0Rows.map Grid.ofRows
private theorem box12112_22_gram645_run0_eq : (box12112_22_gram644_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130)) = box12112_22_gram645_run0 := by decide +kernel

private theorem box12112_22_gram645_run : box12112_22_gram644_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130) = box12112_22_gram645_run0 :=
  box12112_22_gram645_run0_eq

def box12112_22_gram645 : Tree 12 := .close 10 0x51bab1a5a194b56391626532b132613251322130
private theorem box12112_22_gram645_checked : box12112_22_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram644_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram645_run (by decide +kernel)

private def box12112_22_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram644_right.bind (run row12112Orientation.signs 7 0xb1a5a1949162b132613251322130))).map Grid.toRows)
private def box12112_22_gram646_run0 : Option (Grid 12) := box12112_22_gram646_run0Rows.map Grid.ofRows
private theorem box12112_22_gram646_run0_eq : (box12112_22_gram644_right.bind (run row12112Orientation.signs 7 0xb1a5a1949162b132613251322130)) = box12112_22_gram646_run0 := by decide +kernel

private theorem box12112_22_gram646_run : box12112_22_gram644_right.bind (run row12112Orientation.signs 7 0xb1a5a1949162b132613251322130) = box12112_22_gram646_run0 :=
  box12112_22_gram646_run0_eq

def box12112_22_gram646 : Tree 12 := .close 7 0xb1a5a1949162b132613251322130
private theorem box12112_22_gram646_checked : box12112_22_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram644_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram646_run (by decide +kernel)

def box12112_22_gram644 : Tree 12 := .split 18 0xa150a0b88062a052a285b032a8b58673b863b563b3727285b263b3727632753272855082 2 3 (45106509053039) box12112_22_gram645 box12112_22_gram646
private theorem box12112_22_gram644_checked : box12112_22_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram642_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram644_run box12112_22_gram644_left_eq box12112_22_gram644_right_eq box12112_22_gram645_checked box12112_22_gram646_checked

def box12112_22_gram642 : Tree 12 := .split 14 0xb132b032b563b263b3727563b263b372a05250327683b26350636532 2 8 (-150992513048509) box12112_22_gram643 box12112_22_gram644
private theorem box12112_22_gram642_checked : box12112_22_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram636_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram642_run box12112_22_gram642_left_eq box12112_22_gram642_right_eq box12112_22_gram643_checked box12112_22_gram644_checked

def box12112_22_gram636 : Tree 12 := .split 18 0x7285b063b3727532713292717285b263b372753272857283b263b3727532513260322130 3 6 (53975386756422) box12112_22_gram637 box12112_22_gram642
private theorem box12112_22_gram636_checked : box12112_22_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram636_run box12112_22_gram636_left_eq box12112_22_gram636_right_eq box12112_22_gram637_checked box12112_22_gram642_checked

def box12112_22_gram628 : Tree 12 := .split 6 0xb173b263b372b26372857283 2 3 (38569662837059) box12112_22_gram629 box12112_22_gram636
private theorem box12112_22_gram628_checked : box12112_22_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram628_run box12112_22_gram628_left_eq box12112_22_gram628_right_eq box12112_22_gram629_checked box12112_22_gram636_checked

private def box12112_22_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram627_right.bind (run row12112Orientation.signs 9 0xb3728673b173b263b37276327283b2637285))).map Grid.toRows)
private def box12112_22_gram647_run0 : Option (Grid 12) := box12112_22_gram647_run0Rows.map Grid.ofRows
private theorem box12112_22_gram647_run0_eq : (box12112_22_gram627_right.bind (run row12112Orientation.signs 9 0xb3728673b173b263b37276327283b2637285)) = box12112_22_gram647_run0 := by decide +kernel

private theorem box12112_22_gram647_run : box12112_22_gram627_right.bind (run row12112Orientation.signs 9 0xb3728673b173b263b37276327283b2637285) = box12112_22_gram647_run0 :=
  box12112_22_gram647_run0_eq

private def box12112_22_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram647_run0 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram647_left : Option (Grid 12) := box12112_22_gram647_leftRows.map Grid.ofRows
private theorem box12112_22_gram647_left_eq : splitChild? row12112Orientation.signs box12112_22_gram647_run0 0 0 2 3 (38569662837059) false = box12112_22_gram647_left := by decide +kernel

private def box12112_22_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram647_run0 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram647_right : Option (Grid 12) := box12112_22_gram647_rightRows.map Grid.ofRows
private theorem box12112_22_gram647_right_eq : splitChild? row12112Orientation.signs box12112_22_gram647_run0 0 0 2 3 (38569662837059) true = box12112_22_gram647_right := by decide +kernel

private def box12112_22_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram647_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5b873b56381635163b372a152b13261325132a2b85386a8b5a2657283b873b863b563b263826363825382b37286322130))).map Grid.toRows)
private def box12112_22_gram648_run0 : Option (Grid 12) := box12112_22_gram648_run0Rows.map Grid.ofRows
private theorem box12112_22_gram648_run0_eq : (box12112_22_gram647_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5b873b56381635163b372a152b13261325132a2b85386a8b5a2657283b873b863b563b263826363825382b37286322130)) = box12112_22_gram648_run0 := by decide +kernel

private theorem box12112_22_gram648_run : box12112_22_gram647_left.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5b873b56381635163b372a152b13261325132a2b85386a8b5a2657283b873b863b563b263826363825382b37286322130) = box12112_22_gram648_run0 :=
  box12112_22_gram648_run0_eq

def box12112_22_gram648 : Tree 12 := .close 28 0x51baa1b8a8b5b1a5b873b56381635163b372a152b13261325132a2b85386a8b5a2657283b873b863b563b263826363825382b37286322130
private theorem box12112_22_gram648_checked : box12112_22_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram647_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram648_run (by decide +kernel)

private def box12112_22_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram647_right.bind (run row12112Orientation.signs 32 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b854965386a8b542a543b2b5326532b13251324251a2b85496958653869286a8b5b873b263b372b8328632b5328673b263b37276324210a2657283b263613251322130))).map Grid.toRows)
private def box12112_22_gram649_run0 : Option (Grid 12) := box12112_22_gram649_run0Rows.map Grid.ofRows
private theorem box12112_22_gram649_run0_eq : (box12112_22_gram647_right.bind (run row12112Orientation.signs 32 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b854965386a8b542a543b2b5326532b13251324251a2b85496958653869286a8b5b873b263b372b8328632b5328673b263b37276324210a2657283b263613251322130)) = box12112_22_gram649_run0 := by decide +kernel

private def box12112_22_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram649_run0.bind (run row12112Orientation.signs 26 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b85496))).map Grid.toRows)
private def box12112_22_gram649_run32 : Option (Grid 12) := box12112_22_gram649_run32Rows.map Grid.ofRows
private theorem box12112_22_gram649_run32_eq : (box12112_22_gram649_run0.bind (run row12112Orientation.signs 26 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b85496)) = box12112_22_gram649_run32 := by decide +kernel

private theorem box12112_22_gram649_run : box12112_22_gram647_right.bind (run row12112Orientation.signs 58 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b854965386a8b542a543b2b5326532b13251324251a2b85496958653869286a8b5b873b263b372b8328632b5328673b263b37276324210a2657283b263613251322130) = box12112_22_gram649_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b854965386a8b542a543b2b5326532b13251324251a2b85496958653869286a8b5b873b263b372b8328632b5328673b263b37276324210a2657283b263613251322130 box12112_22_gram649_run0_eq (box12112_22_gram649_run32_eq)

def box12112_22_gram649 : Tree 12 := .close 58 0x42b3426364514351431054ba51baa152b532b432b132a2b1403143104296b1a5a265b26343b2b372a152513264514031a2b854965386a8b542a543b2b5326532b13251324251a2b85496958653869286a8b5b873b263b372b8328632b5328673b263b37276324210a2657283b263613251322130
private theorem box12112_22_gram649_checked : box12112_22_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram647_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram649_run (by decide +kernel)

def box12112_22_gram647 : Tree 12 := .split 9 0xb3728673b173b263b37276327283b2637285 2 3 (38569662837059) box12112_22_gram648 box12112_22_gram649
private theorem box12112_22_gram647_checked : box12112_22_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram647_run box12112_22_gram647_left_eq box12112_22_gram647_right_eq box12112_22_gram648_checked box12112_22_gram649_checked

def box12112_22_gram627 : Tree 12 := .split 7 0x7563726376835163516265326132 2 8 (-139583736444562) box12112_22_gram628 box12112_22_gram647
theorem box12112_22_gram627_checked : box12112_22_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram599_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram627_run box12112_22_gram627_left_eq box12112_22_gram627_right_eq box12112_22_gram628_checked box12112_22_gram647_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
