module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram661_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_20_gram677_run0 : Option (Grid 12) := box12112_20_gram677_run0Rows.map Grid.ofRows
private theorem box12112_20_gram677_run0_eq : (box12112_20_gram661_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_20_gram677_run0 := by decide +kernel

private theorem box12112_20_gram677_run : box12112_20_gram661_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_20_gram677_run0 :=
  box12112_20_gram677_run0_eq

private def box12112_20_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram677_run0 0 0 2 3 (51095343690603) false).map Grid.toRows)
private def box12112_20_gram677_left : Option (Grid 12) := box12112_20_gram677_leftRows.map Grid.ofRows
private theorem box12112_20_gram677_left_eq : splitChild? row12112Orientation.signs box12112_20_gram677_run0 0 0 2 3 (51095343690603) false = box12112_20_gram677_left := by decide +kernel

private def box12112_20_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram677_run0 0 0 2 3 (51095343690603) true).map Grid.toRows)
private def box12112_20_gram677_right : Option (Grid 12) := box12112_20_gram677_rightRows.map Grid.ofRows
private theorem box12112_20_gram677_right_eq : splitChild? row12112Orientation.signs box12112_20_gram677_run0 0 0 2 3 (51095343690603) true = box12112_20_gram677_right := by decide +kernel

private def box12112_20_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram677_left.bind (run row12112Orientation.signs 2 0xb2632130))).map Grid.toRows)
private def box12112_20_gram678_run0 : Option (Grid 12) := box12112_20_gram678_run0Rows.map Grid.ofRows
private theorem box12112_20_gram678_run0_eq : (box12112_20_gram677_left.bind (run row12112Orientation.signs 2 0xb2632130)) = box12112_20_gram678_run0 := by decide +kernel

private theorem box12112_20_gram678_run : box12112_20_gram677_left.bind (run row12112Orientation.signs 2 0xb2632130) = box12112_20_gram678_run0 :=
  box12112_20_gram678_run0_eq

private def box12112_20_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram678_run0 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram678_left : Option (Grid 12) := box12112_20_gram678_leftRows.map Grid.ofRows
private theorem box12112_20_gram678_left_eq : splitChild? row12112Orientation.signs box12112_20_gram678_run0 0 0 3 6 (88867093120948) false = box12112_20_gram678_left := by decide +kernel

private def box12112_20_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram678_run0 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram678_right : Option (Grid 12) := box12112_20_gram678_rightRows.map Grid.ofRows
private theorem box12112_20_gram678_right_eq : splitChild? row12112Orientation.signs box12112_20_gram678_run0 0 0 3 6 (88867093120948) true = box12112_20_gram678_right := by decide +kernel

private def box12112_20_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram678_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b372b362b263b372b173b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_20_gram679_run0 : Option (Grid 12) := box12112_20_gram679_run0Rows.map Grid.ofRows
private theorem box12112_20_gram679_run0_eq : (box12112_20_gram678_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b372b362b263b372b173b263b37272857563b2637263768365326132)) = box12112_20_gram679_run0 := by decide +kernel

private theorem box12112_20_gram679_run : box12112_20_gram678_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b372b362b263b372b173b263b37272857563b2637263768365326132) = box12112_20_gram679_run0 :=
  box12112_20_gram679_run0_eq

private def box12112_20_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram679_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram679_left : Option (Grid 12) := box12112_20_gram679_leftRows.map Grid.ofRows
private theorem box12112_20_gram679_left_eq : splitChild? row12112Orientation.signs box12112_20_gram679_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram679_left := by decide +kernel

private def box12112_20_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram679_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram679_right : Option (Grid 12) := box12112_20_gram679_rightRows.map Grid.ofRows
private theorem box12112_20_gram679_right_eq : splitChild? row12112Orientation.signs box12112_20_gram679_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram679_right := by decide +kernel

private def box12112_20_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram679_left.bind (run row12112Orientation.signs 13 0x516351b2b132b563b263b372b263b372b263b372a28572857283))).map Grid.toRows)
private def box12112_20_gram680_run0 : Option (Grid 12) := box12112_20_gram680_run0Rows.map Grid.ofRows
private theorem box12112_20_gram680_run0_eq : (box12112_20_gram679_left.bind (run row12112Orientation.signs 13 0x516351b2b132b563b263b372b263b372b263b372a28572857283)) = box12112_20_gram680_run0 := by decide +kernel

private theorem box12112_20_gram680_run : box12112_20_gram679_left.bind (run row12112Orientation.signs 13 0x516351b2b132b563b263b372b263b372b263b372a28572857283) = box12112_20_gram680_run0 :=
  box12112_20_gram680_run0_eq

private def box12112_20_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram680_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram680_left : Option (Grid 12) := box12112_20_gram680_leftRows.map Grid.ofRows
private theorem box12112_20_gram680_left_eq : splitChild? row12112Orientation.signs box12112_20_gram680_run0 0 0 2 3 (37750531277426) false = box12112_20_gram680_left := by decide +kernel

private def box12112_20_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram680_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram680_right : Option (Grid 12) := box12112_20_gram680_rightRows.map Grid.ofRows
private theorem box12112_20_gram680_right_eq : splitChild? row12112Orientation.signs box12112_20_gram680_run0 0 0 2 3 (37750531277426) true = box12112_20_gram680_right := by decide +kernel

private def box12112_20_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram680_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372a352a152a632b5326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b36265322130))).map Grid.toRows)
private def box12112_20_gram681_run0 : Option (Grid 12) := box12112_20_gram681_run0Rows.map Grid.ofRows
private theorem box12112_20_gram681_run0_eq : (box12112_20_gram680_left.bind (run row12112Orientation.signs 32 0x51baa165a6b3b583b873b372a352a152a632b5326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b36265322130)) = box12112_20_gram681_run0 := by decide +kernel

private def box12112_20_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram681_run0.bind (run row12112Orientation.signs 2 0x51baa165))).map Grid.toRows)
private def box12112_20_gram681_run32 : Option (Grid 12) := box12112_20_gram681_run32Rows.map Grid.ofRows
private theorem box12112_20_gram681_run32_eq : (box12112_20_gram681_run0.bind (run row12112Orientation.signs 2 0x51baa165)) = box12112_20_gram681_run32 := by decide +kernel

private theorem box12112_20_gram681_run : box12112_20_gram680_left.bind (run row12112Orientation.signs 34 0x51baa165a6b3b583b873b372a352a152a632b5326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b36265322130) = box12112_20_gram681_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa165a6b3b583b873b372a352a152a632b5326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b36265322130 box12112_20_gram681_run0_eq (box12112_20_gram681_run32_eq)

def box12112_20_gram681 : Tree 12 := .close 34 0x51baa165a6b3b583b873b372a352a152a632b5326532b1325132a3b853b8a2b8a3b7a8b57285b873b5637563b26376b2b372b362728572b37563b263b372b36265322130
private theorem box12112_20_gram681_checked : box12112_20_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram680_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram681_run (by decide +kernel)

private def box12112_20_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram680_right.bind (run row12112Orientation.signs 32 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285a19472b3b873b263b3729172b362a15275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327285728375636532613251322130))).map Grid.toRows)
private def box12112_20_gram682_run0 : Option (Grid 12) := box12112_20_gram682_run0Rows.map Grid.ofRows
private theorem box12112_20_gram682_run0_eq : (box12112_20_gram680_right.bind (run row12112Orientation.signs 32 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285a19472b3b873b263b3729172b362a15275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327285728375636532613251322130)) = box12112_20_gram682_run0 := by decide +kernel

private def box12112_20_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram682_run0.bind (run row12112Orientation.signs 32 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285))).map Grid.toRows)
private def box12112_20_gram682_run32 : Option (Grid 12) := box12112_20_gram682_run32Rows.map Grid.ofRows
private theorem box12112_20_gram682_run32_eq : (box12112_20_gram682_run0.bind (run row12112Orientation.signs 32 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285)) = box12112_20_gram682_run32 := by decide +kernel

private def box12112_20_gram682_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram682_run32.bind (run row12112Orientation.signs 11 0xba32a351a2513251a321532151bab1a5a365a165a194))).map Grid.toRows)
private def box12112_20_gram682_run64 : Option (Grid 12) := box12112_20_gram682_run64Rows.map Grid.ofRows
private theorem box12112_20_gram682_run64_eq : (box12112_20_gram682_run32.bind (run row12112Orientation.signs 11 0xba32a351a2513251a321532151bab1a5a365a165a194)) = box12112_20_gram682_run64 := by decide +kernel

private theorem box12112_20_gram682_run : box12112_20_gram680_right.bind (run row12112Orientation.signs 75 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285a19472b3b873b263b3729172b362a15275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327285728375636532613251322130) = box12112_20_gram682_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285a19472b3b873b263b3729172b362a15275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327285728375636532613251322130 box12112_20_gram682_run0_eq (run_from_eq row12112Orientation.signs 32 11 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285 box12112_20_gram682_run32_eq (box12112_20_gram682_run64_eq))

def box12112_20_gram682 : Tree 12 := .close 75 0xba32a351a2513251a321532151bab1a5a365a165a194a6b3a2b3b263a253b3729172a352a632b532b1327132a321a3b8a2b8a3b7a8b57285a19472b3b873b563b263b3729172b362a152b53275327132a721a2b87285a19472b3b873b263b3729172b362a15275327132a2b8a8b5728572b3b873b563b263b372b36275327285b263b372b36275327285728375636532613251322130
private theorem box12112_20_gram682_checked : box12112_20_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram680_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram682_run (by decide +kernel)

def box12112_20_gram680 : Tree 12 := .split 13 0x516351b2b132b563b263b372b263b372b263b372a28572857283 2 3 (37750531277426) box12112_20_gram681 box12112_20_gram682
private theorem box12112_20_gram680_checked : box12112_20_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram679_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram680_run box12112_20_gram680_left_eq box12112_20_gram680_right_eq box12112_20_gram681_checked box12112_20_gram682_checked

private def box12112_20_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram679_right.bind (run row12112Orientation.signs 9 0x32b6b283b873b372b3627283b263b372b362))).map Grid.toRows)
private def box12112_20_gram683_run0 : Option (Grid 12) := box12112_20_gram683_run0Rows.map Grid.ofRows
private theorem box12112_20_gram683_run0_eq : (box12112_20_gram679_right.bind (run row12112Orientation.signs 9 0x32b6b283b873b372b3627283b263b372b362)) = box12112_20_gram683_run0 := by decide +kernel

private theorem box12112_20_gram683_run : box12112_20_gram679_right.bind (run row12112Orientation.signs 9 0x32b6b283b873b372b3627283b263b372b362) = box12112_20_gram683_run0 :=
  box12112_20_gram683_run0_eq

def box12112_20_gram683 : Tree 12 := .close 9 0x32b6b283b873b372b3627283b263b372b362
private theorem box12112_20_gram683_checked : box12112_20_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram679_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram683_run (by decide +kernel)

def box12112_20_gram679 : Tree 12 := .split 20 0xb263b372b362b263b372b263b372b362b263b372b173b263b37272857563b2637263768365326132 2 8 (-138943994674911) box12112_20_gram680 box12112_20_gram683
private theorem box12112_20_gram679_checked : box12112_20_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram678_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram679_run box12112_20_gram679_left_eq box12112_20_gram679_right_eq box12112_20_gram680_checked box12112_20_gram683_checked

private def box12112_20_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram678_right.bind (run row12112Orientation.signs 23 0x32b6b273b36232b6728582b3b8737563b263b37276b3b263b372b36272857563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_20_gram684_run0 : Option (Grid 12) := box12112_20_gram684_run0Rows.map Grid.ofRows
private theorem box12112_20_gram684_run0_eq : (box12112_20_gram678_right.bind (run row12112Orientation.signs 23 0x32b6b273b36232b6728582b3b8737563b263b37276b3b263b372b36272857563b2637263b3877683b873b3626532)) = box12112_20_gram684_run0 := by decide +kernel

private theorem box12112_20_gram684_run : box12112_20_gram678_right.bind (run row12112Orientation.signs 23 0x32b6b273b36232b6728582b3b8737563b263b37276b3b263b372b36272857563b2637263b3877683b873b3626532) = box12112_20_gram684_run0 :=
  box12112_20_gram684_run0_eq

def box12112_20_gram684 : Tree 12 := .close 23 0x32b6b273b36232b6728582b3b8737563b263b37276b3b263b372b36272857563b2637263b3877683b873b3626532
private theorem box12112_20_gram684_checked : box12112_20_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram678_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram684_run (by decide +kernel)

def box12112_20_gram678 : Tree 12 := .split 2 0xb2632130 3 6 (88867093120948) box12112_20_gram679 box12112_20_gram684
private theorem box12112_20_gram678_checked : box12112_20_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram677_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram678_run box12112_20_gram678_left_eq box12112_20_gram678_right_eq box12112_20_gram679_checked box12112_20_gram684_checked

private theorem box12112_20_gram685_run : box12112_20_gram677_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram677_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram677_right

private def box12112_20_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram677_right 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram685_left : Option (Grid 12) := box12112_20_gram685_leftRows.map Grid.ofRows
private theorem box12112_20_gram685_left_eq : splitChild? row12112Orientation.signs box12112_20_gram677_right 0 0 3 6 (88867093120948) false = box12112_20_gram685_left := by decide +kernel

private def box12112_20_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram677_right 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram685_right : Option (Grid 12) := box12112_20_gram685_rightRows.map Grid.ofRows
private theorem box12112_20_gram685_right_eq : splitChild? row12112Orientation.signs box12112_20_gram677_right 0 0 3 6 (88867093120948) true = box12112_20_gram685_right := by decide +kernel

private def box12112_20_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram685_left.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_20_gram686_run0 : Option (Grid 12) := box12112_20_gram686_run0Rows.map Grid.ofRows
private theorem box12112_20_gram686_run0_eq : (box12112_20_gram685_left.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_20_gram686_run0 := by decide +kernel

private theorem box12112_20_gram686_run : box12112_20_gram685_left.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_20_gram686_run0 :=
  box12112_20_gram686_run0_eq

private def box12112_20_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram686_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram686_left : Option (Grid 12) := box12112_20_gram686_leftRows.map Grid.ofRows
private theorem box12112_20_gram686_left_eq : splitChild? row12112Orientation.signs box12112_20_gram686_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram686_left := by decide +kernel

private def box12112_20_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram686_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram686_right : Option (Grid 12) := box12112_20_gram686_rightRows.map Grid.ofRows
private theorem box12112_20_gram686_right_eq : splitChild? row12112Orientation.signs box12112_20_gram686_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram686_right := by decide +kernel

private def box12112_20_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram686_left.bind (run row12112Orientation.signs 3 0xb120b263b063))).map Grid.toRows)
private def box12112_20_gram687_run0 : Option (Grid 12) := box12112_20_gram687_run0Rows.map Grid.ofRows
private theorem box12112_20_gram687_run0_eq : (box12112_20_gram686_left.bind (run row12112Orientation.signs 3 0xb120b263b063)) = box12112_20_gram687_run0 := by decide +kernel

private theorem box12112_20_gram687_run : box12112_20_gram686_left.bind (run row12112Orientation.signs 3 0xb120b263b063) = box12112_20_gram687_run0 :=
  box12112_20_gram687_run0_eq

private def box12112_20_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram687_run0 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram687_left : Option (Grid 12) := box12112_20_gram687_leftRows.map Grid.ofRows
private theorem box12112_20_gram687_left_eq : splitChild? row12112Orientation.signs box12112_20_gram687_run0 0 0 2 3 (64440156103779) false = box12112_20_gram687_left := by decide +kernel

private def box12112_20_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram687_run0 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram687_right : Option (Grid 12) := box12112_20_gram687_rightRows.map Grid.ofRows
private theorem box12112_20_gram687_right_eq : splitChild? row12112Orientation.signs box12112_20_gram687_run0 0 0 2 3 (64440156103779) true = box12112_20_gram687_right := by decide +kernel

private def box12112_20_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram687_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728592717521728371838152813251322130))).map Grid.toRows)
private def box12112_20_gram688_run0 : Option (Grid 12) := box12112_20_gram688_run0Rows.map Grid.ofRows
private theorem box12112_20_gram688_run0_eq : (box12112_20_gram687_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728592717521728371838152813251322130)) = box12112_20_gram688_run0 := by decide +kernel

private theorem box12112_20_gram688_run : box12112_20_gram687_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728592717521728371838152813251322130) = box12112_20_gram688_run0 :=
  box12112_20_gram688_run0_eq

private def box12112_20_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram688_run0 0 0 3 6 (76987106416912) false).map Grid.toRows)
private def box12112_20_gram688_left : Option (Grid 12) := box12112_20_gram688_leftRows.map Grid.ofRows
private theorem box12112_20_gram688_left_eq : splitChild? row12112Orientation.signs box12112_20_gram688_run0 0 0 3 6 (76987106416912) false = box12112_20_gram688_left := by decide +kernel

private def box12112_20_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram688_run0 0 0 3 6 (76987106416912) true).map Grid.toRows)
private def box12112_20_gram688_right : Option (Grid 12) := box12112_20_gram688_rightRows.map Grid.ofRows
private theorem box12112_20_gram688_right_eq : splitChild? row12112Orientation.signs box12112_20_gram688_run0 0 0 3 6 (76987106416912) true = box12112_20_gram688_right := by decide +kernel

private def box12112_20_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram688_left.bind (run row12112Orientation.signs 32 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362a152b132a2b1b1a5a194b563b263b372b36291626532b1326132))).map Grid.toRows)
private def box12112_20_gram689_run0 : Option (Grid 12) := box12112_20_gram689_run0Rows.map Grid.ofRows
private theorem box12112_20_gram689_run0_eq : (box12112_20_gram688_left.bind (run row12112Orientation.signs 32 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362a152b132a2b1b1a5a194b563b263b372b36291626532b1326132)) = box12112_20_gram689_run0 := by decide +kernel

private def box12112_20_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram689_run0.bind (run row12112Orientation.signs 5 0xb1a551a4a1b2a152a2b1))).map Grid.toRows)
private def box12112_20_gram689_run32 : Option (Grid 12) := box12112_20_gram689_run32Rows.map Grid.ofRows
private theorem box12112_20_gram689_run32_eq : (box12112_20_gram689_run0.bind (run row12112Orientation.signs 5 0xb1a551a4a1b2a152a2b1)) = box12112_20_gram689_run32 := by decide +kernel

private theorem box12112_20_gram689_run : box12112_20_gram688_left.bind (run row12112Orientation.signs 37 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362a152b132a2b1b1a5a194b563b263b372b36291626532b1326132) = box12112_20_gram689_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362a152b132a2b1b1a5a194b563b263b372b36291626532b1326132 box12112_20_gram689_run0_eq (box12112_20_gram689_run32_eq)

def box12112_20_gram689 : Tree 12 := .close 37 0xb1a551a4a1b2a152a2b15461a25151bab1a5b563b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362a152b132a2b1b1a5a194b563b263b372b36291626532b1326132
private theorem box12112_20_gram689_checked : box12112_20_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram688_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram689_run (by decide +kernel)

private def box12112_20_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram688_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b36291626532b1326132))).map Grid.toRows)
private def box12112_20_gram690_run0 : Option (Grid 12) := box12112_20_gram690_run0Rows.map Grid.ofRows
private theorem box12112_20_gram690_run0_eq : (box12112_20_gram688_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b36291626532b1326132)) = box12112_20_gram690_run0 := by decide +kernel

private theorem box12112_20_gram690_run : box12112_20_gram688_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b36291626532b1326132) = box12112_20_gram690_run0 :=
  box12112_20_gram690_run0_eq

def box12112_20_gram690 : Tree 12 := .close 17 0xb1a2a152a2b1a25151baa152b132a2b1b1a5a194b563b263b36291626532b1326132
private theorem box12112_20_gram690_checked : box12112_20_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram690_run (by decide +kernel)

def box12112_20_gram688 : Tree 12 := .split 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728592717521728371838152813251322130 3 6 (76987106416912) box12112_20_gram689 box12112_20_gram690
private theorem box12112_20_gram688_checked : box12112_20_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram687_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram688_run box12112_20_gram688_left_eq box12112_20_gram688_right_eq box12112_20_gram689_checked box12112_20_gram690_checked

private def box12112_20_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram687_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram691_run0 : Option (Grid 12) := box12112_20_gram691_run0Rows.map Grid.ofRows
private theorem box12112_20_gram691_run0_eq : (box12112_20_gram687_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram691_run0 := by decide +kernel

private theorem box12112_20_gram691_run : box12112_20_gram687_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram691_run0 :=
  box12112_20_gram691_run0_eq

def box12112_20_gram691 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram691_checked : box12112_20_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram687_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram691_run (by decide +kernel)

def box12112_20_gram687 : Tree 12 := .split 3 0xb120b263b063 2 3 (64440156103779) box12112_20_gram688 box12112_20_gram691
private theorem box12112_20_gram687_checked : box12112_20_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram686_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram687_run box12112_20_gram687_left_eq box12112_20_gram687_right_eq box12112_20_gram688_checked box12112_20_gram691_checked

private theorem box12112_20_gram692_run : box12112_20_gram686_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram686_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram686_right

private def box12112_20_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram686_right 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram692_left : Option (Grid 12) := box12112_20_gram692_leftRows.map Grid.ofRows
private theorem box12112_20_gram692_left_eq : splitChild? row12112Orientation.signs box12112_20_gram686_right 0 0 2 3 (64440156103779) false = box12112_20_gram692_left := by decide +kernel

private def box12112_20_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram686_right 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram692_right : Option (Grid 12) := box12112_20_gram692_rightRows.map Grid.ofRows
private theorem box12112_20_gram692_right_eq : splitChild? row12112Orientation.signs box12112_20_gram686_right 0 0 2 3 (64440156103779) true = box12112_20_gram692_right := by decide +kernel

private def box12112_20_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram692_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130))).map Grid.toRows)
private def box12112_20_gram693_run0 : Option (Grid 12) := box12112_20_gram693_run0Rows.map Grid.ofRows
private theorem box12112_20_gram693_run0_eq : (box12112_20_gram692_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130)) = box12112_20_gram693_run0 := by decide +kernel

private theorem box12112_20_gram693_run : box12112_20_gram692_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130) = box12112_20_gram693_run0 :=
  box12112_20_gram693_run0_eq

private def box12112_20_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram693_run0 0 0 3 6 (76987106416912) false).map Grid.toRows)
private def box12112_20_gram693_left : Option (Grid 12) := box12112_20_gram693_leftRows.map Grid.ofRows
private theorem box12112_20_gram693_left_eq : splitChild? row12112Orientation.signs box12112_20_gram693_run0 0 0 3 6 (76987106416912) false = box12112_20_gram693_left := by decide +kernel

private def box12112_20_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram693_run0 0 0 3 6 (76987106416912) true).map Grid.toRows)
private def box12112_20_gram693_right : Option (Grid 12) := box12112_20_gram693_rightRows.map Grid.ofRows
private theorem box12112_20_gram693_right_eq : splitChild? row12112Orientation.signs box12112_20_gram693_run0 0 0 3 6 (76987106416912) true = box12112_20_gram693_right := by decide +kernel

private def box12112_20_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram693_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b132713272857563b2637263b372b3627285a19476837563b2637263916265326132))).map Grid.toRows)
private def box12112_20_gram694_run0 : Option (Grid 12) := box12112_20_gram694_run0Rows.map Grid.ofRows
private theorem box12112_20_gram694_run0_eq : (box12112_20_gram693_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b132713272857563b2637263b372b3627285a19476837563b2637263916265326132)) = box12112_20_gram694_run0 := by decide +kernel

private def box12112_20_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram694_run0.bind (run row12112Orientation.signs 5 0x51a4a1b2a152b132a2b1))).map Grid.toRows)
private def box12112_20_gram694_run32 : Option (Grid 12) := box12112_20_gram694_run32Rows.map Grid.ofRows
private theorem box12112_20_gram694_run32_eq : (box12112_20_gram694_run0.bind (run row12112Orientation.signs 5 0x51a4a1b2a152b132a2b1)) = box12112_20_gram694_run32 := by decide +kernel

private theorem box12112_20_gram694_run : box12112_20_gram693_left.bind (run row12112Orientation.signs 37 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b132713272857563b2637263b372b3627285a19476837563b2637263916265326132) = box12112_20_gram694_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b132713272857563b2637263b372b3627285a19476837563b2637263916265326132 box12112_20_gram694_run0_eq (box12112_20_gram694_run32_eq)

def box12112_20_gram694 : Tree 12 := .close 37 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b172b132713272857563b2637263b372b3627285a19476837563b2637263916265326132
private theorem box12112_20_gram694_checked : box12112_20_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram693_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram694_run (by decide +kernel)

private def box12112_20_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram693_right.bind (run row12112Orientation.signs 32 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b8738673b563b263a6b2b3729172b362a1527632b1327132a2b8a3b6a8b5728572b3b873b5637563b263b372b3627285a26576837563b2637263b372b36265326132))).map Grid.toRows)
private def box12112_20_gram695_run0 : Option (Grid 12) := box12112_20_gram695_run0Rows.map Grid.ofRows
private theorem box12112_20_gram695_run0_eq : (box12112_20_gram693_right.bind (run row12112Orientation.signs 32 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b8738673b563b263a6b2b3729172b362a1527632b1327132a2b8a3b6a8b5728572b3b873b5637563b263b372b3627285a26576837563b2637263b372b36265326132)) = box12112_20_gram695_run0 := by decide +kernel

private def box12112_20_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram695_run0.bind (run row12112Orientation.signs 14 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b873))).map Grid.toRows)
private def box12112_20_gram695_run32 : Option (Grid 12) := box12112_20_gram695_run32Rows.map Grid.ofRows
private theorem box12112_20_gram695_run32_eq : (box12112_20_gram695_run0.bind (run row12112Orientation.signs 14 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b873)) = box12112_20_gram695_run32 := by decide +kernel

private theorem box12112_20_gram695_run : box12112_20_gram693_right.bind (run row12112Orientation.signs 46 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b8738673b563b263a6b2b3729172b362a1527632b1327132a2b8a3b6a8b5728572b3b873b5637563b263b372b3627285a26576837563b2637263b372b36265326132) = box12112_20_gram695_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b8738673b563b263a6b2b3729172b362a1527632b1327132a2b8a3b6a8b5728572b3b873b5637563b263b372b3627285a26576837563b2637263b372b36265326132 box12112_20_gram695_run0_eq (box12112_20_gram695_run32_eq)

def box12112_20_gram695 : Tree 12 := .close 46 0xba32a2b1a361a651a2513251a32151baa6b8a3b8a8b5b1a5a194b8738673b563b263a6b2b3729172b362a1527632b1327132a2b8a3b6a8b5728572b3b873b5637563b263b372b3627285a26576837563b2637263b372b36265326132
private theorem box12112_20_gram695_checked : box12112_20_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram693_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram695_run (by decide +kernel)

def box12112_20_gram693 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372927172857563b2637263b1626532613251322130 3 6 (76987106416912) box12112_20_gram694 box12112_20_gram695
private theorem box12112_20_gram693_checked : box12112_20_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram692_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram693_run box12112_20_gram693_left_eq box12112_20_gram693_right_eq box12112_20_gram694_checked box12112_20_gram695_checked

private def box12112_20_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram692_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372728592717521b160728572837563b263b0638152613251322130))).map Grid.toRows)
private def box12112_20_gram696_run0 : Option (Grid 12) := box12112_20_gram696_run0Rows.map Grid.ofRows
private theorem box12112_20_gram696_run0_eq : (box12112_20_gram692_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372728592717521b160728572837563b263b0638152613251322130)) = box12112_20_gram696_run0 := by decide +kernel

private theorem box12112_20_gram696_run : box12112_20_gram692_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372728592717521b160728572837563b263b0638152613251322130) = box12112_20_gram696_run0 :=
  box12112_20_gram696_run0_eq

private def box12112_20_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram696_run0 0 0 3 6 (76987106416912) false).map Grid.toRows)
private def box12112_20_gram696_left : Option (Grid 12) := box12112_20_gram696_leftRows.map Grid.ofRows
private theorem box12112_20_gram696_left_eq : splitChild? row12112Orientation.signs box12112_20_gram696_run0 0 0 3 6 (76987106416912) false = box12112_20_gram696_left := by decide +kernel

private def box12112_20_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram696_run0 0 0 3 6 (76987106416912) true).map Grid.toRows)
private def box12112_20_gram696_right : Option (Grid 12) := box12112_20_gram696_rightRows.map Grid.ofRows
private theorem box12112_20_gram696_right_eq : splitChild? row12112Orientation.signs box12112_20_gram696_run0 0 0 3 6 (76987106416912) true = box12112_20_gram696_right := by decide +kernel

private def box12112_20_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram696_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b2637063b372a1947683b263b3729162653261326032))).map Grid.toRows)
private def box12112_20_gram697_run0 : Option (Grid 12) := box12112_20_gram697_run0Rows.map Grid.ofRows
private theorem box12112_20_gram697_run0_eq : (box12112_20_gram696_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b2637063b372a1947683b263b3729162653261326032)) = box12112_20_gram697_run0 := by decide +kernel

private theorem box12112_20_gram697_run : box12112_20_gram696_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b2637063b372a1947683b263b3729162653261326032) = box12112_20_gram697_run0 :=
  box12112_20_gram697_run0_eq

private def box12112_20_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram697_run0 0 0 2 8 (-127490167093845) false).map Grid.toRows)
private def box12112_20_gram697_left : Option (Grid 12) := box12112_20_gram697_leftRows.map Grid.ofRows
private theorem box12112_20_gram697_left_eq : splitChild? row12112Orientation.signs box12112_20_gram697_run0 0 0 2 8 (-127490167093845) false = box12112_20_gram697_left := by decide +kernel

private def box12112_20_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram697_run0 0 0 2 8 (-127490167093845) true).map Grid.toRows)
private def box12112_20_gram697_right : Option (Grid 12) := box12112_20_gram697_rightRows.map Grid.ofRows
private theorem box12112_20_gram697_right_eq : splitChild? row12112Orientation.signs box12112_20_gram697_run0 0 0 2 8 (-127490167093845) true = box12112_20_gram697_right := by decide +kernel

private def box12112_20_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram697_left.bind (run row12112Orientation.signs 32 0xb231b1a4a152b432a2b143914251421051bab1a5b563b263b372b1729362a152a2b192714031b1a57285b563b263b372b17243917521728572837183b263b3729362815281327280))).map Grid.toRows)
private def box12112_20_gram698_run0 : Option (Grid 12) := box12112_20_gram698_run0Rows.map Grid.ofRows
private theorem box12112_20_gram698_run0_eq : (box12112_20_gram697_left.bind (run row12112Orientation.signs 32 0xb231b1a4a152b432a2b143914251421051bab1a5b563b263b372b1729362a152a2b192714031b1a57285b563b263b372b17243917521728572837183b263b3729362815281327280)) = box12112_20_gram698_run0 := by decide +kernel

private def box12112_20_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram698_run0.bind (run row12112Orientation.signs 4 0xb231b1a4a152b432))).map Grid.toRows)
private def box12112_20_gram698_run32 : Option (Grid 12) := box12112_20_gram698_run32Rows.map Grid.ofRows
private theorem box12112_20_gram698_run32_eq : (box12112_20_gram698_run0.bind (run row12112Orientation.signs 4 0xb231b1a4a152b432)) = box12112_20_gram698_run32 := by decide +kernel

private theorem box12112_20_gram698_run : box12112_20_gram697_left.bind (run row12112Orientation.signs 36 0xb231b1a4a152b432a2b143914251421051bab1a5b563b263b372b1729362a152a2b192714031b1a57285b563b263b372b17243917521728572837183b263b3729362815281327280) = box12112_20_gram698_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb231b1a4a152b432a2b143914251421051bab1a5b563b263b372b1729362a152a2b192714031b1a57285b563b263b372b17243917521728572837183b263b3729362815281327280 box12112_20_gram698_run0_eq (box12112_20_gram698_run32_eq)

def box12112_20_gram698 : Tree 12 := .close 36 0xb231b1a4a152b432a2b143914251421051bab1a5b563b263b372b1729362a152a2b192714031b1a57285b563b263b372b17243917521728572837183b263b3729362815281327280
private theorem box12112_20_gram698_checked : box12112_20_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram697_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram698_run (by decide +kernel)

private def box12112_20_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram697_right.bind (run row12112Orientation.signs 10 0xb263b372b132b1a5b563b263b372b263b3727285))).map Grid.toRows)
private def box12112_20_gram699_run0 : Option (Grid 12) := box12112_20_gram699_run0Rows.map Grid.ofRows
private theorem box12112_20_gram699_run0_eq : (box12112_20_gram697_right.bind (run row12112Orientation.signs 10 0xb263b372b132b1a5b563b263b372b263b3727285)) = box12112_20_gram699_run0 := by decide +kernel

private theorem box12112_20_gram699_run : box12112_20_gram697_right.bind (run row12112Orientation.signs 10 0xb263b372b132b1a5b563b263b372b263b3727285) = box12112_20_gram699_run0 :=
  box12112_20_gram699_run0_eq

private def box12112_20_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram699_run0 0 0 2 3 (71112562310367) false).map Grid.toRows)
private def box12112_20_gram699_left : Option (Grid 12) := box12112_20_gram699_leftRows.map Grid.ofRows
private theorem box12112_20_gram699_left_eq : splitChild? row12112Orientation.signs box12112_20_gram699_run0 0 0 2 3 (71112562310367) false = box12112_20_gram699_left := by decide +kernel

private def box12112_20_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram699_run0 0 0 2 3 (71112562310367) true).map Grid.toRows)
private def box12112_20_gram699_right : Option (Grid 12) := box12112_20_gram699_rightRows.map Grid.ofRows
private theorem box12112_20_gram699_right_eq : splitChild? row12112Orientation.signs box12112_20_gram699_run0 0 0 2 3 (71112562310367) true = box12112_20_gram699_right := by decide +kernel

private def box12112_20_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram699_left.bind (run row12112Orientation.signs 16 0x321021b7b1a5a19472837183b563b2635382b372916281526532813251322130))).map Grid.toRows)
private def box12112_20_gram700_run0 : Option (Grid 12) := box12112_20_gram700_run0Rows.map Grid.ofRows
private theorem box12112_20_gram700_run0_eq : (box12112_20_gram699_left.bind (run row12112Orientation.signs 16 0x321021b7b1a5a19472837183b563b2635382b372916281526532813251322130)) = box12112_20_gram700_run0 := by decide +kernel

private theorem box12112_20_gram700_run : box12112_20_gram699_left.bind (run row12112Orientation.signs 16 0x321021b7b1a5a19472837183b563b2635382b372916281526532813251322130) = box12112_20_gram700_run0 :=
  box12112_20_gram700_run0_eq

def box12112_20_gram700 : Tree 12 := .close 16 0x321021b7b1a5a19472837183b563b2635382b372916281526532813251322130
private theorem box12112_20_gram700_checked : box12112_20_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram699_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram700_run (by decide +kernel)

private def box12112_20_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram699_right.bind (run row12112Orientation.signs 29 0xa194a1b2b1a2a982b172a152a2b19271a25151bab1a57285a19472837183b5637563b263b3729162a15281526532b132813261325132a2b12130))).map Grid.toRows)
private def box12112_20_gram701_run0 : Option (Grid 12) := box12112_20_gram701_run0Rows.map Grid.ofRows
private theorem box12112_20_gram701_run0_eq : (box12112_20_gram699_right.bind (run row12112Orientation.signs 29 0xa194a1b2b1a2a982b172a152a2b19271a25151bab1a57285a19472837183b5637563b263b3729162a15281526532b132813261325132a2b12130)) = box12112_20_gram701_run0 := by decide +kernel

private theorem box12112_20_gram701_run : box12112_20_gram699_right.bind (run row12112Orientation.signs 29 0xa194a1b2b1a2a982b172a152a2b19271a25151bab1a57285a19472837183b5637563b263b3729162a15281526532b132813261325132a2b12130) = box12112_20_gram701_run0 :=
  box12112_20_gram701_run0_eq

def box12112_20_gram701 : Tree 12 := .close 29 0xa194a1b2b1a2a982b172a152a2b19271a25151bab1a57285a19472837183b5637563b263b3729162a15281526532b132813261325132a2b12130
private theorem box12112_20_gram701_checked : box12112_20_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram699_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram701_run (by decide +kernel)

def box12112_20_gram699 : Tree 12 := .split 10 0xb263b372b132b1a5b563b263b372b263b3727285 2 3 (71112562310367) box12112_20_gram700 box12112_20_gram701
private theorem box12112_20_gram699_checked : box12112_20_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram697_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram699_run box12112_20_gram699_left_eq box12112_20_gram699_right_eq box12112_20_gram700_checked box12112_20_gram701_checked

def box12112_20_gram697 : Tree 12 := .split 17 0xb263b372b263b37272857563b2637063b372a1947683b263b3729162653261326032 2 8 (-127490167093845) box12112_20_gram698 box12112_20_gram699
private theorem box12112_20_gram697_checked : box12112_20_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram697_run box12112_20_gram697_left_eq box12112_20_gram697_right_eq box12112_20_gram698_checked box12112_20_gram699_checked

private def box12112_20_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram696_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432a2b142514321421051ba42a5b563b372b172b362a152a2b143914031b1a5b563b263b372b172b36293624391927172857563b2637263b372b362a19476837183b2638163b372b3629362916265326132))).map Grid.toRows)
private def box12112_20_gram702_run0 : Option (Grid 12) := box12112_20_gram702_run0Rows.map Grid.ofRows
private theorem box12112_20_gram702_run0_eq : (box12112_20_gram696_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432a2b142514321421051ba42a5b563b372b172b362a152a2b143914031b1a5b563b263b372b172b36293624391927172857563b2637263b372b362a19476837183b2638163b372b3629362916265326132)) = box12112_20_gram702_run0 := by decide +kernel

private def box12112_20_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram702_run0.bind (run row12112Orientation.signs 11 0xb1a4a152b432a2b142514321421051ba42a5b563b372))).map Grid.toRows)
private def box12112_20_gram702_run32 : Option (Grid 12) := box12112_20_gram702_run32Rows.map Grid.ofRows
private theorem box12112_20_gram702_run32_eq : (box12112_20_gram702_run0.bind (run row12112Orientation.signs 11 0xb1a4a152b432a2b142514321421051ba42a5b563b372)) = box12112_20_gram702_run32 := by decide +kernel

private theorem box12112_20_gram702_run : box12112_20_gram696_right.bind (run row12112Orientation.signs 43 0xb1a4a152b432a2b142514321421051ba42a5b563b372b172b362a152a2b143914031b1a5b563b263b372b172b36293624391927172857563b2637263b372b362a19476837183b2638163b372b3629362916265326132) = box12112_20_gram702_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4a152b432a2b142514321421051ba42a5b563b372b172b362a152a2b143914031b1a5b563b263b372b172b36293624391927172857563b2637263b372b362a19476837183b2638163b372b3629362916265326132 box12112_20_gram702_run0_eq (box12112_20_gram702_run32_eq)

def box12112_20_gram702 : Tree 12 := .close 43 0xb1a4a152b432a2b142514321421051ba42a5b563b372b172b362a152a2b143914031b1a5b563b263b372b172b36293624391927172857563b2637263b372b362a19476837183b2638163b372b3629362916265326132
private theorem box12112_20_gram702_checked : box12112_20_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram696_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram702_run (by decide +kernel)

def box12112_20_gram696 : Tree 12 := .split 17 0xb263b372b263b372728592717521b160728572837563b263b0638152613251322130 3 6 (76987106416912) box12112_20_gram697 box12112_20_gram702
private theorem box12112_20_gram696_checked : box12112_20_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram692_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram696_run box12112_20_gram696_left_eq box12112_20_gram696_right_eq box12112_20_gram697_checked box12112_20_gram702_checked

def box12112_20_gram692 : Tree 12 := .split 0 0x0 2 3 (64440156103779) box12112_20_gram693 box12112_20_gram696
private theorem box12112_20_gram692_checked : box12112_20_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram686_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram692_run box12112_20_gram692_left_eq box12112_20_gram692_right_eq box12112_20_gram693_checked box12112_20_gram696_checked

def box12112_20_gram686 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-138943994674911) box12112_20_gram687 box12112_20_gram692
private theorem box12112_20_gram686_checked : box12112_20_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram685_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram686_run box12112_20_gram686_left_eq box12112_20_gram686_right_eq box12112_20_gram687_checked box12112_20_gram692_checked

private def box12112_20_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram685_right.bind (run row12112Orientation.signs 10 0x75637263b12051207683b263b063506365326032))).map Grid.toRows)
private def box12112_20_gram703_run0 : Option (Grid 12) := box12112_20_gram703_run0Rows.map Grid.ofRows
private theorem box12112_20_gram703_run0_eq : (box12112_20_gram685_right.bind (run row12112Orientation.signs 10 0x75637263b12051207683b263b063506365326032)) = box12112_20_gram703_run0 := by decide +kernel

private theorem box12112_20_gram703_run : box12112_20_gram685_right.bind (run row12112Orientation.signs 10 0x75637263b12051207683b263b063506365326032) = box12112_20_gram703_run0 :=
  box12112_20_gram703_run0_eq

private def box12112_20_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram703_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram703_left : Option (Grid 12) := box12112_20_gram703_leftRows.map Grid.ofRows
private theorem box12112_20_gram703_left_eq : splitChild? row12112Orientation.signs box12112_20_gram703_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram703_left := by decide +kernel

private def box12112_20_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram703_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram703_right : Option (Grid 12) := box12112_20_gram703_rightRows.map Grid.ofRows
private theorem box12112_20_gram703_right_eq : splitChild? row12112Orientation.signs box12112_20_gram703_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram703_right := by decide +kernel

private def box12112_20_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram703_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b362b263b372b263b38772857283b873b362))).map Grid.toRows)
private def box12112_20_gram704_run0 : Option (Grid 12) := box12112_20_gram704_run0Rows.map Grid.ofRows
private theorem box12112_20_gram704_run0_eq : (box12112_20_gram703_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b362b263b372b263b38772857283b873b362)) = box12112_20_gram704_run0 := by decide +kernel

private theorem box12112_20_gram704_run : box12112_20_gram703_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b362b263b372b263b38772857283b873b362) = box12112_20_gram704_run0 :=
  box12112_20_gram704_run0_eq

private def box12112_20_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram704_run0 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram704_left : Option (Grid 12) := box12112_20_gram704_leftRows.map Grid.ofRows
private theorem box12112_20_gram704_left_eq : splitChild? row12112Orientation.signs box12112_20_gram704_run0 0 0 2 3 (64440156103779) false = box12112_20_gram704_left := by decide +kernel

private def box12112_20_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram704_run0 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram704_right : Option (Grid 12) := box12112_20_gram704_rightRows.map Grid.ofRows
private theorem box12112_20_gram704_right_eq : splitChild? row12112Orientation.signs box12112_20_gram704_run0 0 0 2 3 (64440156103779) true = box12112_20_gram704_right := by decide +kernel

private def box12112_20_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram704_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b183b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130))).map Grid.toRows)
private def box12112_20_gram705_run0 : Option (Grid 12) := box12112_20_gram705_run0Rows.map Grid.ofRows
private theorem box12112_20_gram705_run0_eq : (box12112_20_gram704_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b183b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130)) = box12112_20_gram705_run0 := by decide +kernel

private def box12112_20_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram705_run0.bind (run row12112Orientation.signs 11 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263))).map Grid.toRows)
private def box12112_20_gram705_run32 : Option (Grid 12) := box12112_20_gram705_run32Rows.map Grid.ofRows
private theorem box12112_20_gram705_run32_eq : (box12112_20_gram705_run0.bind (run row12112Orientation.signs 11 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263)) = box12112_20_gram705_run32 := by decide +kernel

private theorem box12112_20_gram705_run : box12112_20_gram704_left.bind (run row12112Orientation.signs 43 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b183b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130) = box12112_20_gram705_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b183b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130 box12112_20_gram705_run0_eq (box12112_20_gram705_run32_eq)

def box12112_20_gram705 : Tree 12 := .close 43 0xb1a2a152a25151baa2b8a8b5b1a5a194b583b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b183b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130
private theorem box12112_20_gram705_checked : box12112_20_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram704_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram705_run (by decide +kernel)

private def box12112_20_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram704_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram706_run0 : Option (Grid 12) := box12112_20_gram706_run0Rows.map Grid.ofRows
private theorem box12112_20_gram706_run0_eq : (box12112_20_gram704_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram706_run0 := by decide +kernel

private theorem box12112_20_gram706_run : box12112_20_gram704_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram706_run0 :=
  box12112_20_gram706_run0_eq

def box12112_20_gram706 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram706_checked : box12112_20_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram704_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram706_run (by decide +kernel)

def box12112_20_gram704 : Tree 12 := .split 13 0xb263b372b263b372b362b263b372b263b38772857283b873b362 2 3 (64440156103779) box12112_20_gram705 box12112_20_gram706
private theorem box12112_20_gram704_checked : box12112_20_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram703_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram704_run box12112_20_gram704_left_eq box12112_20_gram704_right_eq box12112_20_gram705_checked box12112_20_gram706_checked

private def box12112_20_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram703_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b263b3727285))).map Grid.toRows)
private def box12112_20_gram707_run0 : Option (Grid 12) := box12112_20_gram707_run0Rows.map Grid.ofRows
private theorem box12112_20_gram707_run0_eq : (box12112_20_gram703_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b263b3727285)) = box12112_20_gram707_run0 := by decide +kernel

private theorem box12112_20_gram707_run : box12112_20_gram703_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b263b3727285) = box12112_20_gram707_run0 :=
  box12112_20_gram707_run0_eq

private def box12112_20_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram707_run0 0 0 2 3 (64440156103779) false).map Grid.toRows)
private def box12112_20_gram707_left : Option (Grid 12) := box12112_20_gram707_leftRows.map Grid.ofRows
private theorem box12112_20_gram707_left_eq : splitChild? row12112Orientation.signs box12112_20_gram707_run0 0 0 2 3 (64440156103779) false = box12112_20_gram707_left := by decide +kernel

private def box12112_20_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram707_run0 0 0 2 3 (64440156103779) true).map Grid.toRows)
private def box12112_20_gram707_right : Option (Grid 12) := box12112_20_gram707_rightRows.map Grid.ofRows
private theorem box12112_20_gram707_right_eq : splitChild? row12112Orientation.signs box12112_20_gram707_run0 0 0 2 3 (64440156103779) true = box12112_20_gram707_right := by decide +kernel

private def box12112_20_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram707_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a19482b3b583b183b873b563b263b372b1729172b362a152a2b8a8b5728572b3b873b5637563b263b372b36281526532713251322130))).map Grid.toRows)
private def box12112_20_gram708_run0 : Option (Grid 12) := box12112_20_gram708_run0Rows.map Grid.ofRows
private theorem box12112_20_gram708_run0_eq : (box12112_20_gram707_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a19482b3b583b183b873b563b263b372b1729172b362a152a2b8a8b5728572b3b873b5637563b263b372b36281526532713251322130)) = box12112_20_gram708_run0 := by decide +kernel

private theorem box12112_20_gram708_run : box12112_20_gram707_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a19482b3b583b183b873b563b263b372b1729172b362a152a2b8a8b5728572b3b873b5637563b263b372b36281526532713251322130) = box12112_20_gram708_run0 :=
  box12112_20_gram708_run0_eq

def box12112_20_gram708 : Tree 12 := .close 32 0xb1a2a152a25151baa2b8a19482b3b583b183b873b563b263b372b1729172b362a152a2b8a8b5728572b3b873b5637563b263b372b36281526532713251322130
private theorem box12112_20_gram708_checked : box12112_20_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram707_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram708_run (by decide +kernel)

private def box12112_20_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram707_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873b263b372b362a7217521728572b3b263b063b372b362a25175217285a19471837563b26372638163b372b3629162b06290628152653261325132603292712130))).map Grid.toRows)
private def box12112_20_gram709_run0 : Option (Grid 12) := box12112_20_gram709_run0Rows.map Grid.ofRows
private theorem box12112_20_gram709_run0_eq : (box12112_20_gram707_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873b263b372b362a7217521728572b3b263b063b372b362a25175217285a19471837563b26372638163b372b3629162b06290628152653261325132603292712130)) = box12112_20_gram709_run0 := by decide +kernel

private def box12112_20_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram709_run0.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873))).map Grid.toRows)
private def box12112_20_gram709_run32 : Option (Grid 12) := box12112_20_gram709_run32Rows.map Grid.ofRows
private theorem box12112_20_gram709_run32_eq : (box12112_20_gram709_run0.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873)) = box12112_20_gram709_run32 := by decide +kernel

private def box12112_20_gram709_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram709_run32.bind (run row12112Orientation.signs 18 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263))).map Grid.toRows)
private def box12112_20_gram709_run64 : Option (Grid 12) := box12112_20_gram709_run64Rows.map Grid.ofRows
private theorem box12112_20_gram709_run64_eq : (box12112_20_gram709_run32.bind (run row12112Orientation.signs 18 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263)) = box12112_20_gram709_run64 := by decide +kernel

private theorem box12112_20_gram709_run : box12112_20_gram707_right.bind (run row12112Orientation.signs 82 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873b263b372b362a7217521728572b3b263b063b372b362a25175217285a19471837563b26372638163b372b3629162b06290628152653261325132603292712130) = box12112_20_gram709_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873b263b372b362a7217521728572b3b263b063b372b362a25175217285a19471837563b26372638163b372b3629162b06290628152653261325132603292712130 box12112_20_gram709_run0_eq (run_from_eq row12112Orientation.signs 32 18 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873 box12112_20_gram709_run32_eq (box12112_20_gram709_run64_eq))

def box12112_20_gram709 : Tree 12 := .close 82 0xb1a4a152b432b132a2b14321421042a5b263b372a152b132a2b14391403193b672b3b263b372b172b3629362b132a1327132a2b143919271a251b980a3b8a3b7728572b3b873b263b372b172b3629362b132a1327132a7217521a3b8a3b7728572b3b873b263b372b362a7217521728572b3b263b063b372b362a25175217285a19471837563b26372638163b372b3629162b06290628152653261325132603292712130
private theorem box12112_20_gram709_checked : box12112_20_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram707_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram709_run (by decide +kernel)

def box12112_20_gram707 : Tree 12 := .split 21 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b263b3727285 2 3 (64440156103779) box12112_20_gram708 box12112_20_gram709
private theorem box12112_20_gram707_checked : box12112_20_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram703_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram707_run box12112_20_gram707_left_eq box12112_20_gram707_right_eq box12112_20_gram708_checked box12112_20_gram709_checked

def box12112_20_gram703 : Tree 12 := .split 10 0x75637263b12051207683b263b063506365326032 2 8 (-138943994674911) box12112_20_gram704 box12112_20_gram707
private theorem box12112_20_gram703_checked : box12112_20_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram703_run box12112_20_gram703_left_eq box12112_20_gram703_right_eq box12112_20_gram704_checked box12112_20_gram707_checked

def box12112_20_gram685 : Tree 12 := .split 0 0x0 3 6 (88867093120948) box12112_20_gram686 box12112_20_gram703
private theorem box12112_20_gram685_checked : box12112_20_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram677_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram685_run box12112_20_gram685_left_eq box12112_20_gram685_right_eq box12112_20_gram686_checked box12112_20_gram703_checked

def box12112_20_gram677 : Tree 12 := .split 1 0x6582 2 3 (51095343690603) box12112_20_gram678 box12112_20_gram685
theorem box12112_20_gram677_checked : box12112_20_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram661_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram677_run box12112_20_gram677_left_eq box12112_20_gram677_right_eq box12112_20_gram678_checked box12112_20_gram685_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
