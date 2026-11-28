module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram853_left.bind (run row12112Orientation.signs 2 0xb2632130))).map Grid.toRows)
private def box12112_30_gram854_run0 : Option (Grid 12) := box12112_30_gram854_run0Rows.map Grid.ofRows
private theorem box12112_30_gram854_run0_eq : (box12112_30_gram853_left.bind (run row12112Orientation.signs 2 0xb2632130)) = box12112_30_gram854_run0 := by decide +kernel

private theorem box12112_30_gram854_run : box12112_30_gram853_left.bind (run row12112Orientation.signs 2 0xb2632130) = box12112_30_gram854_run0 :=
  box12112_30_gram854_run0_eq

private def box12112_30_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram854_run0 0 0 3 6 (92198149702507) false).map Grid.toRows)
private def box12112_30_gram854_left : Option (Grid 12) := box12112_30_gram854_leftRows.map Grid.ofRows
private theorem box12112_30_gram854_left_eq : splitChild? row12112Orientation.signs box12112_30_gram854_run0 0 0 3 6 (92198149702507) false = box12112_30_gram854_left := by decide +kernel

private def box12112_30_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram854_run0 0 0 3 6 (92198149702507) true).map Grid.toRows)
private def box12112_30_gram854_right : Option (Grid 12) := box12112_30_gram854_rightRows.map Grid.ofRows
private theorem box12112_30_gram854_right_eq : splitChild? row12112Orientation.signs box12112_30_gram854_run0 0 0 3 6 (92198149702507) true = box12112_30_gram854_right := by decide +kernel

private def box12112_30_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram854_left.bind (run row12112Orientation.signs 12 0xb173b263b372b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_30_gram855_run0 : Option (Grid 12) := box12112_30_gram855_run0Rows.map Grid.ofRows
private theorem box12112_30_gram855_run0_eq : (box12112_30_gram854_left.bind (run row12112Orientation.signs 12 0xb173b263b372b263b37272857563b2637263768365326132)) = box12112_30_gram855_run0 := by decide +kernel

private theorem box12112_30_gram855_run : box12112_30_gram854_left.bind (run row12112Orientation.signs 12 0xb173b263b372b263b37272857563b2637263768365326132) = box12112_30_gram855_run0 :=
  box12112_30_gram855_run0_eq

private def box12112_30_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram855_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram855_left : Option (Grid 12) := box12112_30_gram855_leftRows.map Grid.ofRows
private theorem box12112_30_gram855_left_eq : splitChild? row12112Orientation.signs box12112_30_gram855_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram855_left := by decide +kernel

private def box12112_30_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram855_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram855_right : Option (Grid 12) := box12112_30_gram855_rightRows.map Grid.ofRows
private theorem box12112_30_gram855_right_eq : splitChild? row12112Orientation.signs box12112_30_gram855_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram855_right := by decide +kernel

private def box12112_30_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram855_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_30_gram856_run0 : Option (Grid 12) := box12112_30_gram856_run0Rows.map Grid.ofRows
private theorem box12112_30_gram856_run0_eq : (box12112_30_gram855_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_30_gram856_run0 := by decide +kernel

private theorem box12112_30_gram856_run : box12112_30_gram855_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_30_gram856_run0 :=
  box12112_30_gram856_run0_eq

private def box12112_30_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram856_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram856_left : Option (Grid 12) := box12112_30_gram856_leftRows.map Grid.ofRows
private theorem box12112_30_gram856_left_eq : splitChild? row12112Orientation.signs box12112_30_gram856_run0 0 0 2 3 (41831480650853) false = box12112_30_gram856_left := by decide +kernel

private def box12112_30_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram856_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram856_right : Option (Grid 12) := box12112_30_gram856_rightRows.map Grid.ofRows
private theorem box12112_30_gram856_right_eq : splitChild? row12112Orientation.signs box12112_30_gram856_run0 0 0 2 3 (41831480650853) true = box12112_30_gram856_right := by decide +kernel

private def box12112_30_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram856_left.bind (run row12112Orientation.signs 32 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b572b3b873b563b263b372b3627285b263b372b3627532728572837563b2635163b372b362516265322130))).map Grid.toRows)
private def box12112_30_gram857_run0 : Option (Grid 12) := box12112_30_gram857_run0Rows.map Grid.ofRows
private theorem box12112_30_gram857_run0_eq : (box12112_30_gram856_left.bind (run row12112Orientation.signs 32 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b572b3b873b563b263b372b3627285b263b372b3627532728572837563b2635163b372b362516265322130)) = box12112_30_gram857_run0 := by decide +kernel

private def box12112_30_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram857_run0.bind (run row12112Orientation.signs 21 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_30_gram857_run32 : Option (Grid 12) := box12112_30_gram857_run32Rows.map Grid.ofRows
private theorem box12112_30_gram857_run32_eq : (box12112_30_gram857_run0.bind (run row12112Orientation.signs 21 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362)) = box12112_30_gram857_run32 := by decide +kernel

private theorem box12112_30_gram857_run : box12112_30_gram856_left.bind (run row12112Orientation.signs 53 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b572b3b873b563b263b372b3627285b263b372b3627532728572837563b2635163b372b362516265322130) = box12112_30_gram857_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b572b3b873b563b263b372b3627285b263b372b3627532728572837563b2635163b372b362516265322130 box12112_30_gram857_run0_eq (box12112_30_gram857_run32_eq)

private def box12112_30_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram857_run32 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram857_left : Option (Grid 12) := box12112_30_gram857_leftRows.map Grid.ofRows
private theorem box12112_30_gram857_left_eq : splitChild? row12112Orientation.signs box12112_30_gram857_run32 0 0 3 6 (80466550703160) false = box12112_30_gram857_left := by decide +kernel

private def box12112_30_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram857_run32 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram857_right : Option (Grid 12) := box12112_30_gram857_rightRows.map Grid.ofRows
private theorem box12112_30_gram857_right_eq : splitChild? row12112Orientation.signs box12112_30_gram857_run32 0 0 3 6 (80466550703160) true = box12112_30_gram857_right := by decide +kernel

private def box12112_30_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram857_left.bind (run row12112Orientation.signs 32 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a16586b3b8738673b263a163b372b362a3527632b5326532b132a6b853b8a2b8a8b5728572b3b8738673b5637563b26376b2b372b362a63276326532a13261325132))).map Grid.toRows)
private def box12112_30_gram858_run0 : Option (Grid 12) := box12112_30_gram858_run0Rows.map Grid.ofRows
private theorem box12112_30_gram858_run0_eq : (box12112_30_gram857_left.bind (run row12112Orientation.signs 32 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a16586b3b8738673b263a163b372b362a3527632b5326532b132a6b853b8a2b8a8b5728572b3b8738673b5637563b26376b2b372b362a63276326532a13261325132)) = box12112_30_gram858_run0 := by decide +kernel

private def box12112_30_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram858_run0.bind (run row12112Orientation.signs 23 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a165))).map Grid.toRows)
private def box12112_30_gram858_run32 : Option (Grid 12) := box12112_30_gram858_run32Rows.map Grid.ofRows
private theorem box12112_30_gram858_run32_eq : (box12112_30_gram858_run0.bind (run row12112Orientation.signs 23 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a165)) = box12112_30_gram858_run32 := by decide +kernel

private theorem box12112_30_gram858_run : box12112_30_gram857_left.bind (run row12112Orientation.signs 55 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a16586b3b8738673b263a163b372b362a3527632b5326532b132a6b853b8a2b8a8b5728572b3b8738673b5637563b26376b2b372b362a63276326532a13261325132) = box12112_30_gram858_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a16586b3b8738673b263a163b372b362a3527632b5326532b132a6b853b8a2b8a8b5728572b3b8738673b5637563b26376b2b372b362a63276326532a13261325132 box12112_30_gram858_run0_eq (box12112_30_gram858_run32_eq)

def box12112_30_gram858 : Tree 12 := .close 55 0x43b2b43242b14251432154ba51ba42a5b2632153b372b532b432b1324251532151baa2b85496958642a5a865a16586b3b8738673b263a163b372b362a3527632b5326532b132a6b853b8a2b8a8b5728572b3b8738673b5637563b26376b2b372b362a63276326532a13261325132
private theorem box12112_30_gram858_checked : box12112_30_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram857_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram858_run (by decide +kernel)

private def box12112_30_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram857_right.bind (run row12112Orientation.signs 16 0x52b3b583b873b263b372b362b53253b832b6728575b382b3b583b873b263b362))).map Grid.toRows)
private def box12112_30_gram859_run0 : Option (Grid 12) := box12112_30_gram859_run0Rows.map Grid.ofRows
private theorem box12112_30_gram859_run0_eq : (box12112_30_gram857_right.bind (run row12112Orientation.signs 16 0x52b3b583b873b263b372b362b53253b832b6728575b382b3b583b873b263b362)) = box12112_30_gram859_run0 := by decide +kernel

private theorem box12112_30_gram859_run : box12112_30_gram857_right.bind (run row12112Orientation.signs 16 0x52b3b583b873b263b372b362b53253b832b6728575b382b3b583b873b263b362) = box12112_30_gram859_run0 :=
  box12112_30_gram859_run0_eq

def box12112_30_gram859 : Tree 12 := .close 16 0x52b3b583b873b263b372b362b53253b832b6728575b382b3b583b873b263b362
private theorem box12112_30_gram859_checked : box12112_30_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram857_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram859_run (by decide +kernel)

def box12112_30_gram857 : Tree 12 := .split 53 0xa3b853b8a2b8a8b57285b873b263b372b362b532753253b872b3b873b263b372b3627285b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b572b3b873b563b263b372b3627285b263b372b3627532728572837563b2635163b372b362516265322130 3 6 (80466550703160) box12112_30_gram858 box12112_30_gram859
private theorem box12112_30_gram857_checked : box12112_30_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram856_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram857_run box12112_30_gram857_left_eq box12112_30_gram857_right_eq box12112_30_gram858_checked box12112_30_gram859_checked

private def box12112_30_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram856_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b3727285b263b372b3627532728575327283516351622130))).map Grid.toRows)
private def box12112_30_gram860_run0 : Option (Grid 12) := box12112_30_gram860_run0Rows.map Grid.ofRows
private theorem box12112_30_gram860_run0_eq : (box12112_30_gram856_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b3727285b263b372b3627532728575327283516351622130)) = box12112_30_gram860_run0 := by decide +kernel

private theorem box12112_30_gram860_run : box12112_30_gram856_right.bind (run row12112Orientation.signs 21 0xb263b372b362b263b372b263b372b362b263b3727285b263b372b3627532728575327283516351622130) = box12112_30_gram860_run0 :=
  box12112_30_gram860_run0_eq

private def box12112_30_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram860_run0 0 0 3 6 (80466550703160) false).map Grid.toRows)
private def box12112_30_gram860_left : Option (Grid 12) := box12112_30_gram860_leftRows.map Grid.ofRows
private theorem box12112_30_gram860_left_eq : splitChild? row12112Orientation.signs box12112_30_gram860_run0 0 0 3 6 (80466550703160) false = box12112_30_gram860_left := by decide +kernel

private def box12112_30_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram860_run0 0 0 3 6 (80466550703160) true).map Grid.toRows)
private def box12112_30_gram860_right : Option (Grid 12) := box12112_30_gram860_rightRows.map Grid.ofRows
private theorem box12112_30_gram860_right_eq : splitChild? row12112Orientation.signs box12112_30_gram860_run0 0 0 3 6 (80466550703160) true = box12112_30_gram860_right := by decide +kernel

private def box12112_30_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram860_left.bind (run row12112Orientation.signs 16 0xb263b372b362a8b57285b873b5637563b263b06376b2a0525062653261326032))).map Grid.toRows)
private def box12112_30_gram861_run0 : Option (Grid 12) := box12112_30_gram861_run0Rows.map Grid.ofRows
private theorem box12112_30_gram861_run0_eq : (box12112_30_gram860_left.bind (run row12112Orientation.signs 16 0xb263b372b362a8b57285b873b5637563b263b06376b2a0525062653261326032)) = box12112_30_gram861_run0 := by decide +kernel

private theorem box12112_30_gram861_run : box12112_30_gram860_left.bind (run row12112Orientation.signs 16 0xb263b372b362a8b57285b873b5637563b263b06376b2a0525062653261326032) = box12112_30_gram861_run0 :=
  box12112_30_gram861_run0_eq

private def box12112_30_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram861_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram861_left : Option (Grid 12) := box12112_30_gram861_leftRows.map Grid.ofRows
private theorem box12112_30_gram861_left_eq : splitChild? row12112Orientation.signs box12112_30_gram861_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram861_left := by decide +kernel

private def box12112_30_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram861_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram861_right : Option (Grid 12) := box12112_30_gram861_rightRows.map Grid.ofRows
private theorem box12112_30_gram861_right_eq : splitChild? row12112Orientation.signs box12112_30_gram861_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram861_right := by decide +kernel

private def box12112_30_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram861_left.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b57285a1948673b563b2637582b872b372917280627632653271325132b0325032a7219286a2857285758372837183867350635382b0825082b372863276328132))).map Grid.toRows)
private def box12112_30_gram862_run0 : Option (Grid 12) := box12112_30_gram862_run0Rows.map Grid.ofRows
private theorem box12112_30_gram862_run0_eq : (box12112_30_gram861_left.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b57285a1948673b563b2637582b872b372917280627632653271325132b0325032a7219286a2857285758372837183867350635382b0825082b372863276328132)) = box12112_30_gram862_run0 := by decide +kernel

private def box12112_30_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram862_run0.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b5))).map Grid.toRows)
private def box12112_30_gram862_run32 : Option (Grid 12) := box12112_30_gram862_run32Rows.map Grid.ofRows
private theorem box12112_30_gram862_run32_eq : (box12112_30_gram862_run0.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b5)) = box12112_30_gram862_run32 := by decide +kernel

private def box12112_30_gram862_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram862_run32.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a150))).map Grid.toRows)
private def box12112_30_gram862_run64 : Option (Grid 12) := box12112_30_gram862_run64Rows.map Grid.ofRows
private theorem box12112_30_gram862_run64_eq : (box12112_30_gram862_run32.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a150)) = box12112_30_gram862_run64 := by decide +kernel

private def box12112_30_gram862_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram862_run64.bind (run row12112Orientation.signs 17 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3))).map Grid.toRows)
private def box12112_30_gram862_run96 : Option (Grid 12) := box12112_30_gram862_run96Rows.map Grid.ofRows
private theorem box12112_30_gram862_run96_eq : (box12112_30_gram862_run64.bind (run row12112Orientation.signs 17 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3)) = box12112_30_gram862_run96 := by decide +kernel

private theorem box12112_30_gram862_run : box12112_30_gram861_left.bind (run row12112Orientation.signs 113 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b57285a1948673b563b2637582b872b372917280627632653271325132b0325032a7219286a2857285758372837183867350635382b0825082b372863276328132) = box12112_30_gram862_run96 :=
  run_from_eq row12112Orientation.signs 32 81 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b57285a1948673b563b2637582b872b372917280627632653271325132b0325032a7219286a2857285758372837183867350635382b0825082b372863276328132 box12112_30_gram862_run0_eq (run_from_eq row12112Orientation.signs 32 49 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b5 box12112_30_gram862_run32_eq (run_from_eq row12112Orientation.signs 32 17 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a150 box12112_30_gram862_run64_eq (box12112_30_gram862_run96_eq)))

def box12112_30_gram862 : Tree 12 := .close 113 0xb1a5a154b5a3b563b3726532b13254a1a321532151bab1a57285a165a194a6b3b5a3b563b263a253b37291726532b13271327521a321532151baa3b87285a865a165a194a6b38673b563b263a253b872b372b17291727632b13271327521a321a15051baa0b89286a3b57285a865a194a6b38673b5637563b263a25376b2b872b372b17291728062a6327632a1327132b032a321a150a3b8a2b8a0b8a3b79286a8b57285a1948673b563b2637582b872b372917280627632653271325132b0325032a7219286a2857285758372837183867350635382b0825082b372863276328132
private theorem box12112_30_gram862_checked : box12112_30_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram861_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram862_run (by decide +kernel)

private def box12112_30_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram861_right.bind (run row12112Orientation.signs 12 0xa2b8a8b5b873b563b372b36292868673b263b37276327285))).map Grid.toRows)
private def box12112_30_gram863_run0 : Option (Grid 12) := box12112_30_gram863_run0Rows.map Grid.ofRows
private theorem box12112_30_gram863_run0_eq : (box12112_30_gram861_right.bind (run row12112Orientation.signs 12 0xa2b8a8b5b873b563b372b36292868673b263b37276327285)) = box12112_30_gram863_run0 := by decide +kernel

private theorem box12112_30_gram863_run : box12112_30_gram861_right.bind (run row12112Orientation.signs 12 0xa2b8a8b5b873b563b372b36292868673b263b37276327285) = box12112_30_gram863_run0 :=
  box12112_30_gram863_run0_eq

private def box12112_30_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram863_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram863_left : Option (Grid 12) := box12112_30_gram863_leftRows.map Grid.ofRows
private theorem box12112_30_gram863_left_eq : splitChild? row12112Orientation.signs box12112_30_gram863_run0 0 0 2 3 (47809034999479) false = box12112_30_gram863_left := by decide +kernel

private def box12112_30_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram863_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram863_right : Option (Grid 12) := box12112_30_gram863_rightRows.map Grid.ofRows
private theorem box12112_30_gram863_right_eq : splitChild? row12112Orientation.signs box12112_30_gram863_run0 0 0 2 3 (47809034999479) true = box12112_30_gram863_right := by decide +kernel

private def box12112_30_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram863_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563b3729162a1526532b132613251322130))).map Grid.toRows)
private def box12112_30_gram864_run0 : Option (Grid 12) := box12112_30_gram864_run0Rows.map Grid.ofRows
private theorem box12112_30_gram864_run0_eq : (box12112_30_gram863_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563b3729162a1526532b132613251322130)) = box12112_30_gram864_run0 := by decide +kernel

private theorem box12112_30_gram864_run : box12112_30_gram863_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563b3729162a1526532b132613251322130) = box12112_30_gram864_run0 :=
  box12112_30_gram864_run0_eq

def box12112_30_gram864 : Tree 12 := .close 12 0x51bab1a5a194b563b3729162a1526532b132613251322130
private theorem box12112_30_gram864_checked : box12112_30_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram863_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram864_run (by decide +kernel)

private def box12112_30_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram863_right.bind (run row12112Orientation.signs 9 0x51bab1a5a1949162a152b132613251322130))).map Grid.toRows)
private def box12112_30_gram865_run0 : Option (Grid 12) := box12112_30_gram865_run0Rows.map Grid.ofRows
private theorem box12112_30_gram865_run0_eq : (box12112_30_gram863_right.bind (run row12112Orientation.signs 9 0x51bab1a5a1949162a152b132613251322130)) = box12112_30_gram865_run0 := by decide +kernel

private theorem box12112_30_gram865_run : box12112_30_gram863_right.bind (run row12112Orientation.signs 9 0x51bab1a5a1949162a152b132613251322130) = box12112_30_gram865_run0 :=
  box12112_30_gram865_run0_eq

def box12112_30_gram865 : Tree 12 := .close 9 0x51bab1a5a1949162a152b132613251322130
private theorem box12112_30_gram865_checked : box12112_30_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram863_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram865_run (by decide +kernel)

def box12112_30_gram863 : Tree 12 := .split 12 0xa2b8a8b5b873b563b372b36292868673b263b37276327285 2 3 (47809034999479) box12112_30_gram864 box12112_30_gram865
private theorem box12112_30_gram863_checked : box12112_30_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram861_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram863_run box12112_30_gram863_left_eq box12112_30_gram863_right_eq box12112_30_gram864_checked box12112_30_gram865_checked

def box12112_30_gram861 : Tree 12 := .split 16 0xb263b372b362a8b57285b873b5637563b263b06376b2a0525062653261326032 2 8 (-153377337276482) box12112_30_gram862 box12112_30_gram863
private theorem box12112_30_gram861_checked : box12112_30_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram860_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram861_run box12112_30_gram861_left_eq box12112_30_gram861_right_eq box12112_30_gram862_checked box12112_30_gram863_checked

private def box12112_30_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram860_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286a8b5728572b3b8738673b5637563b263b06376b2b372b36290628062763253b89286728572b3b8738673b5637563b26376b2b372b362b0627632653261326032))).map Grid.toRows)
private def box12112_30_gram866_run0 : Option (Grid 12) := box12112_30_gram866_run0Rows.map Grid.ofRows
private theorem box12112_30_gram866_run0_eq : (box12112_30_gram860_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286a8b5728572b3b8738673b5637563b263b06376b2b372b36290628062763253b89286728572b3b8738673b5637563b26376b2b372b362b0627632653261326032)) = box12112_30_gram866_run0 := by decide +kernel

private def box12112_30_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram866_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286))).map Grid.toRows)
private def box12112_30_gram866_run32 : Option (Grid 12) := box12112_30_gram866_run32Rows.map Grid.ofRows
private theorem box12112_30_gram866_run32_eq : (box12112_30_gram866_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286)) = box12112_30_gram866_run32 := by decide +kernel

private def box12112_30_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram866_run32.bind (run row12112Orientation.signs 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b65496))).map Grid.toRows)
private def box12112_30_gram866_run64 : Option (Grid 12) := box12112_30_gram866_run64Rows.map Grid.ofRows
private theorem box12112_30_gram866_run64_eq : (box12112_30_gram866_run32.bind (run row12112Orientation.signs 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b65496)) = box12112_30_gram866_run64 := by decide +kernel

private theorem box12112_30_gram866_run : box12112_30_gram860_right.bind (run row12112Orientation.signs 96 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286a8b5728572b3b8738673b5637563b263b06376b2b372b36290628062763253b89286728572b3b8738673b5637563b26376b2b372b362b0627632653261326032) = box12112_30_gram866_run64 :=
  run_from_eq row12112Orientation.signs 32 64 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286a8b5728572b3b8738673b5637563b263b06376b2b372b36290628062763253b89286728572b3b8738673b5637563b26376b2b372b362b0627632653261326032 box12112_30_gram866_run0_eq (run_from_eq row12112Orientation.signs 32 32 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286 box12112_30_gram866_run32_eq (box12112_30_gram866_run64_eq))

def box12112_30_gram866 : Tree 12 := .close 96 0xb1a4a154b432b13254a14391425151ba93b6549642a5a16591a4a1949583b563b263b3729172b362a1526532b132713264515321b98051baa6b8a2b893b6549695869286a8b57285a19472b380b3b8738673b5637563b26376b2b3729172b3629062a152a6327632b5326532b13271325132b032b980a3b853b8a2b8a3b69286a8b5728572b3b8738673b5637563b263b06376b2b372b36290628062763253b89286728572b3b8738673b5637563b26376b2b372b362b0627632653261326032
private theorem box12112_30_gram866_checked : box12112_30_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram860_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram866_run (by decide +kernel)

def box12112_30_gram860 : Tree 12 := .split 21 0xb263b372b362b263b372b263b372b362b263b3727285b263b372b3627532728575327283516351622130 3 6 (80466550703160) box12112_30_gram861 box12112_30_gram866
private theorem box12112_30_gram860_checked : box12112_30_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram856_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram860_run box12112_30_gram860_left_eq box12112_30_gram860_right_eq box12112_30_gram861_checked box12112_30_gram866_checked

def box12112_30_gram856 : Tree 12 := .split 1 0xa285 2 3 (41831480650853) box12112_30_gram857 box12112_30_gram860
private theorem box12112_30_gram856_checked : box12112_30_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram855_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram856_run box12112_30_gram856_left_eq box12112_30_gram856_right_eq box12112_30_gram857_checked box12112_30_gram860_checked

private def box12112_30_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram855_right.bind (run row12112Orientation.signs 13 0x516351b2b132b563b263b372b362b263b372b3627285b263b372))).map Grid.toRows)
private def box12112_30_gram867_run0 : Option (Grid 12) := box12112_30_gram867_run0Rows.map Grid.ofRows
private theorem box12112_30_gram867_run0_eq : (box12112_30_gram855_right.bind (run row12112Orientation.signs 13 0x516351b2b132b563b263b372b362b263b372b3627285b263b372)) = box12112_30_gram867_run0 := by decide +kernel

private theorem box12112_30_gram867_run : box12112_30_gram855_right.bind (run row12112Orientation.signs 13 0x516351b2b132b563b263b372b362b263b372b3627285b263b372) = box12112_30_gram867_run0 :=
  box12112_30_gram867_run0_eq

private def box12112_30_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram867_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram867_left : Option (Grid 12) := box12112_30_gram867_leftRows.map Grid.ofRows
private theorem box12112_30_gram867_left_eq : splitChild? row12112Orientation.signs box12112_30_gram867_run0 0 0 2 3 (41831480650853) false = box12112_30_gram867_left := by decide +kernel

private def box12112_30_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram867_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram867_right : Option (Grid 12) := box12112_30_gram867_rightRows.map Grid.ofRows
private theorem box12112_30_gram867_right_eq : splitChild? row12112Orientation.signs box12112_30_gram867_run0 0 0 2 3 (41831480650853) true = box12112_30_gram867_right := by decide +kernel

private def box12112_30_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram867_left.bind (run row12112Orientation.signs 5 0x32b6b283b873b372b362))).map Grid.toRows)
private def box12112_30_gram868_run0 : Option (Grid 12) := box12112_30_gram868_run0Rows.map Grid.ofRows
private theorem box12112_30_gram868_run0_eq : (box12112_30_gram867_left.bind (run row12112Orientation.signs 5 0x32b6b283b873b372b362)) = box12112_30_gram868_run0 := by decide +kernel

private theorem box12112_30_gram868_run : box12112_30_gram867_left.bind (run row12112Orientation.signs 5 0x32b6b283b873b372b362) = box12112_30_gram868_run0 :=
  box12112_30_gram868_run0_eq

def box12112_30_gram868 : Tree 12 := .close 5 0x32b6b283b873b372b362
private theorem box12112_30_gram868_checked : box12112_30_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram868_run (by decide +kernel)

private def box12112_30_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram867_right.bind (run row12112Orientation.signs 32 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632b532b1327132b980a2b893b6a8b582b372b380b3b873b563b263b372b3629062b532b03272b3b263b063b372b3627283b2637263653261325132603292712130))).map Grid.toRows)
private def box12112_30_gram869_run0 : Option (Grid 12) := box12112_30_gram869_run0Rows.map Grid.ofRows
private theorem box12112_30_gram869_run0_eq : (box12112_30_gram867_right.bind (run row12112Orientation.signs 32 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632b532b1327132b980a2b893b6a8b582b372b380b3b873b563b263b372b3629062b532b03272b3b263b063b372b3627283b2637263653261325132603292712130)) = box12112_30_gram869_run0 := by decide +kernel

private def box12112_30_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram869_run0.bind (run row12112Orientation.signs 32 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632))).map Grid.toRows)
private def box12112_30_gram869_run32 : Option (Grid 12) := box12112_30_gram869_run32Rows.map Grid.ofRows
private theorem box12112_30_gram869_run32_eq : (box12112_30_gram869_run0.bind (run row12112Orientation.signs 32 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632)) = box12112_30_gram869_run32 := by decide +kernel

private def box12112_30_gram869_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram869_run32.bind (run row12112Orientation.signs 2 0xb142b432))).map Grid.toRows)
private def box12112_30_gram869_run64 : Option (Grid 12) := box12112_30_gram869_run64Rows.map Grid.ofRows
private theorem box12112_30_gram869_run64_eq : (box12112_30_gram869_run32.bind (run row12112Orientation.signs 2 0xb142b432)) = box12112_30_gram869_run64 := by decide +kernel

private theorem box12112_30_gram869_run : box12112_30_gram867_right.bind (run row12112Orientation.signs 66 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632b532b1327132b980a2b893b6a8b582b372b380b3b873b563b263b372b3629062b532b03272b3b263b063b372b3627283b2637263653261325132603292712130) = box12112_30_gram869_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632b532b1327132b980a2b893b6a8b582b372b380b3b873b563b263b372b3629062b532b03272b3b263b063b372b3627283b2637263653261325132603292712130 box12112_30_gram869_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632 box12112_30_gram869_run32_eq (box12112_30_gram869_run64_eq))

def box12112_30_gram869 : Tree 12 := .close 66 0xb142b43242314321429742a57465927343b2b372645142517521742151baa2b8429793b654969586a8b542a5a19472b3b87386739273b263b3729172b362a152b8327632b532b1327132b980a2b893b6a8b582b372b380b3b873b563b263b372b3629062b532b03272b3b263b063b372b3627283b2637263653261325132603292712130
private theorem box12112_30_gram869_checked : box12112_30_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram867_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram869_run (by decide +kernel)

def box12112_30_gram867 : Tree 12 := .split 13 0x516351b2b132b563b263b372b362b263b372b3627285b263b372 2 3 (41831480650853) box12112_30_gram868 box12112_30_gram869
private theorem box12112_30_gram867_checked : box12112_30_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram855_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram867_run box12112_30_gram867_left_eq box12112_30_gram867_right_eq box12112_30_gram868_checked box12112_30_gram869_checked

def box12112_30_gram855 : Tree 12 := .split 12 0xb173b263b372b263b37272857563b2637263768365326132 2 8 (-142149976792584) box12112_30_gram856 box12112_30_gram867
private theorem box12112_30_gram855_checked : box12112_30_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram854_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram855_run box12112_30_gram855_left_eq box12112_30_gram855_right_eq box12112_30_gram856_checked box12112_30_gram867_checked

private def box12112_30_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram854_right.bind (run row12112Orientation.signs 32 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b362728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_30_gram870_run0 : Option (Grid 12) := box12112_30_gram870_run0Rows.map Grid.ofRows
private theorem box12112_30_gram870_run0_eq : (box12112_30_gram854_right.bind (run row12112Orientation.signs 32 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b362728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532)) = box12112_30_gram870_run0 := by decide +kernel

private def box12112_30_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram870_run0.bind (run row12112Orientation.signs 32 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362))).map Grid.toRows)
private def box12112_30_gram870_run32 : Option (Grid 12) := box12112_30_gram870_run32Rows.map Grid.ofRows
private theorem box12112_30_gram870_run32_eq : (box12112_30_gram870_run0.bind (run row12112Orientation.signs 32 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362)) = box12112_30_gram870_run32 := by decide +kernel

private def box12112_30_gram870_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram870_run32.bind (run row12112Orientation.signs 32 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8))).map Grid.toRows)
private def box12112_30_gram870_run64 : Option (Grid 12) := box12112_30_gram870_run64Rows.map Grid.ofRows
private theorem box12112_30_gram870_run64_eq : (box12112_30_gram870_run32.bind (run row12112Orientation.signs 32 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8)) = box12112_30_gram870_run64 := by decide +kernel

private def box12112_30_gram870_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram870_run64.bind (run row12112Orientation.signs 7 0xa7b853b832b6728582b372b3b873))).map Grid.toRows)
private def box12112_30_gram870_run96 : Option (Grid 12) := box12112_30_gram870_run96Rows.map Grid.ofRows
private theorem box12112_30_gram870_run96_eq : (box12112_30_gram870_run64.bind (run row12112Orientation.signs 7 0xa7b853b832b6728582b372b3b873)) = box12112_30_gram870_run96 := by decide +kernel

private theorem box12112_30_gram870_run : box12112_30_gram854_right.bind (run row12112Orientation.signs 103 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b362728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532) = box12112_30_gram870_run96 :=
  run_from_eq row12112Orientation.signs 32 71 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b362728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532 box12112_30_gram870_run0_eq (run_from_eq row12112Orientation.signs 32 39 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362 box12112_30_gram870_run32_eq (run_from_eq row12112Orientation.signs 32 7 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8 box12112_30_gram870_run64_eq (box12112_30_gram870_run96_eq)))

private def box12112_30_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram870_run96 0 0 2 8 (-142315854084629) false).map Grid.toRows)
private def box12112_30_gram870_left : Option (Grid 12) := box12112_30_gram870_leftRows.map Grid.ofRows
private theorem box12112_30_gram870_left_eq : splitChild? row12112Orientation.signs box12112_30_gram870_run96 0 0 2 8 (-142315854084629) false = box12112_30_gram870_left := by decide +kernel

private def box12112_30_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram870_run96 0 0 2 8 (-142315854084629) true).map Grid.toRows)
private def box12112_30_gram870_right : Option (Grid 12) := box12112_30_gram870_rightRows.map Grid.ofRows
private theorem box12112_30_gram870_right_eq : splitChild? row12112Orientation.signs box12112_30_gram870_run96 0 0 2 8 (-142315854084629) true = box12112_30_gram870_right := by decide +kernel

private def box12112_30_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram870_left.bind (run row12112Orientation.signs 32 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3b583b87386737563b26376b2b982b372b362a6327632b532653253b8a2b8a3b732b69286a8b5728572b3b583b87386737563b26376b2b372b3627632b5326532))).map Grid.toRows)
private def box12112_30_gram871_run0 : Option (Grid 12) := box12112_30_gram871_run0Rows.map Grid.ofRows
private theorem box12112_30_gram871_run0_eq : (box12112_30_gram870_left.bind (run row12112Orientation.signs 32 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3b583b87386737563b26376b2b982b372b362a6327632b532653253b8a2b8a3b732b69286a8b5728572b3b583b87386737563b26376b2b372b3627632b5326532)) = box12112_30_gram871_run0 := by decide +kernel

private def box12112_30_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram871_run0.bind (run row12112Orientation.signs 32 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3))).map Grid.toRows)
private def box12112_30_gram871_run32 : Option (Grid 12) := box12112_30_gram871_run32Rows.map Grid.ofRows
private theorem box12112_30_gram871_run32_eq : (box12112_30_gram871_run0.bind (run row12112Orientation.signs 32 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3)) = box12112_30_gram871_run32 := by decide +kernel

private def box12112_30_gram871_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram871_run32.bind (run row12112Orientation.signs 27 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251))).map Grid.toRows)
private def box12112_30_gram871_run64 : Option (Grid 12) := box12112_30_gram871_run64Rows.map Grid.ofRows
private theorem box12112_30_gram871_run64_eq : (box12112_30_gram871_run32.bind (run row12112Orientation.signs 27 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251)) = box12112_30_gram871_run64 := by decide +kernel

private theorem box12112_30_gram871_run : box12112_30_gram870_left.bind (run row12112Orientation.signs 91 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3b583b87386737563b26376b2b982b372b362a6327632b532653253b8a2b8a3b732b69286a8b5728572b3b583b87386737563b26376b2b372b3627632b5326532) = box12112_30_gram871_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3b583b87386737563b26376b2b982b372b362a6327632b532653253b8a2b8a3b732b69286a8b5728572b3b583b87386737563b26376b2b372b3627632b5326532 box12112_30_gram871_run0_eq (run_from_eq row12112Orientation.signs 32 27 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3 box12112_30_gram871_run32_eq (box12112_30_gram871_run64_eq))

def box12112_30_gram871 : Tree 12 := .close 91 0xb142b432b13242b142a14251b4314321213051ba32b642a5a165a194b183b873b263a253b3729172b3628152b1327132613251324251213051baa6b8a3b8a2b832b654967285a8659583b8738673b263b3729372b362a1527632b53275326532b13251322130a6b853b8a2b893b632b6a8b5728572b3b583b87386737563b26376b2b982b372b362a6327632b532653253b8a2b8a3b732b69286a8b5728572b3b583b87386737563b26376b2b372b3627632b5326532
private theorem box12112_30_gram871_checked : box12112_30_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram870_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram871_run (by decide +kernel)

private def box12112_30_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram870_right.bind (run row12112Orientation.signs 9 0xb283b873b263b372b36232b67285b263b372))).map Grid.toRows)
private def box12112_30_gram872_run0 : Option (Grid 12) := box12112_30_gram872_run0Rows.map Grid.ofRows
private theorem box12112_30_gram872_run0_eq : (box12112_30_gram870_right.bind (run row12112Orientation.signs 9 0xb283b873b263b372b36232b67285b263b372)) = box12112_30_gram872_run0 := by decide +kernel

private theorem box12112_30_gram872_run : box12112_30_gram870_right.bind (run row12112Orientation.signs 9 0xb283b873b263b372b36232b67285b263b372) = box12112_30_gram872_run0 :=
  box12112_30_gram872_run0_eq

def box12112_30_gram872 : Tree 12 := .close 9 0xb283b873b263b372b36232b67285b263b372
private theorem box12112_30_gram872_checked : box12112_30_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram870_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram872_run (by decide +kernel)

def box12112_30_gram870 : Tree 12 := .split 103 0xa7b853b832b6728582b372b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b263516351b2b372b362b5326532b132613253b832b6728576b3b8737563b263b372b36253b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b362728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532 2 8 (-142315854084629) box12112_30_gram871 box12112_30_gram872
private theorem box12112_30_gram870_checked : box12112_30_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram854_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram870_run box12112_30_gram870_left_eq box12112_30_gram870_right_eq box12112_30_gram871_checked box12112_30_gram872_checked

def box12112_30_gram854 : Tree 12 := .split 2 0xb2632130 3 6 (92198149702507) box12112_30_gram855 box12112_30_gram870
theorem box12112_30_gram854_checked : box12112_30_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram853_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram854_run box12112_30_gram854_left_eq box12112_30_gram854_right_eq box12112_30_gram855_checked box12112_30_gram870_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
