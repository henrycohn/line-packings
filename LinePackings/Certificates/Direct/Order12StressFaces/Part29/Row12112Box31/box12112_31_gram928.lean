module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram927_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_31_gram928_run0 : Option (Grid 12) := box12112_31_gram928_run0Rows.map Grid.ofRows
private theorem box12112_31_gram928_run0_eq : (box12112_31_gram927_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram928_run0 := by decide +kernel

private theorem box12112_31_gram928_run : box12112_31_gram927_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram928_run0 :=
  box12112_31_gram928_run0_eq

private def box12112_31_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram928_run0 0 0 3 6 (92534961938684) false).map Grid.toRows)
private def box12112_31_gram928_left : Option (Grid 12) := box12112_31_gram928_leftRows.map Grid.ofRows
private theorem box12112_31_gram928_left_eq : splitChild? row12112Orientation.signs box12112_31_gram928_run0 0 0 3 6 (92534961938684) false = box12112_31_gram928_left := by decide +kernel

private def box12112_31_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram928_run0 0 0 3 6 (92534961938684) true).map Grid.toRows)
private def box12112_31_gram928_right : Option (Grid 12) := box12112_31_gram928_rightRows.map Grid.ofRows
private theorem box12112_31_gram928_right_eq : splitChild? row12112Orientation.signs box12112_31_gram928_run0 0 0 3 6 (92534961938684) true = box12112_31_gram928_right := by decide +kernel

private def box12112_31_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram928_left.bind (run row12112Orientation.signs 14 0xb263b372b173b263b372b263b37272857563b2637263768365326132))).map Grid.toRows)
private def box12112_31_gram929_run0 : Option (Grid 12) := box12112_31_gram929_run0Rows.map Grid.ofRows
private theorem box12112_31_gram929_run0_eq : (box12112_31_gram928_left.bind (run row12112Orientation.signs 14 0xb263b372b173b263b372b263b37272857563b2637263768365326132)) = box12112_31_gram929_run0 := by decide +kernel

private theorem box12112_31_gram929_run : box12112_31_gram928_left.bind (run row12112Orientation.signs 14 0xb263b372b173b263b372b263b37272857563b2637263768365326132) = box12112_31_gram929_run0 :=
  box12112_31_gram929_run0_eq

private def box12112_31_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram929_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram929_left : Option (Grid 12) := box12112_31_gram929_leftRows.map Grid.ofRows
private theorem box12112_31_gram929_left_eq : splitChild? row12112Orientation.signs box12112_31_gram929_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram929_left := by decide +kernel

private def box12112_31_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram929_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram929_right : Option (Grid 12) := box12112_31_gram929_rightRows.map Grid.ofRows
private theorem box12112_31_gram929_right_eq : splitChild? row12112Orientation.signs box12112_31_gram929_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram929_right := by decide +kernel

private def box12112_31_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram929_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_31_gram930_run0 : Option (Grid 12) := box12112_31_gram930_run0Rows.map Grid.ofRows
private theorem box12112_31_gram930_run0_eq : (box12112_31_gram929_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_31_gram930_run0 := by decide +kernel

private theorem box12112_31_gram930_run : box12112_31_gram929_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_31_gram930_run0 :=
  box12112_31_gram930_run0_eq

private def box12112_31_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram930_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram930_left : Option (Grid 12) := box12112_31_gram930_leftRows.map Grid.ofRows
private theorem box12112_31_gram930_left_eq : splitChild? row12112Orientation.signs box12112_31_gram930_run0 0 0 2 3 (42237112476109) false = box12112_31_gram930_left := by decide +kernel

private def box12112_31_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram930_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram930_right : Option (Grid 12) := box12112_31_gram930_rightRows.map Grid.ofRows
private theorem box12112_31_gram930_right_eq : splitChild? row12112Orientation.signs box12112_31_gram930_run0 0 0 2 3 (42237112476109) true = box12112_31_gram930_right := by decide +kernel

private def box12112_31_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram930_left.bind (run row12112Orientation.signs 32 0x728572b3b263b372b362753272b3b263b372b362a3b77285b263b3727532a7b8a8b572b3b873b563b263b372b362b263b372728572837563b2635163b372b362516265322130))).map Grid.toRows)
private def box12112_31_gram931_run0 : Option (Grid 12) := box12112_31_gram931_run0Rows.map Grid.ofRows
private theorem box12112_31_gram931_run0_eq : (box12112_31_gram930_left.bind (run row12112Orientation.signs 32 0x728572b3b263b372b362753272b3b263b372b362a3b77285b263b3727532a7b8a8b572b3b873b563b263b372b362b263b372728572837563b2635163b372b362516265322130)) = box12112_31_gram931_run0 := by decide +kernel

private def box12112_31_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram931_run0.bind (run row12112Orientation.signs 3 0x728572b3b263))).map Grid.toRows)
private def box12112_31_gram931_run32 : Option (Grid 12) := box12112_31_gram931_run32Rows.map Grid.ofRows
private theorem box12112_31_gram931_run32_eq : (box12112_31_gram931_run0.bind (run row12112Orientation.signs 3 0x728572b3b263)) = box12112_31_gram931_run32 := by decide +kernel

private theorem box12112_31_gram931_run : box12112_31_gram930_left.bind (run row12112Orientation.signs 35 0x728572b3b263b372b362753272b3b263b372b362a3b77285b263b3727532a7b8a8b572b3b873b563b263b372b362b263b372728572837563b2635163b372b362516265322130) = box12112_31_gram931_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x728572b3b263b372b362753272b3b263b372b362a3b77285b263b3727532a7b8a8b572b3b873b563b263b372b362b263b372728572837563b2635163b372b362516265322130 box12112_31_gram931_run0_eq (box12112_31_gram931_run32_eq)

private def box12112_31_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram931_run32 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram931_left : Option (Grid 12) := box12112_31_gram931_leftRows.map Grid.ofRows
private theorem box12112_31_gram931_left_eq : splitChild? row12112Orientation.signs box12112_31_gram931_run32 0 0 3 6 (80818572367608) false = box12112_31_gram931_left := by decide +kernel

private def box12112_31_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram931_run32 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram931_right : Option (Grid 12) := box12112_31_gram931_rightRows.map Grid.ofRows
private theorem box12112_31_gram931_right_eq : splitChild? row12112Orientation.signs box12112_31_gram931_run32 0 0 3 6 (80818572367608) true = box12112_31_gram931_right := by decide +kernel

private def box12112_31_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram931_left.bind (run row12112Orientation.signs 32 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8a8b5728586b372b3b8738673b5637563b26376b2b372b362a6327632b5326532a3b853b8a2b8a8b5728572b3b873b5637563b26376b2b372b362653261325132))).map Grid.toRows)
private def box12112_31_gram932_run0 : Option (Grid 12) := box12112_31_gram932_run0Rows.map Grid.ofRows
private theorem box12112_31_gram932_run0_eq : (box12112_31_gram931_left.bind (run row12112Orientation.signs 32 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8a8b5728586b372b3b8738673b5637563b26376b2b372b362a6327632b5326532a3b853b8a2b8a8b5728572b3b873b5637563b26376b2b372b362653261325132)) = box12112_31_gram932_run0 := by decide +kernel

private def box12112_31_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram932_run0.bind (run row12112Orientation.signs 32 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8))).map Grid.toRows)
private def box12112_31_gram932_run32 : Option (Grid 12) := box12112_31_gram932_run32Rows.map Grid.ofRows
private theorem box12112_31_gram932_run32_eq : (box12112_31_gram932_run0.bind (run row12112Orientation.signs 32 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8)) = box12112_31_gram932_run32 := by decide +kernel

private def box12112_31_gram932_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram932_run32.bind (run row12112Orientation.signs 14 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372))).map Grid.toRows)
private def box12112_31_gram932_run64 : Option (Grid 12) := box12112_31_gram932_run64Rows.map Grid.ofRows
private theorem box12112_31_gram932_run64_eq : (box12112_31_gram932_run32.bind (run row12112Orientation.signs 14 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372)) = box12112_31_gram932_run64 := by decide +kernel

private theorem box12112_31_gram932_run : box12112_31_gram931_left.bind (run row12112Orientation.signs 78 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8a8b5728586b372b3b8738673b5637563b26376b2b372b362a6327632b5326532a3b853b8a2b8a8b5728572b3b873b5637563b26376b2b372b362653261325132) = box12112_31_gram932_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8a8b5728586b372b3b8738673b5637563b26376b2b372b362a6327632b5326532a3b853b8a2b8a8b5728572b3b873b5637563b26376b2b372b362653261325132 box12112_31_gram932_run0_eq (run_from_eq row12112Orientation.signs 32 14 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8 box12112_31_gram932_run32_eq (box12112_31_gram932_run64_eq))

def box12112_31_gram932 : Tree 12 := .close 78 0xb24343b2b3724251432154ba51ba42a572857563b263215376b2b372b362b532b432b1324251532151baa2b85496958642a57285a865a16572b3b87386737563b263a16376b2b372b362a3527632b5326532b132a132a6b853b8a2b8a8b5728586b372b3b8738673b5637563b26376b2b372b362a6327632b5326532a3b853b8a2b8a8b5728572b3b873b5637563b26376b2b372b362653261325132
private theorem box12112_31_gram932_checked : box12112_31_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram931_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram932_run (by decide +kernel)

private def box12112_31_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram931_right.bind (run row12112Orientation.signs 13 0x32b6b273b372b36232b6728575b382b3b873b563b263b372b362))).map Grid.toRows)
private def box12112_31_gram933_run0 : Option (Grid 12) := box12112_31_gram933_run0Rows.map Grid.ofRows
private theorem box12112_31_gram933_run0_eq : (box12112_31_gram931_right.bind (run row12112Orientation.signs 13 0x32b6b273b372b36232b6728575b382b3b873b563b263b372b362)) = box12112_31_gram933_run0 := by decide +kernel

private theorem box12112_31_gram933_run : box12112_31_gram931_right.bind (run row12112Orientation.signs 13 0x32b6b273b372b36232b6728575b382b3b873b563b263b372b362) = box12112_31_gram933_run0 :=
  box12112_31_gram933_run0_eq

def box12112_31_gram933 : Tree 12 := .close 13 0x32b6b273b372b36232b6728575b382b3b873b563b263b372b362
private theorem box12112_31_gram933_checked : box12112_31_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram933_run (by decide +kernel)

def box12112_31_gram931 : Tree 12 := .split 35 0x728572b3b263b372b362753272b3b263b372b362a3b77285b263b3727532a7b8a8b572b3b873b563b263b372b362b263b372728572837563b2635163b372b362516265322130 3 6 (80818572367608) box12112_31_gram932 box12112_31_gram933
private theorem box12112_31_gram931_checked : box12112_31_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram931_run box12112_31_gram931_left_eq box12112_31_gram931_right_eq box12112_31_gram932_checked box12112_31_gram933_checked

private def box12112_31_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram930_right.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b3627285b263b372753272857283b2635163b372b36251622130))).map Grid.toRows)
private def box12112_31_gram934_run0 : Option (Grid 12) := box12112_31_gram934_run0Rows.map Grid.ofRows
private theorem box12112_31_gram934_run0_eq : (box12112_31_gram930_right.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b3627285b263b372753272857283b2635163b372b36251622130)) = box12112_31_gram934_run0 := by decide +kernel

private theorem box12112_31_gram934_run : box12112_31_gram930_right.bind (run row12112Orientation.signs 18 0xb263b372b362b263b372b3627285b263b372753272857283b2635163b372b36251622130) = box12112_31_gram934_run0 :=
  box12112_31_gram934_run0_eq

private def box12112_31_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram934_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram934_left : Option (Grid 12) := box12112_31_gram934_leftRows.map Grid.ofRows
private theorem box12112_31_gram934_left_eq : splitChild? row12112Orientation.signs box12112_31_gram934_run0 0 0 3 6 (80818572367608) false = box12112_31_gram934_left := by decide +kernel

private def box12112_31_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram934_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram934_right : Option (Grid 12) := box12112_31_gram934_rightRows.map Grid.ofRows
private theorem box12112_31_gram934_right_eq : splitChild? row12112Orientation.signs box12112_31_gram934_run0 0 0 3 6 (80818572367608) true = box12112_31_gram934_right := by decide +kernel

private def box12112_31_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram934_left.bind (run row12112Orientation.signs 19 0xb372b362a8b57285b8738673b5637563b26376b2b372b362a052b26350627632653261326032))).map Grid.toRows)
private def box12112_31_gram935_run0 : Option (Grid 12) := box12112_31_gram935_run0Rows.map Grid.ofRows
private theorem box12112_31_gram935_run0_eq : (box12112_31_gram934_left.bind (run row12112Orientation.signs 19 0xb372b362a8b57285b8738673b5637563b26376b2b372b362a052b26350627632653261326032)) = box12112_31_gram935_run0 := by decide +kernel

private theorem box12112_31_gram935_run : box12112_31_gram934_left.bind (run row12112Orientation.signs 19 0xb372b362a8b57285b8738673b5637563b26376b2b372b362a052b26350627632653261326032) = box12112_31_gram935_run0 :=
  box12112_31_gram935_run0_eq

private def box12112_31_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram935_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram935_left : Option (Grid 12) := box12112_31_gram935_leftRows.map Grid.ofRows
private theorem box12112_31_gram935_left_eq : splitChild? row12112Orientation.signs box12112_31_gram935_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram935_left := by decide +kernel

private def box12112_31_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram935_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram935_right : Option (Grid 12) := box12112_31_gram935_rightRows.map Grid.ofRows
private theorem box12112_31_gram935_right_eq : splitChild? row12112Orientation.signs box12112_31_gram935_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram935_right := by decide +kernel

private def box12112_31_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram935_left.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372b172917290628062a15276326532b1327132513250328130a7b8a2b89286a8b5a2857285758372838673b563b26350635382b08250828062b832863276328132))).map Grid.toRows)
private def box12112_31_gram936_run0 : Option (Grid 12) := box12112_31_gram936_run0Rows.map Grid.ofRows
private theorem box12112_31_gram936_run0_eq : (box12112_31_gram935_left.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372b172917290628062a15276326532b1327132513250328130a7b8a2b89286a8b5a2857285758372838673b563b26350635382b08250828062b832863276328132)) = box12112_31_gram936_run0 := by decide +kernel

private def box12112_31_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram936_run0.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372))).map Grid.toRows)
private def box12112_31_gram936_run32 : Option (Grid 12) := box12112_31_gram936_run32Rows.map Grid.ofRows
private theorem box12112_31_gram936_run32_eq : (box12112_31_gram936_run0.bind (run row12112Orientation.signs 32 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372)) = box12112_31_gram936_run32 := by decide +kernel

private def box12112_31_gram936_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram936_run32.bind (run row12112Orientation.signs 13 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5))).map Grid.toRows)
private def box12112_31_gram936_run64 : Option (Grid 12) := box12112_31_gram936_run64Rows.map Grid.ofRows
private theorem box12112_31_gram936_run64_eq : (box12112_31_gram936_run32.bind (run row12112Orientation.signs 13 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5)) = box12112_31_gram936_run64 := by decide +kernel

private theorem box12112_31_gram936_run : box12112_31_gram935_left.bind (run row12112Orientation.signs 77 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372b172917290628062a15276326532b1327132513250328130a7b8a2b89286a8b5a2857285758372838673b563b26350635382b08250828062b832863276328132) = box12112_31_gram936_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372b172917290628062a15276326532b1327132513250328130a7b8a2b89286a8b5a2857285758372838673b563b26350635382b08250828062b832863276328132 box12112_31_gram936_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372 box12112_31_gram936_run32_eq (box12112_31_gram936_run64_eq))

def box12112_31_gram936 : Tree 12 := .close 77 0xb1a5a154b5a3b563b3726532b132a321532154ba51bab496b1a5a165a194a6b3b563b263a253b3729172b1326481a321b980a150813051baa3b8a0b8a3b792869086a8b57285a19471838673b563b263b063a6b27582b872b372b172917290628062a15276326532b1327132513250328130a7b8a2b89286a8b5a2857285758372838673b563b26350635382b08250828062b832863276328132
private theorem box12112_31_gram936_checked : box12112_31_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram935_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram936_run (by decide +kernel)

private def box12112_31_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram935_right.bind (run row12112Orientation.signs 14 0xa2b8a8b5b873b563b372b263b372b36292868673b263b37276327285))).map Grid.toRows)
private def box12112_31_gram937_run0 : Option (Grid 12) := box12112_31_gram937_run0Rows.map Grid.ofRows
private theorem box12112_31_gram937_run0_eq : (box12112_31_gram935_right.bind (run row12112Orientation.signs 14 0xa2b8a8b5b873b563b372b263b372b36292868673b263b37276327285)) = box12112_31_gram937_run0 := by decide +kernel

private theorem box12112_31_gram937_run : box12112_31_gram935_right.bind (run row12112Orientation.signs 14 0xa2b8a8b5b873b563b372b263b372b36292868673b263b37276327285) = box12112_31_gram937_run0 :=
  box12112_31_gram937_run0_eq

private def box12112_31_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram937_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram937_left : Option (Grid 12) := box12112_31_gram937_leftRows.map Grid.ofRows
private theorem box12112_31_gram937_left_eq : splitChild? row12112Orientation.signs box12112_31_gram937_run0 0 0 2 3 (48142616650169) false = box12112_31_gram937_left := by decide +kernel

private def box12112_31_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram937_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram937_right : Option (Grid 12) := box12112_31_gram937_rightRows.map Grid.ofRows
private theorem box12112_31_gram937_right_eq : splitChild? row12112Orientation.signs box12112_31_gram937_run0 0 0 2 3 (48142616650169) true = box12112_31_gram937_right := by decide +kernel

private def box12112_31_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram937_left.bind (run row12112Orientation.signs 22 0x217371b2b1a2a152a25151baa2b8a8b5b1a5a194b873b563b263b372b3629162a1526532b132613251322130))).map Grid.toRows)
private def box12112_31_gram938_run0 : Option (Grid 12) := box12112_31_gram938_run0Rows.map Grid.ofRows
private theorem box12112_31_gram938_run0_eq : (box12112_31_gram937_left.bind (run row12112Orientation.signs 22 0x217371b2b1a2a152a25151baa2b8a8b5b1a5a194b873b563b263b372b3629162a1526532b132613251322130)) = box12112_31_gram938_run0 := by decide +kernel

private theorem box12112_31_gram938_run : box12112_31_gram937_left.bind (run row12112Orientation.signs 22 0x217371b2b1a2a152a25151baa2b8a8b5b1a5a194b873b563b263b372b3629162a1526532b132613251322130) = box12112_31_gram938_run0 :=
  box12112_31_gram938_run0_eq

def box12112_31_gram938 : Tree 12 := .close 22 0x217371b2b1a2a152a25151baa2b8a8b5b1a5a194b873b563b263b372b3629162a1526532b132613251322130
private theorem box12112_31_gram938_checked : box12112_31_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram937_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram938_run (by decide +kernel)

private def box12112_31_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram937_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a1949162a152b132613251322130))).map Grid.toRows)
private def box12112_31_gram939_run0 : Option (Grid 12) := box12112_31_gram939_run0Rows.map Grid.ofRows
private theorem box12112_31_gram939_run0_eq : (box12112_31_gram937_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a1949162a152b132613251322130)) = box12112_31_gram939_run0 := by decide +kernel

private theorem box12112_31_gram939_run : box12112_31_gram937_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a1949162a152b132613251322130) = box12112_31_gram939_run0 :=
  box12112_31_gram939_run0_eq

def box12112_31_gram939 : Tree 12 := .close 13 0xb1a2a152a2b1a25151bab1a5a1949162a152b132613251322130
private theorem box12112_31_gram939_checked : box12112_31_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram937_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram939_run (by decide +kernel)

def box12112_31_gram937 : Tree 12 := .split 14 0xa2b8a8b5b873b563b372b263b372b36292868673b263b37276327285 2 3 (48142616650169) box12112_31_gram938 box12112_31_gram939
private theorem box12112_31_gram937_checked : box12112_31_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram935_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram937_run box12112_31_gram937_left_eq box12112_31_gram937_right_eq box12112_31_gram938_checked box12112_31_gram939_checked

def box12112_31_gram935 : Tree 12 := .split 19 0xb372b362a8b57285b8738673b5637563b26376b2b372b362a052b26350627632653261326032 2 8 (-153676122173987) box12112_31_gram936 box12112_31_gram937
private theorem box12112_31_gram935_checked : box12112_31_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram934_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram935_run box12112_31_gram935_left_eq box12112_31_gram935_right_eq box12112_31_gram936_checked box12112_31_gram937_checked

private def box12112_31_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram934_right.bind (run row12112Orientation.signs 32 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152a632763265325132a3b853b8a2b8a3b6a8b5728572b3b873b5637563b263b063a6b276b2b372b362728572b37563b26376b2b372b362b0626532b13261326032))).map Grid.toRows)
private def box12112_31_gram940_run0 : Option (Grid 12) := box12112_31_gram940_run0Rows.map Grid.ofRows
private theorem box12112_31_gram940_run0_eq : (box12112_31_gram934_right.bind (run row12112Orientation.signs 32 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152a632763265325132a3b853b8a2b8a3b6a8b5728572b3b873b5637563b263b063a6b276b2b372b362728572b37563b26376b2b372b362b0626532b13261326032)) = box12112_31_gram940_run0 := by decide +kernel

private def box12112_31_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram940_run0.bind (run row12112Orientation.signs 32 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152))).map Grid.toRows)
private def box12112_31_gram940_run32 : Option (Grid 12) := box12112_31_gram940_run32Rows.map Grid.ofRows
private theorem box12112_31_gram940_run32_eq : (box12112_31_gram940_run0.bind (run row12112Orientation.signs 32 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152)) = box12112_31_gram940_run32 := by decide +kernel

private def box12112_31_gram940_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram940_run32.bind (run row12112Orientation.signs 10 0xb1949172b432b1327132927142514321b98051ba))).map Grid.toRows)
private def box12112_31_gram940_run64 : Option (Grid 12) := box12112_31_gram940_run64Rows.map Grid.ofRows
private theorem box12112_31_gram940_run64_eq : (box12112_31_gram940_run32.bind (run row12112Orientation.signs 10 0xb1949172b432b1327132927142514321b98051ba)) = box12112_31_gram940_run64 := by decide +kernel

private theorem box12112_31_gram940_run : box12112_31_gram934_right.bind (run row12112Orientation.signs 74 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152a632763265325132a3b853b8a2b8a3b6a8b5728572b3b873b5637563b263b063a6b276b2b372b362728572b37563b26376b2b372b362b0626532b13261326032) = box12112_31_gram940_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152a632763265325132a3b853b8a2b8a3b6a8b5728572b3b873b5637563b263b063a6b276b2b372b362728572b37563b26376b2b372b362b0626532b13261326032 box12112_31_gram940_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152 box12112_31_gram940_run32_eq (box12112_31_gram940_run64_eq))

def box12112_31_gram940 : Tree 12 := .close 74 0xb1949172b432b1327132927142514321b98051ba42a591a472b3b873b26380b2b3729172b3629062b0324251a2b8549695869286a865a165b263b372a6b8a8b57285b8738673b5637563b26376b2b372b362a152a632763265325132a3b853b8a2b8a3b6a8b5728572b3b873b5637563b263b063a6b276b2b372b362728572b37563b26376b2b372b362b0626532b13261326032
private theorem box12112_31_gram940_checked : box12112_31_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram934_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram940_run (by decide +kernel)

def box12112_31_gram934 : Tree 12 := .split 18 0xb263b372b362b263b372b3627285b263b372753272857283b2635163b372b36251622130 3 6 (80818572367608) box12112_31_gram935 box12112_31_gram940
private theorem box12112_31_gram934_checked : box12112_31_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram934_run box12112_31_gram934_left_eq box12112_31_gram934_right_eq box12112_31_gram935_checked box12112_31_gram940_checked

def box12112_31_gram930 : Tree 12 := .split 1 0xa285 2 3 (42237112476109) box12112_31_gram931 box12112_31_gram934
private theorem box12112_31_gram930_checked : box12112_31_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram929_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram930_run box12112_31_gram930_left_eq box12112_31_gram930_right_eq box12112_31_gram931_checked box12112_31_gram934_checked

private def box12112_31_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram929_right.bind (run row12112Orientation.signs 17 0xb263b372b263516351b2b372b132b563b263b372b362b263b3727285b263b372b362))).map Grid.toRows)
private def box12112_31_gram941_run0 : Option (Grid 12) := box12112_31_gram941_run0Rows.map Grid.ofRows
private theorem box12112_31_gram941_run0_eq : (box12112_31_gram929_right.bind (run row12112Orientation.signs 17 0xb263b372b263516351b2b372b132b563b263b372b362b263b3727285b263b372b362)) = box12112_31_gram941_run0 := by decide +kernel

private theorem box12112_31_gram941_run : box12112_31_gram929_right.bind (run row12112Orientation.signs 17 0xb263b372b263516351b2b372b132b563b263b372b362b263b3727285b263b372b362) = box12112_31_gram941_run0 :=
  box12112_31_gram941_run0_eq

private def box12112_31_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram941_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram941_left : Option (Grid 12) := box12112_31_gram941_leftRows.map Grid.ofRows
private theorem box12112_31_gram941_left_eq : splitChild? row12112Orientation.signs box12112_31_gram941_run0 0 0 2 3 (42237112476109) false = box12112_31_gram941_left := by decide +kernel

private def box12112_31_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram941_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram941_right : Option (Grid 12) := box12112_31_gram941_rightRows.map Grid.ofRows
private theorem box12112_31_gram941_right_eq : splitChild? row12112Orientation.signs box12112_31_gram941_run0 0 0 2 3 (42237112476109) true = box12112_31_gram941_right := by decide +kernel

private def box12112_31_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram941_left.bind (run row12112Orientation.signs 5 0x32b6b283b873b372b362))).map Grid.toRows)
private def box12112_31_gram942_run0 : Option (Grid 12) := box12112_31_gram942_run0Rows.map Grid.ofRows
private theorem box12112_31_gram942_run0_eq : (box12112_31_gram941_left.bind (run row12112Orientation.signs 5 0x32b6b283b873b372b362)) = box12112_31_gram942_run0 := by decide +kernel

private theorem box12112_31_gram942_run : box12112_31_gram941_left.bind (run row12112Orientation.signs 5 0x32b6b283b873b372b362) = box12112_31_gram942_run0 :=
  box12112_31_gram942_run0_eq

def box12112_31_gram942 : Tree 12 := .close 5 0x32b6b283b873b372b362
private theorem box12112_31_gram942_checked : box12112_31_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram941_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram942_run (by decide +kernel)

private def box12112_31_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram941_right.bind (run row12112Orientation.signs 7 0x72857563b2637263653251322130))).map Grid.toRows)
private def box12112_31_gram943_run0 : Option (Grid 12) := box12112_31_gram943_run0Rows.map Grid.ofRows
private theorem box12112_31_gram943_run0_eq : (box12112_31_gram941_right.bind (run row12112Orientation.signs 7 0x72857563b2637263653251322130)) = box12112_31_gram943_run0 := by decide +kernel

private theorem box12112_31_gram943_run : box12112_31_gram941_right.bind (run row12112Orientation.signs 7 0x72857563b2637263653251322130) = box12112_31_gram943_run0 :=
  box12112_31_gram943_run0_eq

private def box12112_31_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram943_run0 0 0 3 6 (80818572367608) false).map Grid.toRows)
private def box12112_31_gram943_left : Option (Grid 12) := box12112_31_gram943_leftRows.map Grid.ofRows
private theorem box12112_31_gram943_left_eq : splitChild? row12112Orientation.signs box12112_31_gram943_run0 0 0 3 6 (80818572367608) false = box12112_31_gram943_left := by decide +kernel

private def box12112_31_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram943_run0 0 0 3 6 (80818572367608) true).map Grid.toRows)
private def box12112_31_gram943_right : Option (Grid 12) := box12112_31_gram943_rightRows.map Grid.ofRows
private theorem box12112_31_gram943_right_eq : splitChild? row12112Orientation.signs box12112_31_gram943_run0 0 0 3 6 (80818572367608) true = box12112_31_gram943_right := by decide +kernel

private def box12112_31_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram943_left.bind (run row12112Orientation.signs 32 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673b563b263b3729172b362a152b8327632b532b1327132a2b8a8b582b372b3b873b563b263b372b3627283b2637263b372b362728576837563b2637263b3726532))).map Grid.toRows)
private def box12112_31_gram944_run0 : Option (Grid 12) := box12112_31_gram944_run0Rows.map Grid.ofRows
private theorem box12112_31_gram944_run0_eq : (box12112_31_gram943_left.bind (run row12112Orientation.signs 32 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673b563b263b3729172b362a152b8327632b532b1327132a2b8a8b582b372b3b873b563b263b372b3627283b2637263b372b362728576837563b2637263b3726532)) = box12112_31_gram944_run0 := by decide +kernel

private def box12112_31_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram944_run0.bind (run row12112Orientation.signs 27 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673))).map Grid.toRows)
private def box12112_31_gram944_run32 : Option (Grid 12) := box12112_31_gram944_run32Rows.map Grid.ofRows
private theorem box12112_31_gram944_run32_eq : (box12112_31_gram944_run0.bind (run row12112Orientation.signs 27 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673)) = box12112_31_gram944_run32 := by decide +kernel

private theorem box12112_31_gram944_run : box12112_31_gram943_left.bind (run row12112Orientation.signs 59 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673b563b263b3729172b362a152b8327632b532b1327132a2b8a8b582b372b3b873b563b263b372b3627283b2637263b372b362728576837563b2637263b3726532) = box12112_31_gram944_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673b563b263b3729172b362a152b8327632b532b1327132a2b8a8b582b372b3b873b563b263b372b3627283b2637263b372b362728576837563b2637263b3726532 box12112_31_gram944_run0_eq (box12112_31_gram944_run32_eq)

def box12112_31_gram944 : Tree 12 := .close 59 0x5431432154ba51ba42a5a19443b2b3729172a152b532b432b13271324251532151baa2b854969586a8b542a5a19482b372b3b8738673b563b263b3729172b362a152b8327632b532b1327132a2b8a8b582b372b3b873b563b263b372b3627283b2637263b372b362728576837563b2637263b3726532
private theorem box12112_31_gram944_checked : box12112_31_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram943_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram944_run (by decide +kernel)

private def box12112_31_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram943_right.bind (run row12112Orientation.signs 17 0xb873b372b362b83232b782b37283b873b263b372b362728572b37563b263b372b362))).map Grid.toRows)
private def box12112_31_gram945_run0 : Option (Grid 12) := box12112_31_gram945_run0Rows.map Grid.ofRows
private theorem box12112_31_gram945_run0_eq : (box12112_31_gram943_right.bind (run row12112Orientation.signs 17 0xb873b372b362b83232b782b37283b873b263b372b362728572b37563b263b372b362)) = box12112_31_gram945_run0 := by decide +kernel

private theorem box12112_31_gram945_run : box12112_31_gram943_right.bind (run row12112Orientation.signs 17 0xb873b372b362b83232b782b37283b873b263b372b362728572b37563b263b372b362) = box12112_31_gram945_run0 :=
  box12112_31_gram945_run0_eq

def box12112_31_gram945 : Tree 12 := .close 17 0xb873b372b362b83232b782b37283b873b263b372b362728572b37563b263b372b362
private theorem box12112_31_gram945_checked : box12112_31_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram943_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram945_run (by decide +kernel)

def box12112_31_gram943 : Tree 12 := .split 7 0x72857563b2637263653251322130 3 6 (80818572367608) box12112_31_gram944 box12112_31_gram945
private theorem box12112_31_gram943_checked : box12112_31_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram941_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram943_run box12112_31_gram943_left_eq box12112_31_gram943_right_eq box12112_31_gram944_checked box12112_31_gram945_checked

def box12112_31_gram941 : Tree 12 := .split 17 0xb263b372b263516351b2b372b132b563b263b372b362b263b3727285b263b372b362 2 3 (42237112476109) box12112_31_gram942 box12112_31_gram943
private theorem box12112_31_gram941_checked : box12112_31_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram929_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram941_run box12112_31_gram941_left_eq box12112_31_gram941_right_eq box12112_31_gram942_checked box12112_31_gram943_checked

def box12112_31_gram929 : Tree 12 := .split 14 0xb263b372b173b263b372b263b37272857563b2637263768365326132 2 8 (-142471575078896) box12112_31_gram930 box12112_31_gram941
private theorem box12112_31_gram929_checked : box12112_31_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram928_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram929_run box12112_31_gram929_left_eq box12112_31_gram929_right_eq box12112_31_gram930_checked box12112_31_gram941_checked

private def box12112_31_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram928_right.bind (run row12112Orientation.signs 30 0x728576b37563b263b372728576b37563b263b372b36276b3b263b372b362b263b372b263b372b362b263b37272857563b2637263b3627683b2636532))).map Grid.toRows)
private def box12112_31_gram946_run0 : Option (Grid 12) := box12112_31_gram946_run0Rows.map Grid.ofRows
private theorem box12112_31_gram946_run0_eq : (box12112_31_gram928_right.bind (run row12112Orientation.signs 30 0x728576b37563b263b372728576b37563b263b372b36276b3b263b372b362b263b372b263b372b362b263b37272857563b2637263b3627683b2636532)) = box12112_31_gram946_run0 := by decide +kernel

private theorem box12112_31_gram946_run : box12112_31_gram928_right.bind (run row12112Orientation.signs 30 0x728576b37563b263b372728576b37563b263b372b36276b3b263b372b362b263b372b263b372b362b263b37272857563b2637263b3627683b2636532) = box12112_31_gram946_run0 :=
  box12112_31_gram946_run0_eq

private def box12112_31_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram946_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram946_left : Option (Grid 12) := box12112_31_gram946_leftRows.map Grid.ofRows
private theorem box12112_31_gram946_left_eq : splitChild? row12112Orientation.signs box12112_31_gram946_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram946_left := by decide +kernel

private def box12112_31_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram946_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram946_right : Option (Grid 12) := box12112_31_gram946_rightRows.map Grid.ofRows
private theorem box12112_31_gram946_right_eq : splitChild? row12112Orientation.signs box12112_31_gram946_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram946_right := by decide +kernel

private def box12112_31_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram946_left.bind (run row12112Orientation.signs 32 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3b87386737563b2635163b372b36251627632b532653261322130a7b853b832b6728576b3b583b8737563b263b372b362b532a285728576b37563b263b372b362))).map Grid.toRows)
private def box12112_31_gram947_run0 : Option (Grid 12) := box12112_31_gram947_run0Rows.map Grid.ofRows
private theorem box12112_31_gram947_run0_eq : (box12112_31_gram946_left.bind (run row12112Orientation.signs 32 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3b87386737563b2635163b372b36251627632b532653261322130a7b853b832b6728576b3b583b8737563b263b372b362b532a285728576b37563b263b372b362)) = box12112_31_gram947_run0 := by decide +kernel

private def box12112_31_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram947_run0.bind (run row12112Orientation.signs 32 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3))).map Grid.toRows)
private def box12112_31_gram947_run32 : Option (Grid 12) := box12112_31_gram947_run32Rows.map Grid.ofRows
private theorem box12112_31_gram947_run32_eq : (box12112_31_gram947_run0.bind (run row12112Orientation.signs 32 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3)) = box12112_31_gram947_run32 := by decide +kernel

private def box12112_31_gram947_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram947_run32.bind (run row12112Orientation.signs 32 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b57285))).map Grid.toRows)
private def box12112_31_gram947_run64 : Option (Grid 12) := box12112_31_gram947_run64Rows.map Grid.ofRows
private theorem box12112_31_gram947_run64_eq : (box12112_31_gram947_run32.bind (run row12112Orientation.signs 32 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b57285)) = box12112_31_gram947_run64 := by decide +kernel

private def box12112_31_gram947_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram947_run64.bind (run row12112Orientation.signs 30 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b132713261325132425175212130))).map Grid.toRows)
private def box12112_31_gram947_run96 : Option (Grid 12) := box12112_31_gram947_run96Rows.map Grid.ofRows
private theorem box12112_31_gram947_run96_eq : (box12112_31_gram947_run64.bind (run row12112Orientation.signs 30 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b132713261325132425175212130)) = box12112_31_gram947_run96 := by decide +kernel

private theorem box12112_31_gram947_run : box12112_31_gram946_left.bind (run row12112Orientation.signs 126 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3b87386737563b2635163b372b36251627632b532653261322130a7b853b832b6728576b3b583b8737563b263b372b362b532a285728576b37563b263b372b362) = box12112_31_gram947_run96 :=
  run_from_eq row12112Orientation.signs 32 94 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3b87386737563b2635163b372b36251627632b532653261322130a7b853b832b6728576b3b583b8737563b263b372b362b532a285728576b37563b263b372b362 box12112_31_gram947_run0_eq (run_from_eq row12112Orientation.signs 32 62 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3 box12112_31_gram947_run32_eq (run_from_eq row12112Orientation.signs 32 30 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b57285 box12112_31_gram947_run64_eq (box12112_31_gram947_run96_eq)))

def box12112_31_gram947 : Tree 12 := .close 126 0xb243b37242b142a142514321213051baa2b832b6549642a57285a865a165a194b263a253b3729172b362b5326532b13271326132513242517521213051baa6b853b8a2b832b654967285a86572b39583b8738673b263b3729372b3627632b53275326532b132a132713251322130a6b8a3b853b893b632b6a8b5728572b3b583b8738673b263b982b372b362a6327632b532753253b8a2b832b6728572b3b8737563b26376b2b372b362b532653253b8a3b732b69286a8b5728572b3b87386737563b2635163b372b36251627632b532653261322130a7b853b832b6728576b3b583b8737563b263b372b362b532a285728576b37563b263b372b362
private theorem box12112_31_gram947_checked : box12112_31_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram946_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram947_run (by decide +kernel)

private def box12112_31_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram946_right.bind (run row12112Orientation.signs 13 0xb283b873b273b263b372b36232b6728582b3b873b263b3727285))).map Grid.toRows)
private def box12112_31_gram948_run0 : Option (Grid 12) := box12112_31_gram948_run0Rows.map Grid.ofRows
private theorem box12112_31_gram948_run0_eq : (box12112_31_gram946_right.bind (run row12112Orientation.signs 13 0xb283b873b273b263b372b36232b6728582b3b873b263b3727285)) = box12112_31_gram948_run0 := by decide +kernel

private theorem box12112_31_gram948_run : box12112_31_gram946_right.bind (run row12112Orientation.signs 13 0xb283b873b273b263b372b36232b6728582b3b873b263b3727285) = box12112_31_gram948_run0 :=
  box12112_31_gram948_run0_eq

def box12112_31_gram948 : Tree 12 := .close 13 0xb283b873b273b263b372b36232b6728582b3b873b263b3727285
private theorem box12112_31_gram948_checked : box12112_31_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram946_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram948_run (by decide +kernel)

def box12112_31_gram946 : Tree 12 := .split 30 0x728576b37563b263b372728576b37563b263b372b36276b3b263b372b362b263b372b263b372b362b263b37272857563b2637263b3627683b2636532 2 8 (-142471575078896) box12112_31_gram947 box12112_31_gram948
private theorem box12112_31_gram946_checked : box12112_31_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram928_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram946_run box12112_31_gram946_left_eq box12112_31_gram946_right_eq box12112_31_gram947_checked box12112_31_gram948_checked

def box12112_31_gram928 : Tree 12 := .split 1 0x2130 3 6 (92534961938684) box12112_31_gram929 box12112_31_gram946
theorem box12112_31_gram928_checked : box12112_31_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram927_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram928_run box12112_31_gram928_left_eq box12112_31_gram928_right_eq box12112_31_gram929_checked box12112_31_gram946_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
