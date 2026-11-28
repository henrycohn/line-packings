module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_15_gram696_run : box12112_15_gram678_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram678_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram678_right

private def box12112_15_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram678_right 0 0 2 3 (86871256808010) false).map Grid.toRows)
private def box12112_15_gram696_left : Option (Grid 12) := box12112_15_gram696_leftRows.map Grid.ofRows
private theorem box12112_15_gram696_left_eq : splitChild? row12112Orientation.signs box12112_15_gram678_right 0 0 2 3 (86871256808010) false = box12112_15_gram696_left := by decide +kernel

private def box12112_15_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram678_right 0 0 2 3 (86871256808010) true).map Grid.toRows)
private def box12112_15_gram696_right : Option (Grid 12) := box12112_15_gram696_rightRows.map Grid.ofRows
private theorem box12112_15_gram696_right_eq : splitChild? row12112Orientation.signs box12112_15_gram678_right 0 0 2 3 (86871256808010) true = box12112_15_gram696_right := by decide +kernel

private def box12112_15_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram696_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_15_gram697_run0 : Option (Grid 12) := box12112_15_gram697_run0Rows.map Grid.ofRows
private theorem box12112_15_gram697_run0_eq : (box12112_15_gram696_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_15_gram697_run0 := by decide +kernel

private theorem box12112_15_gram697_run : box12112_15_gram696_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_15_gram697_run0 :=
  box12112_15_gram697_run0_eq

private def box12112_15_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram697_run0 0 0 3 6 (158936709298090) false).map Grid.toRows)
private def box12112_15_gram697_left : Option (Grid 12) := box12112_15_gram697_leftRows.map Grid.ofRows
private theorem box12112_15_gram697_left_eq : splitChild? row12112Orientation.signs box12112_15_gram697_run0 0 0 3 6 (158936709298090) false = box12112_15_gram697_left := by decide +kernel

private def box12112_15_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram697_run0 0 0 3 6 (158936709298090) true).map Grid.toRows)
private def box12112_15_gram697_right : Option (Grid 12) := box12112_15_gram697_rightRows.map Grid.ofRows
private theorem box12112_15_gram697_right_eq : splitChild? row12112Orientation.signs box12112_15_gram697_run0 0 0 3 6 (158936709298090) true = box12112_15_gram697_right := by decide +kernel

private def box12112_15_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram697_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b387b873b3628673b2636130))).map Grid.toRows)
private def box12112_15_gram698_run0 : Option (Grid 12) := box12112_15_gram698_run0Rows.map Grid.ofRows
private theorem box12112_15_gram698_run0_eq : (box12112_15_gram697_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b387b873b3628673b2636130)) = box12112_15_gram698_run0 := by decide +kernel

private theorem box12112_15_gram698_run : box12112_15_gram697_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b873b263b387b873b3628673b2636130) = box12112_15_gram698_run0 :=
  box12112_15_gram698_run0_eq

private def box12112_15_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram698_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram698_left : Option (Grid 12) := box12112_15_gram698_leftRows.map Grid.ofRows
private theorem box12112_15_gram698_left_eq : splitChild? row12112Orientation.signs box12112_15_gram698_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram698_left := by decide +kernel

private def box12112_15_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram698_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram698_right : Option (Grid 12) := box12112_15_gram698_rightRows.map Grid.ofRows
private theorem box12112_15_gram698_right_eq : splitChild? row12112Orientation.signs box12112_15_gram698_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram698_right := by decide +kernel

private def box12112_15_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram698_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_15_gram699_run0 : Option (Grid 12) := box12112_15_gram699_run0Rows.map Grid.ofRows
private theorem box12112_15_gram699_run0_eq : (box12112_15_gram698_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_15_gram699_run0 := by decide +kernel

private theorem box12112_15_gram699_run : box12112_15_gram698_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_15_gram699_run0 :=
  box12112_15_gram699_run0_eq

private def box12112_15_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram699_run0 0 0 2 3 (54279916150565) false).map Grid.toRows)
private def box12112_15_gram699_left : Option (Grid 12) := box12112_15_gram699_leftRows.map Grid.ofRows
private theorem box12112_15_gram699_left_eq : splitChild? row12112Orientation.signs box12112_15_gram699_run0 0 0 2 3 (54279916150565) false = box12112_15_gram699_left := by decide +kernel

private def box12112_15_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram699_run0 0 0 2 3 (54279916150565) true).map Grid.toRows)
private def box12112_15_gram699_right : Option (Grid 12) := box12112_15_gram699_rightRows.map Grid.ofRows
private theorem box12112_15_gram699_right_eq : splitChild? row12112Orientation.signs box12112_15_gram699_run0 0 0 2 3 (54279916150565) true = box12112_15_gram699_right := by decide +kernel

private def box12112_15_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram699_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362))).map Grid.toRows)
private def box12112_15_gram700_run0 : Option (Grid 12) := box12112_15_gram700_run0Rows.map Grid.ofRows
private theorem box12112_15_gram700_run0_eq : (box12112_15_gram699_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362)) = box12112_15_gram700_run0 := by decide +kernel

private theorem box12112_15_gram700_run : box12112_15_gram699_left.bind (run row12112Orientation.signs 4 0x32b6b283b873b362) = box12112_15_gram700_run0 :=
  box12112_15_gram700_run0_eq

def box12112_15_gram700 : Tree 12 := .close 4 0x32b6b283b873b362
private theorem box12112_15_gram700_checked : box12112_15_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram699_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram700_run (by decide +kernel)

private def box12112_15_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram699_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8735182b3628130b387b873b263b3628062b387b873b173b2638653b36281626532613260322130))).map Grid.toRows)
private def box12112_15_gram701_run0 : Option (Grid 12) := box12112_15_gram701_run0Rows.map Grid.ofRows
private theorem box12112_15_gram701_run0_eq : (box12112_15_gram699_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8735182b3628130b387b873b263b3628062b387b873b173b2638653b36281626532613260322130)) = box12112_15_gram701_run0 := by decide +kernel

private def box12112_15_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram701_run0.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_15_gram701_run32 : Option (Grid 12) := box12112_15_gram701_run32Rows.map Grid.ofRows
private theorem box12112_15_gram701_run32_eq : (box12112_15_gram701_run0.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362)) = box12112_15_gram701_run32 := by decide +kernel

private theorem box12112_15_gram701_run : box12112_15_gram699_right.bind (run row12112Orientation.signs 52 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8735182b3628130b387b873b263b3628062b387b873b173b2638653b36281626532613260322130) = box12112_15_gram701_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8735182b3628130b387b873b263b3628062b387b873b173b2638653b36281626532613260322130 box12112_15_gram701_run0_eq (box12112_15_gram701_run32_eq)

private def box12112_15_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram701_run32 0 0 3 6 (135033378750147) false).map Grid.toRows)
private def box12112_15_gram701_left : Option (Grid 12) := box12112_15_gram701_leftRows.map Grid.ofRows
private theorem box12112_15_gram701_left_eq : splitChild? row12112Orientation.signs box12112_15_gram701_run32 0 0 3 6 (135033378750147) false = box12112_15_gram701_left := by decide +kernel

private def box12112_15_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram701_run32 0 0 3 6 (135033378750147) true).map Grid.toRows)
private def box12112_15_gram701_right : Option (Grid 12) := box12112_15_gram701_rightRows.map Grid.ofRows
private theorem box12112_15_gram701_right_eq : splitChild? row12112Orientation.signs box12112_15_gram701_run32 0 0 3 6 (135033378750147) true = box12112_15_gram701_right := by decide +kernel

private def box12112_15_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram701_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b387728572b3b873b263b3627521b3877285b873b263b362b387b8737563b2637263b36290625132927151207285768370837563b2637263706350636082865265326032))).map Grid.toRows)
private def box12112_15_gram702_run0 : Option (Grid 12) := box12112_15_gram702_run0Rows.map Grid.ofRows
private theorem box12112_15_gram702_run0_eq : (box12112_15_gram701_left.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b387728572b3b873b263b3627521b3877285b873b263b362b387b8737563b2637263b36290625132927151207285768370837563b2637263706350636082865265326032)) = box12112_15_gram702_run0 := by decide +kernel

private def box12112_15_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram702_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b3877285))).map Grid.toRows)
private def box12112_15_gram702_run32 : Option (Grid 12) := box12112_15_gram702_run32Rows.map Grid.ofRows
private theorem box12112_15_gram702_run32_eq : (box12112_15_gram702_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b3877285)) = box12112_15_gram702_run32 := by decide +kernel

private def box12112_15_gram702_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram702_run32.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b3))).map Grid.toRows)
private def box12112_15_gram702_run64 : Option (Grid 12) := box12112_15_gram702_run64Rows.map Grid.ofRows
private theorem box12112_15_gram702_run64_eq : (box12112_15_gram702_run32.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b3)) = box12112_15_gram702_run64 := by decide +kernel

private def box12112_15_gram702_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram702_run64.bind (run row12112Orientation.signs 30 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132))).map Grid.toRows)
private def box12112_15_gram702_run96 : Option (Grid 12) := box12112_15_gram702_run96Rows.map Grid.ofRows
private theorem box12112_15_gram702_run96_eq : (box12112_15_gram702_run64.bind (run row12112Orientation.signs 30 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132)) = box12112_15_gram702_run96 := by decide +kernel

private theorem box12112_15_gram702_run : box12112_15_gram701_left.bind (run row12112Orientation.signs 126 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b387728572b3b873b263b3627521b3877285b873b263b362b387b8737563b2637263b36290625132927151207285768370837563b2637263706350636082865265326032) = box12112_15_gram702_run96 :=
  run_from_eq row12112Orientation.signs 32 94 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b387728572b3b873b263b3627521b3877285b873b263b362b387b8737563b2637263b36290625132927151207285768370837563b2637263706350636082865265326032 box12112_15_gram702_run0_eq (run_from_eq row12112Orientation.signs 32 62 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b3877285 box12112_15_gram702_run32_eq (run_from_eq row12112Orientation.signs 32 30 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b3 box12112_15_gram702_run64_eq (box12112_15_gram702_run96_eq)))

def box12112_15_gram702 : Tree 12 := .close 126 0xb1a4a194b1729172a152b43271325132a941432121304210a2b832b6a8b542a57285a19482b372b3b873b563b2635182b3729172b362a15265325132439140312130a2b893b632b6a8b5728582b372b3b583b873b563b2635182b372b3626532213032b6728582b372b3b873b263b372b3624391917093b6728582b372b3b873b263b372b36290717521b980728582b372b3b873b263b063b372728582b372b3b873b263b372b3627521728582b372b3b873b263b3627521b387728572b3b873b263b3627521b3877285b873b263b362b387b8737563b2637263b36290625132927151207285768370837563b2637263706350636082865265326032
private theorem box12112_15_gram702_checked : box12112_15_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram701_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram702_run (by decide +kernel)

private def box12112_15_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram701_right.bind (run row12112Orientation.signs 17 0x32b6b273b3627280b38732b6b28672857083b873756370638653b362806265326032))).map Grid.toRows)
private def box12112_15_gram703_run0 : Option (Grid 12) := box12112_15_gram703_run0Rows.map Grid.ofRows
private theorem box12112_15_gram703_run0_eq : (box12112_15_gram701_right.bind (run row12112Orientation.signs 17 0x32b6b273b3627280b38732b6b28672857083b873756370638653b362806265326032)) = box12112_15_gram703_run0 := by decide +kernel

private theorem box12112_15_gram703_run : box12112_15_gram701_right.bind (run row12112Orientation.signs 17 0x32b6b273b3627280b38732b6b28672857083b873756370638653b362806265326032) = box12112_15_gram703_run0 :=
  box12112_15_gram703_run0_eq

def box12112_15_gram703 : Tree 12 := .close 17 0x32b6b273b3627280b38732b6b28672857083b873756370638653b362806265326032
private theorem box12112_15_gram703_checked : box12112_15_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram701_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram703_run (by decide +kernel)

def box12112_15_gram701 : Tree 12 := .split 52 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b8735182b3628130b387b873b263b3628062b387b873b173b2638653b36281626532613260322130 3 6 (135033378750147) box12112_15_gram702 box12112_15_gram703
private theorem box12112_15_gram701_checked : box12112_15_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram699_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram701_run box12112_15_gram701_left_eq box12112_15_gram701_right_eq box12112_15_gram702_checked box12112_15_gram703_checked

def box12112_15_gram699 : Tree 12 := .split 1 0x6582 2 3 (54279916150565) box12112_15_gram700 box12112_15_gram701
private theorem box12112_15_gram699_checked : box12112_15_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram698_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram699_run box12112_15_gram699_left_eq box12112_15_gram699_right_eq box12112_15_gram700_checked box12112_15_gram701_checked

private def box12112_15_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram698_right.bind (run row12112Orientation.signs 9 0x20b6b086b283b863b0636082b36280628620))).map Grid.toRows)
private def box12112_15_gram704_run0 : Option (Grid 12) := box12112_15_gram704_run0Rows.map Grid.ofRows
private theorem box12112_15_gram704_run0_eq : (box12112_15_gram698_right.bind (run row12112Orientation.signs 9 0x20b6b086b283b863b0636082b36280628620)) = box12112_15_gram704_run0 := by decide +kernel

private theorem box12112_15_gram704_run : box12112_15_gram698_right.bind (run row12112Orientation.signs 9 0x20b6b086b283b863b0636082b36280628620) = box12112_15_gram704_run0 :=
  box12112_15_gram704_run0_eq

def box12112_15_gram704 : Tree 12 := .close 9 0x20b6b086b283b863b0636082b36280628620
private theorem box12112_15_gram704_checked : box12112_15_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram704_run (by decide +kernel)

def box12112_15_gram698 : Tree 12 := .split 13 0xb387b873b263b362b387b873b263b387b873b3628673b2636130 2 8 (-67952274218334) box12112_15_gram699 box12112_15_gram704
private theorem box12112_15_gram698_checked : box12112_15_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram697_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram698_run box12112_15_gram698_left_eq box12112_15_gram698_right_eq box12112_15_gram699_checked box12112_15_gram704_checked

private def box12112_15_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram697_right.bind (run row12112Orientation.signs 5 0x32b6b387b3868673b863))).map Grid.toRows)
private def box12112_15_gram705_run0 : Option (Grid 12) := box12112_15_gram705_run0Rows.map Grid.ofRows
private theorem box12112_15_gram705_run0_eq : (box12112_15_gram697_right.bind (run row12112Orientation.signs 5 0x32b6b387b3868673b863)) = box12112_15_gram705_run0 := by decide +kernel

private theorem box12112_15_gram705_run : box12112_15_gram697_right.bind (run row12112Orientation.signs 5 0x32b6b387b3868673b863) = box12112_15_gram705_run0 :=
  box12112_15_gram705_run0_eq

def box12112_15_gram705 : Tree 12 := .close 5 0x32b6b387b3868673b863
private theorem box12112_15_gram705_checked : box12112_15_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram697_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram705_run (by decide +kernel)

def box12112_15_gram697 : Tree 12 := .split 1 0x6032 3 6 (158936709298090) box12112_15_gram698 box12112_15_gram705
private theorem box12112_15_gram697_checked : box12112_15_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram697_run box12112_15_gram697_left_eq box12112_15_gram697_right_eq box12112_15_gram698_checked box12112_15_gram705_checked

private def box12112_15_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram696_right.bind (run row12112Orientation.signs 32 0x7283718382319162816261329271823121303210867391628162613292718231762121303210728382312130321081626132867321306120321021303210425372302130))).map Grid.toRows)
private def box12112_15_gram706_run0 : Option (Grid 12) := box12112_15_gram706_run0Rows.map Grid.ofRows
private theorem box12112_15_gram706_run0_eq : (box12112_15_gram696_right.bind (run row12112Orientation.signs 32 0x7283718382319162816261329271823121303210867391628162613292718231762121303210728382312130321081626132867321306120321021303210425372302130)) = box12112_15_gram706_run0 := by decide +kernel

private def box12112_15_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram706_run0.bind (run row12112Orientation.signs 2 0x72837183))).map Grid.toRows)
private def box12112_15_gram706_run32 : Option (Grid 12) := box12112_15_gram706_run32Rows.map Grid.ofRows
private theorem box12112_15_gram706_run32_eq : (box12112_15_gram706_run0.bind (run row12112Orientation.signs 2 0x72837183)) = box12112_15_gram706_run32 := by decide +kernel

private theorem box12112_15_gram706_run : box12112_15_gram696_right.bind (run row12112Orientation.signs 34 0x7283718382319162816261329271823121303210867391628162613292718231762121303210728382312130321081626132867321306120321021303210425372302130) = box12112_15_gram706_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x7283718382319162816261329271823121303210867391628162613292718231762121303210728382312130321081626132867321306120321021303210425372302130 box12112_15_gram706_run0_eq (box12112_15_gram706_run32_eq)

private def box12112_15_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram706_run32 0 0 3 6 (158936709298090) false).map Grid.toRows)
private def box12112_15_gram706_left : Option (Grid 12) := box12112_15_gram706_leftRows.map Grid.ofRows
private theorem box12112_15_gram706_left_eq : splitChild? row12112Orientation.signs box12112_15_gram706_run32 0 0 3 6 (158936709298090) false = box12112_15_gram706_left := by decide +kernel

private def box12112_15_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram706_run32 0 0 3 6 (158936709298090) true).map Grid.toRows)
private def box12112_15_gram706_right : Option (Grid 12) := box12112_15_gram706_rightRows.map Grid.ofRows
private theorem box12112_15_gram706_right_eq : splitChild? row12112Orientation.signs box12112_15_gram706_run32 0 0 3 6 (158936709298090) true = box12112_15_gram706_right := by decide +kernel

private def box12112_15_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram706_left.bind (run row12112Orientation.signs 32 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b36243918231723170314031b120b3877183b873b263b0637063b3629362916281624391927172318621a19476837183b26372636082936291628162613260329271))).map Grid.toRows)
private def box12112_15_gram707_run0 : Option (Grid 12) := box12112_15_gram707_run0Rows.map Grid.ofRows
private theorem box12112_15_gram707_run0_eq : (box12112_15_gram706_left.bind (run row12112Orientation.signs 32 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b36243918231723170314031b120b3877183b873b263b0637063b3629362916281624391927172318621a19476837183b26372636082936291628162613260329271)) = box12112_15_gram707_run0 := by decide +kernel

private def box12112_15_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram707_run0.bind (run row12112Orientation.signs 32 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b362))).map Grid.toRows)
private def box12112_15_gram707_run32 : Option (Grid 12) := box12112_15_gram707_run32Rows.map Grid.ofRows
private theorem box12112_15_gram707_run32_eq : (box12112_15_gram707_run0.bind (run row12112Orientation.signs 32 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b362)) = box12112_15_gram707_run32 := by decide +kernel

private def box12112_15_gram707_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram707_run32.bind (run row12112Orientation.signs 29 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296))).map Grid.toRows)
private def box12112_15_gram707_run64 : Option (Grid 12) := box12112_15_gram707_run64Rows.map Grid.ofRows
private theorem box12112_15_gram707_run64_eq : (box12112_15_gram707_run32.bind (run row12112Orientation.signs 29 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296)) = box12112_15_gram707_run64 := by decide +kernel

private theorem box12112_15_gram707_run : box12112_15_gram706_left.bind (run row12112Orientation.signs 93 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b36243918231723170314031b120b3877183b873b263b0637063b3629362916281624391927172318621a19476837183b26372636082936291628162613260329271) = box12112_15_gram707_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b36243918231723170314031b120b3877183b873b263b0637063b3629362916281624391927172318621a19476837183b26372636082936291628162613260329271 box12112_15_gram707_run0_eq (run_from_eq row12112Orientation.signs 32 29 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b362 box12112_15_gram707_run32_eq (box12112_15_gram707_run64_eq))

def box12112_15_gram707 : Tree 12 := .close 93 0xb162b271b172b142b261b42142304296b1a4b172a1426432b2614031b421432142304296b1a4b263b172a142b4324031432164804230b3874296b873b263b36240314321849064804230b387b873b2638453b3629071403143214230b387b873b263b36291629062403143214210b387b873b26361826082b36243918231723170314031b120b3877183b873b263b0637063b3629362916281624391927172318621a19476837183b26372636082936291628162613260329271
private theorem box12112_15_gram707_checked : box12112_15_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram706_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram707_run (by decide +kernel)

private def box12112_15_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram706_right.bind (run row12112Orientation.signs 5 0x86206083867380626032))).map Grid.toRows)
private def box12112_15_gram708_run0 : Option (Grid 12) := box12112_15_gram708_run0Rows.map Grid.ofRows
private theorem box12112_15_gram708_run0_eq : (box12112_15_gram706_right.bind (run row12112Orientation.signs 5 0x86206083867380626032)) = box12112_15_gram708_run0 := by decide +kernel

private theorem box12112_15_gram708_run : box12112_15_gram706_right.bind (run row12112Orientation.signs 5 0x86206083867380626032) = box12112_15_gram708_run0 :=
  box12112_15_gram708_run0_eq

def box12112_15_gram708 : Tree 12 := .close 5 0x86206083867380626032
private theorem box12112_15_gram708_checked : box12112_15_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram706_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram708_run (by decide +kernel)

def box12112_15_gram706 : Tree 12 := .split 34 0x7283718382319162816261329271823121303210867391628162613292718231762121303210728382312130321081626132867321306120321021303210425372302130 3 6 (158936709298090) box12112_15_gram707 box12112_15_gram708
private theorem box12112_15_gram706_checked : box12112_15_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram696_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram706_run box12112_15_gram706_left_eq box12112_15_gram706_right_eq box12112_15_gram707_checked box12112_15_gram708_checked

def box12112_15_gram696 : Tree 12 := .split 0 0x0 2 3 (86871256808010) box12112_15_gram697 box12112_15_gram706
theorem box12112_15_gram696_checked : box12112_15_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram678_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram696_run box12112_15_gram696_left_eq box12112_15_gram696_right_eq box12112_15_gram697_checked box12112_15_gram706_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
