module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram825_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032))).map Grid.toRows)
private def box12112_25_gram859_run0 : Option (Grid 12) := box12112_25_gram859_run0Rows.map Grid.ofRows
private theorem box12112_25_gram859_run0_eq : (box12112_25_gram825_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032)) = box12112_25_gram859_run0 := by decide +kernel

private theorem box12112_25_gram859_run : box12112_25_gram825_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032) = box12112_25_gram859_run0 :=
  box12112_25_gram859_run0_eq

private def box12112_25_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram859_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram859_left : Option (Grid 12) := box12112_25_gram859_leftRows.map Grid.ofRows
private theorem box12112_25_gram859_left_eq : splitChild? row12112Orientation.signs box12112_25_gram859_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram859_left := by decide +kernel

private def box12112_25_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram859_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram859_right : Option (Grid 12) := box12112_25_gram859_rightRows.map Grid.ofRows
private theorem box12112_25_gram859_right_eq : splitChild? row12112Orientation.signs box12112_25_gram859_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram859_right := by decide +kernel

private def box12112_25_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram859_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372728575217285b263b372b3627521728572837183b26381528132))).map Grid.toRows)
private def box12112_25_gram860_run0 : Option (Grid 12) := box12112_25_gram860_run0Rows.map Grid.ofRows
private theorem box12112_25_gram860_run0_eq : (box12112_25_gram859_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372728575217285b263b372b3627521728572837183b26381528132)) = box12112_25_gram860_run0 := by decide +kernel

private def box12112_25_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram860_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_25_gram860_run32 : Option (Grid 12) := box12112_25_gram860_run32Rows.map Grid.ofRows
private theorem box12112_25_gram860_run32_eq : (box12112_25_gram860_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_25_gram860_run32 := by decide +kernel

private theorem box12112_25_gram860_run : box12112_25_gram859_left.bind (run row12112Orientation.signs 33 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372728575217285b263b372b3627521728572837183b26381528132) = box12112_25_gram860_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372728575217285b263b372b3627521728572837183b26381528132 box12112_25_gram860_run0_eq (box12112_25_gram860_run32_eq)

private def box12112_25_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram860_run32 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram860_left : Option (Grid 12) := box12112_25_gram860_leftRows.map Grid.ofRows
private theorem box12112_25_gram860_left_eq : splitChild? row12112Orientation.signs box12112_25_gram860_run32 0 0 2 3 (65117759929233) false = box12112_25_gram860_left := by decide +kernel

private def box12112_25_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram860_run32 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram860_right : Option (Grid 12) := box12112_25_gram860_rightRows.map Grid.ofRows
private theorem box12112_25_gram860_right_eq : splitChild? row12112Orientation.signs box12112_25_gram860_run32 0 0 2 3 (65117759929233) true = box12112_25_gram860_right := by decide +kernel

private def box12112_25_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram860_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372b3629062b532b03292717521728572b3b263b063b372b362805250327521728572837183b2635063b372b3629162b06281527532813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram861_run0 : Option (Grid 12) := box12112_25_gram861_run0Rows.map Grid.ofRows
private theorem box12112_25_gram861_run0_eq : (box12112_25_gram860_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372b3629062b532b03292717521728572b3b263b063b372b362805250327521728572837183b2635063b372b3629162b06281527532813261325132603292712130)) = box12112_25_gram861_run0 := by decide +kernel

private def box12112_25_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram861_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372))).map Grid.toRows)
private def box12112_25_gram861_run32 : Option (Grid 12) := box12112_25_gram861_run32Rows.map Grid.ofRows
private theorem box12112_25_gram861_run32_eq : (box12112_25_gram861_run0.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372)) = box12112_25_gram861_run32 := by decide +kernel

private def box12112_25_gram861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram861_run32.bind (run row12112Orientation.signs 17 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b583))).map Grid.toRows)
private def box12112_25_gram861_run64 : Option (Grid 12) := box12112_25_gram861_run64Rows.map Grid.ofRows
private theorem box12112_25_gram861_run64_eq : (box12112_25_gram861_run32.bind (run row12112Orientation.signs 17 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b583)) = box12112_25_gram861_run64 := by decide +kernel

private theorem box12112_25_gram861_run : box12112_25_gram860_left.bind (run row12112Orientation.signs 81 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372b3629062b532b03292717521728572b3b263b063b372b362805250327521728572837183b2635063b372b3629162b06281527532813261325132603292712130) = box12112_25_gram861_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372b3629062b532b03292717521728572b3b263b063b372b362805250327521728572837183b2635063b372b3629162b06281527532813261325132603292712130 box12112_25_gram861_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372 box12112_25_gram861_run32_eq (box12112_25_gram861_run64_eq))

def box12112_25_gram861 : Tree 12 := .close 81 0xb1a4a1949172a152b432b13242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b3729172b362a152b5326532b1325132439153b8a2b893b6a8b57285b583b873b263b3729172b362b5327521b98053b8728572b3b873b263b372b3629062b532b03292717521728572b3b263b063b372b362805250327521728572837183b2635063b372b3629162b06281527532813261325132603292712130
private theorem box12112_25_gram861_checked : box12112_25_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram860_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram861_run (by decide +kernel)

private def box12112_25_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram860_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram862_run0 : Option (Grid 12) := box12112_25_gram862_run0Rows.map Grid.ofRows
private theorem box12112_25_gram862_run0_eq : (box12112_25_gram860_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram862_run0 := by decide +kernel

private theorem box12112_25_gram862_run : box12112_25_gram860_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram862_run0 :=
  box12112_25_gram862_run0_eq

def box12112_25_gram862 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram862_checked : box12112_25_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram860_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram862_run (by decide +kernel)

def box12112_25_gram860 : Tree 12 := .split 33 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372728575217285b263b372b3627521728572837183b26381528132 2 3 (65117759929233) box12112_25_gram861 box12112_25_gram862
private theorem box12112_25_gram860_checked : box12112_25_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram859_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram860_run box12112_25_gram860_left_eq box12112_25_gram860_right_eq box12112_25_gram861_checked box12112_25_gram862_checked

private def box12112_25_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram859_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_25_gram863_run0 : Option (Grid 12) := box12112_25_gram863_run0Rows.map Grid.ofRows
private theorem box12112_25_gram863_run0_eq : (box12112_25_gram859_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263)) = box12112_25_gram863_run0 := by decide +kernel

private theorem box12112_25_gram863_run : box12112_25_gram859_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263) = box12112_25_gram863_run0 :=
  box12112_25_gram863_run0_eq

private def box12112_25_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram863_run0 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram863_left : Option (Grid 12) := box12112_25_gram863_leftRows.map Grid.ofRows
private theorem box12112_25_gram863_left_eq : splitChild? row12112Orientation.signs box12112_25_gram863_run0 0 0 2 3 (65117759929233) false = box12112_25_gram863_left := by decide +kernel

private def box12112_25_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram863_run0 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram863_right : Option (Grid 12) := box12112_25_gram863_rightRows.map Grid.ofRows
private theorem box12112_25_gram863_right_eq : splitChild? row12112Orientation.signs box12112_25_gram863_run0 0 0 2 3 (65117759929233) true = box12112_25_gram863_right := by decide +kernel

private def box12112_25_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram863_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5a194b583b183b8738173b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572b37563b263b372b362653271322130))).map Grid.toRows)
private def box12112_25_gram864_run0 : Option (Grid 12) := box12112_25_gram864_run0Rows.map Grid.ofRows
private theorem box12112_25_gram864_run0_eq : (box12112_25_gram863_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5a194b583b183b8738173b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572b37563b263b372b362653271322130)) = box12112_25_gram864_run0 := by decide +kernel

private def box12112_25_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram864_run0.bind (run row12112Orientation.signs 10 0xb1a2a152b132a25151baa2b8a8b5a194b583b183))).map Grid.toRows)
private def box12112_25_gram864_run32 : Option (Grid 12) := box12112_25_gram864_run32Rows.map Grid.ofRows
private theorem box12112_25_gram864_run32_eq : (box12112_25_gram864_run0.bind (run row12112Orientation.signs 10 0xb1a2a152b132a25151baa2b8a8b5a194b583b183)) = box12112_25_gram864_run32 := by decide +kernel

private theorem box12112_25_gram864_run : box12112_25_gram863_left.bind (run row12112Orientation.signs 42 0xb1a2a152b132a25151baa2b8a8b5a194b583b183b8738173b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572b37563b263b372b362653271322130) = box12112_25_gram864_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a2a152b132a25151baa2b8a8b5a194b583b183b8738173b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572b37563b263b372b362653271322130 box12112_25_gram864_run0_eq (box12112_25_gram864_run32_eq)

def box12112_25_gram864 : Tree 12 := .close 42 0xb1a2a152b132a25151baa2b8a8b5a194b583b183b8738173b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b583b873b563b263b372b3627521728572b37563b263b372b362653271322130
private theorem box12112_25_gram864_checked : box12112_25_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram863_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram864_run (by decide +kernel)

private def box12112_25_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram863_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b362752172b3b263b372b362b263b063b372b3627285b263b372b3627521728571837563b26372634253b372b3629162b062906281526532813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram865_run0 : Option (Grid 12) := box12112_25_gram865_run0Rows.map Grid.ofRows
private theorem box12112_25_gram865_run0_eq : (box12112_25_gram863_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b362752172b3b263b372b362b263b063b372b3627285b263b372b3627521728571837563b26372634253b372b3629162b062906281526532813261325132603292712130)) = box12112_25_gram865_run0 := by decide +kernel

private def box12112_25_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram865_run0.bind (run row12112Orientation.signs 27 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b3627521))).map Grid.toRows)
private def box12112_25_gram865_run32 : Option (Grid 12) := box12112_25_gram865_run32Rows.map Grid.ofRows
private theorem box12112_25_gram865_run32_eq : (box12112_25_gram865_run0.bind (run row12112Orientation.signs 27 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b3627521)) = box12112_25_gram865_run32 := by decide +kernel

private theorem box12112_25_gram865_run : box12112_25_gram863_right.bind (run row12112Orientation.signs 59 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b362752172b3b263b372b362b263b063b372b3627285b263b372b3627521728571837563b26372634253b372b3629162b062906281526532813261325132603292712130) = box12112_25_gram865_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b362752172b3b263b372b362b263b063b372b3627285b263b372b3627521728571837563b26372634253b372b3629162b062906281526532813261325132603292712130 box12112_25_gram865_run0_eq (box12112_25_gram865_run32_eq)

private def box12112_25_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram865_run32 0 0 3 6 (102330846047587) false).map Grid.toRows)
private def box12112_25_gram865_left : Option (Grid 12) := box12112_25_gram865_leftRows.map Grid.ofRows
private theorem box12112_25_gram865_left_eq : splitChild? row12112Orientation.signs box12112_25_gram865_run32 0 0 3 6 (102330846047587) false = box12112_25_gram865_left := by decide +kernel

private def box12112_25_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram865_run32 0 0 3 6 (102330846047587) true).map Grid.toRows)
private def box12112_25_gram865_right : Option (Grid 12) := box12112_25_gram865_rightRows.map Grid.ofRows
private theorem box12112_25_gram865_right_eq : splitChild? row12112Orientation.signs box12112_25_gram865_run32 0 0 3 6 (102330846047587) true = box12112_25_gram865_right := by decide +kernel

private def box12112_25_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram865_left.bind (run row12112Orientation.signs 27 0x54b1b451b52154ba51bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b36243914031a19472b3b2639362916265326132))).map Grid.toRows)
private def box12112_25_gram866_run0 : Option (Grid 12) := box12112_25_gram866_run0Rows.map Grid.ofRows
private theorem box12112_25_gram866_run0_eq : (box12112_25_gram865_left.bind (run row12112Orientation.signs 27 0x54b1b451b52154ba51bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b36243914031a19472b3b2639362916265326132)) = box12112_25_gram866_run0 := by decide +kernel

private theorem box12112_25_gram866_run : box12112_25_gram865_left.bind (run row12112Orientation.signs 27 0x54b1b451b52154ba51bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b36243914031a19472b3b2639362916265326132) = box12112_25_gram866_run0 :=
  box12112_25_gram866_run0_eq

def box12112_25_gram866 : Tree 12 := .close 27 0x54b1b451b52154ba51bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b36243914031a19472b3b2639362916265326132
private theorem box12112_25_gram866_checked : box12112_25_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram865_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram866_run (by decide +kernel)

private def box12112_25_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram865_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873b563b263b372b172b362a1526532b432b132713251324391421053b8a2b893b6a8b5a19472b3b583b873b563b263b372b362936291626532613292714031b980))).map Grid.toRows)
private def box12112_25_gram867_run0 : Option (Grid 12) := box12112_25_gram867_run0Rows.map Grid.ofRows
private theorem box12112_25_gram867_run0_eq : (box12112_25_gram865_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873b563b263b372b172b362a1526532b432b132713251324391421053b8a2b893b6a8b5a19472b3b583b873b563b263b372b362936291626532613292714031b980)) = box12112_25_gram867_run0 := by decide +kernel

private def box12112_25_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram867_run0.bind (run row12112Orientation.signs 13 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873))).map Grid.toRows)
private def box12112_25_gram867_run32 : Option (Grid 12) := box12112_25_gram867_run32Rows.map Grid.ofRows
private theorem box12112_25_gram867_run32_eq : (box12112_25_gram867_run0.bind (run row12112Orientation.signs 13 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873)) = box12112_25_gram867_run32 := by decide +kernel

private theorem box12112_25_gram867_run : box12112_25_gram865_right.bind (run row12112Orientation.signs 45 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873b563b263b372b172b362a1526532b432b132713251324391421053b8a2b893b6a8b5a19472b3b583b873b563b263b372b362936291626532613292714031b980) = box12112_25_gram867_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873b563b263b372b172b362a1526532b432b132713251324391421053b8a2b893b6a8b5a19472b3b583b873b563b263b372b362936291626532613292714031b980 box12112_25_gram867_run0_eq (box12112_25_gram867_run32_eq)

def box12112_25_gram867 : Tree 12 := .close 45 0xb142b432b13242b142a1a251425154ba51baa2b8a8b5b583b873b563b263b372b172b362a1526532b432b132713251324391421053b8a2b893b6a8b5a19472b3b583b873b563b263b372b362936291626532613292714031b980
private theorem box12112_25_gram867_checked : box12112_25_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram865_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram867_run (by decide +kernel)

def box12112_25_gram865 : Tree 12 := .split 59 0x72b3b873b263b372b362439172b3b263b372b3629362927172b3b263b37272b3b263b372b362b263b372728572b3b263b372b362752172b3b263b372b362b263b063b372b3627285b263b372b3627521728571837563b26372634253b372b3629162b062906281526532813261325132603292712130 3 6 (102330846047587) box12112_25_gram866 box12112_25_gram867
private theorem box12112_25_gram865_checked : box12112_25_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram863_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram865_run box12112_25_gram865_left_eq box12112_25_gram865_right_eq box12112_25_gram866_checked box12112_25_gram867_checked

def box12112_25_gram863 : Tree 12 := .split 14 0xb263b372b362b263b372b263b372b362b263b372b263b3727285b263 2 3 (65117759929233) box12112_25_gram864 box12112_25_gram865
private theorem box12112_25_gram863_checked : box12112_25_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram859_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram863_run box12112_25_gram863_left_eq box12112_25_gram863_right_eq box12112_25_gram864_checked box12112_25_gram865_checked

def box12112_25_gram859 : Tree 12 := .split 16 0x5132518686737632b120728575637263b0635120768381635063653261326032 2 8 (-140544712837055) box12112_25_gram860 box12112_25_gram863
theorem box12112_25_gram859_checked : box12112_25_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram825_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram859_run box12112_25_gram859_left_eq box12112_25_gram859_right_eq box12112_25_gram860_checked box12112_25_gram863_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
