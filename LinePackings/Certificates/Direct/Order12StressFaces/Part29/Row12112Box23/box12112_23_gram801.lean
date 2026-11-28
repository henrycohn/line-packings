module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram773_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032))).map Grid.toRows)
private def box12112_23_gram801_run0 : Option (Grid 12) := box12112_23_gram801_run0Rows.map Grid.ofRows
private theorem box12112_23_gram801_run0_eq : (box12112_23_gram773_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032)) = box12112_23_gram801_run0 := by decide +kernel

private theorem box12112_23_gram801_run : box12112_23_gram773_right.bind (run row12112Orientation.signs 16 0x5132518686737632b120728575637263b0635120768381635063653261326032) = box12112_23_gram801_run0 :=
  box12112_23_gram801_run0_eq

private def box12112_23_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram801_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram801_left : Option (Grid 12) := box12112_23_gram801_leftRows.map Grid.ofRows
private theorem box12112_23_gram801_left_eq : splitChild? row12112Orientation.signs box12112_23_gram801_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram801_left := by decide +kernel

private def box12112_23_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram801_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram801_right : Option (Grid 12) := box12112_23_gram801_rightRows.map Grid.ofRows
private theorem box12112_23_gram801_right_eq : splitChild? row12112Orientation.signs box12112_23_gram801_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram801_right := by decide +kernel

private def box12112_23_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram801_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b263b372b3627285b263b3727521a28572857283b263))).map Grid.toRows)
private def box12112_23_gram802_run0 : Option (Grid 12) := box12112_23_gram802_run0Rows.map Grid.ofRows
private theorem box12112_23_gram802_run0_eq : (box12112_23_gram801_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b263b372b3627285b263b3727521a28572857283b263)) = box12112_23_gram802_run0 := by decide +kernel

private theorem box12112_23_gram802_run : box12112_23_gram801_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b362b263b372b263b372b3627285b263b3727521a28572857283b263) = box12112_23_gram802_run0 :=
  box12112_23_gram802_run0_eq

private def box12112_23_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram802_run0 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram802_left : Option (Grid 12) := box12112_23_gram802_leftRows.map Grid.ofRows
private theorem box12112_23_gram802_left_eq : splitChild? row12112Orientation.signs box12112_23_gram802_run0 0 0 2 3 (64852635595347) false = box12112_23_gram802_left := by decide +kernel

private def box12112_23_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram802_run0 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram802_right : Option (Grid 12) := box12112_23_gram802_rightRows.map Grid.ofRows
private theorem box12112_23_gram802_right_eq : splitChild? row12112Orientation.signs box12112_23_gram802_run0 0 0 2 3 (64852635595347) true = box12112_23_gram802_right := by decide +kernel

private def box12112_23_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram802_left.bind (run row12112Orientation.signs 32 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8a8b5728572b3b873b563b263b063b372b362936290628052503292717521728572837183b2635063b372b3629162b06281527532813261325132603292712130))).map Grid.toRows)
private def box12112_23_gram803_run0 : Option (Grid 12) := box12112_23_gram803_run0Rows.map Grid.ofRows
private theorem box12112_23_gram803_run0_eq : (box12112_23_gram802_left.bind (run row12112Orientation.signs 32 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8a8b5728572b3b873b563b263b063b372b362936290628052503292717521728572837183b2635063b372b3629162b06281527532813261325132603292712130)) = box12112_23_gram803_run0 := by decide +kernel

private def box12112_23_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram803_run0.bind (run row12112Orientation.signs 32 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8))).map Grid.toRows)
private def box12112_23_gram803_run32 : Option (Grid 12) := box12112_23_gram803_run32Rows.map Grid.ofRows
private theorem box12112_23_gram803_run32_eq : (box12112_23_gram803_run0.bind (run row12112Orientation.signs 32 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8)) = box12112_23_gram803_run32 := by decide +kernel

private def box12112_23_gram803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram803_run32.bind (run row12112Orientation.signs 27 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362))).map Grid.toRows)
private def box12112_23_gram803_run64 : Option (Grid 12) := box12112_23_gram803_run64Rows.map Grid.ofRows
private theorem box12112_23_gram803_run64_eq : (box12112_23_gram803_run32.bind (run row12112Orientation.signs 27 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362)) = box12112_23_gram803_run64 := by decide +kernel

private theorem box12112_23_gram803_run : box12112_23_gram802_left.bind (run row12112Orientation.signs 91 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8a8b5728572b3b873b563b263b063b372b362936290628052503292717521728572837183b2635063b372b3629162b06281527532813261325132603292712130) = box12112_23_gram803_run64 :=
  run_from_eq row12112Orientation.signs 32 59 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8a8b5728572b3b873b563b263b063b372b362936290628052503292717521728572837183b2635063b372b3629162b06281527532813261325132603292712130 box12112_23_gram803_run0_eq (run_from_eq row12112Orientation.signs 32 27 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8 box12112_23_gram803_run32_eq (box12112_23_gram803_run64_eq))

def box12112_23_gram803 : Tree 12 := .close 91 0xb154b5a3b4a354a3a3b2b372b432a251a32153214321421051baa2b85496a8b542a57285a194b5839583b873b263a253b3729172b362a152b53275326532b1327132513243914031a321a3b853b8a2b8a3b793b6a8b57285a19472b3b583b873b263b3729172b362a152b5324391a7217521b980a2b8a8b5728572b3b873b563b263b063b372b362936290628052503292717521728572837183b2635063b372b3629162b06281527532813261325132603292712130
private theorem box12112_23_gram803_checked : box12112_23_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram802_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram803_run (by decide +kernel)

private def box12112_23_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram802_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram804_run0 : Option (Grid 12) := box12112_23_gram804_run0Rows.map Grid.ofRows
private theorem box12112_23_gram804_run0_eq : (box12112_23_gram802_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram804_run0 := by decide +kernel

private theorem box12112_23_gram804_run : box12112_23_gram802_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram804_run0 :=
  box12112_23_gram804_run0_eq

def box12112_23_gram804 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram804_checked : box12112_23_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram802_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram804_run (by decide +kernel)

def box12112_23_gram802 : Tree 12 := .split 19 0xb263b372b362b263b372b362b263b372b263b372b3627285b263b3727521a28572857283b263 2 3 (64852635595347) box12112_23_gram803 box12112_23_gram804
private theorem box12112_23_gram802_checked : box12112_23_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram801_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram802_run box12112_23_gram802_left_eq box12112_23_gram802_right_eq box12112_23_gram803_checked box12112_23_gram804_checked

private def box12112_23_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram801_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b362b2637285))).map Grid.toRows)
private def box12112_23_gram805_run0 : Option (Grid 12) := box12112_23_gram805_run0Rows.map Grid.ofRows
private theorem box12112_23_gram805_run0_eq : (box12112_23_gram801_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b362b2637285)) = box12112_23_gram805_run0 := by decide +kernel

private theorem box12112_23_gram805_run : box12112_23_gram801_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b362b2637285) = box12112_23_gram805_run0 :=
  box12112_23_gram805_run0_eq

private def box12112_23_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram805_run0 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram805_left : Option (Grid 12) := box12112_23_gram805_leftRows.map Grid.ofRows
private theorem box12112_23_gram805_left_eq : splitChild? row12112Orientation.signs box12112_23_gram805_run0 0 0 2 3 (64852635595347) false = box12112_23_gram805_left := by decide +kernel

private def box12112_23_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram805_run0 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram805_right : Option (Grid 12) := box12112_23_gram805_rightRows.map Grid.ofRows
private theorem box12112_23_gram805_right_eq : splitChild? row12112Orientation.signs box12112_23_gram805_run0 0 0 2 3 (64852635595347) true = box12112_23_gram805_right := by decide +kernel

private def box12112_23_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram805_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130))).map Grid.toRows)
private def box12112_23_gram806_run0 : Option (Grid 12) := box12112_23_gram806_run0Rows.map Grid.ofRows
private theorem box12112_23_gram806_run0_eq : (box12112_23_gram805_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130)) = box12112_23_gram806_run0 := by decide +kernel

private theorem box12112_23_gram806_run : box12112_23_gram805_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130) = box12112_23_gram806_run0 :=
  box12112_23_gram806_run0_eq

def box12112_23_gram806 : Tree 12 := .close 31 0x51bab1a5a194b583b873b372b1729172b362a152b5327132513253b8a2b8a8b572b3b583b873b563b263b372b362728572b37563b263b372b36265322130
private theorem box12112_23_gram806_checked : box12112_23_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram805_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram806_run (by decide +kernel)

private def box12112_23_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram805_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263b372b3629271752172b3b263b372b362b263b063b3727285b263b372b362a2517521a194b26372634253b372b3629162b0629062815261325132603292712130))).map Grid.toRows)
private def box12112_23_gram807_run0 : Option (Grid 12) := box12112_23_gram807_run0Rows.map Grid.ofRows
private theorem box12112_23_gram807_run0_eq : (box12112_23_gram805_right.bind (run row12112Orientation.signs 32 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263b372b3629271752172b3b263b372b362b263b063b3727285b263b372b362a2517521a194b26372634253b372b3629162b0629062815261325132603292712130)) = box12112_23_gram807_run0 := by decide +kernel

private def box12112_23_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram807_run0.bind (run row12112Orientation.signs 30 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263))).map Grid.toRows)
private def box12112_23_gram807_run32 : Option (Grid 12) := box12112_23_gram807_run32Rows.map Grid.ofRows
private theorem box12112_23_gram807_run32_eq : (box12112_23_gram807_run0.bind (run row12112Orientation.signs 30 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263)) = box12112_23_gram807_run32 := by decide +kernel

private theorem box12112_23_gram807_run : box12112_23_gram805_right.bind (run row12112Orientation.signs 62 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263b372b3629271752172b3b263b372b362b263b063b3727285b263b372b362a2517521a194b26372634253b372b3629162b0629062815261325132603292712130) = box12112_23_gram807_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263b372b3629271752172b3b263b372b362b263b063b3727285b263b372b362a2517521a194b26372634253b372b3629162b0629062815261325132603292712130 box12112_23_gram807_run0_eq (box12112_23_gram807_run32_eq)

private def box12112_23_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram807_run32 0 0 3 6 (101695526944653) false).map Grid.toRows)
private def box12112_23_gram807_left : Option (Grid 12) := box12112_23_gram807_leftRows.map Grid.ofRows
private theorem box12112_23_gram807_left_eq : splitChild? row12112Orientation.signs box12112_23_gram807_run32 0 0 3 6 (101695526944653) false = box12112_23_gram807_left := by decide +kernel

private def box12112_23_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram807_run32 0 0 3 6 (101695526944653) true).map Grid.toRows)
private def box12112_23_gram807_right : Option (Grid 12) := box12112_23_gram807_rightRows.map Grid.ofRows
private theorem box12112_23_gram807_right_eq : splitChild? row12112Orientation.signs box12112_23_gram807_run32 0 0 3 6 (101695526944653) true = box12112_23_gram807_right := by decide +kernel

private def box12112_23_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram807_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a25151bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5a19472b37183b873b563b2638163b372b362936291626532613292714031b980))).map Grid.toRows)
private def box12112_23_gram808_run0 : Option (Grid 12) := box12112_23_gram808_run0Rows.map Grid.ofRows
private theorem box12112_23_gram808_run0_eq : (box12112_23_gram807_left.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a25151bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5a19472b37183b873b563b2638163b372b362936291626532613292714031b980)) = box12112_23_gram808_run0 := by decide +kernel

private def box12112_23_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram808_run0.bind (run row12112Orientation.signs 3 0xb1a2a152b132))).map Grid.toRows)
private def box12112_23_gram808_run32 : Option (Grid 12) := box12112_23_gram808_run32Rows.map Grid.ofRows
private theorem box12112_23_gram808_run32_eq : (box12112_23_gram808_run0.bind (run row12112Orientation.signs 3 0xb1a2a152b132)) = box12112_23_gram808_run32 := by decide +kernel

private theorem box12112_23_gram808_run : box12112_23_gram807_left.bind (run row12112Orientation.signs 35 0xb1a2a152b132a2b1a25151bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5a19472b37183b873b563b2638163b372b362936291626532613292714031b980) = box12112_23_gram808_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a2a152b132a2b1a25151bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5a19472b37183b873b563b2638163b372b362936291626532613292714031b980 box12112_23_gram808_run0_eq (box12112_23_gram808_run32_eq)

def box12112_23_gram808 : Tree 12 := .close 35 0xb1a2a152b132a2b1a25151bab1a4b563b263b372b172b362a152b43243914210a2b893b6a8b5a19472b37183b873b563b2638163b372b362936291626532613292714031b980
private theorem box12112_23_gram808_checked : box12112_23_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram807_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram808_run (by decide +kernel)

private def box12112_23_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram807_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b263a972b372b362a152b4327132513243919271a251a721421053b8a2b893b6a8b5a19472b3b583b873b563b263b362936291626532613292714031))).map Grid.toRows)
private def box12112_23_gram809_run0 : Option (Grid 12) := box12112_23_gram809_run0Rows.map Grid.ofRows
private theorem box12112_23_gram809_run0_eq : (box12112_23_gram807_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194b263a972b372b362a152b4327132513243919271a251a721421053b8a2b893b6a8b5a19472b3b583b873b563b263b362936291626532613292714031)) = box12112_23_gram809_run0 := by decide +kernel

private def box12112_23_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram809_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_23_gram809_run32 : Option (Grid 12) := box12112_23_gram809_run32Rows.map Grid.ofRows
private theorem box12112_23_gram809_run32_eq : (box12112_23_gram809_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_23_gram809_run32 := by decide +kernel

private theorem box12112_23_gram809_run : box12112_23_gram807_right.bind (run row12112Orientation.signs 33 0x21b7b1a4a194b263a972b372b362a152b4327132513243919271a251a721421053b8a2b893b6a8b5a19472b3b583b873b563b263b362936291626532613292714031) = box12112_23_gram809_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a4a194b263a972b372b362a152b4327132513243919271a251a721421053b8a2b893b6a8b5a19472b3b583b873b563b263b362936291626532613292714031 box12112_23_gram809_run0_eq (box12112_23_gram809_run32_eq)

def box12112_23_gram809 : Tree 12 := .close 33 0x21b7b1a4a194b263a972b372b362a152b4327132513243919271a251a721421053b8a2b893b6a8b5a19472b3b583b873b563b263b362936291626532613292714031
private theorem box12112_23_gram809_checked : box12112_23_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram807_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram809_run (by decide +kernel)

def box12112_23_gram807 : Tree 12 := .split 62 0x72b3b873b263b372b3627132439193b672b3b263b372b362b98072b3b873b263b372b36272b3b263b372b36272b3b263b372b3629362728572b3b263b372b3629271752172b3b263b372b362b263b063b3727285b263b372b362a2517521a194b26372634253b372b3629162b0629062815261325132603292712130 3 6 (101695526944653) box12112_23_gram808 box12112_23_gram809
private theorem box12112_23_gram807_checked : box12112_23_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram805_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram807_run box12112_23_gram807_left_eq box12112_23_gram807_right_eq box12112_23_gram808_checked box12112_23_gram809_checked

def box12112_23_gram805 : Tree 12 := .split 9 0xb263b372b263b372b263b372b362b2637285 2 3 (64852635595347) box12112_23_gram806 box12112_23_gram807
private theorem box12112_23_gram805_checked : box12112_23_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram801_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram805_run box12112_23_gram805_left_eq box12112_23_gram805_right_eq box12112_23_gram806_checked box12112_23_gram807_checked

def box12112_23_gram801 : Tree 12 := .split 16 0x5132518686737632b120728575637263b0635120768381635063653261326032 2 8 (-139903880076991) box12112_23_gram802 box12112_23_gram805
theorem box12112_23_gram801_checked : box12112_23_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram773_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram801_run box12112_23_gram801_left_eq box12112_23_gram801_right_eq box12112_23_gram802_checked box12112_23_gram805_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
