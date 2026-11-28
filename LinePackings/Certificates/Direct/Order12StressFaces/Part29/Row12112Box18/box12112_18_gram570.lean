module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram546_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_18_gram570_run0 : Option (Grid 12) := box12112_18_gram570_run0Rows.map Grid.ofRows
private theorem box12112_18_gram570_run0_eq : (box12112_18_gram546_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_18_gram570_run0 := by decide +kernel

private theorem box12112_18_gram570_run : box12112_18_gram546_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_18_gram570_run0 :=
  box12112_18_gram570_run0_eq

private def box12112_18_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram570_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram570_left : Option (Grid 12) := box12112_18_gram570_leftRows.map Grid.ofRows
private theorem box12112_18_gram570_left_eq : splitChild? row12112Orientation.signs box12112_18_gram570_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram570_left := by decide +kernel

private def box12112_18_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram570_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram570_right : Option (Grid 12) := box12112_18_gram570_rightRows.map Grid.ofRows
private theorem box12112_18_gram570_right_eq : splitChild? row12112Orientation.signs box12112_18_gram570_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram570_right := by decide +kernel

private def box12112_18_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram570_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_18_gram571_run0 : Option (Grid 12) := box12112_18_gram571_run0Rows.map Grid.ofRows
private theorem box12112_18_gram571_run0_eq : (box12112_18_gram570_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_18_gram571_run0 := by decide +kernel

private theorem box12112_18_gram571_run : box12112_18_gram570_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_18_gram571_run0 :=
  box12112_18_gram571_run0_eq

private def box12112_18_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram571_run0 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram571_left : Option (Grid 12) := box12112_18_gram571_leftRows.map Grid.ofRows
private theorem box12112_18_gram571_left_eq : splitChild? row12112Orientation.signs box12112_18_gram571_run0 0 0 2 3 (64156054037244) false = box12112_18_gram571_left := by decide +kernel

private def box12112_18_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram571_run0 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram571_right : Option (Grid 12) := box12112_18_gram571_rightRows.map Grid.ofRows
private theorem box12112_18_gram571_right_eq : splitChild? row12112Orientation.signs box12112_18_gram571_run0 0 0 2 3 (64156054037244) true = box12112_18_gram571_right := by decide +kernel

private def box12112_18_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram571_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b1327285b263b3727521b263b372b263b37271327285b263b3727521b160728572837183b263b0638152753265328132513260322130))).map Grid.toRows)
private def box12112_18_gram572_run0 : Option (Grid 12) := box12112_18_gram572_run0Rows.map Grid.ofRows
private theorem box12112_18_gram572_run0_eq : (box12112_18_gram571_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b1327285b263b3727521b263b372b263b37271327285b263b3727521b160728572837183b263b0638152753265328132513260322130)) = box12112_18_gram572_run0 := by decide +kernel

private def box12112_18_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram572_run0.bind (run row12112Orientation.signs 31 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5))).map Grid.toRows)
private def box12112_18_gram572_run32 : Option (Grid 12) := box12112_18_gram572_run32Rows.map Grid.ofRows
private theorem box12112_18_gram572_run32_eq : (box12112_18_gram572_run0.bind (run row12112Orientation.signs 31 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5)) = box12112_18_gram572_run32 := by decide +kernel

private theorem box12112_18_gram572_run : box12112_18_gram571_left.bind (run row12112Orientation.signs 63 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b1327285b263b3727521b263b372b263b37271327285b263b3727521b160728572837183b263b0638152753265328132513260322130) = box12112_18_gram572_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b1327285b263b3727521b263b372b263b37271327285b263b3727521b160728572837183b263b0638152753265328132513260322130 box12112_18_gram572_run0_eq (box12112_18_gram572_run32_eq)

def box12112_18_gram572 : Tree 12 := .close 63 0x51bab1a5a1949183b563a1528152b132a2b1532151bab1a5a194b563b263b37291729362a152b1327132a2b19271b1a5b563b263b372a152b132a2b1b1a5a194b563b263b3729172b1327285b263b3727521b263b372b263b37271327285b263b3727521b160728572837183b263b0638152753265328132513260322130
private theorem box12112_18_gram572_checked : box12112_18_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram571_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram572_run (by decide +kernel)

private def box12112_18_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram571_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_18_gram573_run0 : Option (Grid 12) := box12112_18_gram573_run0Rows.map Grid.ofRows
private theorem box12112_18_gram573_run0_eq : (box12112_18_gram571_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130)) = box12112_18_gram573_run0 := by decide +kernel

private theorem box12112_18_gram573_run : box12112_18_gram571_right.bind (run row12112Orientation.signs 9 0x619881969183936286328132613292712130) = box12112_18_gram573_run0 :=
  box12112_18_gram573_run0_eq

def box12112_18_gram573 : Tree 12 := .close 9 0x619881969183936286328132613292712130
private theorem box12112_18_gram573_checked : box12112_18_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram573_run (by decide +kernel)

def box12112_18_gram571 : Tree 12 := .split 5 0x72857521728575217283 2 3 (64156054037244) box12112_18_gram572 box12112_18_gram573
private theorem box12112_18_gram571_checked : box12112_18_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram570_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram571_run box12112_18_gram571_left_eq box12112_18_gram571_right_eq box12112_18_gram572_checked box12112_18_gram573_checked

private def box12112_18_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram570_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_18_gram574_run0 : Option (Grid 12) := box12112_18_gram574_run0Rows.map Grid.ofRows
private theorem box12112_18_gram574_run0_eq : (box12112_18_gram570_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_18_gram574_run0 := by decide +kernel

private theorem box12112_18_gram574_run : box12112_18_gram570_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_18_gram574_run0 :=
  box12112_18_gram574_run0_eq

private def box12112_18_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram574_run0 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram574_left : Option (Grid 12) := box12112_18_gram574_leftRows.map Grid.ofRows
private theorem box12112_18_gram574_left_eq : splitChild? row12112Orientation.signs box12112_18_gram574_run0 0 0 2 3 (64156054037244) false = box12112_18_gram574_left := by decide +kernel

private def box12112_18_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram574_run0 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram574_right : Option (Grid 12) := box12112_18_gram574_rightRows.map Grid.ofRows
private theorem box12112_18_gram574_right_eq : splitChild? row12112Orientation.signs box12112_18_gram574_run0 0 0 2 3 (64156054037244) true = box12112_18_gram574_right := by decide +kernel

private def box12112_18_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram574_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521728572837563b263b1628152653251322130))).map Grid.toRows)
private def box12112_18_gram575_run0 : Option (Grid 12) := box12112_18_gram575_run0Rows.map Grid.ofRows
private theorem box12112_18_gram575_run0_eq : (box12112_18_gram574_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521728572837563b263b1628152653251322130)) = box12112_18_gram575_run0 := by decide +kernel

private theorem box12112_18_gram575_run : box12112_18_gram574_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521728572837563b263b1628152653251322130) = box12112_18_gram575_run0 :=
  box12112_18_gram575_run0_eq

private def box12112_18_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram575_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram575_left : Option (Grid 12) := box12112_18_gram575_leftRows.map Grid.ofRows
private theorem box12112_18_gram575_left_eq : splitChild? row12112Orientation.signs box12112_18_gram575_run0 0 0 3 6 (52482361949914) false = box12112_18_gram575_left := by decide +kernel

private def box12112_18_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram575_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram575_right : Option (Grid 12) := box12112_18_gram575_rightRows.map Grid.ofRows
private theorem box12112_18_gram575_right_eq : splitChild? row12112Orientation.signs box12112_18_gram575_run0 0 0 3 6 (52482361949914) true = box12112_18_gram575_right := by decide +kernel

private def box12112_18_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram575_left.bind (run row12112Orientation.signs 8 0xb263b37272857563b263816386526132))).map Grid.toRows)
private def box12112_18_gram576_run0 : Option (Grid 12) := box12112_18_gram576_run0Rows.map Grid.ofRows
private theorem box12112_18_gram576_run0_eq : (box12112_18_gram575_left.bind (run row12112Orientation.signs 8 0xb263b37272857563b263816386526132)) = box12112_18_gram576_run0 := by decide +kernel

private theorem box12112_18_gram576_run : box12112_18_gram575_left.bind (run row12112Orientation.signs 8 0xb263b37272857563b263816386526132) = box12112_18_gram576_run0 :=
  box12112_18_gram576_run0_eq

private def box12112_18_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram576_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram576_left : Option (Grid 12) := box12112_18_gram576_leftRows.map Grid.ofRows
private theorem box12112_18_gram576_left_eq : splitChild? row12112Orientation.signs box12112_18_gram576_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram576_left := by decide +kernel

private def box12112_18_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram576_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram576_right : Option (Grid 12) := box12112_18_gram576_rightRows.map Grid.ofRows
private theorem box12112_18_gram576_right_eq : splitChild? row12112Orientation.signs box12112_18_gram576_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram576_right := by decide +kernel

private def box12112_18_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram576_left.bind (run row12112Orientation.signs 11 0xb3727285b263b3727521b263b3727132728575327283))).map Grid.toRows)
private def box12112_18_gram577_run0 : Option (Grid 12) := box12112_18_gram577_run0Rows.map Grid.ofRows
private theorem box12112_18_gram577_run0_eq : (box12112_18_gram576_left.bind (run row12112Orientation.signs 11 0xb3727285b263b3727521b263b3727132728575327283)) = box12112_18_gram577_run0 := by decide +kernel

private theorem box12112_18_gram577_run : box12112_18_gram576_left.bind (run row12112Orientation.signs 11 0xb3727285b263b3727521b263b3727132728575327283) = box12112_18_gram577_run0 :=
  box12112_18_gram577_run0_eq

private def box12112_18_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram577_run0 0 0 2 3 (57349612841355) false).map Grid.toRows)
private def box12112_18_gram577_left : Option (Grid 12) := box12112_18_gram577_leftRows.map Grid.ofRows
private theorem box12112_18_gram577_left_eq : splitChild? row12112Orientation.signs box12112_18_gram577_run0 0 0 2 3 (57349612841355) false = box12112_18_gram577_left := by decide +kernel

private def box12112_18_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram577_run0 0 0 2 3 (57349612841355) true).map Grid.toRows)
private def box12112_18_gram577_right : Option (Grid 12) := box12112_18_gram577_rightRows.map Grid.ofRows
private theorem box12112_18_gram577_right_eq : splitChild? row12112Orientation.signs box12112_18_gram577_run0 0 0 2 3 (57349612841355) true = box12112_18_gram577_right := by decide +kernel

private def box12112_18_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram577_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130))).map Grid.toRows)
private def box12112_18_gram578_run0 : Option (Grid 12) := box12112_18_gram578_run0Rows.map Grid.ofRows
private theorem box12112_18_gram578_run0_eq : (box12112_18_gram577_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130)) = box12112_18_gram578_run0 := by decide +kernel

private theorem box12112_18_gram578_run : box12112_18_gram577_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130) = box12112_18_gram578_run0 :=
  box12112_18_gram578_run0_eq

def box12112_18_gram578 : Tree 12 := .close 8 0xb1a5a194b5639162b132613251322130
private theorem box12112_18_gram578_checked : box12112_18_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram577_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram578_run (by decide +kernel)

private def box12112_18_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram577_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_18_gram579_run0 : Option (Grid 12) := box12112_18_gram579_run0Rows.map Grid.ofRows
private theorem box12112_18_gram579_run0_eq : (box12112_18_gram577_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130)) = box12112_18_gram579_run0 := by decide +kernel

private theorem box12112_18_gram579_run : box12112_18_gram577_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130) = box12112_18_gram579_run0 :=
  box12112_18_gram579_run0_eq

def box12112_18_gram579 : Tree 12 := .close 10 0xb1a5a1949183b56393626532b132813251322130
private theorem box12112_18_gram579_checked : box12112_18_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram577_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram579_run (by decide +kernel)

def box12112_18_gram577 : Tree 12 := .split 11 0xb3727285b263b3727521b263b3727132728575327283 2 3 (57349612841355) box12112_18_gram578 box12112_18_gram579
private theorem box12112_18_gram577_checked : box12112_18_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram577_run box12112_18_gram577_left_eq box12112_18_gram577_right_eq box12112_18_gram578_checked box12112_18_gram579_checked

private def box12112_18_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram576_right.bind (run row12112Orientation.signs 18 0xb1a5b563b372b1726532b132713251325386b376a19476837283b2639182b37286328132))).map Grid.toRows)
private def box12112_18_gram580_run0 : Option (Grid 12) := box12112_18_gram580_run0Rows.map Grid.ofRows
private theorem box12112_18_gram580_run0_eq : (box12112_18_gram576_right.bind (run row12112Orientation.signs 18 0xb1a5b563b372b1726532b132713251325386b376a19476837283b2639182b37286328132)) = box12112_18_gram580_run0 := by decide +kernel

private theorem box12112_18_gram580_run : box12112_18_gram576_right.bind (run row12112Orientation.signs 18 0xb1a5b563b372b1726532b132713251325386b376a19476837283b2639182b37286328132) = box12112_18_gram580_run0 :=
  box12112_18_gram580_run0_eq

def box12112_18_gram580 : Tree 12 := .close 18 0xb1a5b563b372b1726532b132713251325386b376a19476837283b2639182b37286328132
private theorem box12112_18_gram580_checked : box12112_18_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram576_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram580_run (by decide +kernel)

def box12112_18_gram576 : Tree 12 := .split 8 0xb263b37272857563b263816386526132 2 8 (-126806222895173) box12112_18_gram577 box12112_18_gram580
private theorem box12112_18_gram576_checked : box12112_18_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram575_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram576_run box12112_18_gram576_left_eq box12112_18_gram576_right_eq box12112_18_gram577_checked box12112_18_gram580_checked

private def box12112_18_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram575_right.bind (run row12112Orientation.signs 32 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372713272857563b2637263b3727285a19476837563b263b372916265326132))).map Grid.toRows)
private def box12112_18_gram581_run0 : Option (Grid 12) := box12112_18_gram581_run0Rows.map Grid.ofRows
private theorem box12112_18_gram581_run0_eq : (box12112_18_gram575_right.bind (run row12112Orientation.signs 32 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372713272857563b2637263b3727285a19476837563b263b372916265326132)) = box12112_18_gram581_run0 := by decide +kernel

private def box12112_18_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram581_run0.bind (run row12112Orientation.signs 27 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132))).map Grid.toRows)
private def box12112_18_gram581_run32 : Option (Grid 12) := box12112_18_gram581_run32Rows.map Grid.ofRows
private theorem box12112_18_gram581_run32_eq : (box12112_18_gram581_run0.bind (run row12112Orientation.signs 27 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132)) = box12112_18_gram581_run32 := by decide +kernel

private theorem box12112_18_gram581_run : box12112_18_gram575_right.bind (run row12112Orientation.signs 59 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372713272857563b2637263b3727285a19476837563b263b372916265326132) = box12112_18_gram581_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372713272857563b2637263b3727285a19476837563b263b372916265326132 box12112_18_gram581_run0_eq (box12112_18_gram581_run32_eq)

def box12112_18_gram581 : Tree 12 := .close 59 0xb263b24343b2b3724251b321432154ba51ba42a5b1a57285b563a152a2b1546142517521532154ba51bab1a5b563b263b372a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372713272857563b2637263b3727285a19476837563b263b372916265326132
private theorem box12112_18_gram581_checked : box12112_18_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram575_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram581_run (by decide +kernel)

def box12112_18_gram575 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b37292717521728572837563b263b1628152653251322130 3 6 (52482361949914) box12112_18_gram576 box12112_18_gram581
private theorem box12112_18_gram575_checked : box12112_18_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram574_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram575_run box12112_18_gram575_left_eq box12112_18_gram575_right_eq box12112_18_gram576_checked box12112_18_gram581_checked

private def box12112_18_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram574_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_18_gram582_run0 : Option (Grid 12) := box12112_18_gram582_run0Rows.map Grid.ofRows
private theorem box12112_18_gram582_run0_eq : (box12112_18_gram574_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130)) = box12112_18_gram582_run0 := by decide +kernel

private theorem box12112_18_gram582_run : box12112_18_gram574_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130) = box12112_18_gram582_run0 :=
  box12112_18_gram582_run0_eq

private def box12112_18_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram582_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram582_left : Option (Grid 12) := box12112_18_gram582_leftRows.map Grid.ofRows
private theorem box12112_18_gram582_left_eq : splitChild? row12112Orientation.signs box12112_18_gram582_run0 0 0 3 6 (52482361949914) false = box12112_18_gram582_left := by decide +kernel

private def box12112_18_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram582_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram582_right : Option (Grid 12) := box12112_18_gram582_rightRows.map Grid.ofRows
private theorem box12112_18_gram582_right_eq : splitChild? row12112Orientation.signs box12112_18_gram582_run0 0 0 3 6 (52482361949914) true = box12112_18_gram582_right := by decide +kernel

private def box12112_18_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram582_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b263936292716532))).map Grid.toRows)
private def box12112_18_gram583_run0 : Option (Grid 12) := box12112_18_gram583_run0Rows.map Grid.ofRows
private theorem box12112_18_gram583_run0_eq : (box12112_18_gram582_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b263936292716532)) = box12112_18_gram583_run0 := by decide +kernel

private theorem box12112_18_gram583_run : box12112_18_gram582_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b263936292716532) = box12112_18_gram583_run0 :=
  box12112_18_gram583_run0_eq

private def box12112_18_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram583_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram583_left : Option (Grid 12) := box12112_18_gram583_leftRows.map Grid.ofRows
private theorem box12112_18_gram583_left_eq : splitChild? row12112Orientation.signs box12112_18_gram583_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram583_left := by decide +kernel

private def box12112_18_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram583_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram583_right : Option (Grid 12) := box12112_18_gram583_rightRows.map Grid.ofRows
private theorem box12112_18_gram583_right_eq : splitChild? row12112Orientation.signs box12112_18_gram583_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram583_right := by decide +kernel

private def box12112_18_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram583_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_18_gram584_run0 : Option (Grid 12) := box12112_18_gram584_run0Rows.map Grid.ofRows
private theorem box12112_18_gram584_run0_eq : (box12112_18_gram583_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132)) = box12112_18_gram584_run0 := by decide +kernel

private def box12112_18_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram584_run0.bind (run row12112Orientation.signs 7 0xb1a2a152b142b432a2b142b14351))).map Grid.toRows)
private def box12112_18_gram584_run32 : Option (Grid 12) := box12112_18_gram584_run32Rows.map Grid.ofRows
private theorem box12112_18_gram584_run32_eq : (box12112_18_gram584_run0.bind (run row12112Orientation.signs 7 0xb1a2a152b142b432a2b142b14351)) = box12112_18_gram584_run32 := by decide +kernel

private theorem box12112_18_gram584_run : box12112_18_gram583_left.bind (run row12112Orientation.signs 39 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132) = box12112_18_gram584_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132 box12112_18_gram584_run0_eq (box12112_18_gram584_run32_eq)

def box12112_18_gram584 : Tree 12 := .close 39 0xb1a2a152b142b432a2b142b14351a251425154ba51bab1a4b563b263b372b172a152b432a2b14391b1a572859183b563b263b372b1729362927175217285a194728391837183b263b37281528132
private theorem box12112_18_gram584_checked : box12112_18_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram584_run (by decide +kernel)

private def box12112_18_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram583_right.bind (run row12112Orientation.signs 6 0xb263b3729183b263b3727285))).map Grid.toRows)
private def box12112_18_gram585_run0 : Option (Grid 12) := box12112_18_gram585_run0Rows.map Grid.ofRows
private theorem box12112_18_gram585_run0_eq : (box12112_18_gram583_right.bind (run row12112Orientation.signs 6 0xb263b3729183b263b3727285)) = box12112_18_gram585_run0 := by decide +kernel

private theorem box12112_18_gram585_run : box12112_18_gram583_right.bind (run row12112Orientation.signs 6 0xb263b3729183b263b3727285) = box12112_18_gram585_run0 :=
  box12112_18_gram585_run0_eq

private def box12112_18_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram585_run0 0 0 2 3 (70962495233132) false).map Grid.toRows)
private def box12112_18_gram585_left : Option (Grid 12) := box12112_18_gram585_leftRows.map Grid.ofRows
private theorem box12112_18_gram585_left_eq : splitChild? row12112Orientation.signs box12112_18_gram585_run0 0 0 2 3 (70962495233132) false = box12112_18_gram585_left := by decide +kernel

private def box12112_18_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram585_run0 0 0 2 3 (70962495233132) true).map Grid.toRows)
private def box12112_18_gram585_right : Option (Grid 12) := box12112_18_gram585_rightRows.map Grid.ofRows
private theorem box12112_18_gram585_right_eq : splitChild? row12112Orientation.signs box12112_18_gram585_run0 0 0 2 3 (70962495233132) true = box12112_18_gram585_right := by decide +kernel

private def box12112_18_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram585_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2635382b3729162815265328132613251322130))).map Grid.toRows)
private def box12112_18_gram586_run0 : Option (Grid 12) := box12112_18_gram586_run0Rows.map Grid.ofRows
private theorem box12112_18_gram586_run0_eq : (box12112_18_gram585_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2635382b3729162815265328132613251322130)) = box12112_18_gram586_run0 := by decide +kernel

private theorem box12112_18_gram586_run : box12112_18_gram585_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2635382b3729162815265328132613251322130) = box12112_18_gram586_run0 :=
  box12112_18_gram586_run0_eq

def box12112_18_gram586 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b2635382b3729162815265328132613251322130
private theorem box12112_18_gram586_checked : box12112_18_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram585_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram586_run (by decide +kernel)

private def box12112_18_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram585_right.bind (run row12112Orientation.signs 32 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285a194728391837183b563b2634253b372b172936281526532b132813271325132927175212130))).map Grid.toRows)
private def box12112_18_gram587_run0 : Option (Grid 12) := box12112_18_gram587_run0Rows.map Grid.ofRows
private theorem box12112_18_gram587_run0_eq : (box12112_18_gram585_right.bind (run row12112Orientation.signs 32 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285a194728391837183b563b2634253b372b172936281526532b132813271325132927175212130)) = box12112_18_gram587_run0 := by decide +kernel

private def box12112_18_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram587_run0.bind (run row12112Orientation.signs 5 0x21b77285b1a4a194b263))).map Grid.toRows)
private def box12112_18_gram587_run32 : Option (Grid 12) := box12112_18_gram587_run32Rows.map Grid.ofRows
private theorem box12112_18_gram587_run32_eq : (box12112_18_gram587_run0.bind (run row12112Orientation.signs 5 0x21b77285b1a4a194b263)) = box12112_18_gram587_run32 := by decide +kernel

private theorem box12112_18_gram587_run : box12112_18_gram585_right.bind (run row12112Orientation.signs 37 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285a194728391837183b563b2634253b372b172936281526532b132813271325132927175212130) = box12112_18_gram587_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285a194728391837183b563b2634253b372b172936281526532b132813271325132927175212130 box12112_18_gram587_run0_eq (box12112_18_gram587_run32_eq)

def box12112_18_gram587 : Tree 12 := .close 37 0x21b77285b1a4a194b263a982b372a152b432a2b143919271a2517521b3214210b1a57285a194728391837183b563b2634253b372b172936281526532b132813271325132927175212130
private theorem box12112_18_gram587_checked : box12112_18_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram585_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram587_run (by decide +kernel)

def box12112_18_gram585 : Tree 12 := .split 6 0xb263b3729183b263b3727285 2 3 (70962495233132) box12112_18_gram586 box12112_18_gram587
private theorem box12112_18_gram585_checked : box12112_18_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram583_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram585_run box12112_18_gram585_left_eq box12112_18_gram585_right_eq box12112_18_gram586_checked box12112_18_gram587_checked

def box12112_18_gram583 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b372b263936292716532 2 8 (-126806222895173) box12112_18_gram584 box12112_18_gram585
private theorem box12112_18_gram583_checked : box12112_18_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram582_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram583_run box12112_18_gram583_left_eq box12112_18_gram583_right_eq box12112_18_gram584_checked box12112_18_gram585_checked

private def box12112_18_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram582_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37293629271b2636532))).map Grid.toRows)
private def box12112_18_gram588_run0 : Option (Grid 12) := box12112_18_gram588_run0Rows.map Grid.ofRows
private theorem box12112_18_gram588_run0_eq : (box12112_18_gram582_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37293629271b2636532)) = box12112_18_gram588_run0 := by decide +kernel

private theorem box12112_18_gram588_run : box12112_18_gram582_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b37293629271b2636532) = box12112_18_gram588_run0 :=
  box12112_18_gram588_run0_eq

private def box12112_18_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram588_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram588_left : Option (Grid 12) := box12112_18_gram588_leftRows.map Grid.ofRows
private theorem box12112_18_gram588_left_eq : splitChild? row12112Orientation.signs box12112_18_gram588_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram588_left := by decide +kernel

private def box12112_18_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram588_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram588_right : Option (Grid 12) := box12112_18_gram588_rightRows.map Grid.ofRows
private theorem box12112_18_gram588_right_eq : splitChild? row12112Orientation.signs box12112_18_gram588_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram588_right := by decide +kernel

private def box12112_18_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram588_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362a152a2b19271b1a57285b563b263b372b17275217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_18_gram589_run0 : Option (Grid 12) := box12112_18_gram589_run0Rows.map Grid.ofRows
private theorem box12112_18_gram589_run0_eq : (box12112_18_gram588_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362a152a2b19271b1a57285b563b263b372b17275217285a194728391837183b263b37281528132)) = box12112_18_gram589_run0 := by decide +kernel

private theorem box12112_18_gram589_run : box12112_18_gram588_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362a152a2b19271b1a57285b563b263b372b17275217285a194728391837183b263b37281528132) = box12112_18_gram589_run0 :=
  box12112_18_gram589_run0_eq

def box12112_18_gram589 : Tree 12 := .close 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b372b1729362a152a2b19271b1a57285b563b263b372b17275217285a194728391837183b263b37281528132
private theorem box12112_18_gram589_checked : box12112_18_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram588_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram589_run (by decide +kernel)

private def box12112_18_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram588_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3727285b263b372752172857183b263b37281528132))).map Grid.toRows)
private def box12112_18_gram590_run0 : Option (Grid 12) := box12112_18_gram590_run0Rows.map Grid.ofRows
private theorem box12112_18_gram590_run0_eq : (box12112_18_gram588_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3727285b263b372752172857183b263b37281528132)) = box12112_18_gram590_run0 := by decide +kernel

private theorem box12112_18_gram590_run : box12112_18_gram588_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3727285b263b372752172857183b263b37281528132) = box12112_18_gram590_run0 :=
  box12112_18_gram590_run0_eq

private def box12112_18_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram590_run0 0 0 2 3 (70962495233132) false).map Grid.toRows)
private def box12112_18_gram590_left : Option (Grid 12) := box12112_18_gram590_leftRows.map Grid.ofRows
private theorem box12112_18_gram590_left_eq : splitChild? row12112Orientation.signs box12112_18_gram590_run0 0 0 2 3 (70962495233132) false = box12112_18_gram590_left := by decide +kernel

private def box12112_18_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram590_run0 0 0 2 3 (70962495233132) true).map Grid.toRows)
private def box12112_18_gram590_right : Option (Grid 12) := box12112_18_gram590_rightRows.map Grid.ofRows
private theorem box12112_18_gram590_right_eq : splitChild? row12112Orientation.signs box12112_18_gram590_run0 0 0 2 3 (70962495233132) true = box12112_18_gram590_right := by decide +kernel

private def box12112_18_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram590_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2635382b37291628152653261325132))).map Grid.toRows)
private def box12112_18_gram591_run0 : Option (Grid 12) := box12112_18_gram591_run0Rows.map Grid.ofRows
private theorem box12112_18_gram591_run0_eq : (box12112_18_gram590_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2635382b37291628152653261325132)) = box12112_18_gram591_run0 := by decide +kernel

private theorem box12112_18_gram591_run : box12112_18_gram590_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2635382b37291628152653261325132) = box12112_18_gram591_run0 :=
  box12112_18_gram591_run0_eq

def box12112_18_gram591 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2635382b37291628152653261325132
private theorem box12112_18_gram591_checked : box12112_18_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram590_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram591_run (by decide +kernel)

private def box12112_18_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram590_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2b172a152a2b1a25151bab1a5a19472837183b563b263b37291626532b1328132613251322130))).map Grid.toRows)
private def box12112_18_gram592_run0 : Option (Grid 12) := box12112_18_gram592_run0Rows.map Grid.ofRows
private theorem box12112_18_gram592_run0_eq : (box12112_18_gram590_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2b172a152a2b1a25151bab1a5a19472837183b563b263b37291626532b1328132613251322130)) = box12112_18_gram592_run0 := by decide +kernel

private theorem box12112_18_gram592_run : box12112_18_gram590_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2b172a152a2b1a25151bab1a5a19472837183b563b263b37291626532b1328132613251322130) = box12112_18_gram592_run0 :=
  box12112_18_gram592_run0_eq

def box12112_18_gram592 : Tree 12 := .close 21 0xa1b2b1a2b172a152a2b1a25151bab1a5a19472837183b563b263b37291626532b1328132613251322130
private theorem box12112_18_gram592_checked : box12112_18_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram590_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram592_run (by decide +kernel)

def box12112_18_gram590 : Tree 12 := .split 14 0xb263b372b263b3727285b263b372752172857183b263b37281528132 2 3 (70962495233132) box12112_18_gram591 box12112_18_gram592
private theorem box12112_18_gram590_checked : box12112_18_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram588_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram590_run box12112_18_gram590_left_eq box12112_18_gram590_right_eq box12112_18_gram591_checked box12112_18_gram592_checked

def box12112_18_gram588 : Tree 12 := .split 10 0xb263b372b263b372b263b37293629271b2636532 2 8 (-126806222895173) box12112_18_gram589 box12112_18_gram590
private theorem box12112_18_gram588_checked : box12112_18_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram582_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram588_run box12112_18_gram588_left_eq box12112_18_gram588_right_eq box12112_18_gram589_checked box12112_18_gram590_checked

def box12112_18_gram582 : Tree 12 := .split 12 0x7285752172857521728371834253b1628152813251322130 3 6 (52482361949914) box12112_18_gram583 box12112_18_gram588
private theorem box12112_18_gram582_checked : box12112_18_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram574_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram582_run box12112_18_gram582_left_eq box12112_18_gram582_right_eq box12112_18_gram583_checked box12112_18_gram588_checked

def box12112_18_gram574 : Tree 12 := .split 2 0x91727285 2 3 (64156054037244) box12112_18_gram575 box12112_18_gram582
private theorem box12112_18_gram574_checked : box12112_18_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram570_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram574_run box12112_18_gram574_left_eq box12112_18_gram574_right_eq box12112_18_gram575_checked box12112_18_gram582_checked

def box12112_18_gram570 : Tree 12 := .split 1 0x7683 2 8 (-138304980232202) box12112_18_gram571 box12112_18_gram574
theorem box12112_18_gram570_checked : box12112_18_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram546_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram570_run box12112_18_gram570_left_eq box12112_18_gram570_right_eq box12112_18_gram571_checked box12112_18_gram574_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
