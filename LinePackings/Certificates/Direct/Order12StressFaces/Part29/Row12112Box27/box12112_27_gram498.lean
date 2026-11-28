module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram497_left.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_27_gram498_run0 : Option (Grid 12) := box12112_27_gram498_run0Rows.map Grid.ofRows
private theorem box12112_27_gram498_run0_eq : (box12112_27_gram497_left.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_27_gram498_run0 := by decide +kernel

private theorem box12112_27_gram498_run : box12112_27_gram497_left.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_27_gram498_run0 :=
  box12112_27_gram498_run0_eq

private def box12112_27_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram498_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram498_left : Option (Grid 12) := box12112_27_gram498_leftRows.map Grid.ofRows
private theorem box12112_27_gram498_left_eq : splitChild? row12112Orientation.signs box12112_27_gram498_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram498_left := by decide +kernel

private def box12112_27_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram498_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram498_right : Option (Grid 12) := box12112_27_gram498_rightRows.map Grid.ofRows
private theorem box12112_27_gram498_right_eq : splitChild? row12112Orientation.signs box12112_27_gram498_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram498_right := by decide +kernel

private theorem box12112_27_gram499_run : box12112_27_gram498_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram498_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram498_left

private def box12112_27_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram498_left 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram499_left : Option (Grid 12) := box12112_27_gram499_leftRows.map Grid.ofRows
private theorem box12112_27_gram499_left_eq : splitChild? row12112Orientation.signs box12112_27_gram498_left 0 0 2 3 (75764852448665) false = box12112_27_gram499_left := by decide +kernel

private def box12112_27_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram498_left 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram499_right : Option (Grid 12) := box12112_27_gram499_rightRows.map Grid.ofRows
private theorem box12112_27_gram499_right_eq : splitChild? row12112Orientation.signs box12112_27_gram498_left 0 0 2 3 (75764852448665) true = box12112_27_gram499_right := by decide +kernel

private def box12112_27_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram499_left.bind (run row12112Orientation.signs 3 0xb16261322130))).map Grid.toRows)
private def box12112_27_gram500_run0 : Option (Grid 12) := box12112_27_gram500_run0Rows.map Grid.ofRows
private theorem box12112_27_gram500_run0_eq : (box12112_27_gram499_left.bind (run row12112Orientation.signs 3 0xb16261322130)) = box12112_27_gram500_run0 := by decide +kernel

private theorem box12112_27_gram500_run : box12112_27_gram499_left.bind (run row12112Orientation.signs 3 0xb16261322130) = box12112_27_gram500_run0 :=
  box12112_27_gram500_run0_eq

private def box12112_27_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram500_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram500_left : Option (Grid 12) := box12112_27_gram500_leftRows.map Grid.ofRows
private theorem box12112_27_gram500_left_eq : splitChild? row12112Orientation.signs box12112_27_gram500_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram500_left := by decide +kernel

private def box12112_27_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram500_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram500_right : Option (Grid 12) := box12112_27_gram500_rightRows.map Grid.ofRows
private theorem box12112_27_gram500_right_eq : splitChild? row12112Orientation.signs box12112_27_gram500_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram500_right := by decide +kernel

private def box12112_27_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram500_left.bind (run row12112Orientation.signs 4 0x8673763272837263))).map Grid.toRows)
private def box12112_27_gram501_run0 : Option (Grid 12) := box12112_27_gram501_run0Rows.map Grid.ofRows
private theorem box12112_27_gram501_run0_eq : (box12112_27_gram500_left.bind (run row12112Orientation.signs 4 0x8673763272837263)) = box12112_27_gram501_run0 := by decide +kernel

private theorem box12112_27_gram501_run : box12112_27_gram500_left.bind (run row12112Orientation.signs 4 0x8673763272837263) = box12112_27_gram501_run0 :=
  box12112_27_gram501_run0_eq

private def box12112_27_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram501_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram501_left : Option (Grid 12) := box12112_27_gram501_leftRows.map Grid.ofRows
private theorem box12112_27_gram501_left_eq : splitChild? row12112Orientation.signs box12112_27_gram501_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram501_left := by decide +kernel

private def box12112_27_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram501_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram501_right : Option (Grid 12) := box12112_27_gram501_rightRows.map Grid.ofRows
private theorem box12112_27_gram501_right_eq : splitChild? row12112Orientation.signs box12112_27_gram501_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram501_right := by decide +kernel

private def box12112_27_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram501_left.bind (run row12112Orientation.signs 6 0x713292867283816353828632))).map Grid.toRows)
private def box12112_27_gram502_run0 : Option (Grid 12) := box12112_27_gram502_run0Rows.map Grid.ofRows
private theorem box12112_27_gram502_run0_eq : (box12112_27_gram501_left.bind (run row12112Orientation.signs 6 0x713292867283816353828632)) = box12112_27_gram502_run0 := by decide +kernel

private theorem box12112_27_gram502_run : box12112_27_gram501_left.bind (run row12112Orientation.signs 6 0x713292867283816353828632) = box12112_27_gram502_run0 :=
  box12112_27_gram502_run0_eq

private def box12112_27_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram502_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram502_left : Option (Grid 12) := box12112_27_gram502_leftRows.map Grid.ofRows
private theorem box12112_27_gram502_left_eq : splitChild? row12112Orientation.signs box12112_27_gram502_run0 0 0 2 3 (67842391163588) false = box12112_27_gram502_left := by decide +kernel

private def box12112_27_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram502_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram502_right : Option (Grid 12) := box12112_27_gram502_rightRows.map Grid.ofRows
private theorem box12112_27_gram502_right_eq : splitChild? row12112Orientation.signs box12112_27_gram502_run0 0 0 2 3 (67842391163588) true = box12112_27_gram502_right := by decide +kernel

private def box12112_27_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram502_left.bind (run row12112Orientation.signs 26 0x321021b7b1a5a194b563b263a9829182b372653271329271a2519286b276a19476837283b2635382918251828632813251322130))).map Grid.toRows)
private def box12112_27_gram503_run0 : Option (Grid 12) := box12112_27_gram503_run0Rows.map Grid.ofRows
private theorem box12112_27_gram503_run0_eq : (box12112_27_gram502_left.bind (run row12112Orientation.signs 26 0x321021b7b1a5a194b563b263a9829182b372653271329271a2519286b276a19476837283b2635382918251828632813251322130)) = box12112_27_gram503_run0 := by decide +kernel

private theorem box12112_27_gram503_run : box12112_27_gram502_left.bind (run row12112Orientation.signs 26 0x321021b7b1a5a194b563b263a9829182b372653271329271a2519286b276a19476837283b2635382918251828632813251322130) = box12112_27_gram503_run0 :=
  box12112_27_gram503_run0_eq

def box12112_27_gram503 : Tree 12 := .close 26 0x321021b7b1a5a194b563b263a9829182b372653271329271a2519286b276a19476837283b2635382918251828632813251322130
private theorem box12112_27_gram503_checked : box12112_27_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram502_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram503_run (by decide +kernel)

private def box12112_27_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram502_right.bind (run row12112Orientation.signs 12 0x849184618621619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_27_gram504_run0 : Option (Grid 12) := box12112_27_gram504_run0Rows.map Grid.ofRows
private theorem box12112_27_gram504_run0_eq : (box12112_27_gram502_right.bind (run row12112Orientation.signs 12 0x849184618621619881969183936286328132613292712130)) = box12112_27_gram504_run0 := by decide +kernel

private theorem box12112_27_gram504_run : box12112_27_gram502_right.bind (run row12112Orientation.signs 12 0x849184618621619881969183936286328132613292712130) = box12112_27_gram504_run0 :=
  box12112_27_gram504_run0_eq

def box12112_27_gram504 : Tree 12 := .close 12 0x849184618621619881969183936286328132613292712130
private theorem box12112_27_gram504_checked : box12112_27_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram502_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram504_run (by decide +kernel)

def box12112_27_gram502 : Tree 12 := .split 6 0x713292867283816353828632 2 3 (67842391163588) box12112_27_gram503 box12112_27_gram504
private theorem box12112_27_gram502_checked : box12112_27_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram501_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram502_run box12112_27_gram502_left_eq box12112_27_gram502_right_eq box12112_27_gram503_checked box12112_27_gram504_checked

private def box12112_27_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram501_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2767683728353828632))).map Grid.toRows)
private def box12112_27_gram505_run0 : Option (Grid 12) := box12112_27_gram505_run0Rows.map Grid.ofRows
private theorem box12112_27_gram505_run0_eq : (box12112_27_gram501_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2767683728353828632)) = box12112_27_gram505_run0 := by decide +kernel

private theorem box12112_27_gram505_run : box12112_27_gram501_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2767683728353828632) = box12112_27_gram505_run0 :=
  box12112_27_gram505_run0_eq

private def box12112_27_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram505_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram505_left : Option (Grid 12) := box12112_27_gram505_leftRows.map Grid.ofRows
private theorem box12112_27_gram505_left_eq : splitChild? row12112Orientation.signs box12112_27_gram505_run0 0 0 2 3 (67842391163588) false = box12112_27_gram505_left := by decide +kernel

private def box12112_27_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram505_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram505_right : Option (Grid 12) := box12112_27_gram505_rightRows.map Grid.ofRows
private theorem box12112_27_gram505_right_eq : splitChild? row12112Orientation.signs box12112_27_gram505_run0 0 0 2 3 (67842391163588) true = box12112_27_gram505_right := by decide +kernel

private def box12112_27_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram505_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_27_gram506_run0 : Option (Grid 12) := box12112_27_gram506_run0Rows.map Grid.ofRows
private theorem box12112_27_gram506_run0_eq : (box12112_27_gram505_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_27_gram506_run0 := by decide +kernel

private theorem box12112_27_gram506_run : box12112_27_gram505_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_27_gram506_run0 :=
  box12112_27_gram506_run0_eq

def box12112_27_gram506 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_27_gram506_checked : box12112_27_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram506_run (by decide +kernel)

private def box12112_27_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram505_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a982b372b1729172653271329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_27_gram507_run0 : Option (Grid 12) := box12112_27_gram507_run0Rows.map Grid.ofRows
private theorem box12112_27_gram507_run0_eq : (box12112_27_gram505_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a982b372b1729172653271329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_27_gram507_run0 := by decide +kernel

private theorem box12112_27_gram507_run : box12112_27_gram505_right.bind (run row12112Orientation.signs 24 0xb1a5a194b563a982b372b1729172653271329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_27_gram507_run0 :=
  box12112_27_gram507_run0_eq

def box12112_27_gram507 : Tree 12 := .close 24 0xb1a5a194b563a982b372b1729172653271329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_27_gram507_checked : box12112_27_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram507_run (by decide +kernel)

def box12112_27_gram505 : Tree 12 := .split 9 0xb263b372b263b372b2767683728353828632 2 3 (67842391163588) box12112_27_gram506 box12112_27_gram507
private theorem box12112_27_gram505_checked : box12112_27_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram501_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram505_run box12112_27_gram505_left_eq box12112_27_gram505_right_eq box12112_27_gram506_checked box12112_27_gram507_checked

def box12112_27_gram501 : Tree 12 := .split 4 0x8673763272837263 2 8 (-107299416468304) box12112_27_gram502 box12112_27_gram505
private theorem box12112_27_gram501_checked : box12112_27_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram501_run box12112_27_gram501_left_eq box12112_27_gram501_right_eq box12112_27_gram502_checked box12112_27_gram505_checked

private def box12112_27_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram500_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_27_gram508_run0 : Option (Grid 12) := box12112_27_gram508_run0Rows.map Grid.ofRows
private theorem box12112_27_gram508_run0_eq : (box12112_27_gram500_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_27_gram508_run0 := by decide +kernel

private theorem box12112_27_gram508_run : box12112_27_gram500_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_27_gram508_run0 :=
  box12112_27_gram508_run0_eq

private def box12112_27_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram508_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram508_left : Option (Grid 12) := box12112_27_gram508_leftRows.map Grid.ofRows
private theorem box12112_27_gram508_left_eq : splitChild? row12112Orientation.signs box12112_27_gram508_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram508_left := by decide +kernel

private def box12112_27_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram508_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram508_right : Option (Grid 12) := box12112_27_gram508_rightRows.map Grid.ofRows
private theorem box12112_27_gram508_right_eq : splitChild? row12112Orientation.signs box12112_27_gram508_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram508_right := by decide +kernel

private def box12112_27_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram508_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b2767683863286738173763271327283))).map Grid.toRows)
private def box12112_27_gram509_run0 : Option (Grid 12) := box12112_27_gram509_run0Rows.map Grid.ofRows
private theorem box12112_27_gram509_run0_eq : (box12112_27_gram508_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b2767683863286738173763271327283)) = box12112_27_gram509_run0 := by decide +kernel

private theorem box12112_27_gram509_run : box12112_27_gram508_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b2767683863286738173763271327283) = box12112_27_gram509_run0 :=
  box12112_27_gram509_run0_eq

private def box12112_27_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram509_run0 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram509_left : Option (Grid 12) := box12112_27_gram509_leftRows.map Grid.ofRows
private theorem box12112_27_gram509_left_eq : splitChild? row12112Orientation.signs box12112_27_gram509_run0 0 0 2 3 (67842391163588) false = box12112_27_gram509_left := by decide +kernel

private def box12112_27_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram509_run0 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram509_right : Option (Grid 12) := box12112_27_gram509_rightRows.map Grid.ofRows
private theorem box12112_27_gram509_right_eq : splitChild? row12112Orientation.signs box12112_27_gram509_run0 0 0 2 3 (67842391163588) true = box12112_27_gram509_right := by decide +kernel

private def box12112_27_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram509_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b372b1727132513292867283b26365825382b372863281322130))).map Grid.toRows)
private def box12112_27_gram510_run0 : Option (Grid 12) := box12112_27_gram510_run0Rows.map Grid.ofRows
private theorem box12112_27_gram510_run0_eq : (box12112_27_gram509_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b372b1727132513292867283b26365825382b372863281322130)) = box12112_27_gram510_run0 := by decide +kernel

private theorem box12112_27_gram510_run : box12112_27_gram509_left.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b372b1727132513292867283b26365825382b372863281322130) = box12112_27_gram510_run0 :=
  box12112_27_gram510_run0_eq

def box12112_27_gram510 : Tree 12 := .close 17 0xb1a5a194b5639182b372b1727132513292867283b26365825382b372863281322130
private theorem box12112_27_gram510_checked : box12112_27_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram509_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram510_run (by decide +kernel)

private def box12112_27_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram509_right.bind (run row12112Orientation.signs 23 0x61946483849143918690819690869183936290629271907192867283918290628632813261327032603292712130))).map Grid.toRows)
private def box12112_27_gram511_run0 : Option (Grid 12) := box12112_27_gram511_run0Rows.map Grid.ofRows
private theorem box12112_27_gram511_run0_eq : (box12112_27_gram509_right.bind (run row12112Orientation.signs 23 0x61946483849143918690819690869183936290629271907192867283918290628632813261327032603292712130)) = box12112_27_gram511_run0 := by decide +kernel

private theorem box12112_27_gram511_run : box12112_27_gram509_right.bind (run row12112Orientation.signs 23 0x61946483849143918690819690869183936290629271907192867283918290628632813261327032603292712130) = box12112_27_gram511_run0 :=
  box12112_27_gram511_run0_eq

def box12112_27_gram511 : Tree 12 := .close 23 0x61946483849143918690819690869183936290629271907192867283918290628632813261327032603292712130
private theorem box12112_27_gram511_checked : box12112_27_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram511_run (by decide +kernel)

def box12112_27_gram509 : Tree 12 := .split 12 0xb263b372b263b372b2767683863286738173763271327283 2 3 (67842391163588) box12112_27_gram510 box12112_27_gram511
private theorem box12112_27_gram509_checked : box12112_27_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram508_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram509_run box12112_27_gram509_left_eq box12112_27_gram509_right_eq box12112_27_gram510_checked box12112_27_gram511_checked

private theorem box12112_27_gram512_run : box12112_27_gram508_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram508_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram508_right

private def box12112_27_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram508_right 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram512_left : Option (Grid 12) := box12112_27_gram512_leftRows.map Grid.ofRows
private theorem box12112_27_gram512_left_eq : splitChild? row12112Orientation.signs box12112_27_gram508_right 0 0 2 3 (67842391163588) false = box12112_27_gram512_left := by decide +kernel

private def box12112_27_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram508_right 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram512_right : Option (Grid 12) := box12112_27_gram512_rightRows.map Grid.ofRows
private theorem box12112_27_gram512_right_eq : splitChild? row12112Orientation.signs box12112_27_gram508_right 0 0 2 3 (67842391163588) true = box12112_27_gram512_right := by decide +kernel

private def box12112_27_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram512_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132))).map Grid.toRows)
private def box12112_27_gram513_run0 : Option (Grid 12) := box12112_27_gram513_run0Rows.map Grid.ofRows
private theorem box12112_27_gram513_run0_eq : (box12112_27_gram512_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132)) = box12112_27_gram513_run0 := by decide +kernel

private theorem box12112_27_gram513_run : box12112_27_gram512_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132) = box12112_27_gram513_run0 :=
  box12112_27_gram513_run0_eq

def box12112_27_gram513 : Tree 12 := .close 11 0x61949184648384534381846153829182863281326132
private theorem box12112_27_gram513_checked : box12112_27_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram512_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram513_run (by decide +kernel)

private def box12112_27_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram512_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_27_gram514_run0 : Option (Grid 12) := box12112_27_gram514_run0Rows.map Grid.ofRows
private theorem box12112_27_gram514_run0_eq : (box12112_27_gram512_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_27_gram514_run0 := by decide +kernel

private theorem box12112_27_gram514_run : box12112_27_gram512_right.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_27_gram514_run0 :=
  box12112_27_gram514_run0_eq

def box12112_27_gram514 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_27_gram514_checked : box12112_27_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram514_run (by decide +kernel)

def box12112_27_gram512 : Tree 12 := .split 0 0x0 2 3 (67842391163588) box12112_27_gram513 box12112_27_gram514
private theorem box12112_27_gram512_checked : box12112_27_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram508_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram512_run box12112_27_gram512_left_eq box12112_27_gram512_right_eq box12112_27_gram513_checked box12112_27_gram514_checked

def box12112_27_gram508 : Tree 12 := .split 2 0x86526532 2 8 (-107299416468304) box12112_27_gram509 box12112_27_gram512
private theorem box12112_27_gram508_checked : box12112_27_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram500_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram508_run box12112_27_gram508_left_eq box12112_27_gram508_right_eq box12112_27_gram509_checked box12112_27_gram512_checked

def box12112_27_gram500 : Tree 12 := .split 3 0xb16261322130 3 6 (-14799633971490) box12112_27_gram501 box12112_27_gram508
private theorem box12112_27_gram500_checked : box12112_27_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram499_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram500_run box12112_27_gram500_left_eq box12112_27_gram500_right_eq box12112_27_gram501_checked box12112_27_gram508_checked

private def box12112_27_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram499_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_27_gram515_run0 : Option (Grid 12) := box12112_27_gram515_run0Rows.map Grid.ofRows
private theorem box12112_27_gram515_run0_eq : (box12112_27_gram499_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_27_gram515_run0 := by decide +kernel

private theorem box12112_27_gram515_run : box12112_27_gram499_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_27_gram515_run0 :=
  box12112_27_gram515_run0_eq

private def box12112_27_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram515_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram515_left : Option (Grid 12) := box12112_27_gram515_leftRows.map Grid.ofRows
private theorem box12112_27_gram515_left_eq : splitChild? row12112Orientation.signs box12112_27_gram515_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram515_left := by decide +kernel

private def box12112_27_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram515_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram515_right : Option (Grid 12) := box12112_27_gram515_rightRows.map Grid.ofRows
private theorem box12112_27_gram515_right_eq : splitChild? row12112Orientation.signs box12112_27_gram515_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram515_right := by decide +kernel

private def box12112_27_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram515_left.bind (run row12112Orientation.signs 5 0x86737263936286326532))).map Grid.toRows)
private def box12112_27_gram516_run0 : Option (Grid 12) := box12112_27_gram516_run0Rows.map Grid.ofRows
private theorem box12112_27_gram516_run0_eq : (box12112_27_gram515_left.bind (run row12112Orientation.signs 5 0x86737263936286326532)) = box12112_27_gram516_run0 := by decide +kernel

private theorem box12112_27_gram516_run : box12112_27_gram515_left.bind (run row12112Orientation.signs 5 0x86737263936286326532) = box12112_27_gram516_run0 :=
  box12112_27_gram516_run0_eq

private def box12112_27_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram516_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram516_left : Option (Grid 12) := box12112_27_gram516_leftRows.map Grid.ofRows
private theorem box12112_27_gram516_left_eq : splitChild? row12112Orientation.signs box12112_27_gram516_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram516_left := by decide +kernel

private def box12112_27_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram516_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram516_right : Option (Grid 12) := box12112_27_gram516_rightRows.map Grid.ofRows
private theorem box12112_27_gram516_right_eq : splitChild? row12112Orientation.signs box12112_27_gram516_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram516_right := by decide +kernel

private def box12112_27_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram516_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132))).map Grid.toRows)
private def box12112_27_gram517_run0 : Option (Grid 12) := box12112_27_gram517_run0Rows.map Grid.ofRows
private theorem box12112_27_gram517_run0_eq : (box12112_27_gram516_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132)) = box12112_27_gram517_run0 := by decide +kernel

private theorem box12112_27_gram517_run : box12112_27_gram516_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132) = box12112_27_gram517_run0 :=
  box12112_27_gram517_run0_eq

def box12112_27_gram517 : Tree 12 := .close 10 0x9286928586929562927192867283918386328132
private theorem box12112_27_gram517_checked : box12112_27_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram517_run (by decide +kernel)

private def box12112_27_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram516_right.bind (run row12112Orientation.signs 4 0x8173713292867283))).map Grid.toRows)
private def box12112_27_gram518_run0 : Option (Grid 12) := box12112_27_gram518_run0Rows.map Grid.ofRows
private theorem box12112_27_gram518_run0_eq : (box12112_27_gram516_right.bind (run row12112Orientation.signs 4 0x8173713292867283)) = box12112_27_gram518_run0 := by decide +kernel

private theorem box12112_27_gram518_run : box12112_27_gram516_right.bind (run row12112Orientation.signs 4 0x8173713292867283) = box12112_27_gram518_run0 :=
  box12112_27_gram518_run0_eq

private def box12112_27_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram518_run0 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram518_left : Option (Grid 12) := box12112_27_gram518_leftRows.map Grid.ofRows
private theorem box12112_27_gram518_left_eq : splitChild? row12112Orientation.signs box12112_27_gram518_run0 0 0 2 3 (83687313733742) false = box12112_27_gram518_left := by decide +kernel

private def box12112_27_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram518_run0 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram518_right : Option (Grid 12) := box12112_27_gram518_rightRows.map Grid.ofRows
private theorem box12112_27_gram518_right_eq : splitChild? row12112Orientation.signs box12112_27_gram518_run0 0 0 2 3 (83687313733742) true = box12112_27_gram518_right := by decide +kernel

private def box12112_27_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram518_left.bind (run row12112Orientation.signs 13 0x8196869291829271619892867283718391828632813261322130))).map Grid.toRows)
private def box12112_27_gram519_run0 : Option (Grid 12) := box12112_27_gram519_run0Rows.map Grid.ofRows
private theorem box12112_27_gram519_run0_eq : (box12112_27_gram518_left.bind (run row12112Orientation.signs 13 0x8196869291829271619892867283718391828632813261322130)) = box12112_27_gram519_run0 := by decide +kernel

private theorem box12112_27_gram519_run : box12112_27_gram518_left.bind (run row12112Orientation.signs 13 0x8196869291829271619892867283718391828632813261322130) = box12112_27_gram519_run0 :=
  box12112_27_gram519_run0_eq

def box12112_27_gram519 : Tree 12 := .close 13 0x8196869291829271619892867283718391828632813261322130
private theorem box12112_27_gram519_checked : box12112_27_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram519_run (by decide +kernel)

private def box12112_27_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram518_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_27_gram520_run0 : Option (Grid 12) := box12112_27_gram520_run0Rows.map Grid.ofRows
private theorem box12112_27_gram520_run0_eq : (box12112_27_gram518_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_27_gram520_run0 := by decide +kernel

private theorem box12112_27_gram520_run : box12112_27_gram518_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_27_gram520_run0 :=
  box12112_27_gram520_run0_eq

def box12112_27_gram520 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_27_gram520_checked : box12112_27_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram520_run (by decide +kernel)

def box12112_27_gram518 : Tree 12 := .split 4 0x8173713292867283 2 3 (83687313733742) box12112_27_gram519 box12112_27_gram520
private theorem box12112_27_gram518_checked : box12112_27_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram516_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram518_run box12112_27_gram518_left_eq box12112_27_gram518_right_eq box12112_27_gram519_checked box12112_27_gram520_checked

def box12112_27_gram516 : Tree 12 := .split 5 0x86737263936286326532 2 8 (-107299416468304) box12112_27_gram517 box12112_27_gram518
private theorem box12112_27_gram516_checked : box12112_27_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram516_run box12112_27_gram516_left_eq box12112_27_gram516_right_eq box12112_27_gram517_checked box12112_27_gram518_checked

private def box12112_27_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram515_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_27_gram521_run0 : Option (Grid 12) := box12112_27_gram521_run0Rows.map Grid.ofRows
private theorem box12112_27_gram521_run0_eq : (box12112_27_gram515_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_27_gram521_run0 := by decide +kernel

private theorem box12112_27_gram521_run : box12112_27_gram515_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_27_gram521_run0 :=
  box12112_27_gram521_run0_eq

private def box12112_27_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram521_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram521_left : Option (Grid 12) := box12112_27_gram521_leftRows.map Grid.ofRows
private theorem box12112_27_gram521_left_eq : splitChild? row12112Orientation.signs box12112_27_gram521_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram521_left := by decide +kernel

private def box12112_27_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram521_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram521_right : Option (Grid 12) := box12112_27_gram521_rightRows.map Grid.ofRows
private theorem box12112_27_gram521_right_eq : splitChild? row12112Orientation.signs box12112_27_gram521_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram521_right := by decide +kernel

private def box12112_27_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram521_left.bind (run row12112Orientation.signs 16 0x8196918381638692938293628632829692868692927192867283918386328132))).map Grid.toRows)
private def box12112_27_gram522_run0 : Option (Grid 12) := box12112_27_gram522_run0Rows.map Grid.ofRows
private theorem box12112_27_gram522_run0_eq : (box12112_27_gram521_left.bind (run row12112Orientation.signs 16 0x8196918381638692938293628632829692868692927192867283918386328132)) = box12112_27_gram522_run0 := by decide +kernel

private theorem box12112_27_gram522_run : box12112_27_gram521_left.bind (run row12112Orientation.signs 16 0x8196918381638692938293628632829692868692927192867283918386328132) = box12112_27_gram522_run0 :=
  box12112_27_gram522_run0_eq

def box12112_27_gram522 : Tree 12 := .close 16 0x8196918381638692938293628632829692868692927192867283918386328132
private theorem box12112_27_gram522_checked : box12112_27_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram522_run (by decide +kernel)

private theorem box12112_27_gram523_run : box12112_27_gram521_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram521_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram521_right

private def box12112_27_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram521_right 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram523_left : Option (Grid 12) := box12112_27_gram523_leftRows.map Grid.ofRows
private theorem box12112_27_gram523_left_eq : splitChild? row12112Orientation.signs box12112_27_gram521_right 0 0 2 3 (83687313733742) false = box12112_27_gram523_left := by decide +kernel

private def box12112_27_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram521_right 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram523_right : Option (Grid 12) := box12112_27_gram523_rightRows.map Grid.ofRows
private theorem box12112_27_gram523_right_eq : splitChild? row12112Orientation.signs box12112_27_gram521_right 0 0 2 3 (83687313733742) true = box12112_27_gram523_right := by decide +kernel

private def box12112_27_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram523_left.bind (run row12112Orientation.signs 31 0x8491846186908196908691829082905280329271907192868063863281327132703250327283918353829362906286528152653281326132513260322130))).map Grid.toRows)
private def box12112_27_gram524_run0 : Option (Grid 12) := box12112_27_gram524_run0Rows.map Grid.ofRows
private theorem box12112_27_gram524_run0_eq : (box12112_27_gram523_left.bind (run row12112Orientation.signs 31 0x8491846186908196908691829082905280329271907192868063863281327132703250327283918353829362906286528152653281326132513260322130)) = box12112_27_gram524_run0 := by decide +kernel

private theorem box12112_27_gram524_run : box12112_27_gram523_left.bind (run row12112Orientation.signs 31 0x8491846186908196908691829082905280329271907192868063863281327132703250327283918353829362906286528152653281326132513260322130) = box12112_27_gram524_run0 :=
  box12112_27_gram524_run0_eq

def box12112_27_gram524 : Tree 12 := .close 31 0x8491846186908196908691829082905280329271907192868063863281327132703250327283918353829362906286528152653281326132513260322130
private theorem box12112_27_gram524_checked : box12112_27_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram523_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram524_run (by decide +kernel)

private def box12112_27_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram523_right.bind (run row12112Orientation.signs 16 0x9286869286329271829692868673763271329271728391837263863281322130))).map Grid.toRows)
private def box12112_27_gram525_run0 : Option (Grid 12) := box12112_27_gram525_run0Rows.map Grid.ofRows
private theorem box12112_27_gram525_run0_eq : (box12112_27_gram523_right.bind (run row12112Orientation.signs 16 0x9286869286329271829692868673763271329271728391837263863281322130)) = box12112_27_gram525_run0 := by decide +kernel

private theorem box12112_27_gram525_run : box12112_27_gram523_right.bind (run row12112Orientation.signs 16 0x9286869286329271829692868673763271329271728391837263863281322130) = box12112_27_gram525_run0 :=
  box12112_27_gram525_run0_eq

def box12112_27_gram525 : Tree 12 := .close 16 0x9286869286329271829692868673763271329271728391837263863281322130
private theorem box12112_27_gram525_checked : box12112_27_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram523_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram525_run (by decide +kernel)

def box12112_27_gram523 : Tree 12 := .split 0 0x0 2 3 (83687313733742) box12112_27_gram524 box12112_27_gram525
private theorem box12112_27_gram523_checked : box12112_27_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram521_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram523_run box12112_27_gram523_left_eq box12112_27_gram523_right_eq box12112_27_gram524_checked box12112_27_gram525_checked

def box12112_27_gram521 : Tree 12 := .split 3 0x867393626132 2 8 (-107299416468304) box12112_27_gram522 box12112_27_gram523
private theorem box12112_27_gram521_checked : box12112_27_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram521_run box12112_27_gram521_left_eq box12112_27_gram521_right_eq box12112_27_gram522_checked box12112_27_gram523_checked

def box12112_27_gram515 : Tree 12 := .split 3 0x927172832130 3 6 (-14799633971490) box12112_27_gram516 box12112_27_gram521
private theorem box12112_27_gram515_checked : box12112_27_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram499_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram515_run box12112_27_gram515_left_eq box12112_27_gram515_right_eq box12112_27_gram516_checked box12112_27_gram521_checked

def box12112_27_gram499 : Tree 12 := .split 0 0x0 2 3 (75764852448665) box12112_27_gram500 box12112_27_gram515
private theorem box12112_27_gram499_checked : box12112_27_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram498_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram499_run box12112_27_gram499_left_eq box12112_27_gram499_right_eq box12112_27_gram500_checked box12112_27_gram515_checked

private def box12112_27_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram498_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram526_run0 : Option (Grid 12) := box12112_27_gram526_run0Rows.map Grid.ofRows
private theorem box12112_27_gram526_run0_eq : (box12112_27_gram498_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram526_run0 := by decide +kernel

private theorem box12112_27_gram526_run : box12112_27_gram498_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram526_run0 :=
  box12112_27_gram526_run0_eq

private def box12112_27_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram526_run0 0 0 2 3 (75764852448665) false).map Grid.toRows)
private def box12112_27_gram526_left : Option (Grid 12) := box12112_27_gram526_leftRows.map Grid.ofRows
private theorem box12112_27_gram526_left_eq : splitChild? row12112Orientation.signs box12112_27_gram526_run0 0 0 2 3 (75764852448665) false = box12112_27_gram526_left := by decide +kernel

private def box12112_27_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram526_run0 0 0 2 3 (75764852448665) true).map Grid.toRows)
private def box12112_27_gram526_right : Option (Grid 12) := box12112_27_gram526_rightRows.map Grid.ofRows
private theorem box12112_27_gram526_right_eq : splitChild? row12112Orientation.signs box12112_27_gram526_run0 0 0 2 3 (75764852448665) true = box12112_27_gram526_right := by decide +kernel

private def box12112_27_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram526_left.bind (run row12112Orientation.signs 12 0xb372b263b2767683863242107283b1628652653281322130))).map Grid.toRows)
private def box12112_27_gram527_run0 : Option (Grid 12) := box12112_27_gram527_run0Rows.map Grid.ofRows
private theorem box12112_27_gram527_run0_eq : (box12112_27_gram526_left.bind (run row12112Orientation.signs 12 0xb372b263b2767683863242107283b1628652653281322130)) = box12112_27_gram527_run0 := by decide +kernel

private theorem box12112_27_gram527_run : box12112_27_gram526_left.bind (run row12112Orientation.signs 12 0xb372b263b2767683863242107283b1628652653281322130) = box12112_27_gram527_run0 :=
  box12112_27_gram527_run0_eq

private def box12112_27_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram527_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram527_left : Option (Grid 12) := box12112_27_gram527_leftRows.map Grid.ofRows
private theorem box12112_27_gram527_left_eq : splitChild? row12112Orientation.signs box12112_27_gram527_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram527_left := by decide +kernel

private def box12112_27_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram527_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram527_right : Option (Grid 12) := box12112_27_gram527_rightRows.map Grid.ofRows
private theorem box12112_27_gram527_right_eq : splitChild? row12112Orientation.signs box12112_27_gram527_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram527_right := by decide +kernel

private def box12112_27_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram527_left.bind (run row12112Orientation.signs 32 0xb387b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532))).map Grid.toRows)
private def box12112_27_gram528_run0 : Option (Grid 12) := box12112_27_gram528_run0Rows.map Grid.ofRows
private theorem box12112_27_gram528_run0_eq : (box12112_27_gram527_left.bind (run row12112Orientation.signs 32 0xb387b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532)) = box12112_27_gram528_run0 := by decide +kernel

private def box12112_27_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram528_run0.bind (run row12112Orientation.signs 3 0xb387b263b832))).map Grid.toRows)
private def box12112_27_gram528_run32 : Option (Grid 12) := box12112_27_gram528_run32Rows.map Grid.ofRows
private theorem box12112_27_gram528_run32_eq : (box12112_27_gram528_run0.bind (run row12112Orientation.signs 3 0xb387b263b832)) = box12112_27_gram528_run32 := by decide +kernel

private theorem box12112_27_gram528_run : box12112_27_gram527_left.bind (run row12112Orientation.signs 35 0xb387b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532) = box12112_27_gram528_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb387b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532 box12112_27_gram528_run0_eq (box12112_27_gram528_run32_eq)

private def box12112_27_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram528_run32 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram528_left : Option (Grid 12) := box12112_27_gram528_leftRows.map Grid.ofRows
private theorem box12112_27_gram528_left_eq : splitChild? row12112Orientation.signs box12112_27_gram528_run32 0 0 2 8 (-84708178831133) false = box12112_27_gram528_left := by decide +kernel

private def box12112_27_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram528_run32 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram528_right : Option (Grid 12) := box12112_27_gram528_rightRows.map Grid.ofRows
private theorem box12112_27_gram528_right_eq : splitChild? row12112Orientation.signs box12112_27_gram528_run32 0 0 2 8 (-84708178831133) true = box12112_27_gram528_right := by decide +kernel

private def box12112_27_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram528_left.bind (run row12112Orientation.signs 32 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26365825382b832))).map Grid.toRows)
private def box12112_27_gram529_run0 : Option (Grid 12) := box12112_27_gram529_run0Rows.map Grid.ofRows
private theorem box12112_27_gram529_run0_eq : (box12112_27_gram528_left.bind (run row12112Orientation.signs 32 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26365825382b832)) = box12112_27_gram529_run0 := by decide +kernel

private def box12112_27_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram529_run0.bind (run row12112Orientation.signs 24 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_27_gram529_run32 : Option (Grid 12) := box12112_27_gram529_run32Rows.map Grid.ofRows
private theorem box12112_27_gram529_run32_eq : (box12112_27_gram529_run0.bind (run row12112Orientation.signs 24 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873)) = box12112_27_gram529_run32 := by decide +kernel

private theorem box12112_27_gram529_run : box12112_27_gram528_left.bind (run row12112Orientation.signs 56 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26365825382b832) = box12112_27_gram529_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26365825382b832 box12112_27_gram529_run0_eq (box12112_27_gram529_run32_eq)

private def box12112_27_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram529_run32 0 0 2 3 (67842391163588) false).map Grid.toRows)
private def box12112_27_gram529_left : Option (Grid 12) := box12112_27_gram529_leftRows.map Grid.ofRows
private theorem box12112_27_gram529_left_eq : splitChild? row12112Orientation.signs box12112_27_gram529_run32 0 0 2 3 (67842391163588) false = box12112_27_gram529_left := by decide +kernel

private def box12112_27_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram529_run32 0 0 2 3 (67842391163588) true).map Grid.toRows)
private def box12112_27_gram529_right : Option (Grid 12) := box12112_27_gram529_rightRows.map Grid.ofRows
private theorem box12112_27_gram529_right_eq : splitChild? row12112Orientation.signs box12112_27_gram529_run32 0 0 2 3 (67842391163588) true = box12112_27_gram529_right := by decide +kernel

private def box12112_27_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram529_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b5636582538291825182a1528632b132813251322130))).map Grid.toRows)
private def box12112_27_gram530_run0 : Option (Grid 12) := box12112_27_gram530_run0Rows.map Grid.ofRows
private theorem box12112_27_gram530_run0_eq : (box12112_27_gram529_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b5636582538291825182a1528632b132813251322130)) = box12112_27_gram530_run0 := by decide +kernel

private theorem box12112_27_gram530_run : box12112_27_gram529_left.bind (run row12112Orientation.signs 16 0x825151baa1b5b1a5a194b5636582538291825182a1528632b132813251322130) = box12112_27_gram530_run0 :=
  box12112_27_gram530_run0_eq

def box12112_27_gram530 : Tree 12 := .close 16 0x825151baa1b5b1a5a194b5636582538291825182a1528632b132813251322130
private theorem box12112_27_gram530_checked : box12112_27_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram529_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram530_run (by decide +kernel)

private def box12112_27_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram529_right.bind (run row12112Orientation.signs 22 0x815353825182815281328251532151bab1a5a194b5636582538291825182a15286326532b132813251322130))).map Grid.toRows)
private def box12112_27_gram531_run0 : Option (Grid 12) := box12112_27_gram531_run0Rows.map Grid.ofRows
private theorem box12112_27_gram531_run0_eq : (box12112_27_gram529_right.bind (run row12112Orientation.signs 22 0x815353825182815281328251532151bab1a5a194b5636582538291825182a15286326532b132813251322130)) = box12112_27_gram531_run0 := by decide +kernel

private theorem box12112_27_gram531_run : box12112_27_gram529_right.bind (run row12112Orientation.signs 22 0x815353825182815281328251532151bab1a5a194b5636582538291825182a15286326532b132813251322130) = box12112_27_gram531_run0 :=
  box12112_27_gram531_run0_eq

def box12112_27_gram531 : Tree 12 := .close 22 0x815353825182815281328251532151bab1a5a194b5636582538291825182a15286326532b132813251322130
private theorem box12112_27_gram531_checked : box12112_27_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram529_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram531_run (by decide +kernel)

def box12112_27_gram529 : Tree 12 := .split 56 0xb3879286a285b8738673b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b26365825382b832 2 3 (67842391163588) box12112_27_gram530 box12112_27_gram531
private theorem box12112_27_gram529_checked : box12112_27_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram529_run box12112_27_gram529_left_eq box12112_27_gram529_right_eq box12112_27_gram530_checked box12112_27_gram531_checked

private def box12112_27_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram528_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632))).map Grid.toRows)
private def box12112_27_gram532_run0 : Option (Grid 12) := box12112_27_gram532_run0Rows.map Grid.ofRows
private theorem box12112_27_gram532_run0_eq : (box12112_27_gram528_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632)) = box12112_27_gram532_run0 := by decide +kernel

private theorem box12112_27_gram532_run : box12112_27_gram528_right.bind (run row12112Orientation.signs 6 0x819491828421928642858632) = box12112_27_gram532_run0 :=
  box12112_27_gram532_run0_eq

def box12112_27_gram532 : Tree 12 := .close 6 0x819491828421928642858632
private theorem box12112_27_gram532_checked : box12112_27_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram532_run (by decide +kernel)

def box12112_27_gram528 : Tree 12 := .split 35 0xb387b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532 2 8 (-84708178831133) box12112_27_gram529 box12112_27_gram532
private theorem box12112_27_gram528_checked : box12112_27_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram528_run box12112_27_gram528_left_eq box12112_27_gram528_right_eq box12112_27_gram529_checked box12112_27_gram532_checked

private def box12112_27_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram527_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132))).map Grid.toRows)
private def box12112_27_gram533_run0 : Option (Grid 12) := box12112_27_gram533_run0Rows.map Grid.ofRows
private theorem box12112_27_gram533_run0_eq : (box12112_27_gram527_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132)) = box12112_27_gram533_run0 := by decide +kernel

private theorem box12112_27_gram533_run : box12112_27_gram527_right.bind (run row12112Orientation.signs 8 0x43214398428593628461928686326132) = box12112_27_gram533_run0 :=
  box12112_27_gram533_run0_eq

def box12112_27_gram533 : Tree 12 := .close 8 0x43214398428593628461928686326132
private theorem box12112_27_gram533_checked : box12112_27_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram533_run (by decide +kernel)

def box12112_27_gram527 : Tree 12 := .split 12 0xb372b263b2767683863242107283b1628652653281322130 3 6 (-14799633971490) box12112_27_gram528 box12112_27_gram533
private theorem box12112_27_gram527_checked : box12112_27_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram526_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram527_run box12112_27_gram527_left_eq box12112_27_gram527_right_eq box12112_27_gram528_checked box12112_27_gram533_checked

private def box12112_27_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram526_right.bind (run row12112Orientation.signs 5 0x86526532421053822130))).map Grid.toRows)
private def box12112_27_gram534_run0 : Option (Grid 12) := box12112_27_gram534_run0Rows.map Grid.ofRows
private theorem box12112_27_gram534_run0_eq : (box12112_27_gram526_right.bind (run row12112Orientation.signs 5 0x86526532421053822130)) = box12112_27_gram534_run0 := by decide +kernel

private theorem box12112_27_gram534_run : box12112_27_gram526_right.bind (run row12112Orientation.signs 5 0x86526532421053822130) = box12112_27_gram534_run0 :=
  box12112_27_gram534_run0_eq

private def box12112_27_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram534_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram534_left : Option (Grid 12) := box12112_27_gram534_leftRows.map Grid.ofRows
private theorem box12112_27_gram534_left_eq : splitChild? row12112Orientation.signs box12112_27_gram534_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram534_left := by decide +kernel

private def box12112_27_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram534_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram534_right : Option (Grid 12) := box12112_27_gram534_rightRows.map Grid.ofRows
private theorem box12112_27_gram534_right_eq : splitChild? row12112Orientation.signs box12112_27_gram534_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram534_right := by decide +kernel

private theorem box12112_27_gram535_run : box12112_27_gram534_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram534_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram534_left

private def box12112_27_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram534_left 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram535_left : Option (Grid 12) := box12112_27_gram535_leftRows.map Grid.ofRows
private theorem box12112_27_gram535_left_eq : splitChild? row12112Orientation.signs box12112_27_gram534_left 0 0 2 8 (-84708178831133) false = box12112_27_gram535_left := by decide +kernel

private def box12112_27_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram534_left 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram535_right : Option (Grid 12) := box12112_27_gram535_rightRows.map Grid.ofRows
private theorem box12112_27_gram535_right_eq : splitChild? row12112Orientation.signs box12112_27_gram534_left 0 0 2 8 (-84708178831133) true = box12112_27_gram535_right := by decide +kernel

private def box12112_27_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram535_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_27_gram536_run0 : Option (Grid 12) := box12112_27_gram536_run0Rows.map Grid.ofRows
private theorem box12112_27_gram536_run0_eq : (box12112_27_gram535_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_27_gram536_run0 := by decide +kernel

private theorem box12112_27_gram536_run : box12112_27_gram535_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_27_gram536_run0 :=
  box12112_27_gram536_run0_eq

private def box12112_27_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram536_run0 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram536_left : Option (Grid 12) := box12112_27_gram536_leftRows.map Grid.ofRows
private theorem box12112_27_gram536_left_eq : splitChild? row12112Orientation.signs box12112_27_gram536_run0 0 0 2 3 (83687313733742) false = box12112_27_gram536_left := by decide +kernel

private def box12112_27_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram536_run0 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram536_right : Option (Grid 12) := box12112_27_gram536_rightRows.map Grid.ofRows
private theorem box12112_27_gram536_right_eq : splitChild? row12112Orientation.signs box12112_27_gram536_run0 0 0 2 3 (83687313733742) true = box12112_27_gram536_right := by decide +kernel

private def box12112_27_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram536_left.bind (run row12112Orientation.signs 8 0x91848491846191828632813261322130))).map Grid.toRows)
private def box12112_27_gram537_run0 : Option (Grid 12) := box12112_27_gram537_run0Rows.map Grid.ofRows
private theorem box12112_27_gram537_run0_eq : (box12112_27_gram536_left.bind (run row12112Orientation.signs 8 0x91848491846191828632813261322130)) = box12112_27_gram537_run0 := by decide +kernel

private theorem box12112_27_gram537_run : box12112_27_gram536_left.bind (run row12112Orientation.signs 8 0x91848491846191828632813261322130) = box12112_27_gram537_run0 :=
  box12112_27_gram537_run0_eq

def box12112_27_gram537 : Tree 12 := .close 8 0x91848491846191828632813261322130
private theorem box12112_27_gram537_checked : box12112_27_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram536_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram537_run (by decide +kernel)

private def box12112_27_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram536_right.bind (run row12112Orientation.signs 15 0x219881969286918686929271619892867283718391828632813261322130))).map Grid.toRows)
private def box12112_27_gram538_run0 : Option (Grid 12) := box12112_27_gram538_run0Rows.map Grid.ofRows
private theorem box12112_27_gram538_run0_eq : (box12112_27_gram536_right.bind (run row12112Orientation.signs 15 0x219881969286918686929271619892867283718391828632813261322130)) = box12112_27_gram538_run0 := by decide +kernel

private theorem box12112_27_gram538_run : box12112_27_gram536_right.bind (run row12112Orientation.signs 15 0x219881969286918686929271619892867283718391828632813261322130) = box12112_27_gram538_run0 :=
  box12112_27_gram538_run0_eq

def box12112_27_gram538 : Tree 12 := .close 15 0x219881969286918686929271619892867283718391828632813261322130
private theorem box12112_27_gram538_checked : box12112_27_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram538_run (by decide +kernel)

def box12112_27_gram536 : Tree 12 := .split 2 0x92868632 2 3 (83687313733742) box12112_27_gram537 box12112_27_gram538
private theorem box12112_27_gram536_checked : box12112_27_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram536_run box12112_27_gram536_left_eq box12112_27_gram536_right_eq box12112_27_gram537_checked box12112_27_gram538_checked

private def box12112_27_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram535_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_27_gram539_run0 : Option (Grid 12) := box12112_27_gram539_run0Rows.map Grid.ofRows
private theorem box12112_27_gram539_run0_eq : (box12112_27_gram535_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_27_gram539_run0 := by decide +kernel

private theorem box12112_27_gram539_run : box12112_27_gram535_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_27_gram539_run0 :=
  box12112_27_gram539_run0_eq

def box12112_27_gram539 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_27_gram539_checked : box12112_27_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram539_run (by decide +kernel)

def box12112_27_gram535 : Tree 12 := .split 0 0x0 2 8 (-84708178831133) box12112_27_gram536 box12112_27_gram539
private theorem box12112_27_gram535_checked : box12112_27_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram535_run box12112_27_gram535_left_eq box12112_27_gram535_right_eq box12112_27_gram536_checked box12112_27_gram539_checked

private theorem box12112_27_gram540_run : box12112_27_gram534_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram534_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram534_right

private def box12112_27_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram534_right 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram540_left : Option (Grid 12) := box12112_27_gram540_leftRows.map Grid.ofRows
private theorem box12112_27_gram540_left_eq : splitChild? row12112Orientation.signs box12112_27_gram534_right 0 0 2 8 (-84708178831133) false = box12112_27_gram540_left := by decide +kernel

private def box12112_27_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram534_right 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram540_right : Option (Grid 12) := box12112_27_gram540_rightRows.map Grid.ofRows
private theorem box12112_27_gram540_right_eq : splitChild? row12112Orientation.signs box12112_27_gram534_right 0 0 2 8 (-84708178831133) true = box12112_27_gram540_right := by decide +kernel

private def box12112_27_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram540_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram541_run0 : Option (Grid 12) := box12112_27_gram541_run0Rows.map Grid.ofRows
private theorem box12112_27_gram541_run0_eq : (box12112_27_gram540_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram541_run0 := by decide +kernel

private theorem box12112_27_gram541_run : box12112_27_gram540_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram541_run0 :=
  box12112_27_gram541_run0_eq

private def box12112_27_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram541_run0 0 0 2 3 (83687313733742) false).map Grid.toRows)
private def box12112_27_gram541_left : Option (Grid 12) := box12112_27_gram541_leftRows.map Grid.ofRows
private theorem box12112_27_gram541_left_eq : splitChild? row12112Orientation.signs box12112_27_gram541_run0 0 0 2 3 (83687313733742) false = box12112_27_gram541_left := by decide +kernel

private def box12112_27_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram541_run0 0 0 2 3 (83687313733742) true).map Grid.toRows)
private def box12112_27_gram541_right : Option (Grid 12) := box12112_27_gram541_rightRows.map Grid.ofRows
private theorem box12112_27_gram541_right_eq : splitChild? row12112Orientation.signs box12112_27_gram541_run0 0 0 2 3 (83687313733742) true = box12112_27_gram541_right := by decide +kernel

private def box12112_27_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram541_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132))).map Grid.toRows)
private def box12112_27_gram542_run0 : Option (Grid 12) := box12112_27_gram542_run0Rows.map Grid.ofRows
private theorem box12112_27_gram542_run0_eq : (box12112_27_gram541_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132)) = box12112_27_gram542_run0 := by decide +kernel

private theorem box12112_27_gram542_run : box12112_27_gram541_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132) = box12112_27_gram542_run0 :=
  box12112_27_gram542_run0_eq

def box12112_27_gram542 : Tree 12 := .close 11 0x61949184648384534381846153829182863281326132
private theorem box12112_27_gram542_checked : box12112_27_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram541_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram542_run (by decide +kernel)

private def box12112_27_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram541_right.bind (run row12112Orientation.signs 29 0x86418431432186906480431090868453908290525032927190714031902143104210928672835382918286328132613280327032603240212130))).map Grid.toRows)
private def box12112_27_gram543_run0 : Option (Grid 12) := box12112_27_gram543_run0Rows.map Grid.ofRows
private theorem box12112_27_gram543_run0_eq : (box12112_27_gram541_right.bind (run row12112Orientation.signs 29 0x86418431432186906480431090868453908290525032927190714031902143104210928672835382918286328132613280327032603240212130)) = box12112_27_gram543_run0 := by decide +kernel

private theorem box12112_27_gram543_run : box12112_27_gram541_right.bind (run row12112Orientation.signs 29 0x86418431432186906480431090868453908290525032927190714031902143104210928672835382918286328132613280327032603240212130) = box12112_27_gram543_run0 :=
  box12112_27_gram543_run0_eq

def box12112_27_gram543 : Tree 12 := .close 29 0x86418431432186906480431090868453908290525032927190714031902143104210928672835382918286328132613280327032603240212130
private theorem box12112_27_gram543_checked : box12112_27_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram541_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram543_run (by decide +kernel)

def box12112_27_gram541 : Tree 12 := .split 1 0x7283 2 3 (83687313733742) box12112_27_gram542 box12112_27_gram543
private theorem box12112_27_gram541_checked : box12112_27_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram540_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram541_run box12112_27_gram541_left_eq box12112_27_gram541_right_eq box12112_27_gram542_checked box12112_27_gram543_checked

private def box12112_27_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram540_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_27_gram544_run0 : Option (Grid 12) := box12112_27_gram544_run0Rows.map Grid.ofRows
private theorem box12112_27_gram544_run0_eq : (box12112_27_gram540_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_27_gram544_run0 := by decide +kernel

private theorem box12112_27_gram544_run : box12112_27_gram540_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_27_gram544_run0 :=
  box12112_27_gram544_run0_eq

def box12112_27_gram544 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_27_gram544_checked : box12112_27_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram544_run (by decide +kernel)

def box12112_27_gram540 : Tree 12 := .split 0 0x0 2 8 (-84708178831133) box12112_27_gram541 box12112_27_gram544
private theorem box12112_27_gram540_checked : box12112_27_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram534_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram540_run box12112_27_gram540_left_eq box12112_27_gram540_right_eq box12112_27_gram541_checked box12112_27_gram544_checked

def box12112_27_gram534 : Tree 12 := .split 5 0x86526532421053822130 3 6 (-14799633971490) box12112_27_gram535 box12112_27_gram540
private theorem box12112_27_gram534_checked : box12112_27_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram526_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram534_run box12112_27_gram534_left_eq box12112_27_gram534_right_eq box12112_27_gram535_checked box12112_27_gram540_checked

def box12112_27_gram526 : Tree 12 := .split 1 0x4285 2 3 (75764852448665) box12112_27_gram527 box12112_27_gram534
private theorem box12112_27_gram526_checked : box12112_27_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram498_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram526_run box12112_27_gram526_left_eq box12112_27_gram526_right_eq box12112_27_gram527_checked box12112_27_gram534_checked

def box12112_27_gram498 : Tree 12 := .split 4 0x5120726350636532 2 8 (-96003797649718) box12112_27_gram499 box12112_27_gram526
theorem box12112_27_gram498_checked : box12112_27_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram497_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram498_run box12112_27_gram498_left_eq box12112_27_gram498_right_eq box12112_27_gram499_checked box12112_27_gram526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
