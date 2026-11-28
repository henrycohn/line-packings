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
private theorem box12112_31_gram346_run : box12112_31_gram292_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram292_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram292_right

private def box12112_31_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram292_right 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram346_left : Option (Grid 12) := box12112_31_gram346_leftRows.map Grid.ofRows
private theorem box12112_31_gram346_left_eq : splitChild? row12112Orientation.signs box12112_31_gram292_right 0 0 2 3 (42237112476109) false = box12112_31_gram346_left := by decide +kernel

private def box12112_31_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram292_right 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram346_right : Option (Grid 12) := box12112_31_gram346_rightRows.map Grid.ofRows
private theorem box12112_31_gram346_right_eq : splitChild? row12112Orientation.signs box12112_31_gram292_right 0 0 2 3 (42237112476109) true = box12112_31_gram346_right := by decide +kernel

private def box12112_31_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram346_left.bind (run row12112Orientation.signs 11 0xb372b263b37272837263b1657683b263865265322130))).map Grid.toRows)
private def box12112_31_gram347_run0 : Option (Grid 12) := box12112_31_gram347_run0Rows.map Grid.ofRows
private theorem box12112_31_gram347_run0_eq : (box12112_31_gram346_left.bind (run row12112Orientation.signs 11 0xb372b263b37272837263b1657683b263865265322130)) = box12112_31_gram347_run0 := by decide +kernel

private theorem box12112_31_gram347_run : box12112_31_gram346_left.bind (run row12112Orientation.signs 11 0xb372b263b37272837263b1657683b263865265322130) = box12112_31_gram347_run0 :=
  box12112_31_gram347_run0_eq

private def box12112_31_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram347_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram347_left : Option (Grid 12) := box12112_31_gram347_leftRows.map Grid.ofRows
private theorem box12112_31_gram347_left_eq : splitChild? row12112Orientation.signs box12112_31_gram347_run0 0 0 3 6 (10520234941155) false = box12112_31_gram347_left := by decide +kernel

private def box12112_31_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram347_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram347_right : Option (Grid 12) := box12112_31_gram347_rightRows.map Grid.ofRows
private theorem box12112_31_gram347_right_eq : splitChild? row12112Orientation.signs box12112_31_gram347_run0 0 0 3 6 (10520234941155) true = box12112_31_gram347_right := by decide +kernel

private def box12112_31_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram347_left.bind (run row12112Orientation.signs 5 0xa3b6b2638163a6536132))).map Grid.toRows)
private def box12112_31_gram348_run0 : Option (Grid 12) := box12112_31_gram348_run0Rows.map Grid.ofRows
private theorem box12112_31_gram348_run0_eq : (box12112_31_gram347_left.bind (run row12112Orientation.signs 5 0xa3b6b2638163a6536132)) = box12112_31_gram348_run0 := by decide +kernel

private theorem box12112_31_gram348_run : box12112_31_gram347_left.bind (run row12112Orientation.signs 5 0xa3b6b2638163a6536132) = box12112_31_gram348_run0 :=
  box12112_31_gram348_run0_eq

private def box12112_31_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram348_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram348_left : Option (Grid 12) := box12112_31_gram348_leftRows.map Grid.ofRows
private theorem box12112_31_gram348_left_eq : splitChild? row12112Orientation.signs box12112_31_gram348_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram348_left := by decide +kernel

private def box12112_31_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram348_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram348_right : Option (Grid 12) := box12112_31_gram348_rightRows.map Grid.ofRows
private theorem box12112_31_gram348_right_eq : splitChild? row12112Orientation.signs box12112_31_gram348_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram348_right := by decide +kernel

private def box12112_31_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram348_left.bind (run row12112Orientation.signs 12 0xa253a3b5b563b37265325386b263b3726532538672838632))).map Grid.toRows)
private def box12112_31_gram349_run0 : Option (Grid 12) := box12112_31_gram349_run0Rows.map Grid.ofRows
private theorem box12112_31_gram349_run0_eq : (box12112_31_gram348_left.bind (run row12112Orientation.signs 12 0xa253a3b5b563b37265325386b263b3726532538672838632)) = box12112_31_gram349_run0 := by decide +kernel

private theorem box12112_31_gram349_run : box12112_31_gram348_left.bind (run row12112Orientation.signs 12 0xa253a3b5b563b37265325386b263b3726532538672838632) = box12112_31_gram349_run0 :=
  box12112_31_gram349_run0_eq

private def box12112_31_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram349_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram349_left : Option (Grid 12) := box12112_31_gram349_leftRows.map Grid.ofRows
private theorem box12112_31_gram349_left_eq : splitChild? row12112Orientation.signs box12112_31_gram349_run0 0 0 2 3 (36331608302049) false = box12112_31_gram349_left := by decide +kernel

private def box12112_31_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram349_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram349_right : Option (Grid 12) := box12112_31_gram349_rightRows.map Grid.ofRows
private theorem box12112_31_gram349_right_eq : splitChild? row12112Orientation.signs box12112_31_gram349_run0 0 0 2 3 (36331608302049) true = box12112_31_gram349_right := by decide +kernel

private def box12112_31_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram349_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5a152b832b532b132813251322130))).map Grid.toRows)
private def box12112_31_gram350_run0 : Option (Grid 12) := box12112_31_gram350_run0Rows.map Grid.ofRows
private theorem box12112_31_gram350_run0_eq : (box12112_31_gram349_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5a152b832b532b132813251322130)) = box12112_31_gram350_run0 := by decide +kernel

private theorem box12112_31_gram350_run : box12112_31_gram349_left.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5a152b832b532b132813251322130) = box12112_31_gram350_run0 :=
  box12112_31_gram350_run0_eq

def box12112_31_gram350 : Tree 12 := .close 10 0x51baa1b8a8b5a152b832b532b132813251322130
private theorem box12112_31_gram350_checked : box12112_31_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram349_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram350_run (by decide +kernel)

private def box12112_31_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram349_right.bind (run row12112Orientation.signs 7 0xb1a5b563a1526532b13251322130))).map Grid.toRows)
private def box12112_31_gram351_run0 : Option (Grid 12) := box12112_31_gram351_run0Rows.map Grid.ofRows
private theorem box12112_31_gram351_run0_eq : (box12112_31_gram349_right.bind (run row12112Orientation.signs 7 0xb1a5b563a1526532b13251322130)) = box12112_31_gram351_run0 := by decide +kernel

private theorem box12112_31_gram351_run : box12112_31_gram349_right.bind (run row12112Orientation.signs 7 0xb1a5b563a1526532b13251322130) = box12112_31_gram351_run0 :=
  box12112_31_gram351_run0_eq

def box12112_31_gram351 : Tree 12 := .close 7 0xb1a5b563a1526532b13251322130
private theorem box12112_31_gram351_checked : box12112_31_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram349_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram351_run (by decide +kernel)

def box12112_31_gram349 : Tree 12 := .split 12 0xa253a3b5b563b37265325386b263b3726532538672838632 2 3 (36331608302049) box12112_31_gram350 box12112_31_gram351
private theorem box12112_31_gram349_checked : box12112_31_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram349_run box12112_31_gram349_left_eq box12112_31_gram349_right_eq box12112_31_gram350_checked box12112_31_gram351_checked

private def box12112_31_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram348_right.bind (run row12112Orientation.signs 21 0x51baa1b8b1a5b873b5635163b3726532b1325386a186a8b57283b873b563a6535382b372b83286328132))).map Grid.toRows)
private def box12112_31_gram352_run0 : Option (Grid 12) := box12112_31_gram352_run0Rows.map Grid.ofRows
private theorem box12112_31_gram352_run0_eq : (box12112_31_gram348_right.bind (run row12112Orientation.signs 21 0x51baa1b8b1a5b873b5635163b3726532b1325386a186a8b57283b873b563a6535382b372b83286328132)) = box12112_31_gram352_run0 := by decide +kernel

private theorem box12112_31_gram352_run : box12112_31_gram348_right.bind (run row12112Orientation.signs 21 0x51baa1b8b1a5b873b5635163b3726532b1325386a186a8b57283b873b563a6535382b372b83286328132) = box12112_31_gram352_run0 :=
  box12112_31_gram352_run0_eq

def box12112_31_gram352 : Tree 12 := .close 21 0x51baa1b8b1a5b873b5635163b3726532b1325386a186a8b57283b873b563a6535382b372b83286328132
private theorem box12112_31_gram352_checked : box12112_31_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram352_run (by decide +kernel)

def box12112_31_gram348 : Tree 12 := .split 5 0xa3b6b2638163a6536132 2 8 (-131267027983806) box12112_31_gram349 box12112_31_gram352
private theorem box12112_31_gram348_checked : box12112_31_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram348_run box12112_31_gram348_left_eq box12112_31_gram348_right_eq box12112_31_gram349_checked box12112_31_gram352_checked

private def box12112_31_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram347_right.bind (run row12112Orientation.signs 18 0xb372653251325386a3b5b563b263b372653253866532a3b65386b2638163516386326132))).map Grid.toRows)
private def box12112_31_gram353_run0 : Option (Grid 12) := box12112_31_gram353_run0Rows.map Grid.ofRows
private theorem box12112_31_gram353_run0_eq : (box12112_31_gram347_right.bind (run row12112Orientation.signs 18 0xb372653251325386a3b5b563b263b372653253866532a3b65386b2638163516386326132)) = box12112_31_gram353_run0 := by decide +kernel

private theorem box12112_31_gram353_run : box12112_31_gram347_right.bind (run row12112Orientation.signs 18 0xb372653251325386a3b5b563b263b372653253866532a3b65386b2638163516386326132) = box12112_31_gram353_run0 :=
  box12112_31_gram353_run0_eq

private def box12112_31_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram353_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram353_left : Option (Grid 12) := box12112_31_gram353_leftRows.map Grid.ofRows
private theorem box12112_31_gram353_left_eq : splitChild? row12112Orientation.signs box12112_31_gram353_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram353_left := by decide +kernel

private def box12112_31_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram353_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram353_right : Option (Grid 12) := box12112_31_gram353_rightRows.map Grid.ofRows
private theorem box12112_31_gram353_right_eq : splitChild? row12112Orientation.signs box12112_31_gram353_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram353_right := by decide +kernel

private def box12112_31_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram353_left.bind (run row12112Orientation.signs 27 0x325151baa1b8a186a8b5b1a5b873b563a653b372b132a186a8b5a3b5b873b563b263a653b372b832a3b5b563b263b3727283b2638132))).map Grid.toRows)
private def box12112_31_gram354_run0 : Option (Grid 12) := box12112_31_gram354_run0Rows.map Grid.ofRows
private theorem box12112_31_gram354_run0_eq : (box12112_31_gram353_left.bind (run row12112Orientation.signs 27 0x325151baa1b8a186a8b5b1a5b873b563a653b372b132a186a8b5a3b5b873b563b263a653b372b832a3b5b563b263b3727283b2638132)) = box12112_31_gram354_run0 := by decide +kernel

private theorem box12112_31_gram354_run : box12112_31_gram353_left.bind (run row12112Orientation.signs 27 0x325151baa1b8a186a8b5b1a5b873b563a653b372b132a186a8b5a3b5b873b563b263a653b372b832a3b5b563b263b3727283b2638132) = box12112_31_gram354_run0 :=
  box12112_31_gram354_run0_eq

def box12112_31_gram354 : Tree 12 := .close 27 0x325151baa1b8a186a8b5b1a5b873b563a653b372b132a186a8b5a3b5b873b563b263a653b372b832a3b5b563b263b3727283b2638132
private theorem box12112_31_gram354_checked : box12112_31_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram354_run (by decide +kernel)

private def box12112_31_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram353_right.bind (run row12112Orientation.signs 12 0x51baa186a8b5b873b5635163a6535382b8328632b1328132))).map Grid.toRows)
private def box12112_31_gram355_run0 : Option (Grid 12) := box12112_31_gram355_run0Rows.map Grid.ofRows
private theorem box12112_31_gram355_run0_eq : (box12112_31_gram353_right.bind (run row12112Orientation.signs 12 0x51baa186a8b5b873b5635163a6535382b8328632b1328132)) = box12112_31_gram355_run0 := by decide +kernel

private theorem box12112_31_gram355_run : box12112_31_gram353_right.bind (run row12112Orientation.signs 12 0x51baa186a8b5b873b5635163a6535382b8328632b1328132) = box12112_31_gram355_run0 :=
  box12112_31_gram355_run0_eq

def box12112_31_gram355 : Tree 12 := .close 12 0x51baa186a8b5b873b5635163a6535382b8328632b1328132
private theorem box12112_31_gram355_checked : box12112_31_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram355_run (by decide +kernel)

def box12112_31_gram353 : Tree 12 := .split 18 0xb372653251325386a3b5b563b263b372653253866532a3b65386b2638163516386326132 2 8 (-131267027983806) box12112_31_gram354 box12112_31_gram355
private theorem box12112_31_gram353_checked : box12112_31_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram353_run box12112_31_gram353_left_eq box12112_31_gram353_right_eq box12112_31_gram354_checked box12112_31_gram355_checked

def box12112_31_gram347 : Tree 12 := .split 11 0xb372b263b37272837263b1657683b263865265322130 3 6 (10520234941155) box12112_31_gram348 box12112_31_gram353
private theorem box12112_31_gram347_checked : box12112_31_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram347_run box12112_31_gram347_left_eq box12112_31_gram347_right_eq box12112_31_gram348_checked box12112_31_gram353_checked

private def box12112_31_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram346_right.bind (run row12112Orientation.signs 2 0x86522130))).map Grid.toRows)
private def box12112_31_gram356_run0 : Option (Grid 12) := box12112_31_gram356_run0Rows.map Grid.ofRows
private theorem box12112_31_gram356_run0_eq : (box12112_31_gram346_right.bind (run row12112Orientation.signs 2 0x86522130)) = box12112_31_gram356_run0 := by decide +kernel

private theorem box12112_31_gram356_run : box12112_31_gram346_right.bind (run row12112Orientation.signs 2 0x86522130) = box12112_31_gram356_run0 :=
  box12112_31_gram356_run0_eq

private def box12112_31_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram356_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram356_left : Option (Grid 12) := box12112_31_gram356_leftRows.map Grid.ofRows
private theorem box12112_31_gram356_left_eq : splitChild? row12112Orientation.signs box12112_31_gram356_run0 0 0 3 6 (10520234941155) false = box12112_31_gram356_left := by decide +kernel

private def box12112_31_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram356_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram356_right : Option (Grid 12) := box12112_31_gram356_rightRows.map Grid.ofRows
private theorem box12112_31_gram356_right_eq : splitChild? row12112Orientation.signs box12112_31_gram356_run0 0 0 3 6 (10520234941155) true = box12112_31_gram356_right := by decide +kernel

private def box12112_31_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram356_left.bind (run row12112Orientation.signs 2 0x72636132))).map Grid.toRows)
private def box12112_31_gram357_run0 : Option (Grid 12) := box12112_31_gram357_run0Rows.map Grid.ofRows
private theorem box12112_31_gram357_run0_eq : (box12112_31_gram356_left.bind (run row12112Orientation.signs 2 0x72636132)) = box12112_31_gram357_run0 := by decide +kernel

private theorem box12112_31_gram357_run : box12112_31_gram356_left.bind (run row12112Orientation.signs 2 0x72636132) = box12112_31_gram357_run0 :=
  box12112_31_gram357_run0_eq

private def box12112_31_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram357_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram357_left : Option (Grid 12) := box12112_31_gram357_leftRows.map Grid.ofRows
private theorem box12112_31_gram357_left_eq : splitChild? row12112Orientation.signs box12112_31_gram357_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram357_left := by decide +kernel

private def box12112_31_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram357_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram357_right : Option (Grid 12) := box12112_31_gram357_rightRows.map Grid.ofRows
private theorem box12112_31_gram357_right_eq : splitChild? row12112Orientation.signs box12112_31_gram357_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram357_right := by decide +kernel

private def box12112_31_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram357_left.bind (run row12112Orientation.signs 28 0xb263b372b263b3729183b263b3729362b263b372b263b372b163b26371329271728391837285936275329271728575637683728386328132))).map Grid.toRows)
private def box12112_31_gram358_run0 : Option (Grid 12) := box12112_31_gram358_run0Rows.map Grid.ofRows
private theorem box12112_31_gram358_run0_eq : (box12112_31_gram357_left.bind (run row12112Orientation.signs 28 0xb263b372b263b3729183b263b3729362b263b372b263b372b163b26371329271728391837285936275329271728575637683728386328132)) = box12112_31_gram358_run0 := by decide +kernel

private theorem box12112_31_gram358_run : box12112_31_gram357_left.bind (run row12112Orientation.signs 28 0xb263b372b263b3729183b263b3729362b263b372b263b372b163b26371329271728391837285936275329271728575637683728386328132) = box12112_31_gram358_run0 :=
  box12112_31_gram358_run0_eq

private def box12112_31_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram358_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram358_left : Option (Grid 12) := box12112_31_gram358_leftRows.map Grid.ofRows
private theorem box12112_31_gram358_left_eq : splitChild? row12112Orientation.signs box12112_31_gram358_run0 0 0 2 3 (48142616650169) false = box12112_31_gram358_left := by decide +kernel

private def box12112_31_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram358_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram358_right : Option (Grid 12) := box12112_31_gram358_rightRows.map Grid.ofRows
private theorem box12112_31_gram358_right_eq : splitChild? row12112Orientation.signs box12112_31_gram358_run0 0 0 2 3 (48142616650169) true = box12112_31_gram358_right := by decide +kernel

private def box12112_31_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram358_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b37293626532813271325132927192867283538286322130))).map Grid.toRows)
private def box12112_31_gram359_run0 : Option (Grid 12) := box12112_31_gram359_run0Rows.map Grid.ofRows
private theorem box12112_31_gram359_run0_eq : (box12112_31_gram358_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b37293626532813271325132927192867283538286322130)) = box12112_31_gram359_run0 := by decide +kernel

private theorem box12112_31_gram359_run : box12112_31_gram358_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b37293626532813271325132927192867283538286322130) = box12112_31_gram359_run0 :=
  box12112_31_gram359_run0_eq

def box12112_31_gram359 : Tree 12 := .close 18 0x21b7b1a5a1949183b563b263b37293626532813271325132927192867283538286322130
private theorem box12112_31_gram359_checked : box12112_31_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram358_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram359_run (by decide +kernel)

private def box12112_31_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram358_right.bind (run row12112Orientation.signs 14 0xb1a551bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_31_gram360_run0 : Option (Grid 12) := box12112_31_gram360_run0Rows.map Grid.ofRows
private theorem box12112_31_gram360_run0_eq : (box12112_31_gram358_right.bind (run row12112Orientation.signs 14 0xb1a551bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_31_gram360_run0 := by decide +kernel

private theorem box12112_31_gram360_run : box12112_31_gram358_right.bind (run row12112Orientation.signs 14 0xb1a551bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_31_gram360_run0 :=
  box12112_31_gram360_run0_eq

def box12112_31_gram360 : Tree 12 := .close 14 0xb1a551bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_31_gram360_checked : box12112_31_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram360_run (by decide +kernel)

def box12112_31_gram358 : Tree 12 := .split 28 0xb263b372b263b3729183b263b3729362b263b372b263b372b163b26371329271728391837285936275329271728575637683728386328132 2 3 (48142616650169) box12112_31_gram359 box12112_31_gram360
private theorem box12112_31_gram358_checked : box12112_31_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram358_run box12112_31_gram358_left_eq box12112_31_gram358_right_eq box12112_31_gram359_checked box12112_31_gram360_checked

private def box12112_31_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram357_right.bind (run row12112Orientation.signs 24 0x5283532151bab1a5a152b132b263a253a3b5b563b372a3b6b263b372b263b163b37265325132b2767683728353828632))).map Grid.toRows)
private def box12112_31_gram361_run0 : Option (Grid 12) := box12112_31_gram361_run0Rows.map Grid.ofRows
private theorem box12112_31_gram361_run0_eq : (box12112_31_gram357_right.bind (run row12112Orientation.signs 24 0x5283532151bab1a5a152b132b263a253a3b5b563b372a3b6b263b372b263b163b37265325132b2767683728353828632)) = box12112_31_gram361_run0 := by decide +kernel

private theorem box12112_31_gram361_run : box12112_31_gram357_right.bind (run row12112Orientation.signs 24 0x5283532151bab1a5a152b132b263a253a3b5b563b372a3b6b263b372b263b163b37265325132b2767683728353828632) = box12112_31_gram361_run0 :=
  box12112_31_gram361_run0_eq

def box12112_31_gram361 : Tree 12 := .close 24 0x5283532151bab1a5a152b132b263a253a3b5b563b372a3b6b263b372b263b163b37265325132b2767683728353828632
private theorem box12112_31_gram361_checked : box12112_31_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram361_run (by decide +kernel)

def box12112_31_gram357 : Tree 12 := .split 2 0x72636132 2 8 (-131267027983806) box12112_31_gram358 box12112_31_gram361
private theorem box12112_31_gram357_checked : box12112_31_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram357_run box12112_31_gram357_left_eq box12112_31_gram357_right_eq box12112_31_gram358_checked box12112_31_gram361_checked

private def box12112_31_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram356_right.bind (run row12112Orientation.signs 6 0x728575637683865265326132))).map Grid.toRows)
private def box12112_31_gram362_run0 : Option (Grid 12) := box12112_31_gram362_run0Rows.map Grid.ofRows
private theorem box12112_31_gram362_run0_eq : (box12112_31_gram356_right.bind (run row12112Orientation.signs 6 0x728575637683865265326132)) = box12112_31_gram362_run0 := by decide +kernel

private theorem box12112_31_gram362_run : box12112_31_gram356_right.bind (run row12112Orientation.signs 6 0x728575637683865265326132) = box12112_31_gram362_run0 :=
  box12112_31_gram362_run0_eq

private def box12112_31_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram362_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram362_left : Option (Grid 12) := box12112_31_gram362_leftRows.map Grid.ofRows
private theorem box12112_31_gram362_left_eq : splitChild? row12112Orientation.signs box12112_31_gram362_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram362_left := by decide +kernel

private def box12112_31_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram362_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram362_right : Option (Grid 12) := box12112_31_gram362_rightRows.map Grid.ofRows
private theorem box12112_31_gram362_right_eq : splitChild? row12112Orientation.signs box12112_31_gram362_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram362_right := by decide +kernel

private def box12112_31_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram362_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3729183b263b3729362b263b163b3727132927172837285b26375327285753272838132))).map Grid.toRows)
private def box12112_31_gram363_run0 : Option (Grid 12) := box12112_31_gram363_run0Rows.map Grid.ofRows
private theorem box12112_31_gram363_run0_eq : (box12112_31_gram362_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3729183b263b3729362b263b163b3727132927172837285b26375327285753272838132)) = box12112_31_gram363_run0 := by decide +kernel

private theorem box12112_31_gram363_run : box12112_31_gram362_left.bind (run row12112Orientation.signs 21 0xb263b372b263b3729183b263b3729362b263b163b3727132927172837285b26375327285753272838132) = box12112_31_gram363_run0 :=
  box12112_31_gram363_run0_eq

private def box12112_31_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram363_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram363_left : Option (Grid 12) := box12112_31_gram363_leftRows.map Grid.ofRows
private theorem box12112_31_gram363_left_eq : splitChild? row12112Orientation.signs box12112_31_gram363_run0 0 0 2 3 (48142616650169) false = box12112_31_gram363_left := by decide +kernel

private def box12112_31_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram363_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram363_right : Option (Grid 12) := box12112_31_gram363_rightRows.map Grid.ofRows
private theorem box12112_31_gram363_right_eq : splitChild? row12112Orientation.signs box12112_31_gram363_run0 0 0 2 3 (48142616650169) true = box12112_31_gram363_right := by decide +kernel

private def box12112_31_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram363_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b2635382b372936292712130))).map Grid.toRows)
private def box12112_31_gram364_run0 : Option (Grid 12) := box12112_31_gram364_run0Rows.map Grid.ofRows
private theorem box12112_31_gram364_run0_eq : (box12112_31_gram363_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b2635382b372936292712130)) = box12112_31_gram364_run0 := by decide +kernel

private theorem box12112_31_gram364_run : box12112_31_gram363_left.bind (run row12112Orientation.signs 21 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b2635382b372936292712130) = box12112_31_gram364_run0 :=
  box12112_31_gram364_run0_eq

def box12112_31_gram364 : Tree 12 := .close 21 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b2635382b372936292712130
private theorem box12112_31_gram364_checked : box12112_31_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram364_run (by decide +kernel)

private def box12112_31_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram363_right.bind (run row12112Orientation.signs 16 0xa152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_31_gram365_run0 : Option (Grid 12) := box12112_31_gram365_run0Rows.map Grid.ofRows
private theorem box12112_31_gram365_run0_eq : (box12112_31_gram363_right.bind (run row12112Orientation.signs 16 0xa152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_31_gram365_run0 := by decide +kernel

private theorem box12112_31_gram365_run : box12112_31_gram363_right.bind (run row12112Orientation.signs 16 0xa152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_31_gram365_run0 :=
  box12112_31_gram365_run0_eq

def box12112_31_gram365 : Tree 12 := .close 16 0xa152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_31_gram365_checked : box12112_31_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram365_run (by decide +kernel)

def box12112_31_gram363 : Tree 12 := .split 21 0xb263b372b263b3729183b263b3729362b263b163b3727132927172837285b26375327285753272838132 2 3 (48142616650169) box12112_31_gram364 box12112_31_gram365
private theorem box12112_31_gram363_checked : box12112_31_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram363_run box12112_31_gram363_left_eq box12112_31_gram363_right_eq box12112_31_gram364_checked box12112_31_gram365_checked

private def box12112_31_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram362_right.bind (run row12112Orientation.signs 32 0x51baa1b5b1a4b5636532b432b132a1325132a34142314310a3b5b1a5425343b2b372a1524031a2b8a3b65386a8b5a265b873b863b563b26343b2b372425154969586b263b37265325132b27642857683728353828632))).map Grid.toRows)
private def box12112_31_gram366_run0 : Option (Grid 12) := box12112_31_gram366_run0Rows.map Grid.ofRows
private theorem box12112_31_gram366_run0_eq : (box12112_31_gram362_right.bind (run row12112Orientation.signs 32 0x51baa1b5b1a4b5636532b432b132a1325132a34142314310a3b5b1a5425343b2b372a1524031a2b8a3b65386a8b5a265b873b863b563b26343b2b372425154969586b263b37265325132b27642857683728353828632)) = box12112_31_gram366_run0 := by decide +kernel

private def box12112_31_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram366_run0.bind (run row12112Orientation.signs 11 0x51baa1b5b1a4b5636532b432b132a1325132a3414231))).map Grid.toRows)
private def box12112_31_gram366_run32 : Option (Grid 12) := box12112_31_gram366_run32Rows.map Grid.ofRows
private theorem box12112_31_gram366_run32_eq : (box12112_31_gram366_run0.bind (run row12112Orientation.signs 11 0x51baa1b5b1a4b5636532b432b132a1325132a3414231)) = box12112_31_gram366_run32 := by decide +kernel

private theorem box12112_31_gram366_run : box12112_31_gram362_right.bind (run row12112Orientation.signs 43 0x51baa1b5b1a4b5636532b432b132a1325132a34142314310a3b5b1a5425343b2b372a1524031a2b8a3b65386a8b5a265b873b863b563b26343b2b372425154969586b263b37265325132b27642857683728353828632) = box12112_31_gram366_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b5b1a4b5636532b432b132a1325132a34142314310a3b5b1a5425343b2b372a1524031a2b8a3b65386a8b5a265b873b863b563b26343b2b372425154969586b263b37265325132b27642857683728353828632 box12112_31_gram366_run0_eq (box12112_31_gram366_run32_eq)

def box12112_31_gram366 : Tree 12 := .close 43 0x51baa1b5b1a4b5636532b432b132a1325132a34142314310a3b5b1a5425343b2b372a1524031a2b8a3b65386a8b5a265b873b863b563b26343b2b372425154969586b263b37265325132b27642857683728353828632
private theorem box12112_31_gram366_checked : box12112_31_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram362_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram366_run (by decide +kernel)

def box12112_31_gram362 : Tree 12 := .split 6 0x728575637683865265326132 2 8 (-131267027983806) box12112_31_gram363 box12112_31_gram366
private theorem box12112_31_gram362_checked : box12112_31_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram356_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram362_run box12112_31_gram362_left_eq box12112_31_gram362_right_eq box12112_31_gram363_checked box12112_31_gram366_checked

def box12112_31_gram356 : Tree 12 := .split 2 0x86522130 3 6 (10520234941155) box12112_31_gram357 box12112_31_gram362
private theorem box12112_31_gram356_checked : box12112_31_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram356_run box12112_31_gram356_left_eq box12112_31_gram356_right_eq box12112_31_gram357_checked box12112_31_gram362_checked

def box12112_31_gram346 : Tree 12 := .split 0 0x0 2 3 (42237112476109) box12112_31_gram347 box12112_31_gram356
theorem box12112_31_gram346_checked : box12112_31_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram346_run box12112_31_gram346_left_eq box12112_31_gram346_right_eq box12112_31_gram347_checked box12112_31_gram356_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
