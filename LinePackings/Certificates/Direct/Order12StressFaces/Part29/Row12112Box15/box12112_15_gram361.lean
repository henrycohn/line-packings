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
private def box12112_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram333_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_15_gram361_run0 : Option (Grid 12) := box12112_15_gram361_run0Rows.map Grid.ofRows
private theorem box12112_15_gram361_run0_eq : (box12112_15_gram333_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_15_gram361_run0 := by decide +kernel

private theorem box12112_15_gram361_run : box12112_15_gram333_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_15_gram361_run0 :=
  box12112_15_gram361_run0_eq

private def box12112_15_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram361_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram361_left : Option (Grid 12) := box12112_15_gram361_leftRows.map Grid.ofRows
private theorem box12112_15_gram361_left_eq : splitChild? row12112Orientation.signs box12112_15_gram361_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram361_left := by decide +kernel

private def box12112_15_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram361_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram361_right : Option (Grid 12) := box12112_15_gram361_rightRows.map Grid.ofRows
private theorem box12112_15_gram361_right_eq : splitChild? row12112Orientation.signs box12112_15_gram361_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram361_right := by decide +kernel

private theorem box12112_15_gram362_run : box12112_15_gram361_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram361_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram361_left

private def box12112_15_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram361_left 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram362_left : Option (Grid 12) := box12112_15_gram362_leftRows.map Grid.ofRows
private theorem box12112_15_gram362_left_eq : splitChild? row12112Orientation.signs box12112_15_gram361_left 0 0 2 3 (70449331964593) false = box12112_15_gram362_left := by decide +kernel

private def box12112_15_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram361_left 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram362_right : Option (Grid 12) := box12112_15_gram362_rightRows.map Grid.ofRows
private theorem box12112_15_gram362_right_eq : splitChild? row12112Orientation.signs box12112_15_gram361_left 0 0 2 3 (70449331964593) true = box12112_15_gram362_right := by decide +kernel

private def box12112_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram362_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b276768372837263b162863276838652653261322130))).map Grid.toRows)
private def box12112_15_gram363_run0 : Option (Grid 12) := box12112_15_gram363_run0Rows.map Grid.ofRows
private theorem box12112_15_gram363_run0_eq : (box12112_15_gram362_left.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b276768372837263b162863276838652653261322130)) = box12112_15_gram363_run0 := by decide +kernel

private def box12112_15_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram363_run0.bind (run row12112Orientation.signs 17 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b832))).map Grid.toRows)
private def box12112_15_gram363_run32 : Option (Grid 12) := box12112_15_gram363_run32Rows.map Grid.ofRows
private theorem box12112_15_gram363_run32_eq : (box12112_15_gram363_run0.bind (run row12112Orientation.signs 17 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b832)) = box12112_15_gram363_run32 := by decide +kernel

private theorem box12112_15_gram363_run : box12112_15_gram362_left.bind (run row12112Orientation.signs 49 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b276768372837263b162863276838652653261322130) = box12112_15_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b276768372837263b162863276838652653261322130 box12112_15_gram363_run0_eq (box12112_15_gram363_run32_eq)

private def box12112_15_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram363_run32 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram363_left : Option (Grid 12) := box12112_15_gram363_leftRows.map Grid.ofRows
private theorem box12112_15_gram363_left_eq : splitChild? row12112Orientation.signs box12112_15_gram363_run32 0 0 3 6 (3565060736462) false = box12112_15_gram363_left := by decide +kernel

private def box12112_15_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram363_run32 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram363_right : Option (Grid 12) := box12112_15_gram363_rightRows.map Grid.ofRows
private theorem box12112_15_gram363_right_eq : splitChild? row12112Orientation.signs box12112_15_gram363_run32 0 0 3 6 (3565060736462) true = box12112_15_gram363_right := by decide +kernel

private def box12112_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram363_left.bind (run row12112Orientation.signs 26 0xb1a5a1949183b5638152653251ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b873b563b263936265329271))).map Grid.toRows)
private def box12112_15_gram364_run0 : Option (Grid 12) := box12112_15_gram364_run0Rows.map Grid.ofRows
private theorem box12112_15_gram364_run0_eq : (box12112_15_gram363_left.bind (run row12112Orientation.signs 26 0xb1a5a1949183b5638152653251ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b873b563b263936265329271)) = box12112_15_gram364_run0 := by decide +kernel

private theorem box12112_15_gram364_run : box12112_15_gram363_left.bind (run row12112Orientation.signs 26 0xb1a5a1949183b5638152653251ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b873b563b263936265329271) = box12112_15_gram364_run0 :=
  box12112_15_gram364_run0_eq

def box12112_15_gram364 : Tree 12 := .close 26 0xb1a5a1949183b5638152653251ba5386b1a58673b563a1526532b1325132a2b8b3875386a8b576b3b873b563b263936265329271
private theorem box12112_15_gram364_checked : box12112_15_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram364_run (by decide +kernel)

private def box12112_15_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram363_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563a1526532b1325132a2b8b3875386a8b5b873b863b563b26386326532))).map Grid.toRows)
private def box12112_15_gram365_run0 : Option (Grid 12) := box12112_15_gram365_run0Rows.map Grid.ofRows
private theorem box12112_15_gram365_run0_eq : (box12112_15_gram363_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563a1526532b1325132a2b8b3875386a8b5b873b863b563b26386326532)) = box12112_15_gram365_run0 := by decide +kernel

private theorem box12112_15_gram365_run : box12112_15_gram363_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563a1526532b1325132a2b8b3875386a8b5b873b863b563b26386326532) = box12112_15_gram365_run0 :=
  box12112_15_gram365_run0_eq

def box12112_15_gram365 : Tree 12 := .close 18 0x51baa1b5b1a5b563a1526532b1325132a2b8b3875386a8b5b873b863b563b26386326532
private theorem box12112_15_gram365_checked : box12112_15_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram365_run (by decide +kernel)

def box12112_15_gram363 : Tree 12 := .split 49 0xb387b873b832b387b873b832b263b3875386b873b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b276768372837263b162863276838652653261322130 3 6 (3565060736462) box12112_15_gram364 box12112_15_gram365
private theorem box12112_15_gram363_checked : box12112_15_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram363_run box12112_15_gram363_left_eq box12112_15_gram363_right_eq box12112_15_gram364_checked box12112_15_gram365_checked

private def box12112_15_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram362_right.bind (run row12112Orientation.signs 6 0x927172838132513272302130))).map Grid.toRows)
private def box12112_15_gram366_run0 : Option (Grid 12) := box12112_15_gram366_run0Rows.map Grid.ofRows
private theorem box12112_15_gram366_run0_eq : (box12112_15_gram362_right.bind (run row12112Orientation.signs 6 0x927172838132513272302130)) = box12112_15_gram366_run0 := by decide +kernel

private theorem box12112_15_gram366_run : box12112_15_gram362_right.bind (run row12112Orientation.signs 6 0x927172838132513272302130) = box12112_15_gram366_run0 :=
  box12112_15_gram366_run0_eq

private def box12112_15_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram366_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram366_left : Option (Grid 12) := box12112_15_gram366_leftRows.map Grid.ofRows
private theorem box12112_15_gram366_left_eq : splitChild? row12112Orientation.signs box12112_15_gram366_run0 0 0 3 6 (3565060736462) false = box12112_15_gram366_left := by decide +kernel

private def box12112_15_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram366_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram366_right : Option (Grid 12) := box12112_15_gram366_rightRows.map Grid.ofRows
private theorem box12112_15_gram366_right_eq : splitChild? row12112Orientation.signs box12112_15_gram366_run0 0 0 3 6 (3565060736462) true = box12112_15_gram366_right := by decide +kernel

private def box12112_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram366_left.bind (run row12112Orientation.signs 6 0x726390639362906261326032))).map Grid.toRows)
private def box12112_15_gram367_run0 : Option (Grid 12) := box12112_15_gram367_run0Rows.map Grid.ofRows
private theorem box12112_15_gram367_run0_eq : (box12112_15_gram366_left.bind (run row12112Orientation.signs 6 0x726390639362906261326032)) = box12112_15_gram367_run0 := by decide +kernel

private theorem box12112_15_gram367_run : box12112_15_gram366_left.bind (run row12112Orientation.signs 6 0x726390639362906261326032) = box12112_15_gram367_run0 :=
  box12112_15_gram367_run0_eq

private def box12112_15_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram367_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram367_left : Option (Grid 12) := box12112_15_gram367_leftRows.map Grid.ofRows
private theorem box12112_15_gram367_left_eq : splitChild? row12112Orientation.signs box12112_15_gram367_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram367_left := by decide +kernel

private def box12112_15_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram367_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram367_right : Option (Grid 12) := box12112_15_gram367_rightRows.map Grid.ofRows
private theorem box12112_15_gram367_right_eq : splitChild? row12112Orientation.signs box12112_15_gram367_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram367_right := by decide +kernel

private def box12112_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram367_left.bind (run row12112Orientation.signs 32 0xb2638063b372b263b3728690b2638063b372b263b3728690b2638063b372b263b37290718173b263b37271327283b2637263b3877683b16286328690b860b0639071706386527683918386328132))).map Grid.toRows)
private def box12112_15_gram368_run0 : Option (Grid 12) := box12112_15_gram368_run0Rows.map Grid.ofRows
private theorem box12112_15_gram368_run0_eq : (box12112_15_gram367_left.bind (run row12112Orientation.signs 32 0xb2638063b372b263b3728690b2638063b372b263b3728690b2638063b372b263b37290718173b263b37271327283b2637263b3877683b16286328690b860b0639071706386527683918386328132)) = box12112_15_gram368_run0 := by decide +kernel

private def box12112_15_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram368_run0.bind (run row12112Orientation.signs 7 0xb2638063b372b263b3728690b263))).map Grid.toRows)
private def box12112_15_gram368_run32 : Option (Grid 12) := box12112_15_gram368_run32Rows.map Grid.ofRows
private theorem box12112_15_gram368_run32_eq : (box12112_15_gram368_run0.bind (run row12112Orientation.signs 7 0xb2638063b372b263b3728690b263)) = box12112_15_gram368_run32 := by decide +kernel

private theorem box12112_15_gram368_run : box12112_15_gram367_left.bind (run row12112Orientation.signs 39 0xb2638063b372b263b3728690b2638063b372b263b3728690b2638063b372b263b37290718173b263b37271327283b2637263b3877683b16286328690b860b0639071706386527683918386328132) = box12112_15_gram368_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb2638063b372b263b3728690b2638063b372b263b3728690b2638063b372b263b37290718173b263b37271327283b2637263b3877683b16286328690b860b0639071706386527683918386328132 box12112_15_gram368_run0_eq (box12112_15_gram368_run32_eq)

private def box12112_15_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram368_run32 0 0 2 3 (78576124709838) false).map Grid.toRows)
private def box12112_15_gram368_left : Option (Grid 12) := box12112_15_gram368_leftRows.map Grid.ofRows
private theorem box12112_15_gram368_left_eq : splitChild? row12112Orientation.signs box12112_15_gram368_run32 0 0 2 3 (78576124709838) false = box12112_15_gram368_left := by decide +kernel

private def box12112_15_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram368_run32 0 0 2 3 (78576124709838) true).map Grid.toRows)
private def box12112_15_gram368_right : Option (Grid 12) := box12112_15_gram368_rightRows.map Grid.ofRows
private theorem box12112_15_gram368_right_eq : splitChild? row12112Orientation.signs box12112_15_gram368_run32 0 0 2 3 (78576124709838) true = box12112_15_gram368_right := by decide +kernel

private def box12112_15_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram368_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b372b172936286326532813271322130))).map Grid.toRows)
private def box12112_15_gram369_run0 : Option (Grid 12) := box12112_15_gram369_run0Rows.map Grid.ofRows
private theorem box12112_15_gram369_run0_eq : (box12112_15_gram368_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b372b172936286326532813271322130)) = box12112_15_gram369_run0 := by decide +kernel

private theorem box12112_15_gram369_run : box12112_15_gram368_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b372b172936286326532813271322130) = box12112_15_gram369_run0 :=
  box12112_15_gram369_run0_eq

def box12112_15_gram369 : Tree 12 := .close 15 0xb1a5a1949183b563658253825182b372b172936286326532813271322130
private theorem box12112_15_gram369_checked : box12112_15_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram369_run (by decide +kernel)

private def box12112_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram368_right.bind (run row12112Orientation.signs 11 0x63216198918393829362863281326132927186902130))).map Grid.toRows)
private def box12112_15_gram370_run0 : Option (Grid 12) := box12112_15_gram370_run0Rows.map Grid.ofRows
private theorem box12112_15_gram370_run0_eq : (box12112_15_gram368_right.bind (run row12112Orientation.signs 11 0x63216198918393829362863281326132927186902130)) = box12112_15_gram370_run0 := by decide +kernel

private theorem box12112_15_gram370_run : box12112_15_gram368_right.bind (run row12112Orientation.signs 11 0x63216198918393829362863281326132927186902130) = box12112_15_gram370_run0 :=
  box12112_15_gram370_run0_eq

def box12112_15_gram370 : Tree 12 := .close 11 0x63216198918393829362863281326132927186902130
private theorem box12112_15_gram370_checked : box12112_15_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram370_run (by decide +kernel)

def box12112_15_gram368 : Tree 12 := .split 39 0xb2638063b372b263b3728690b2638063b372b263b3728690b2638063b372b263b37290718173b263b37271327283b2637263b3877683b16286328690b860b0639071706386527683918386328132 2 3 (78576124709838) box12112_15_gram369 box12112_15_gram370
private theorem box12112_15_gram368_checked : box12112_15_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram368_run box12112_15_gram368_left_eq box12112_15_gram368_right_eq box12112_15_gram369_checked box12112_15_gram370_checked

private def box12112_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram367_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b2767683b2636582863265327132b165a194728353829182518286528132))).map Grid.toRows)
private def box12112_15_gram371_run0 : Option (Grid 12) := box12112_15_gram371_run0Rows.map Grid.ofRows
private theorem box12112_15_gram371_run0_eq : (box12112_15_gram367_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b2767683b2636582863265327132b165a194728353829182518286528132)) = box12112_15_gram371_run0 := by decide +kernel

private def box12112_15_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram371_run0.bind (run row12112Orientation.signs 1 0x8152))).map Grid.toRows)
private def box12112_15_gram371_run32 : Option (Grid 12) := box12112_15_gram371_run32Rows.map Grid.ofRows
private theorem box12112_15_gram371_run32_eq : (box12112_15_gram371_run0.bind (run row12112Orientation.signs 1 0x8152)) = box12112_15_gram371_run32 := by decide +kernel

private theorem box12112_15_gram371_run : box12112_15_gram367_right.bind (run row12112Orientation.signs 33 0x81528132825151bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b2767683b2636582863265327132b165a194728353829182518286528132) = box12112_15_gram371_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x81528132825151bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b2767683b2636582863265327132b165a194728353829182518286528132 box12112_15_gram371_run0_eq (box12112_15_gram371_run32_eq)

def box12112_15_gram371 : Tree 12 := .close 33 0x81528132825151bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b172b263b372b2767683b2636582863265327132b165a194728353829182518286528132
private theorem box12112_15_gram371_checked : box12112_15_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram367_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram371_run (by decide +kernel)

def box12112_15_gram367 : Tree 12 := .split 6 0x726390639362906261326032 2 8 (-102650048262245) box12112_15_gram368 box12112_15_gram371
private theorem box12112_15_gram367_checked : box12112_15_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram367_run box12112_15_gram367_left_eq box12112_15_gram367_right_eq box12112_15_gram368_checked box12112_15_gram371_checked

private def box12112_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram366_right.bind (run row12112Orientation.signs 15 0x726376838690907170639021768391839362b16290628652653261326032))).map Grid.toRows)
private def box12112_15_gram372_run0 : Option (Grid 12) := box12112_15_gram372_run0Rows.map Grid.ofRows
private theorem box12112_15_gram372_run0_eq : (box12112_15_gram366_right.bind (run row12112Orientation.signs 15 0x726376838690907170639021768391839362b16290628652653261326032)) = box12112_15_gram372_run0 := by decide +kernel

private theorem box12112_15_gram372_run : box12112_15_gram366_right.bind (run row12112Orientation.signs 15 0x726376838690907170639021768391839362b16290628652653261326032) = box12112_15_gram372_run0 :=
  box12112_15_gram372_run0_eq

private def box12112_15_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram372_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram372_left : Option (Grid 12) := box12112_15_gram372_leftRows.map Grid.ofRows
private theorem box12112_15_gram372_left_eq : splitChild? row12112Orientation.signs box12112_15_gram372_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram372_left := by decide +kernel

private def box12112_15_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram372_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram372_right : Option (Grid 12) := box12112_15_gram372_rightRows.map Grid.ofRows
private theorem box12112_15_gram372_right_eq : splitChild? row12112Orientation.signs box12112_15_gram372_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram372_right := by decide +kernel

private def box12112_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram372_left.bind (run row12112Orientation.signs 6 0x869090717063815276838632))).map Grid.toRows)
private def box12112_15_gram373_run0 : Option (Grid 12) := box12112_15_gram373_run0Rows.map Grid.ofRows
private theorem box12112_15_gram373_run0_eq : (box12112_15_gram372_left.bind (run row12112Orientation.signs 6 0x869090717063815276838632)) = box12112_15_gram373_run0 := by decide +kernel

private theorem box12112_15_gram373_run : box12112_15_gram372_left.bind (run row12112Orientation.signs 6 0x869090717063815276838632) = box12112_15_gram373_run0 :=
  box12112_15_gram373_run0_eq

private def box12112_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram373_run0 0 0 2 3 (78576124709838) false).map Grid.toRows)
private def box12112_15_gram373_left : Option (Grid 12) := box12112_15_gram373_leftRows.map Grid.ofRows
private theorem box12112_15_gram373_left_eq : splitChild? row12112Orientation.signs box12112_15_gram373_run0 0 0 2 3 (78576124709838) false = box12112_15_gram373_left := by decide +kernel

private def box12112_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram373_run0 0 0 2 3 (78576124709838) true).map Grid.toRows)
private def box12112_15_gram373_right : Option (Grid 12) := box12112_15_gram373_rightRows.map Grid.ofRows
private theorem box12112_15_gram373_right_eq : splitChild? row12112Orientation.signs box12112_15_gram373_run0 0 0 2 3 (78576124709838) true = box12112_15_gram373_right := by decide +kernel

private def box12112_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram373_left.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b172936271329271b276768372835182863265328132))).map Grid.toRows)
private def box12112_15_gram374_run0 : Option (Grid 12) := box12112_15_gram374_run0Rows.map Grid.ofRows
private theorem box12112_15_gram374_run0_eq : (box12112_15_gram373_left.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b172936271329271b276768372835182863265328132)) = box12112_15_gram374_run0 := by decide +kernel

private theorem box12112_15_gram374_run : box12112_15_gram373_left.bind (run row12112Orientation.signs 16 0xb1a5a1949183b563b372b172936271329271b276768372835182863265328132) = box12112_15_gram374_run0 :=
  box12112_15_gram374_run0_eq

def box12112_15_gram374 : Tree 12 := .close 16 0xb1a5a1949183b563b372b172936271329271b276768372835182863265328132
private theorem box12112_15_gram374_checked : box12112_15_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram374_run (by decide +kernel)

private def box12112_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram373_right.bind (run row12112Orientation.signs 24 0x864186906480619881969183806386929082936290628132849192719071928672839183718381638632813261322130))).map Grid.toRows)
private def box12112_15_gram375_run0 : Option (Grid 12) := box12112_15_gram375_run0Rows.map Grid.ofRows
private theorem box12112_15_gram375_run0_eq : (box12112_15_gram373_right.bind (run row12112Orientation.signs 24 0x864186906480619881969183806386929082936290628132849192719071928672839183718381638632813261322130)) = box12112_15_gram375_run0 := by decide +kernel

private theorem box12112_15_gram375_run : box12112_15_gram373_right.bind (run row12112Orientation.signs 24 0x864186906480619881969183806386929082936290628132849192719071928672839183718381638632813261322130) = box12112_15_gram375_run0 :=
  box12112_15_gram375_run0_eq

def box12112_15_gram375 : Tree 12 := .close 24 0x864186906480619881969183806386929082936290628132849192719071928672839183718381638632813261322130
private theorem box12112_15_gram375_checked : box12112_15_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram375_run (by decide +kernel)

def box12112_15_gram373 : Tree 12 := .split 6 0x869090717063815276838632 2 3 (78576124709838) box12112_15_gram374 box12112_15_gram375
private theorem box12112_15_gram373_checked : box12112_15_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram372_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram373_run box12112_15_gram373_left_eq box12112_15_gram373_right_eq box12112_15_gram374_checked box12112_15_gram375_checked

private def box12112_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram372_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b372b276a194768372837183658253829182518286328132))).map Grid.toRows)
private def box12112_15_gram376_run0 : Option (Grid 12) := box12112_15_gram376_run0Rows.map Grid.ofRows
private theorem box12112_15_gram376_run0_eq : (box12112_15_gram372_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b372b276a194768372837183658253829182518286328132)) = box12112_15_gram376_run0 := by decide +kernel

private theorem box12112_15_gram376_run : box12112_15_gram372_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b372b276a194768372837183658253829182518286328132) = box12112_15_gram376_run0 :=
  box12112_15_gram376_run0_eq

def box12112_15_gram376 : Tree 12 := .close 18 0x21b7b1a5b563b263b372b263b372b276a194768372837183658253829182518286328132
private theorem box12112_15_gram376_checked : box12112_15_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram376_run (by decide +kernel)

def box12112_15_gram372 : Tree 12 := .split 15 0x726376838690907170639021768391839362b16290628652653261326032 2 8 (-102650048262245) box12112_15_gram373 box12112_15_gram376
private theorem box12112_15_gram372_checked : box12112_15_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram372_run box12112_15_gram372_left_eq box12112_15_gram372_right_eq box12112_15_gram373_checked box12112_15_gram376_checked

def box12112_15_gram366 : Tree 12 := .split 6 0x927172838132513272302130 3 6 (3565060736462) box12112_15_gram367 box12112_15_gram372
private theorem box12112_15_gram366_checked : box12112_15_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram366_run box12112_15_gram366_left_eq box12112_15_gram366_right_eq box12112_15_gram367_checked box12112_15_gram372_checked

def box12112_15_gram362 : Tree 12 := .split 0 0x0 2 3 (70449331964593) box12112_15_gram363 box12112_15_gram366
private theorem box12112_15_gram362_checked : box12112_15_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram362_run box12112_15_gram362_left_eq box12112_15_gram362_right_eq box12112_15_gram363_checked box12112_15_gram366_checked

private def box12112_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram361_right.bind (run row12112Orientation.signs 4 0x7263428576838652))).map Grid.toRows)
private def box12112_15_gram377_run0 : Option (Grid 12) := box12112_15_gram377_run0Rows.map Grid.ofRows
private theorem box12112_15_gram377_run0_eq : (box12112_15_gram361_right.bind (run row12112Orientation.signs 4 0x7263428576838652)) = box12112_15_gram377_run0 := by decide +kernel

private theorem box12112_15_gram377_run : box12112_15_gram361_right.bind (run row12112Orientation.signs 4 0x7263428576838652) = box12112_15_gram377_run0 :=
  box12112_15_gram377_run0_eq

private def box12112_15_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram377_run0 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram377_left : Option (Grid 12) := box12112_15_gram377_leftRows.map Grid.ofRows
private theorem box12112_15_gram377_left_eq : splitChild? row12112Orientation.signs box12112_15_gram377_run0 0 0 2 3 (70449331964593) false = box12112_15_gram377_left := by decide +kernel

private def box12112_15_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram377_run0 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram377_right : Option (Grid 12) := box12112_15_gram377_rightRows.map Grid.ofRows
private theorem box12112_15_gram377_right_eq : splitChild? row12112Orientation.signs box12112_15_gram377_run0 0 0 2 3 (70449331964593) true = box12112_15_gram377_right := by decide +kernel

private def box12112_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram377_left.bind (run row12112Orientation.signs 28 0x61949184845364535482638291826182653243818461425163b7549695865386928676838263816361825182863265328132613251322130))).map Grid.toRows)
private def box12112_15_gram378_run0 : Option (Grid 12) := box12112_15_gram378_run0Rows.map Grid.ofRows
private theorem box12112_15_gram378_run0_eq : (box12112_15_gram377_left.bind (run row12112Orientation.signs 28 0x61949184845364535482638291826182653243818461425163b7549695865386928676838263816361825182863265328132613251322130)) = box12112_15_gram378_run0 := by decide +kernel

private theorem box12112_15_gram378_run : box12112_15_gram377_left.bind (run row12112Orientation.signs 28 0x61949184845364535482638291826182653243818461425163b7549695865386928676838263816361825182863265328132613251322130) = box12112_15_gram378_run0 :=
  box12112_15_gram378_run0_eq

def box12112_15_gram378 : Tree 12 := .close 28 0x61949184845364535482638291826182653243818461425163b7549695865386928676838263816361825182863265328132613251322130
private theorem box12112_15_gram378_checked : box12112_15_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram378_run (by decide +kernel)

private def box12112_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram377_right.bind (run row12112Orientation.signs 32 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b2635182b162863281326132513260322130))).map Grid.toRows)
private def box12112_15_gram379_run0 : Option (Grid 12) := box12112_15_gram379_run0Rows.map Grid.ofRows
private theorem box12112_15_gram379_run0_eq : (box12112_15_gram377_right.bind (run row12112Orientation.signs 32 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b2635182b162863281326132513260322130)) = box12112_15_gram379_run0 := by decide +kernel

private def box12112_15_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram379_run0.bind (run row12112Orientation.signs 32 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b387))).map Grid.toRows)
private def box12112_15_gram379_run32 : Option (Grid 12) := box12112_15_gram379_run32Rows.map Grid.ofRows
private theorem box12112_15_gram379_run32_eq : (box12112_15_gram379_run0.bind (run row12112Orientation.signs 32 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b387)) = box12112_15_gram379_run32 := by decide +kernel

private def box12112_15_gram379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram379_run32.bind (run row12112Orientation.signs 2 0x63216194))).map Grid.toRows)
private def box12112_15_gram379_run64 : Option (Grid 12) := box12112_15_gram379_run64Rows.map Grid.ofRows
private theorem box12112_15_gram379_run64_eq : (box12112_15_gram379_run32.bind (run row12112Orientation.signs 2 0x63216194)) = box12112_15_gram379_run64 := by decide +kernel

private theorem box12112_15_gram379_run : box12112_15_gram377_right.bind (run row12112Orientation.signs 66 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b2635182b162863281326132513260322130) = box12112_15_gram379_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b2635182b162863281326132513260322130 box12112_15_gram379_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b387 box12112_15_gram379_run32_eq (box12112_15_gram379_run64_eq))

def box12112_15_gram379 : Tree 12 := .close 66 0x6321619491826480928691a486b382b3b8738063a152403151baa2b8b387b873b26343b2a152b832b132a2b8b387a8b5b873b563b263b8326532b387b873b263b832b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b863b387b873b863b3724210b27676837283b2635182b162863281326132513260322130
private theorem box12112_15_gram379_checked : box12112_15_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram379_run (by decide +kernel)

def box12112_15_gram377 : Tree 12 := .split 4 0x7263428576838652 2 3 (70449331964593) box12112_15_gram378 box12112_15_gram379
private theorem box12112_15_gram377_checked : box12112_15_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram377_run box12112_15_gram377_left_eq box12112_15_gram377_right_eq box12112_15_gram378_checked box12112_15_gram379_checked

def box12112_15_gram361 : Tree 12 := .split 4 0x5120506365326032 2 8 (-91084123580941) box12112_15_gram362 box12112_15_gram377
theorem box12112_15_gram361_checked : box12112_15_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram361_run box12112_15_gram361_left_eq box12112_15_gram361_right_eq box12112_15_gram362_checked box12112_15_gram377_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
