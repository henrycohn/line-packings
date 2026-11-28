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
private def box12112_20_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram557_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_20_gram558_run0 : Option (Grid 12) := box12112_20_gram558_run0Rows.map Grid.ofRows
private theorem box12112_20_gram558_run0_eq : (box12112_20_gram557_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_20_gram558_run0 := by decide +kernel

private theorem box12112_20_gram558_run : box12112_20_gram557_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_20_gram558_run0 :=
  box12112_20_gram558_run0_eq

private def box12112_20_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram558_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram558_left : Option (Grid 12) := box12112_20_gram558_leftRows.map Grid.ofRows
private theorem box12112_20_gram558_left_eq : splitChild? row12112Orientation.signs box12112_20_gram558_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram558_left := by decide +kernel

private def box12112_20_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram558_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram558_right : Option (Grid 12) := box12112_20_gram558_rightRows.map Grid.ofRows
private theorem box12112_20_gram558_right_eq : splitChild? row12112Orientation.signs box12112_20_gram558_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram558_right := by decide +kernel

private theorem box12112_20_gram559_run : box12112_20_gram558_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram558_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram558_left

private def box12112_20_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram558_left 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram559_left : Option (Grid 12) := box12112_20_gram559_leftRows.map Grid.ofRows
private theorem box12112_20_gram559_left_eq : splitChild? row12112Orientation.signs box12112_20_gram558_left 0 0 2 3 (37750531277426) false = box12112_20_gram559_left := by decide +kernel

private def box12112_20_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram558_left 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram559_right : Option (Grid 12) := box12112_20_gram559_rightRows.map Grid.ofRows
private theorem box12112_20_gram559_right_eq : splitChild? row12112Orientation.signs box12112_20_gram558_left 0 0 2 3 (37750531277426) true = box12112_20_gram559_right := by decide +kernel

private def box12112_20_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram559_left.bind (run row12112Orientation.signs 9 0x728575327285b16572837563516365322130))).map Grid.toRows)
private def box12112_20_gram560_run0 : Option (Grid 12) := box12112_20_gram560_run0Rows.map Grid.ofRows
private theorem box12112_20_gram560_run0_eq : (box12112_20_gram559_left.bind (run row12112Orientation.signs 9 0x728575327285b16572837563516365322130)) = box12112_20_gram560_run0 := by decide +kernel

private theorem box12112_20_gram560_run : box12112_20_gram559_left.bind (run row12112Orientation.signs 9 0x728575327285b16572837563516365322130) = box12112_20_gram560_run0 :=
  box12112_20_gram560_run0_eq

private def box12112_20_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram560_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram560_left : Option (Grid 12) := box12112_20_gram560_leftRows.map Grid.ofRows
private theorem box12112_20_gram560_left_eq : splitChild? row12112Orientation.signs box12112_20_gram560_run0 0 0 3 6 (29467159600769) false = box12112_20_gram560_left := by decide +kernel

private def box12112_20_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram560_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram560_right : Option (Grid 12) := box12112_20_gram560_rightRows.map Grid.ofRows
private theorem box12112_20_gram560_right_eq : splitChild? row12112Orientation.signs box12112_20_gram560_run0 0 0 3 6 (29467159600769) true = box12112_20_gram560_right := by decide +kernel

private def box12112_20_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram560_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26386526132))).map Grid.toRows)
private def box12112_20_gram561_run0 : Option (Grid 12) := box12112_20_gram561_run0Rows.map Grid.ofRows
private theorem box12112_20_gram561_run0_eq : (box12112_20_gram560_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26386526132)) = box12112_20_gram561_run0 := by decide +kernel

private theorem box12112_20_gram561_run : box12112_20_gram560_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26386526132) = box12112_20_gram561_run0 :=
  box12112_20_gram561_run0_eq

private def box12112_20_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram561_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram561_left : Option (Grid 12) := box12112_20_gram561_leftRows.map Grid.ofRows
private theorem box12112_20_gram561_left_eq : splitChild? row12112Orientation.signs box12112_20_gram561_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram561_left := by decide +kernel

private def box12112_20_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram561_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram561_right : Option (Grid 12) := box12112_20_gram561_rightRows.map Grid.ofRows
private theorem box12112_20_gram561_right_eq : splitChild? row12112Orientation.signs box12112_20_gram561_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram561_right := by decide +kernel

private def box12112_20_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram561_left.bind (run row12112Orientation.signs 7 0xb3729172b263b372728575327283))).map Grid.toRows)
private def box12112_20_gram562_run0 : Option (Grid 12) := box12112_20_gram562_run0Rows.map Grid.ofRows
private theorem box12112_20_gram562_run0_eq : (box12112_20_gram561_left.bind (run row12112Orientation.signs 7 0xb3729172b263b372728575327283)) = box12112_20_gram562_run0 := by decide +kernel

private theorem box12112_20_gram562_run : box12112_20_gram561_left.bind (run row12112Orientation.signs 7 0xb3729172b263b372728575327283) = box12112_20_gram562_run0 :=
  box12112_20_gram562_run0_eq

private def box12112_20_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram562_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram562_left : Option (Grid 12) := box12112_20_gram562_leftRows.map Grid.ofRows
private theorem box12112_20_gram562_left_eq : splitChild? row12112Orientation.signs box12112_20_gram562_run0 0 0 2 3 (31078125070838) false = box12112_20_gram562_left := by decide +kernel

private def box12112_20_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram562_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram562_right : Option (Grid 12) := box12112_20_gram562_rightRows.map Grid.ofRows
private theorem box12112_20_gram562_right_eq : splitChild? row12112Orientation.signs box12112_20_gram562_run0 0 0 2 3 (31078125070838) true = box12112_20_gram562_right := by decide +kernel

private def box12112_20_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram562_left.bind (run row12112Orientation.signs 23 0xb1a4a152b432b1324231a2b8a8b5b873b563b26343b2b372b8324251421054ba7283b563b2635163653261322130))).map Grid.toRows)
private def box12112_20_gram563_run0 : Option (Grid 12) := box12112_20_gram563_run0Rows.map Grid.ofRows
private theorem box12112_20_gram563_run0_eq : (box12112_20_gram562_left.bind (run row12112Orientation.signs 23 0xb1a4a152b432b1324231a2b8a8b5b873b563b26343b2b372b8324251421054ba7283b563b2635163653261322130)) = box12112_20_gram563_run0 := by decide +kernel

private theorem box12112_20_gram563_run : box12112_20_gram562_left.bind (run row12112Orientation.signs 23 0xb1a4a152b432b1324231a2b8a8b5b873b563b26343b2b372b8324251421054ba7283b563b2635163653261322130) = box12112_20_gram563_run0 :=
  box12112_20_gram563_run0_eq

def box12112_20_gram563 : Tree 12 := .close 23 0xb1a4a152b432b1324231a2b8a8b5b873b563b26343b2b372b8324251421054ba7283b563b2635163653261322130
private theorem box12112_20_gram563_checked : box12112_20_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram562_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram563_run (by decide +kernel)

private def box12112_20_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram562_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram564_run0 : Option (Grid 12) := box12112_20_gram564_run0Rows.map Grid.ofRows
private theorem box12112_20_gram564_run0_eq : (box12112_20_gram562_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_20_gram564_run0 := by decide +kernel

private theorem box12112_20_gram564_run : box12112_20_gram562_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_20_gram564_run0 :=
  box12112_20_gram564_run0_eq

def box12112_20_gram564 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_20_gram564_checked : box12112_20_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram564_run (by decide +kernel)

def box12112_20_gram562 : Tree 12 := .split 7 0xb3729172b263b372728575327283 2 3 (31078125070838) box12112_20_gram563 box12112_20_gram564
private theorem box12112_20_gram562_checked : box12112_20_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram562_run box12112_20_gram562_left_eq box12112_20_gram562_right_eq box12112_20_gram563_checked box12112_20_gram564_checked

private def box12112_20_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram561_right.bind (run row12112Orientation.signs 19 0x51bab1a5b563b372a152b132a2b8a8b5b873b863b563b263b372653251325386728351638632))).map Grid.toRows)
private def box12112_20_gram565_run0 : Option (Grid 12) := box12112_20_gram565_run0Rows.map Grid.ofRows
private theorem box12112_20_gram565_run0_eq : (box12112_20_gram561_right.bind (run row12112Orientation.signs 19 0x51bab1a5b563b372a152b132a2b8a8b5b873b863b563b263b372653251325386728351638632)) = box12112_20_gram565_run0 := by decide +kernel

private theorem box12112_20_gram565_run : box12112_20_gram561_right.bind (run row12112Orientation.signs 19 0x51bab1a5b563b372a152b132a2b8a8b5b873b863b563b263b372653251325386728351638632) = box12112_20_gram565_run0 :=
  box12112_20_gram565_run0_eq

def box12112_20_gram565 : Tree 12 := .close 19 0x51bab1a5b563b372a152b132a2b8a8b5b873b863b563b263b372653251325386728351638632
private theorem box12112_20_gram565_checked : box12112_20_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram561_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram565_run (by decide +kernel)

def box12112_20_gram561 : Tree 12 := .split 9 0xb263b372b263b372b263b372b26386526132 2 8 (-150397822255977) box12112_20_gram562 box12112_20_gram565
private theorem box12112_20_gram561_checked : box12112_20_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram561_run box12112_20_gram561_left_eq box12112_20_gram561_right_eq box12112_20_gram562_checked box12112_20_gram565_checked

private def box12112_20_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram560_right.bind (run row12112Orientation.signs 12 0xb263b372b263b37272857563b263b3727683b26386526532))).map Grid.toRows)
private def box12112_20_gram566_run0 : Option (Grid 12) := box12112_20_gram566_run0Rows.map Grid.ofRows
private theorem box12112_20_gram566_run0_eq : (box12112_20_gram560_right.bind (run row12112Orientation.signs 12 0xb263b372b263b37272857563b263b3727683b26386526532)) = box12112_20_gram566_run0 := by decide +kernel

private theorem box12112_20_gram566_run : box12112_20_gram560_right.bind (run row12112Orientation.signs 12 0xb263b372b263b37272857563b263b3727683b26386526532) = box12112_20_gram566_run0 :=
  box12112_20_gram566_run0_eq

private def box12112_20_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram566_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram566_left : Option (Grid 12) := box12112_20_gram566_leftRows.map Grid.ofRows
private theorem box12112_20_gram566_left_eq : splitChild? row12112Orientation.signs box12112_20_gram566_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram566_left := by decide +kernel

private def box12112_20_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram566_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram566_right : Option (Grid 12) := box12112_20_gram566_rightRows.map Grid.ofRows
private theorem box12112_20_gram566_right_eq : splitChild? row12112Orientation.signs box12112_20_gram566_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram566_right := by decide +kernel

private def box12112_20_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram566_left.bind (run row12112Orientation.signs 19 0xa253a3b5b563b372b263b372a3b67285b263a6b2b37275327285b263b3727532a28572857283))).map Grid.toRows)
private def box12112_20_gram567_run0 : Option (Grid 12) := box12112_20_gram567_run0Rows.map Grid.ofRows
private theorem box12112_20_gram567_run0_eq : (box12112_20_gram566_left.bind (run row12112Orientation.signs 19 0xa253a3b5b563b372b263b372a3b67285b263a6b2b37275327285b263b3727532a28572857283)) = box12112_20_gram567_run0 := by decide +kernel

private theorem box12112_20_gram567_run : box12112_20_gram566_left.bind (run row12112Orientation.signs 19 0xa253a3b5b563b372b263b372a3b67285b263a6b2b37275327285b263b3727532a28572857283) = box12112_20_gram567_run0 :=
  box12112_20_gram567_run0_eq

private def box12112_20_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram567_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram567_left : Option (Grid 12) := box12112_20_gram567_leftRows.map Grid.ofRows
private theorem box12112_20_gram567_left_eq : splitChild? row12112Orientation.signs box12112_20_gram567_run0 0 0 2 3 (31078125070838) false = box12112_20_gram567_left := by decide +kernel

private def box12112_20_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram567_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram567_right : Option (Grid 12) := box12112_20_gram567_rightRows.map Grid.ofRows
private theorem box12112_20_gram567_right_eq : splitChild? row12112Orientation.signs box12112_20_gram567_run0 0 0 2 3 (31078125070838) true = box12112_20_gram567_right := by decide +kernel

private def box12112_20_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram567_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a3414231a2b8a186a8b5b873b56343b2b372b83281324251421054ba7283b2638163a63286326532613251322130))).map Grid.toRows)
private def box12112_20_gram568_run0 : Option (Grid 12) := box12112_20_gram568_run0Rows.map Grid.ofRows
private theorem box12112_20_gram568_run0_eq : (box12112_20_gram567_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a3414231a2b8a186a8b5b873b56343b2b372b83281324251421054ba7283b2638163a63286326532613251322130)) = box12112_20_gram568_run0 := by decide +kernel

private theorem box12112_20_gram568_run : box12112_20_gram567_left.bind (run row12112Orientation.signs 27 0xb1a4b432b132a132a3414231a2b8a186a8b5b873b56343b2b372b83281324251421054ba7283b2638163a63286326532613251322130) = box12112_20_gram568_run0 :=
  box12112_20_gram568_run0_eq

def box12112_20_gram568 : Tree 12 := .close 27 0xb1a4b432b132a132a3414231a2b8a186a8b5b873b56343b2b372b83281324251421054ba7283b2638163a63286326532613251322130
private theorem box12112_20_gram568_checked : box12112_20_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram568_run (by decide +kernel)

private def box12112_20_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram567_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_20_gram569_run0 : Option (Grid 12) := box12112_20_gram569_run0Rows.map Grid.ofRows
private theorem box12112_20_gram569_run0_eq : (box12112_20_gram567_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_20_gram569_run0 := by decide +kernel

private theorem box12112_20_gram569_run : box12112_20_gram567_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_20_gram569_run0 :=
  box12112_20_gram569_run0_eq

def box12112_20_gram569 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_20_gram569_checked : box12112_20_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram569_run (by decide +kernel)

def box12112_20_gram567 : Tree 12 := .split 19 0xa253a3b5b563b372b263b372a3b67285b263a6b2b37275327285b263b3727532a28572857283 2 3 (31078125070838) box12112_20_gram568 box12112_20_gram569
private theorem box12112_20_gram567_checked : box12112_20_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram566_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram567_run box12112_20_gram567_left_eq box12112_20_gram567_right_eq box12112_20_gram568_checked box12112_20_gram569_checked

private def box12112_20_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram566_right.bind (run row12112Orientation.signs 17 0x51bab1a5b563a152b1325132a2b85386a8b5b873b863b563b263b372728351638632))).map Grid.toRows)
private def box12112_20_gram570_run0 : Option (Grid 12) := box12112_20_gram570_run0Rows.map Grid.ofRows
private theorem box12112_20_gram570_run0_eq : (box12112_20_gram566_right.bind (run row12112Orientation.signs 17 0x51bab1a5b563a152b1325132a2b85386a8b5b873b863b563b263b372728351638632)) = box12112_20_gram570_run0 := by decide +kernel

private theorem box12112_20_gram570_run : box12112_20_gram566_right.bind (run row12112Orientation.signs 17 0x51bab1a5b563a152b1325132a2b85386a8b5b873b863b563b263b372728351638632) = box12112_20_gram570_run0 :=
  box12112_20_gram570_run0_eq

def box12112_20_gram570 : Tree 12 := .close 17 0x51bab1a5b563a152b1325132a2b85386a8b5b873b863b563b263b372728351638632
private theorem box12112_20_gram570_checked : box12112_20_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram566_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram570_run (by decide +kernel)

def box12112_20_gram566 : Tree 12 := .split 12 0xb263b372b263b37272857563b263b3727683b26386526532 2 8 (-150397822255977) box12112_20_gram567 box12112_20_gram570
private theorem box12112_20_gram566_checked : box12112_20_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram566_run box12112_20_gram566_left_eq box12112_20_gram566_right_eq box12112_20_gram567_checked box12112_20_gram570_checked

def box12112_20_gram560 : Tree 12 := .split 9 0x728575327285b16572837563516365322130 3 6 (29467159600769) box12112_20_gram561 box12112_20_gram566
private theorem box12112_20_gram560_checked : box12112_20_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram559_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram560_run box12112_20_gram560_left_eq box12112_20_gram560_right_eq box12112_20_gram561_checked box12112_20_gram566_checked

private def box12112_20_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram559_right.bind (run row12112Orientation.signs 16 0x728575327132728591727532728575327285752172857283b162613251322130))).map Grid.toRows)
private def box12112_20_gram571_run0 : Option (Grid 12) := box12112_20_gram571_run0Rows.map Grid.ofRows
private theorem box12112_20_gram571_run0_eq : (box12112_20_gram559_right.bind (run row12112Orientation.signs 16 0x728575327132728591727532728575327285752172857283b162613251322130)) = box12112_20_gram571_run0 := by decide +kernel

private theorem box12112_20_gram571_run : box12112_20_gram559_right.bind (run row12112Orientation.signs 16 0x728575327132728591727532728575327285752172857283b162613251322130) = box12112_20_gram571_run0 :=
  box12112_20_gram571_run0_eq

private def box12112_20_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram571_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram571_left : Option (Grid 12) := box12112_20_gram571_leftRows.map Grid.ofRows
private theorem box12112_20_gram571_left_eq : splitChild? row12112Orientation.signs box12112_20_gram571_run0 0 0 3 6 (29467159600769) false = box12112_20_gram571_left := by decide +kernel

private def box12112_20_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram571_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram571_right : Option (Grid 12) := box12112_20_gram571_rightRows.map Grid.ofRows
private theorem box12112_20_gram571_right_eq : splitChild? row12112Orientation.signs box12112_20_gram571_run0 0 0 3 6 (29467159600769) true = box12112_20_gram571_right := by decide +kernel

private def box12112_20_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram571_left.bind (run row12112Orientation.signs 13 0xb563b372b263b372b263b372b263b372b263b372b26393629271))).map Grid.toRows)
private def box12112_20_gram572_run0 : Option (Grid 12) := box12112_20_gram572_run0Rows.map Grid.ofRows
private theorem box12112_20_gram572_run0_eq : (box12112_20_gram571_left.bind (run row12112Orientation.signs 13 0xb563b372b263b372b263b372b263b372b263b372b26393629271)) = box12112_20_gram572_run0 := by decide +kernel

private theorem box12112_20_gram572_run : box12112_20_gram571_left.bind (run row12112Orientation.signs 13 0xb563b372b263b372b263b372b263b372b263b372b26393629271) = box12112_20_gram572_run0 :=
  box12112_20_gram572_run0_eq

private def box12112_20_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram572_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram572_left : Option (Grid 12) := box12112_20_gram572_leftRows.map Grid.ofRows
private theorem box12112_20_gram572_left_eq : splitChild? row12112Orientation.signs box12112_20_gram572_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram572_left := by decide +kernel

private def box12112_20_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram572_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram572_right : Option (Grid 12) := box12112_20_gram572_rightRows.map Grid.ofRows
private theorem box12112_20_gram572_right_eq : splitChild? row12112Orientation.signs box12112_20_gram572_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram572_right := by decide +kernel

private def box12112_20_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram572_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132))).map Grid.toRows)
private def box12112_20_gram573_run0 : Option (Grid 12) := box12112_20_gram573_run0Rows.map Grid.ofRows
private theorem box12112_20_gram573_run0_eq : (box12112_20_gram572_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132)) = box12112_20_gram573_run0 := by decide +kernel

private theorem box12112_20_gram573_run : box12112_20_gram572_left.bind (run row12112Orientation.signs 11 0xa052a2b1a051502151bab1a5a19491835082b1328132) = box12112_20_gram573_run0 :=
  box12112_20_gram573_run0_eq

def box12112_20_gram573 : Tree 12 := .close 11 0xa052a2b1a051502151bab1a5a19491835082b1328132
private theorem box12112_20_gram573_checked : box12112_20_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram573_run (by decide +kernel)

private def box12112_20_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram572_right.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b132927172859183b263b372753272858132))).map Grid.toRows)
private def box12112_20_gram574_run0 : Option (Grid 12) := box12112_20_gram574_run0Rows.map Grid.ofRows
private theorem box12112_20_gram574_run0_eq : (box12112_20_gram572_right.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b132927172859183b263b372753272858132)) = box12112_20_gram574_run0 := by decide +kernel

private theorem box12112_20_gram574_run : box12112_20_gram572_right.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b132927172859183b263b372753272858132) = box12112_20_gram574_run0 :=
  box12112_20_gram574_run0_eq

def box12112_20_gram574 : Tree 12 := .close 28 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b132927172859183b263b372753272858132
private theorem box12112_20_gram574_checked : box12112_20_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram574_run (by decide +kernel)

def box12112_20_gram572 : Tree 12 := .split 13 0xb563b372b263b372b263b372b263b372b263b372b26393629271 2 8 (-150397822255977) box12112_20_gram573 box12112_20_gram574
private theorem box12112_20_gram572_checked : box12112_20_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram572_run box12112_20_gram572_left_eq box12112_20_gram572_right_eq box12112_20_gram573_checked box12112_20_gram574_checked

private def box12112_20_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram571_right.bind (run row12112Orientation.signs 16 0xb372b563b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_20_gram575_run0 : Option (Grid 12) := box12112_20_gram575_run0Rows.map Grid.ofRows
private theorem box12112_20_gram575_run0_eq : (box12112_20_gram571_right.bind (run row12112Orientation.signs 16 0xb372b563b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_20_gram575_run0 := by decide +kernel

private theorem box12112_20_gram575_run : box12112_20_gram571_right.bind (run row12112Orientation.signs 16 0xb372b563b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_20_gram575_run0 :=
  box12112_20_gram575_run0_eq

private def box12112_20_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram575_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram575_left : Option (Grid 12) := box12112_20_gram575_leftRows.map Grid.ofRows
private theorem box12112_20_gram575_left_eq : splitChild? row12112Orientation.signs box12112_20_gram575_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram575_left := by decide +kernel

private def box12112_20_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram575_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram575_right : Option (Grid 12) := box12112_20_gram575_rightRows.map Grid.ofRows
private theorem box12112_20_gram575_right_eq : splitChild? row12112Orientation.signs box12112_20_gram575_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram575_right := by decide +kernel

private def box12112_20_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram575_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132))).map Grid.toRows)
private def box12112_20_gram576_run0 : Option (Grid 12) := box12112_20_gram576_run0Rows.map Grid.ofRows
private theorem box12112_20_gram576_run0_eq : (box12112_20_gram575_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132)) = box12112_20_gram576_run0 := by decide +kernel

private theorem box12112_20_gram576_run : box12112_20_gram575_left.bind (run row12112Orientation.signs 7 0x805151bab1a5a1949183b1328132) = box12112_20_gram576_run0 :=
  box12112_20_gram576_run0_eq

def box12112_20_gram576 : Tree 12 := .close 7 0x805151bab1a5a1949183b1328132
private theorem box12112_20_gram576_checked : box12112_20_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram576_run (by decide +kernel)

private def box12112_20_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram575_right.bind (run row12112Orientation.signs 12 0xb263b372b263b3727285b263b37275327132728575327285))).map Grid.toRows)
private def box12112_20_gram577_run0 : Option (Grid 12) := box12112_20_gram577_run0Rows.map Grid.ofRows
private theorem box12112_20_gram577_run0_eq : (box12112_20_gram575_right.bind (run row12112Orientation.signs 12 0xb263b372b263b3727285b263b37275327132728575327285)) = box12112_20_gram577_run0 := by decide +kernel

private theorem box12112_20_gram577_run : box12112_20_gram575_right.bind (run row12112Orientation.signs 12 0xb263b372b263b3727285b263b37275327132728575327285) = box12112_20_gram577_run0 :=
  box12112_20_gram577_run0_eq

private def box12112_20_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram577_run0 0 0 2 3 (44422937484014) false).map Grid.toRows)
private def box12112_20_gram577_left : Option (Grid 12) := box12112_20_gram577_leftRows.map Grid.ofRows
private theorem box12112_20_gram577_left_eq : splitChild? row12112Orientation.signs box12112_20_gram577_run0 0 0 2 3 (44422937484014) false = box12112_20_gram577_left := by decide +kernel

private def box12112_20_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram577_run0 0 0 2 3 (44422937484014) true).map Grid.toRows)
private def box12112_20_gram577_right : Option (Grid 12) := box12112_20_gram577_rightRows.map Grid.ofRows
private theorem box12112_20_gram577_right_eq : splitChild? row12112Orientation.signs box12112_20_gram577_run0 0 0 2 3 (44422937484014) true = box12112_20_gram577_right := by decide +kernel

private def box12112_20_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram577_left.bind (run row12112Orientation.signs 20 0x5231532151ba21b7b1a5a19472839183b563b2635382b37293626532b13281327132513292712130))).map Grid.toRows)
private def box12112_20_gram578_run0 : Option (Grid 12) := box12112_20_gram578_run0Rows.map Grid.ofRows
private theorem box12112_20_gram578_run0_eq : (box12112_20_gram577_left.bind (run row12112Orientation.signs 20 0x5231532151ba21b7b1a5a19472839183b563b2635382b37293626532b13281327132513292712130)) = box12112_20_gram578_run0 := by decide +kernel

private theorem box12112_20_gram578_run : box12112_20_gram577_left.bind (run row12112Orientation.signs 20 0x5231532151ba21b7b1a5a19472839183b563b2635382b37293626532b13281327132513292712130) = box12112_20_gram578_run0 :=
  box12112_20_gram578_run0_eq

def box12112_20_gram578 : Tree 12 := .close 20 0x5231532151ba21b7b1a5a19472839183b563b2635382b37293626532b13281327132513292712130
private theorem box12112_20_gram578_checked : box12112_20_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram577_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram578_run (by decide +kernel)

private def box12112_20_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram577_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b5639362b13281325132))).map Grid.toRows)
private def box12112_20_gram579_run0 : Option (Grid 12) := box12112_20_gram579_run0Rows.map Grid.ofRows
private theorem box12112_20_gram579_run0_eq : (box12112_20_gram577_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b5639362b13281325132)) = box12112_20_gram579_run0 := by decide +kernel

private theorem box12112_20_gram579_run : box12112_20_gram577_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b5639362b13281325132) = box12112_20_gram579_run0 :=
  box12112_20_gram579_run0_eq

def box12112_20_gram579 : Tree 12 := .close 8 0xb1a5a1949183b5639362b13281325132
private theorem box12112_20_gram579_checked : box12112_20_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram577_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram579_run (by decide +kernel)

def box12112_20_gram577 : Tree 12 := .split 12 0xb263b372b263b3727285b263b37275327132728575327285 2 3 (44422937484014) box12112_20_gram578 box12112_20_gram579
private theorem box12112_20_gram577_checked : box12112_20_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram575_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram577_run box12112_20_gram577_left_eq box12112_20_gram577_right_eq box12112_20_gram578_checked box12112_20_gram579_checked

def box12112_20_gram575 : Tree 12 := .split 16 0xb372b563b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-150397822255977) box12112_20_gram576 box12112_20_gram577
private theorem box12112_20_gram575_checked : box12112_20_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram571_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram575_run box12112_20_gram575_left_eq box12112_20_gram575_right_eq box12112_20_gram576_checked box12112_20_gram577_checked

def box12112_20_gram571 : Tree 12 := .split 16 0x728575327132728591727532728575327285752172857283b162613251322130 3 6 (29467159600769) box12112_20_gram572 box12112_20_gram575
private theorem box12112_20_gram571_checked : box12112_20_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram559_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram571_run box12112_20_gram571_left_eq box12112_20_gram571_right_eq box12112_20_gram572_checked box12112_20_gram575_checked

def box12112_20_gram559 : Tree 12 := .split 0 0x0 2 3 (37750531277426) box12112_20_gram560 box12112_20_gram571
private theorem box12112_20_gram559_checked : box12112_20_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram558_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram559_run box12112_20_gram559_left_eq box12112_20_gram559_right_eq box12112_20_gram560_checked box12112_20_gram571_checked

private def box12112_20_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram558_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_20_gram580_run0 : Option (Grid 12) := box12112_20_gram580_run0Rows.map Grid.ofRows
private theorem box12112_20_gram580_run0_eq : (box12112_20_gram558_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_20_gram580_run0 := by decide +kernel

private theorem box12112_20_gram580_run : box12112_20_gram558_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_20_gram580_run0 :=
  box12112_20_gram580_run0_eq

private def box12112_20_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram580_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram580_left : Option (Grid 12) := box12112_20_gram580_leftRows.map Grid.ofRows
private theorem box12112_20_gram580_left_eq : splitChild? row12112Orientation.signs box12112_20_gram580_run0 0 0 2 3 (37750531277426) false = box12112_20_gram580_left := by decide +kernel

private def box12112_20_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram580_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram580_right : Option (Grid 12) := box12112_20_gram580_rightRows.map Grid.ofRows
private theorem box12112_20_gram580_right_eq : splitChild? row12112Orientation.signs box12112_20_gram580_run0 0 0 2 3 (37750531277426) true = box12112_20_gram580_right := by decide +kernel

private def box12112_20_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram580_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563756343b2b372b8327532653242514051b387549695865386a8b576b3b863b563b263b372653281325132421053867283b2638163516386326532613250322130))).map Grid.toRows)
private def box12112_20_gram581_run0 : Option (Grid 12) := box12112_20_gram581_run0Rows.map Grid.ofRows
private theorem box12112_20_gram581_run0_eq : (box12112_20_gram580_left.bind (run row12112Orientation.signs 32 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563756343b2b372b8327532653242514051b387549695865386a8b576b3b863b563b263b372653281325132421053867283b2638163516386326532613250322130)) = box12112_20_gram581_run0 := by decide +kernel

private def box12112_20_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram581_run0.bind (run row12112Orientation.signs 17 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563))).map Grid.toRows)
private def box12112_20_gram581_run32 : Option (Grid 12) := box12112_20_gram581_run32Rows.map Grid.ofRows
private theorem box12112_20_gram581_run32_eq : (box12112_20_gram581_run0.bind (run row12112Orientation.signs 17 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563)) = box12112_20_gram581_run32 := by decide +kernel

private theorem box12112_20_gram581_run : box12112_20_gram580_left.bind (run row12112Orientation.signs 49 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563756343b2b372b8327532653242514051b387549695865386a8b576b3b863b563b263b372653281325132421053867283b2638163516386326532613250322130) = box12112_20_gram581_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563756343b2b372b8327532653242514051b387549695865386a8b576b3b863b563b263b372653281325132421053867283b2638163516386326532613250322130 box12112_20_gram581_run0_eq (box12112_20_gram581_run32_eq)

def box12112_20_gram581 : Tree 12 := .close 49 0x21a3a163a653a253a352a341a2314310a1875386a8b5a7b5a3b5a385a365b873b563756343b2b372b8327532653242514051b387549695865386a8b576b3b863b563b263b372653281325132421053867283b2638163516386326532613250322130
private theorem box12112_20_gram581_checked : box12112_20_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram581_run (by decide +kernel)

private def box12112_20_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram580_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183b4a2a152815242b1425154ba51bab1a5a152b1325132a2b8a8b5b873b563b263b372b832b263b3729362653253869286b263b37286327283b263b1628652653261322130))).map Grid.toRows)
private def box12112_20_gram582_run0 : Option (Grid 12) := box12112_20_gram582_run0Rows.map Grid.ofRows
private theorem box12112_20_gram582_run0_eq : (box12112_20_gram580_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183b4a2a152815242b1425154ba51bab1a5a152b1325132a2b8a8b5b873b563b263b372b832b263b3729362653253869286b263b37286327283b263b1628652653261322130)) = box12112_20_gram582_run0 := by decide +kernel

private def box12112_20_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram582_run0.bind (run row12112Orientation.signs 5 0xb1a4a1949183b4a2a152))).map Grid.toRows)
private def box12112_20_gram582_run32 : Option (Grid 12) := box12112_20_gram582_run32Rows.map Grid.ofRows
private theorem box12112_20_gram582_run32_eq : (box12112_20_gram582_run0.bind (run row12112Orientation.signs 5 0xb1a4a1949183b4a2a152)) = box12112_20_gram582_run32 := by decide +kernel

private theorem box12112_20_gram582_run : box12112_20_gram580_right.bind (run row12112Orientation.signs 37 0xb1a4a1949183b4a2a152815242b1425154ba51bab1a5a152b1325132a2b8a8b5b873b563b263b372b832b263b3729362653253869286b263b37286327283b263b1628652653261322130) = box12112_20_gram582_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4a1949183b4a2a152815242b1425154ba51bab1a5a152b1325132a2b8a8b5b873b563b263b372b832b263b3729362653253869286b263b37286327283b263b1628652653261322130 box12112_20_gram582_run0_eq (box12112_20_gram582_run32_eq)

def box12112_20_gram582 : Tree 12 := .close 37 0xb1a4a1949183b4a2a152815242b1425154ba51bab1a5a152b1325132a2b8a8b5b873b563b263b372b832b263b3729362653253869286b263b37286327283b263b1628652653261322130
private theorem box12112_20_gram582_checked : box12112_20_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram582_run (by decide +kernel)

def box12112_20_gram580 : Tree 12 := .split 2 0x72858652 2 3 (37750531277426) box12112_20_gram581 box12112_20_gram582
private theorem box12112_20_gram580_checked : box12112_20_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram558_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram580_run box12112_20_gram580_left_eq box12112_20_gram580_right_eq box12112_20_gram581_checked box12112_20_gram582_checked

def box12112_20_gram558 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-138943994674911) box12112_20_gram559 box12112_20_gram580
theorem box12112_20_gram558_checked : box12112_20_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram557_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram558_run box12112_20_gram558_left_eq box12112_20_gram558_right_eq box12112_20_gram559_checked box12112_20_gram580_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
