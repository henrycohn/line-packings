module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_22_gram220_run : box12112_22_gram219_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram219_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram219_left

private def box12112_22_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram219_left 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram220_left : Option (Grid 12) := box12112_22_gram220_leftRows.map Grid.ofRows
private theorem box12112_22_gram220_left_eq : splitChild? row12112Orientation.signs box12112_22_gram219_left 0 0 2 3 (38569662837059) false = box12112_22_gram220_left := by decide +kernel

private def box12112_22_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram219_left 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram220_right : Option (Grid 12) := box12112_22_gram220_rightRows.map Grid.ofRows
private theorem box12112_22_gram220_right_eq : splitChild? row12112Orientation.signs box12112_22_gram219_left 0 0 2 3 (38569662837059) true = box12112_22_gram220_right := by decide +kernel

private def box12112_22_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram220_left.bind (run row12112Orientation.signs 5 0x76837283865265322130))).map Grid.toRows)
private def box12112_22_gram221_run0 : Option (Grid 12) := box12112_22_gram221_run0Rows.map Grid.ofRows
private theorem box12112_22_gram221_run0_eq : (box12112_22_gram220_left.bind (run row12112Orientation.signs 5 0x76837283865265322130)) = box12112_22_gram221_run0 := by decide +kernel

private theorem box12112_22_gram221_run : box12112_22_gram220_left.bind (run row12112Orientation.signs 5 0x76837283865265322130) = box12112_22_gram221_run0 :=
  box12112_22_gram221_run0_eq

private def box12112_22_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram221_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram221_left : Option (Grid 12) := box12112_22_gram221_leftRows.map Grid.ofRows
private theorem box12112_22_gram221_left_eq : splitChild? row12112Orientation.signs box12112_22_gram221_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram221_left := by decide +kernel

private def box12112_22_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram221_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram221_right : Option (Grid 12) := box12112_22_gram221_rightRows.map Grid.ofRows
private theorem box12112_22_gram221_right_eq : splitChild? row12112Orientation.signs box12112_22_gram221_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram221_right := by decide +kernel

private def box12112_22_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram221_left.bind (run row12112Orientation.signs 2 0x75637632))).map Grid.toRows)
private def box12112_22_gram222_run0 : Option (Grid 12) := box12112_22_gram222_run0Rows.map Grid.ofRows
private theorem box12112_22_gram222_run0_eq : (box12112_22_gram221_left.bind (run row12112Orientation.signs 2 0x75637632)) = box12112_22_gram222_run0 := by decide +kernel

private theorem box12112_22_gram222_run : box12112_22_gram221_left.bind (run row12112Orientation.signs 2 0x75637632) = box12112_22_gram222_run0 :=
  box12112_22_gram222_run0_eq

private def box12112_22_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram222_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram222_left : Option (Grid 12) := box12112_22_gram222_leftRows.map Grid.ofRows
private theorem box12112_22_gram222_left_eq : splitChild? row12112Orientation.signs box12112_22_gram222_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram222_left := by decide +kernel

private def box12112_22_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram222_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram222_right : Option (Grid 12) := box12112_22_gram222_rightRows.map Grid.ofRows
private theorem box12112_22_gram222_right_eq : splitChild? row12112Orientation.signs box12112_22_gram222_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram222_right := by decide +kernel

private def box12112_22_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram222_left.bind (run row12112Orientation.signs 5 0x92867285728350828632))).map Grid.toRows)
private def box12112_22_gram223_run0 : Option (Grid 12) := box12112_22_gram223_run0Rows.map Grid.ofRows
private theorem box12112_22_gram223_run0_eq : (box12112_22_gram222_left.bind (run row12112Orientation.signs 5 0x92867285728350828632)) = box12112_22_gram223_run0 := by decide +kernel

private theorem box12112_22_gram223_run : box12112_22_gram222_left.bind (run row12112Orientation.signs 5 0x92867285728350828632) = box12112_22_gram223_run0 :=
  box12112_22_gram223_run0_eq

private def box12112_22_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram223_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram223_left : Option (Grid 12) := box12112_22_gram223_leftRows.map Grid.ofRows
private theorem box12112_22_gram223_left_eq : splitChild? row12112Orientation.signs box12112_22_gram223_run0 0 0 2 3 (32032816621078) false = box12112_22_gram223_left := by decide +kernel

private def box12112_22_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram223_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram223_right : Option (Grid 12) := box12112_22_gram223_rightRows.map Grid.ofRows
private theorem box12112_22_gram223_right_eq : splitChild? row12112Orientation.signs box12112_22_gram223_run0 0 0 2 3 (32032816621078) true = box12112_22_gram223_right := by decide +kernel

private def box12112_22_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram223_left.bind (run row12112Orientation.signs 32 0xa8b5b263b372b263b372b832a285b563b263b372a8b5b863b563b263b163b372b263b372a194b26391729286b376863276327132421072838652653280322130))).map Grid.toRows)
private def box12112_22_gram224_run0 : Option (Grid 12) := box12112_22_gram224_run0Rows.map Grid.ofRows
private theorem box12112_22_gram224_run0_eq : (box12112_22_gram223_left.bind (run row12112Orientation.signs 32 0xa8b5b263b372b263b372b832a285b563b263b372a8b5b863b563b263b163b372b263b372a194b26391729286b376863276327132421072838652653280322130)) = box12112_22_gram224_run0 := by decide +kernel

private theorem box12112_22_gram224_run : box12112_22_gram223_left.bind (run row12112Orientation.signs 32 0xa8b5b263b372b263b372b832a285b563b263b372a8b5b863b563b263b163b372b263b372a194b26391729286b376863276327132421072838652653280322130) = box12112_22_gram224_run0 :=
  box12112_22_gram224_run0_eq

private def box12112_22_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram224_run0 0 0 3 6 (-23055117899487) false).map Grid.toRows)
private def box12112_22_gram224_left : Option (Grid 12) := box12112_22_gram224_leftRows.map Grid.ofRows
private theorem box12112_22_gram224_left_eq : splitChild? row12112Orientation.signs box12112_22_gram224_run0 0 0 3 6 (-23055117899487) false = box12112_22_gram224_left := by decide +kernel

private def box12112_22_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram224_run0 0 0 3 6 (-23055117899487) true).map Grid.toRows)
private def box12112_22_gram224_right : Option (Grid 12) := box12112_22_gram224_rightRows.map Grid.ofRows
private theorem box12112_22_gram224_right_eq : splitChild? row12112Orientation.signs box12112_22_gram224_run0 0 0 3 6 (-23055117899487) true = box12112_22_gram224_right := by decide +kernel

private def box12112_22_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram224_left.bind (run row12112Orientation.signs 32 0xb2a3a253a352a2b1a251a321a150a31051bab1a5a051a15051baa0b8a3b7a8b5b1a5a194b063b3729172b832b532b132b032a0519286a085b2635163b37250628632653261326032))).map Grid.toRows)
private def box12112_22_gram225_run0 : Option (Grid 12) := box12112_22_gram225_run0Rows.map Grid.ofRows
private theorem box12112_22_gram225_run0_eq : (box12112_22_gram224_left.bind (run row12112Orientation.signs 32 0xb2a3a253a352a2b1a251a321a150a31051bab1a5a051a15051baa0b8a3b7a8b5b1a5a194b063b3729172b832b532b132b032a0519286a085b2635163b37250628632653261326032)) = box12112_22_gram225_run0 := by decide +kernel

private def box12112_22_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram225_run0.bind (run row12112Orientation.signs 4 0xb2a3a253a352a2b1))).map Grid.toRows)
private def box12112_22_gram225_run32 : Option (Grid 12) := box12112_22_gram225_run32Rows.map Grid.ofRows
private theorem box12112_22_gram225_run32_eq : (box12112_22_gram225_run0.bind (run row12112Orientation.signs 4 0xb2a3a253a352a2b1)) = box12112_22_gram225_run32 := by decide +kernel

private theorem box12112_22_gram225_run : box12112_22_gram224_left.bind (run row12112Orientation.signs 36 0xb2a3a253a352a2b1a251a321a150a31051bab1a5a051a15051baa0b8a3b7a8b5b1a5a194b063b3729172b832b532b132b032a0519286a085b2635163b37250628632653261326032) = box12112_22_gram225_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb2a3a253a352a2b1a251a321a150a31051bab1a5a051a15051baa0b8a3b7a8b5b1a5a194b063b3729172b832b532b132b032a0519286a085b2635163b37250628632653261326032 box12112_22_gram225_run0_eq (box12112_22_gram225_run32_eq)

def box12112_22_gram225 : Tree 12 := .close 36 0xb2a3a253a352a2b1a251a321a150a31051bab1a5a051a15051baa0b8a3b7a8b5b1a5a194b063b3729172b832b532b132b032a0519286a085b2635163b37250628632653261326032
private theorem box12112_22_gram225_checked : box12112_22_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram225_run (by decide +kernel)

private def box12112_22_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram224_right.bind (run row12112Orientation.signs 32 0x9174916474b2b4327432743164314231431043b24251405154ba51bab1a5a194b563b263b3729172b432b132425154ba9286b563b2635163b372863265326132))).map Grid.toRows)
private def box12112_22_gram226_run0 : Option (Grid 12) := box12112_22_gram226_run0Rows.map Grid.ofRows
private theorem box12112_22_gram226_run0_eq : (box12112_22_gram224_right.bind (run row12112Orientation.signs 32 0x9174916474b2b4327432743164314231431043b24251405154ba51bab1a5a194b563b263b3729172b432b132425154ba9286b563b2635163b372863265326132)) = box12112_22_gram226_run0 := by decide +kernel

private theorem box12112_22_gram226_run : box12112_22_gram224_right.bind (run row12112Orientation.signs 32 0x9174916474b2b4327432743164314231431043b24251405154ba51bab1a5a194b563b263b3729172b432b132425154ba9286b563b2635163b372863265326132) = box12112_22_gram226_run0 :=
  box12112_22_gram226_run0_eq

def box12112_22_gram226 : Tree 12 := .close 32 0x9174916474b2b4327432743164314231431043b24251405154ba51bab1a5a194b563b263b3729172b432b132425154ba9286b563b2635163b372863265326132
private theorem box12112_22_gram226_checked : box12112_22_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram226_run (by decide +kernel)

def box12112_22_gram224 : Tree 12 := .split 32 0xa8b5b263b372b263b372b832a285b563b263b372a8b5b863b563b263b163b372b263b372a194b26391729286b376863276327132421072838652653280322130 3 6 (-23055117899487) box12112_22_gram225 box12112_22_gram226
private theorem box12112_22_gram224_checked : box12112_22_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram224_run box12112_22_gram224_left_eq box12112_22_gram224_right_eq box12112_22_gram225_checked box12112_22_gram226_checked

private def box12112_22_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram223_right.bind (run row12112Orientation.signs 24 0x619464818490408190718491819690869183936290628652815286326532813271326132513280327032603292712130))).map Grid.toRows)
private def box12112_22_gram227_run0 : Option (Grid 12) := box12112_22_gram227_run0Rows.map Grid.ofRows
private theorem box12112_22_gram227_run0_eq : (box12112_22_gram223_right.bind (run row12112Orientation.signs 24 0x619464818490408190718491819690869183936290628652815286326532813271326132513280327032603292712130)) = box12112_22_gram227_run0 := by decide +kernel

private theorem box12112_22_gram227_run : box12112_22_gram223_right.bind (run row12112Orientation.signs 24 0x619464818490408190718491819690869183936290628652815286326532813271326132513280327032603292712130) = box12112_22_gram227_run0 :=
  box12112_22_gram227_run0_eq

def box12112_22_gram227 : Tree 12 := .close 24 0x619464818490408190718491819690869183936290628652815286326532813271326132513280327032603292712130
private theorem box12112_22_gram227_checked : box12112_22_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram227_run (by decide +kernel)

def box12112_22_gram223 : Tree 12 := .split 5 0x92867285728350828632 2 3 (32032816621078) box12112_22_gram224 box12112_22_gram227
private theorem box12112_22_gram223_checked : box12112_22_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram223_run box12112_22_gram223_left_eq box12112_22_gram223_right_eq box12112_22_gram224_checked box12112_22_gram227_checked

private def box12112_22_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram222_right.bind (run row12112Orientation.signs 30 0xa8b5a285b873b263b372b532a8b5b873b263b372b832b532b263b372b263b372b263b163b372b263b372917271329286b27676837283816353828632))).map Grid.toRows)
private def box12112_22_gram228_run0 : Option (Grid 12) := box12112_22_gram228_run0Rows.map Grid.ofRows
private theorem box12112_22_gram228_run0_eq : (box12112_22_gram222_right.bind (run row12112Orientation.signs 30 0xa8b5a285b873b263b372b532a8b5b873b263b372b832b532b263b372b263b372b263b163b372b263b372917271329286b27676837283816353828632)) = box12112_22_gram228_run0 := by decide +kernel

private theorem box12112_22_gram228_run : box12112_22_gram222_right.bind (run row12112Orientation.signs 30 0xa8b5a285b873b263b372b532a8b5b873b263b372b832b532b263b372b263b372b263b163b372b263b372917271329286b27676837283816353828632) = box12112_22_gram228_run0 :=
  box12112_22_gram228_run0_eq

private def box12112_22_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram228_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram228_left : Option (Grid 12) := box12112_22_gram228_leftRows.map Grid.ofRows
private theorem box12112_22_gram228_left_eq : splitChild? row12112Orientation.signs box12112_22_gram228_run0 0 0 2 3 (32032816621078) false = box12112_22_gram228_left := by decide +kernel

private def box12112_22_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram228_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram228_right : Option (Grid 12) := box12112_22_gram228_rightRows.map Grid.ofRows
private theorem box12112_22_gram228_right_eq : splitChild? row12112Orientation.signs box12112_22_gram228_run0 0 0 2 3 (32032816621078) true = box12112_22_gram228_right := by decide +kernel

private def box12112_22_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram228_left.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382863261322130))).map Grid.toRows)
private def box12112_22_gram229_run0 : Option (Grid 12) := box12112_22_gram229_run0Rows.map Grid.ofRows
private theorem box12112_22_gram229_run0_eq : (box12112_22_gram228_left.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382863261322130)) = box12112_22_gram229_run0 := by decide +kernel

private theorem box12112_22_gram229_run : box12112_22_gram228_left.bind (run row12112Orientation.signs 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382863261322130) = box12112_22_gram229_run0 :=
  box12112_22_gram229_run0_eq

def box12112_22_gram229 : Tree 12 := .close 21 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b26381635382863261322130
private theorem box12112_22_gram229_checked : box12112_22_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram229_run (by decide +kernel)

private def box12112_22_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram228_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a1949183b5635382a1829362b832b5326532b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram230_run0 : Option (Grid 12) := box12112_22_gram230_run0Rows.map Grid.ofRows
private theorem box12112_22_gram230_run0_eq : (box12112_22_gram228_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a1949183b5635382a1829362b832b5326532b1328132513292712130)) = box12112_22_gram230_run0 := by decide +kernel

private theorem box12112_22_gram230_run : box12112_22_gram228_right.bind (run row12112Orientation.signs 18 0x51baa1b8a8b5b1a5a1949183b5635382a1829362b832b5326532b1328132513292712130) = box12112_22_gram230_run0 :=
  box12112_22_gram230_run0_eq

def box12112_22_gram230 : Tree 12 := .close 18 0x51baa1b8a8b5b1a5a1949183b5635382a1829362b832b5326532b1328132513292712130
private theorem box12112_22_gram230_checked : box12112_22_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram230_run (by decide +kernel)

def box12112_22_gram228 : Tree 12 := .split 30 0xa8b5a285b873b263b372b532a8b5b873b263b372b832b532b263b372b263b372b263b163b372b263b372917271329286b27676837283816353828632 2 3 (32032816621078) box12112_22_gram229 box12112_22_gram230
private theorem box12112_22_gram228_checked : box12112_22_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram228_run box12112_22_gram228_left_eq box12112_22_gram228_right_eq box12112_22_gram229_checked box12112_22_gram230_checked

def box12112_22_gram222 : Tree 12 := .split 2 0x75637632 2 8 (-150992513048509) box12112_22_gram223 box12112_22_gram228
private theorem box12112_22_gram222_checked : box12112_22_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram222_run box12112_22_gram222_left_eq box12112_22_gram222_right_eq box12112_22_gram223_checked box12112_22_gram228_checked

private def box12112_22_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram221_right.bind (run row12112Orientation.signs 4 0x7563865265326132))).map Grid.toRows)
private def box12112_22_gram231_run0 : Option (Grid 12) := box12112_22_gram231_run0Rows.map Grid.ofRows
private theorem box12112_22_gram231_run0_eq : (box12112_22_gram221_right.bind (run row12112Orientation.signs 4 0x7563865265326132)) = box12112_22_gram231_run0 := by decide +kernel

private theorem box12112_22_gram231_run : box12112_22_gram221_right.bind (run row12112Orientation.signs 4 0x7563865265326132) = box12112_22_gram231_run0 :=
  box12112_22_gram231_run0_eq

private def box12112_22_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram231_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram231_left : Option (Grid 12) := box12112_22_gram231_leftRows.map Grid.ofRows
private theorem box12112_22_gram231_left_eq : splitChild? row12112Orientation.signs box12112_22_gram231_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram231_left := by decide +kernel

private def box12112_22_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram231_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram231_right : Option (Grid 12) := box12112_22_gram231_rightRows.map Grid.ofRows
private theorem box12112_22_gram231_right_eq : splitChild? row12112Orientation.signs box12112_22_gram231_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram231_right := by decide +kernel

private def box12112_22_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram231_left.bind (run row12112Orientation.signs 6 0x728575327285753272857283))).map Grid.toRows)
private def box12112_22_gram232_run0 : Option (Grid 12) := box12112_22_gram232_run0Rows.map Grid.ofRows
private theorem box12112_22_gram232_run0_eq : (box12112_22_gram231_left.bind (run row12112Orientation.signs 6 0x728575327285753272857283)) = box12112_22_gram232_run0 := by decide +kernel

private theorem box12112_22_gram232_run : box12112_22_gram231_left.bind (run row12112Orientation.signs 6 0x728575327285753272857283) = box12112_22_gram232_run0 :=
  box12112_22_gram232_run0_eq

private def box12112_22_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram232_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram232_left : Option (Grid 12) := box12112_22_gram232_leftRows.map Grid.ofRows
private theorem box12112_22_gram232_left_eq : splitChild? row12112Orientation.signs box12112_22_gram232_run0 0 0 2 3 (32032816621078) false = box12112_22_gram232_left := by decide +kernel

private def box12112_22_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram232_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram232_right : Option (Grid 12) := box12112_22_gram232_rightRows.map Grid.ofRows
private theorem box12112_22_gram232_right_eq : splitChild? row12112Orientation.signs box12112_22_gram232_run0 0 0 2 3 (32032816621078) true = box12112_22_gram232_right := by decide +kernel

private def box12112_22_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram232_left.bind (run row12112Orientation.signs 32 0x6194917474b2b4327432743164314231431043b2b372b4324251405154bab432425154bab563b263b372b263b372b263b37291729286b263b372863271324210b276728351635062865276326532513260322130))).map Grid.toRows)
private def box12112_22_gram233_run0 : Option (Grid 12) := box12112_22_gram233_run0Rows.map Grid.ofRows
private theorem box12112_22_gram233_run0_eq : (box12112_22_gram232_left.bind (run row12112Orientation.signs 32 0x6194917474b2b4327432743164314231431043b2b372b4324251405154bab432425154bab563b263b372b263b372b263b37291729286b263b372863271324210b276728351635062865276326532513260322130)) = box12112_22_gram233_run0 := by decide +kernel

private def box12112_22_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram233_run0.bind (run row12112Orientation.signs 10 0x6194917474b2b4327432743164314231431043b2))).map Grid.toRows)
private def box12112_22_gram233_run32 : Option (Grid 12) := box12112_22_gram233_run32Rows.map Grid.ofRows
private theorem box12112_22_gram233_run32_eq : (box12112_22_gram233_run0.bind (run row12112Orientation.signs 10 0x6194917474b2b4327432743164314231431043b2)) = box12112_22_gram233_run32 := by decide +kernel

private theorem box12112_22_gram233_run : box12112_22_gram232_left.bind (run row12112Orientation.signs 42 0x6194917474b2b4327432743164314231431043b2b372b4324251405154bab432425154bab563b263b372b263b372b263b37291729286b263b372863271324210b276728351635062865276326532513260322130) = box12112_22_gram233_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x6194917474b2b4327432743164314231431043b2b372b4324251405154bab432425154bab563b263b372b263b372b263b37291729286b263b372863271324210b276728351635062865276326532513260322130 box12112_22_gram233_run0_eq (box12112_22_gram233_run32_eq)

def box12112_22_gram233 : Tree 12 := .close 42 0x6194917474b2b4327432743164314231431043b2b372b4324251405154bab432425154bab563b263b372b263b372b263b37291729286b263b372863271324210b276728351635062865276326532513260322130
private theorem box12112_22_gram233_checked : box12112_22_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram233_run (by decide +kernel)

private def box12112_22_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram232_right.bind (run row12112Orientation.signs 32 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263b3724081b2638491b376728591839362906276327532927142108196928672857283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_22_gram234_run0 : Option (Grid 12) := box12112_22_gram234_run0Rows.map Grid.ofRows
private theorem box12112_22_gram234_run0_eq : (box12112_22_gram232_right.bind (run row12112Orientation.signs 32 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263b3724081b2638491b376728591839362906276327532927142108196928672857283918393628652815286327532653281327132613251328032603292712130)) = box12112_22_gram234_run0 := by decide +kernel

private def box12112_22_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram234_run0.bind (run row12112Orientation.signs 18 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263))).map Grid.toRows)
private def box12112_22_gram234_run32 : Option (Grid 12) := box12112_22_gram234_run32Rows.map Grid.ofRows
private theorem box12112_22_gram234_run32_eq : (box12112_22_gram234_run0.bind (run row12112Orientation.signs 18 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263)) = box12112_22_gram234_run32 := by decide +kernel

private theorem box12112_22_gram234_run : box12112_22_gram232_right.bind (run row12112Orientation.signs 50 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263b3724081b2638491b376728591839362906276327532927142108196928672857283918393628652815286327532653281327132613251328032603292712130) = box12112_22_gram234_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263b3724081b2638491b376728591839362906276327532927142108196928672857283918393628652815286327532653281327132613251328032603292712130 box12112_22_gram234_run0_eq (box12112_22_gram234_run32_eq)

def box12112_22_gram234 : Tree 12 := .close 50 0xb24343b2b372b34242814321429681966194b2634263b37264814361849064804310b263b3724081b2638491b376728591839362906276327532927142108196928672857283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_22_gram234_checked : box12112_22_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram234_run (by decide +kernel)

def box12112_22_gram232 : Tree 12 := .split 6 0x728575327285753272857283 2 3 (32032816621078) box12112_22_gram233 box12112_22_gram234
private theorem box12112_22_gram232_checked : box12112_22_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram232_run box12112_22_gram232_left_eq box12112_22_gram232_right_eq box12112_22_gram233_checked box12112_22_gram234_checked

private def box12112_22_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram231_right.bind (run row12112Orientation.signs 22 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b163b37291726532b27676837283816353828632))).map Grid.toRows)
private def box12112_22_gram235_run0 : Option (Grid 12) := box12112_22_gram235_run0Rows.map Grid.ofRows
private theorem box12112_22_gram235_run0_eq : (box12112_22_gram231_right.bind (run row12112Orientation.signs 22 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b163b37291726532b27676837283816353828632)) = box12112_22_gram235_run0 := by decide +kernel

private theorem box12112_22_gram235_run : box12112_22_gram231_right.bind (run row12112Orientation.signs 22 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b163b37291726532b27676837283816353828632) = box12112_22_gram235_run0 :=
  box12112_22_gram235_run0_eq

private def box12112_22_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram235_run0 0 0 2 3 (32032816621078) false).map Grid.toRows)
private def box12112_22_gram235_left : Option (Grid 12) := box12112_22_gram235_leftRows.map Grid.ofRows
private theorem box12112_22_gram235_left_eq : splitChild? row12112Orientation.signs box12112_22_gram235_run0 0 0 2 3 (32032816621078) false = box12112_22_gram235_left := by decide +kernel

private def box12112_22_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram235_run0 0 0 2 3 (32032816621078) true).map Grid.toRows)
private def box12112_22_gram235_right : Option (Grid 12) := box12112_22_gram235_rightRows.map Grid.ofRows
private theorem box12112_22_gram235_right_eq : splitChild? row12112Orientation.signs box12112_22_gram235_run0 0 0 2 3 (32032816621078) true = box12112_22_gram235_right := by decide +kernel

private def box12112_22_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram235_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372a1526532b13251baa2b8a8b57283b873b563b26351635382a182b372b8326532b132813261322130))).map Grid.toRows)
private def box12112_22_gram236_run0 : Option (Grid 12) := box12112_22_gram236_run0Rows.map Grid.ofRows
private theorem box12112_22_gram236_run0_eq : (box12112_22_gram235_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372a1526532b13251baa2b8a8b57283b873b563b26351635382a182b372b8326532b132813261322130)) = box12112_22_gram236_run0 := by decide +kernel

private theorem box12112_22_gram236_run : box12112_22_gram235_left.bind (run row12112Orientation.signs 23 0xb1a5b563b372a1526532b13251baa2b8a8b57283b873b563b26351635382a182b372b8326532b132813261322130) = box12112_22_gram236_run0 :=
  box12112_22_gram236_run0_eq

def box12112_22_gram236 : Tree 12 := .close 23 0xb1a5b563b372a1526532b13251baa2b8a8b57283b873b563b26351635382a182b372b8326532b132813261322130
private theorem box12112_22_gram236_checked : box12112_22_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram236_run (by decide +kernel)

private def box12112_22_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram235_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382a1829362b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram237_run0 : Option (Grid 12) := box12112_22_gram237_run0Rows.map Grid.ofRows
private theorem box12112_22_gram237_run0_eq : (box12112_22_gram235_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382a1829362b1328132513292712130)) = box12112_22_gram237_run0 := by decide +kernel

private theorem box12112_22_gram237_run : box12112_22_gram235_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635382a1829362b1328132513292712130) = box12112_22_gram237_run0 :=
  box12112_22_gram237_run0_eq

def box12112_22_gram237 : Tree 12 := .close 12 0xb1a5a1949183b5635382a1829362b1328132513292712130
private theorem box12112_22_gram237_checked : box12112_22_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram235_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram237_run (by decide +kernel)

def box12112_22_gram235 : Tree 12 := .split 22 0xa285b263b372a8b5b873b563b263b372b832b263b372b263b163b37291726532b27676837283816353828632 2 3 (32032816621078) box12112_22_gram236 box12112_22_gram237
private theorem box12112_22_gram235_checked : box12112_22_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram235_run box12112_22_gram235_left_eq box12112_22_gram235_right_eq box12112_22_gram236_checked box12112_22_gram237_checked

def box12112_22_gram231 : Tree 12 := .split 4 0x7563865265326132 2 8 (-150992513048509) box12112_22_gram232 box12112_22_gram235
private theorem box12112_22_gram231_checked : box12112_22_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram231_run box12112_22_gram231_left_eq box12112_22_gram231_right_eq box12112_22_gram232_checked box12112_22_gram235_checked

def box12112_22_gram221 : Tree 12 := .split 5 0x76837283865265322130 3 6 (-17129694464417) box12112_22_gram222 box12112_22_gram231
private theorem box12112_22_gram221_checked : box12112_22_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram221_run box12112_22_gram221_left_eq box12112_22_gram221_right_eq box12112_22_gram222_checked box12112_22_gram231_checked

private def box12112_22_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram220_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857521728351322130))).map Grid.toRows)
private def box12112_22_gram238_run0 : Option (Grid 12) := box12112_22_gram238_run0Rows.map Grid.ofRows
private theorem box12112_22_gram238_run0_eq : (box12112_22_gram220_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857521728351322130)) = box12112_22_gram238_run0 := by decide +kernel

private theorem box12112_22_gram238_run : box12112_22_gram220_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857521728351322130) = box12112_22_gram238_run0 :=
  box12112_22_gram238_run0_eq

private def box12112_22_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram238_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram238_left : Option (Grid 12) := box12112_22_gram238_leftRows.map Grid.ofRows
private theorem box12112_22_gram238_left_eq : splitChild? row12112Orientation.signs box12112_22_gram238_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram238_left := by decide +kernel

private def box12112_22_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram238_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram238_right : Option (Grid 12) := box12112_22_gram238_rightRows.map Grid.ofRows
private theorem box12112_22_gram238_right_eq : splitChild? row12112Orientation.signs box12112_22_gram238_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram238_right := by decide +kernel

private def box12112_22_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram238_left.bind (run row12112Orientation.signs 7 0x8673506393628632653261326032))).map Grid.toRows)
private def box12112_22_gram239_run0 : Option (Grid 12) := box12112_22_gram239_run0Rows.map Grid.ofRows
private theorem box12112_22_gram239_run0_eq : (box12112_22_gram238_left.bind (run row12112Orientation.signs 7 0x8673506393628632653261326032)) = box12112_22_gram239_run0 := by decide +kernel

private theorem box12112_22_gram239_run : box12112_22_gram238_left.bind (run row12112Orientation.signs 7 0x8673506393628632653261326032) = box12112_22_gram239_run0 :=
  box12112_22_gram239_run0_eq

private def box12112_22_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram239_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram239_left : Option (Grid 12) := box12112_22_gram239_leftRows.map Grid.ofRows
private theorem box12112_22_gram239_left_eq : splitChild? row12112Orientation.signs box12112_22_gram239_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram239_left := by decide +kernel

private def box12112_22_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram239_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram239_right : Option (Grid 12) := box12112_22_gram239_rightRows.map Grid.ofRows
private theorem box12112_22_gram239_right_eq : splitChild? row12112Orientation.signs box12112_22_gram239_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram239_right := by decide +kernel

private def box12112_22_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram239_left.bind (run row12112Orientation.signs 7 0x6310619881969183815286328132))).map Grid.toRows)
private def box12112_22_gram240_run0 : Option (Grid 12) := box12112_22_gram240_run0Rows.map Grid.ofRows
private theorem box12112_22_gram240_run0_eq : (box12112_22_gram239_left.bind (run row12112Orientation.signs 7 0x6310619881969183815286328132)) = box12112_22_gram240_run0 := by decide +kernel

private theorem box12112_22_gram240_run : box12112_22_gram239_left.bind (run row12112Orientation.signs 7 0x6310619881969183815286328132) = box12112_22_gram240_run0 :=
  box12112_22_gram240_run0_eq

def box12112_22_gram240 : Tree 12 := .close 7 0x6310619881969183815286328132
private theorem box12112_22_gram240_checked : box12112_22_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram240_run (by decide +kernel)

private def box12112_22_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram239_right.bind (run row12112Orientation.signs 3 0x928672858652))).map Grid.toRows)
private def box12112_22_gram241_run0 : Option (Grid 12) := box12112_22_gram241_run0Rows.map Grid.ofRows
private theorem box12112_22_gram241_run0_eq : (box12112_22_gram239_right.bind (run row12112Orientation.signs 3 0x928672858652)) = box12112_22_gram241_run0 := by decide +kernel

private theorem box12112_22_gram241_run : box12112_22_gram239_right.bind (run row12112Orientation.signs 3 0x928672858652) = box12112_22_gram241_run0 :=
  box12112_22_gram241_run0_eq

private def box12112_22_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram241_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram241_left : Option (Grid 12) := box12112_22_gram241_leftRows.map Grid.ofRows
private theorem box12112_22_gram241_left_eq : splitChild? row12112Orientation.signs box12112_22_gram241_run0 0 0 2 3 (45106509053039) false = box12112_22_gram241_left := by decide +kernel

private def box12112_22_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram241_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram241_right : Option (Grid 12) := box12112_22_gram241_rightRows.map Grid.ofRows
private theorem box12112_22_gram241_right_eq : splitChild? row12112Orientation.signs box12112_22_gram241_run0 0 0 2 3 (45106509053039) true = box12112_22_gram241_right := by decide +kernel

private def box12112_22_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram241_left.bind (run row12112Orientation.signs 26 0x61946481869064808196908686328491907181969183936290628652815280526532813271326132513270326032503292712130))).map Grid.toRows)
private def box12112_22_gram242_run0 : Option (Grid 12) := box12112_22_gram242_run0Rows.map Grid.ofRows
private theorem box12112_22_gram242_run0_eq : (box12112_22_gram241_left.bind (run row12112Orientation.signs 26 0x61946481869064808196908686328491907181969183936290628652815280526532813271326132513270326032503292712130)) = box12112_22_gram242_run0 := by decide +kernel

private theorem box12112_22_gram242_run : box12112_22_gram241_left.bind (run row12112Orientation.signs 26 0x61946481869064808196908686328491907181969183936290628652815280526532813271326132513270326032503292712130) = box12112_22_gram242_run0 :=
  box12112_22_gram242_run0_eq

def box12112_22_gram242 : Tree 12 := .close 26 0x61946481869064808196908686328491907181969183936290628652815280526532813271326132513270326032503292712130
private theorem box12112_22_gram242_checked : box12112_22_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram242_run (by decide +kernel)

private def box12112_22_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram241_right.bind (run row12112Orientation.signs 8 0x61988196918381528632813261322130))).map Grid.toRows)
private def box12112_22_gram243_run0 : Option (Grid 12) := box12112_22_gram243_run0Rows.map Grid.ofRows
private theorem box12112_22_gram243_run0_eq : (box12112_22_gram241_right.bind (run row12112Orientation.signs 8 0x61988196918381528632813261322130)) = box12112_22_gram243_run0 := by decide +kernel

private theorem box12112_22_gram243_run : box12112_22_gram241_right.bind (run row12112Orientation.signs 8 0x61988196918381528632813261322130) = box12112_22_gram243_run0 :=
  box12112_22_gram243_run0_eq

def box12112_22_gram243 : Tree 12 := .close 8 0x61988196918381528632813261322130
private theorem box12112_22_gram243_checked : box12112_22_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram243_run (by decide +kernel)

def box12112_22_gram241 : Tree 12 := .split 3 0x928672858652 2 3 (45106509053039) box12112_22_gram242 box12112_22_gram243
private theorem box12112_22_gram241_checked : box12112_22_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram241_run box12112_22_gram241_left_eq box12112_22_gram241_right_eq box12112_22_gram242_checked box12112_22_gram243_checked

def box12112_22_gram239 : Tree 12 := .split 7 0x8673506393628632653261326032 2 8 (-150992513048509) box12112_22_gram240 box12112_22_gram241
private theorem box12112_22_gram239_checked : box12112_22_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram239_run box12112_22_gram239_left_eq box12112_22_gram239_right_eq box12112_22_gram240_checked box12112_22_gram241_checked

private def box12112_22_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram238_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_22_gram244_run0 : Option (Grid 12) := box12112_22_gram244_run0Rows.map Grid.ofRows
private theorem box12112_22_gram244_run0_eq : (box12112_22_gram238_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_22_gram244_run0 := by decide +kernel

private theorem box12112_22_gram244_run : box12112_22_gram238_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_22_gram244_run0 :=
  box12112_22_gram244_run0_eq

private def box12112_22_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram244_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram244_left : Option (Grid 12) := box12112_22_gram244_leftRows.map Grid.ofRows
private theorem box12112_22_gram244_left_eq : splitChild? row12112Orientation.signs box12112_22_gram244_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram244_left := by decide +kernel

private def box12112_22_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram244_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram244_right : Option (Grid 12) := box12112_22_gram244_rightRows.map Grid.ofRows
private theorem box12112_22_gram244_right_eq : splitChild? row12112Orientation.signs box12112_22_gram244_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram244_right := by decide +kernel

private def box12112_22_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram244_left.bind (run row12112Orientation.signs 15 0x819686916198819681939183869293629271928672857283918386328132))).map Grid.toRows)
private def box12112_22_gram245_run0 : Option (Grid 12) := box12112_22_gram245_run0Rows.map Grid.ofRows
private theorem box12112_22_gram245_run0_eq : (box12112_22_gram244_left.bind (run row12112Orientation.signs 15 0x819686916198819681939183869293629271928672857283918386328132)) = box12112_22_gram245_run0 := by decide +kernel

private theorem box12112_22_gram245_run : box12112_22_gram244_left.bind (run row12112Orientation.signs 15 0x819686916198819681939183869293629271928672857283918386328132) = box12112_22_gram245_run0 :=
  box12112_22_gram245_run0_eq

def box12112_22_gram245 : Tree 12 := .close 15 0x819686916198819681939183869293629271928672857283918386328132
private theorem box12112_22_gram245_checked : box12112_22_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram245_run (by decide +kernel)

private def box12112_22_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram244_right.bind (run row12112Orientation.signs 5 0x72857532728575327285))).map Grid.toRows)
private def box12112_22_gram246_run0 : Option (Grid 12) := box12112_22_gram246_run0Rows.map Grid.ofRows
private theorem box12112_22_gram246_run0_eq : (box12112_22_gram244_right.bind (run row12112Orientation.signs 5 0x72857532728575327285)) = box12112_22_gram246_run0 := by decide +kernel

private theorem box12112_22_gram246_run : box12112_22_gram244_right.bind (run row12112Orientation.signs 5 0x72857532728575327285) = box12112_22_gram246_run0 :=
  box12112_22_gram246_run0_eq

private def box12112_22_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram246_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram246_left : Option (Grid 12) := box12112_22_gram246_leftRows.map Grid.ofRows
private theorem box12112_22_gram246_left_eq : splitChild? row12112Orientation.signs box12112_22_gram246_run0 0 0 2 3 (45106509053039) false = box12112_22_gram246_left := by decide +kernel

private def box12112_22_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram246_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram246_right : Option (Grid 12) := box12112_22_gram246_rightRows.map Grid.ofRows
private theorem box12112_22_gram246_right_eq : splitChild? row12112Orientation.signs box12112_22_gram246_run0 0 0 2 3 (45106509053039) true = box12112_22_gram246_right := by decide +kernel

private def box12112_22_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram246_left.bind (run row12112Orientation.signs 30 0xa365a6b3b372b321a321a3b7b1a5b563b263b163b372a172a371a251a721b263b372a1727132a251b276a19472839183936276326532813251322130))).map Grid.toRows)
private def box12112_22_gram247_run0 : Option (Grid 12) := box12112_22_gram247_run0Rows.map Grid.ofRows
private theorem box12112_22_gram247_run0_eq : (box12112_22_gram246_left.bind (run row12112Orientation.signs 30 0xa365a6b3b372b321a321a3b7b1a5b563b263b163b372a172a371a251a721b263b372a1727132a251b276a19472839183936276326532813251322130)) = box12112_22_gram247_run0 := by decide +kernel

private theorem box12112_22_gram247_run : box12112_22_gram246_left.bind (run row12112Orientation.signs 30 0xa365a6b3b372b321a321a3b7b1a5b563b263b163b372a172a371a251a721b263b372a1727132a251b276a19472839183936276326532813251322130) = box12112_22_gram247_run0 :=
  box12112_22_gram247_run0_eq

def box12112_22_gram247 : Tree 12 := .close 30 0xa365a6b3b372b321a321a3b7b1a5b563b263b163b372a172a371a251a721b263b372a1727132a251b276a19472839183936276326532813251322130
private theorem box12112_22_gram247_checked : box12112_22_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram247_run (by decide +kernel)

private def box12112_22_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram246_right.bind (run row12112Orientation.signs 19 0x6310619881968692927161988196928672839183865281528632653281327132613260322130))).map Grid.toRows)
private def box12112_22_gram248_run0 : Option (Grid 12) := box12112_22_gram248_run0Rows.map Grid.ofRows
private theorem box12112_22_gram248_run0_eq : (box12112_22_gram246_right.bind (run row12112Orientation.signs 19 0x6310619881968692927161988196928672839183865281528632653281327132613260322130)) = box12112_22_gram248_run0 := by decide +kernel

private theorem box12112_22_gram248_run : box12112_22_gram246_right.bind (run row12112Orientation.signs 19 0x6310619881968692927161988196928672839183865281528632653281327132613260322130) = box12112_22_gram248_run0 :=
  box12112_22_gram248_run0_eq

def box12112_22_gram248 : Tree 12 := .close 19 0x6310619881968692927161988196928672839183865281528632653281327132613260322130
private theorem box12112_22_gram248_checked : box12112_22_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram248_run (by decide +kernel)

def box12112_22_gram246 : Tree 12 := .split 5 0x72857532728575327285 2 3 (45106509053039) box12112_22_gram247 box12112_22_gram248
private theorem box12112_22_gram246_checked : box12112_22_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram246_run box12112_22_gram246_left_eq box12112_22_gram246_right_eq box12112_22_gram247_checked box12112_22_gram248_checked

def box12112_22_gram244 : Tree 12 := .split 3 0x867393626132 2 8 (-150992513048509) box12112_22_gram245 box12112_22_gram246
private theorem box12112_22_gram244_checked : box12112_22_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram244_run box12112_22_gram244_left_eq box12112_22_gram244_right_eq box12112_22_gram245_checked box12112_22_gram246_checked

def box12112_22_gram238 : Tree 12 := .split 10 0x7532713292717285753272857521728351322130 3 6 (-17129694464417) box12112_22_gram239 box12112_22_gram244
private theorem box12112_22_gram238_checked : box12112_22_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram238_run box12112_22_gram238_left_eq box12112_22_gram238_right_eq box12112_22_gram239_checked box12112_22_gram244_checked

def box12112_22_gram220 : Tree 12 := .split 0 0x0 2 3 (38569662837059) box12112_22_gram221 box12112_22_gram238
theorem box12112_22_gram220_checked : box12112_22_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram220_run box12112_22_gram220_left_eq box12112_22_gram220_right_eq box12112_22_gram221_checked box12112_22_gram238_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
