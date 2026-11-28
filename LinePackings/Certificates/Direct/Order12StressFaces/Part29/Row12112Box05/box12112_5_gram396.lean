module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_5_gram396_run : box12112_5_gram395_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram395_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram395_left

private def box12112_5_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram395_left 0 0 3 6 (59815841293924) false).map Grid.toRows)
private def box12112_5_gram396_left : Option (Grid 12) := box12112_5_gram396_leftRows.map Grid.ofRows
private theorem box12112_5_gram396_left_eq : splitChild? row12112Orientation.signs box12112_5_gram395_left 0 0 3 6 (59815841293924) false = box12112_5_gram396_left := by decide +kernel

private def box12112_5_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram395_left 0 0 3 6 (59815841293924) true).map Grid.toRows)
private def box12112_5_gram396_right : Option (Grid 12) := box12112_5_gram396_rightRows.map Grid.ofRows
private theorem box12112_5_gram396_right_eq : splitChild? row12112Orientation.signs box12112_5_gram395_left 0 0 3 6 (59815841293924) true = box12112_5_gram396_right := by decide +kernel

private def box12112_5_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram396_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_5_gram397_run0 : Option (Grid 12) := box12112_5_gram397_run0Rows.map Grid.ofRows
private theorem box12112_5_gram397_run0_eq : (box12112_5_gram396_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_5_gram397_run0 := by decide +kernel

private theorem box12112_5_gram397_run : box12112_5_gram396_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_5_gram397_run0 :=
  box12112_5_gram397_run0_eq

private def box12112_5_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram397_run0 0 0 2 8 (-64254361220884) false).map Grid.toRows)
private def box12112_5_gram397_left : Option (Grid 12) := box12112_5_gram397_leftRows.map Grid.ofRows
private theorem box12112_5_gram397_left_eq : splitChild? row12112Orientation.signs box12112_5_gram397_run0 0 0 2 8 (-64254361220884) false = box12112_5_gram397_left := by decide +kernel

private def box12112_5_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram397_run0 0 0 2 8 (-64254361220884) true).map Grid.toRows)
private def box12112_5_gram397_right : Option (Grid 12) := box12112_5_gram397_rightRows.map Grid.ofRows
private theorem box12112_5_gram397_right_eq : splitChild? row12112Orientation.signs box12112_5_gram397_run0 0 0 2 8 (-64254361220884) true = box12112_5_gram397_right := by decide +kernel

private theorem box12112_5_gram398_run : box12112_5_gram397_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram397_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram397_left

private def box12112_5_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram397_left 0 0 2 3 (49555224108696) false).map Grid.toRows)
private def box12112_5_gram398_left : Option (Grid 12) := box12112_5_gram398_leftRows.map Grid.ofRows
private theorem box12112_5_gram398_left_eq : splitChild? row12112Orientation.signs box12112_5_gram397_left 0 0 2 3 (49555224108696) false = box12112_5_gram398_left := by decide +kernel

private def box12112_5_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram397_left 0 0 2 3 (49555224108696) true).map Grid.toRows)
private def box12112_5_gram398_right : Option (Grid 12) := box12112_5_gram398_rightRows.map Grid.ofRows
private theorem box12112_5_gram398_right_eq : splitChild? row12112Orientation.signs box12112_5_gram397_left 0 0 2 3 (49555224108696) true = box12112_5_gram398_right := by decide +kernel

private def box12112_5_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram398_left.bind (run row12112Orientation.signs 8 0x76b376838632b3767683638286526532))).map Grid.toRows)
private def box12112_5_gram399_run0 : Option (Grid 12) := box12112_5_gram399_run0Rows.map Grid.ofRows
private theorem box12112_5_gram399_run0_eq : (box12112_5_gram398_left.bind (run row12112Orientation.signs 8 0x76b376838632b3767683638286526532)) = box12112_5_gram399_run0 := by decide +kernel

private theorem box12112_5_gram399_run : box12112_5_gram398_left.bind (run row12112Orientation.signs 8 0x76b376838632b3767683638286526532) = box12112_5_gram399_run0 :=
  box12112_5_gram399_run0_eq

def box12112_5_gram399 : Tree 12 := .close 8 0x76b376838632b3767683638286526532
private theorem box12112_5_gram399_checked : box12112_5_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram399_run (by decide +kernel)

private def box12112_5_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram398_right.bind (run row12112Orientation.signs 4 0x5162865261322130))).map Grid.toRows)
private def box12112_5_gram400_run0 : Option (Grid 12) := box12112_5_gram400_run0Rows.map Grid.ofRows
private theorem box12112_5_gram400_run0_eq : (box12112_5_gram398_right.bind (run row12112Orientation.signs 4 0x5162865261322130)) = box12112_5_gram400_run0 := by decide +kernel

private theorem box12112_5_gram400_run : box12112_5_gram398_right.bind (run row12112Orientation.signs 4 0x5162865261322130) = box12112_5_gram400_run0 :=
  box12112_5_gram400_run0_eq

private def box12112_5_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram400_run0 0 0 3 6 (35635783033026) false).map Grid.toRows)
private def box12112_5_gram400_left : Option (Grid 12) := box12112_5_gram400_leftRows.map Grid.ofRows
private theorem box12112_5_gram400_left_eq : splitChild? row12112Orientation.signs box12112_5_gram400_run0 0 0 3 6 (35635783033026) false = box12112_5_gram400_left := by decide +kernel

private def box12112_5_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram400_run0 0 0 3 6 (35635783033026) true).map Grid.toRows)
private def box12112_5_gram400_right : Option (Grid 12) := box12112_5_gram400_rightRows.map Grid.ofRows
private theorem box12112_5_gram400_right_eq : splitChild? row12112Orientation.signs box12112_5_gram400_run0 0 0 3 6 (35635783033026) true = box12112_5_gram400_right := by decide +kernel

private theorem box12112_5_gram401_run : box12112_5_gram400_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram400_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram400_left

private def box12112_5_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram400_left 0 0 2 8 (-87423892099757) false).map Grid.toRows)
private def box12112_5_gram401_left : Option (Grid 12) := box12112_5_gram401_leftRows.map Grid.ofRows
private theorem box12112_5_gram401_left_eq : splitChild? row12112Orientation.signs box12112_5_gram400_left 0 0 2 8 (-87423892099757) false = box12112_5_gram401_left := by decide +kernel

private def box12112_5_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram400_left 0 0 2 8 (-87423892099757) true).map Grid.toRows)
private def box12112_5_gram401_right : Option (Grid 12) := box12112_5_gram401_rightRows.map Grid.ofRows
private theorem box12112_5_gram401_right_eq : splitChild? row12112Orientation.signs box12112_5_gram400_left 0 0 2 8 (-87423892099757) true = box12112_5_gram401_right := by decide +kernel

private theorem box12112_5_gram402_run : box12112_5_gram401_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram401_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram401_left

private def box12112_5_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram401_left 0 0 2 3 (66187508614070) false).map Grid.toRows)
private def box12112_5_gram402_left : Option (Grid 12) := box12112_5_gram402_leftRows.map Grid.ofRows
private theorem box12112_5_gram402_left_eq : splitChild? row12112Orientation.signs box12112_5_gram401_left 0 0 2 3 (66187508614070) false = box12112_5_gram402_left := by decide +kernel

private def box12112_5_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram401_left 0 0 2 3 (66187508614070) true).map Grid.toRows)
private def box12112_5_gram402_right : Option (Grid 12) := box12112_5_gram402_rightRows.map Grid.ofRows
private theorem box12112_5_gram402_right_eq : splitChild? row12112Orientation.signs box12112_5_gram401_left 0 0 2 3 (66187508614070) true = box12112_5_gram402_right := by decide +kernel

private def box12112_5_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram402_left.bind (run row12112Orientation.signs 7 0x8194918284618163863281326132))).map Grid.toRows)
private def box12112_5_gram403_run0 : Option (Grid 12) := box12112_5_gram403_run0Rows.map Grid.ofRows
private theorem box12112_5_gram403_run0_eq : (box12112_5_gram402_left.bind (run row12112Orientation.signs 7 0x8194918284618163863281326132)) = box12112_5_gram403_run0 := by decide +kernel

private theorem box12112_5_gram403_run : box12112_5_gram402_left.bind (run row12112Orientation.signs 7 0x8194918284618163863281326132) = box12112_5_gram403_run0 :=
  box12112_5_gram403_run0_eq

def box12112_5_gram403 : Tree 12 := .close 7 0x8194918284618163863281326132
private theorem box12112_5_gram403_checked : box12112_5_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram403_run (by decide +kernel)

private def box12112_5_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram402_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563b263b372b8326532b1325386b263b37286328673b263b37276327283b263b3727281a19491825182653281327283b26391639362b16281526132513292712130))).map Grid.toRows)
private def box12112_5_gram404_run0 : Option (Grid 12) := box12112_5_gram404_run0Rows.map Grid.ofRows
private theorem box12112_5_gram404_run0_eq : (box12112_5_gram402_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563b263b372b8326532b1325386b263b37286328673b263b37276327283b263b3727281a19491825182653281327283b26391639362b16281526132513292712130)) = box12112_5_gram404_run0 := by decide +kernel

private def box12112_5_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram404_run0.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563))).map Grid.toRows)
private def box12112_5_gram404_run32 : Option (Grid 12) := box12112_5_gram404_run32Rows.map Grid.ofRows
private theorem box12112_5_gram404_run32_eq : (box12112_5_gram404_run0.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563)) = box12112_5_gram404_run32 := by decide +kernel

private def box12112_5_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram404_run32.bind (run row12112Orientation.signs 6 0x81528132825151bab1a5a194))).map Grid.toRows)
private def box12112_5_gram404_run64 : Option (Grid 12) := box12112_5_gram404_run64Rows.map Grid.ofRows
private theorem box12112_5_gram404_run64_eq : (box12112_5_gram404_run32.bind (run row12112Orientation.signs 6 0x81528132825151bab1a5a194)) = box12112_5_gram404_run64 := by decide +kernel

private theorem box12112_5_gram404_run : box12112_5_gram402_right.bind (run row12112Orientation.signs 70 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563b263b372b8326532b1325386b263b37286328673b263b37276327283b263b3727281a19491825182653281327283b26391639362b16281526132513292712130) = box12112_5_gram404_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563b263b372b8326532b1325386b263b37286328673b263b37276327283b263b3727281a19491825182653281327283b26391639362b16281526132513292712130 box12112_5_gram404_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563 box12112_5_gram404_run32_eq (box12112_5_gram404_run64_eq))

def box12112_5_gram404 : Tree 12 := .close 70 0x81528132825151bab1a5a194b5639182a1528152b132a2b1a25151bab387b1a5b873b563b263a152b832b132a2b1b387b1a5b873b563b263a152b8326532b132a2b1b3875386b1a5b873b563b263b372b8326532b1325386b263b37286328673b263b37276327283b263b3727281a19491825182653281327283b26391639362b16281526132513292712130
private theorem box12112_5_gram404_checked : box12112_5_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram404_run (by decide +kernel)

def box12112_5_gram402 : Tree 12 := .split 0 0x0 2 3 (66187508614070) box12112_5_gram403 box12112_5_gram404
private theorem box12112_5_gram402_checked : box12112_5_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram402_run box12112_5_gram402_left_eq box12112_5_gram402_right_eq box12112_5_gram403_checked box12112_5_gram404_checked

private def box12112_5_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram401_right.bind (run row12112Orientation.signs 25 0x6194918481638453918261828132438184616480538632868263816380636582638261826082863261838063608286528132))).map Grid.toRows)
private def box12112_5_gram405_run0 : Option (Grid 12) := box12112_5_gram405_run0Rows.map Grid.ofRows
private theorem box12112_5_gram405_run0_eq : (box12112_5_gram401_right.bind (run row12112Orientation.signs 25 0x6194918481638453918261828132438184616480538632868263816380636582638261826082863261838063608286528132)) = box12112_5_gram405_run0 := by decide +kernel

private theorem box12112_5_gram405_run : box12112_5_gram401_right.bind (run row12112Orientation.signs 25 0x6194918481638453918261828132438184616480538632868263816380636582638261826082863261838063608286528132) = box12112_5_gram405_run0 :=
  box12112_5_gram405_run0_eq

def box12112_5_gram405 : Tree 12 := .close 25 0x6194918481638453918261828132438184616480538632868263816380636582638261826082863261838063608286528132
private theorem box12112_5_gram405_checked : box12112_5_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram401_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram405_run (by decide +kernel)

def box12112_5_gram401 : Tree 12 := .split 0 0x0 2 8 (-87423892099757) box12112_5_gram402 box12112_5_gram405
private theorem box12112_5_gram401_checked : box12112_5_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram401_run box12112_5_gram401_left_eq box12112_5_gram401_right_eq box12112_5_gram402_checked box12112_5_gram405_checked

private def box12112_5_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram400_right.bind (run row12112Orientation.signs 5 0xb2637263865265326032))).map Grid.toRows)
private def box12112_5_gram406_run0 : Option (Grid 12) := box12112_5_gram406_run0Rows.map Grid.ofRows
private theorem box12112_5_gram406_run0_eq : (box12112_5_gram400_right.bind (run row12112Orientation.signs 5 0xb2637263865265326032)) = box12112_5_gram406_run0 := by decide +kernel

private theorem box12112_5_gram406_run : box12112_5_gram400_right.bind (run row12112Orientation.signs 5 0xb2637263865265326032) = box12112_5_gram406_run0 :=
  box12112_5_gram406_run0_eq

private def box12112_5_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram406_run0 0 0 2 8 (-87423892099757) false).map Grid.toRows)
private def box12112_5_gram406_left : Option (Grid 12) := box12112_5_gram406_leftRows.map Grid.ofRows
private theorem box12112_5_gram406_left_eq : splitChild? row12112Orientation.signs box12112_5_gram406_run0 0 0 2 8 (-87423892099757) false = box12112_5_gram406_left := by decide +kernel

private def box12112_5_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram406_run0 0 0 2 8 (-87423892099757) true).map Grid.toRows)
private def box12112_5_gram406_right : Option (Grid 12) := box12112_5_gram406_rightRows.map Grid.ofRows
private theorem box12112_5_gram406_right_eq : splitChild? row12112Orientation.signs box12112_5_gram406_run0 0 0 2 8 (-87423892099757) true = box12112_5_gram406_right := by decide +kernel

private theorem box12112_5_gram407_run : box12112_5_gram406_left.bind (run row12112Orientation.signs 0 0x0) = box12112_5_gram406_left :=
  run_from_zero row12112Orientation.signs 0 box12112_5_gram406_left

private def box12112_5_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram406_left 0 0 2 3 (66187508614070) false).map Grid.toRows)
private def box12112_5_gram407_left : Option (Grid 12) := box12112_5_gram407_leftRows.map Grid.ofRows
private theorem box12112_5_gram407_left_eq : splitChild? row12112Orientation.signs box12112_5_gram406_left 0 0 2 3 (66187508614070) false = box12112_5_gram407_left := by decide +kernel

private def box12112_5_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram406_left 0 0 2 3 (66187508614070) true).map Grid.toRows)
private def box12112_5_gram407_right : Option (Grid 12) := box12112_5_gram407_rightRows.map Grid.ofRows
private theorem box12112_5_gram407_right_eq : splitChild? row12112Orientation.signs box12112_5_gram406_left 0 0 2 3 (66187508614070) true = box12112_5_gram407_right := by decide +kernel

private def box12112_5_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram407_left.bind (run row12112Orientation.signs 23 0x85424281846154616451425121306498549695863286518684658263816363826182863265328132613251322130))).map Grid.toRows)
private def box12112_5_gram408_run0 : Option (Grid 12) := box12112_5_gram408_run0Rows.map Grid.ofRows
private theorem box12112_5_gram408_run0_eq : (box12112_5_gram407_left.bind (run row12112Orientation.signs 23 0x85424281846154616451425121306498549695863286518684658263816363826182863265328132613251322130)) = box12112_5_gram408_run0 := by decide +kernel

private theorem box12112_5_gram408_run : box12112_5_gram407_left.bind (run row12112Orientation.signs 23 0x85424281846154616451425121306498549695863286518684658263816363826182863265328132613251322130) = box12112_5_gram408_run0 :=
  box12112_5_gram408_run0_eq

def box12112_5_gram408 : Tree 12 := .close 23 0x85424281846154616451425121306498549695863286518684658263816363826182863265328132613251322130
private theorem box12112_5_gram408_checked : box12112_5_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram408_run (by decide +kernel)

private def box12112_5_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram407_right.bind (run row12112Orientation.signs 31 0x32b6b386b873b273b372b321b1a57283b563b263b372b172863272818621a194518291626532813292717283916353829362b16281526132513292712130))).map Grid.toRows)
private def box12112_5_gram409_run0 : Option (Grid 12) := box12112_5_gram409_run0Rows.map Grid.ofRows
private theorem box12112_5_gram409_run0_eq : (box12112_5_gram407_right.bind (run row12112Orientation.signs 31 0x32b6b386b873b273b372b321b1a57283b563b263b372b172863272818621a194518291626532813292717283916353829362b16281526132513292712130)) = box12112_5_gram409_run0 := by decide +kernel

private theorem box12112_5_gram409_run : box12112_5_gram407_right.bind (run row12112Orientation.signs 31 0x32b6b386b873b273b372b321b1a57283b563b263b372b172863272818621a194518291626532813292717283916353829362b16281526132513292712130) = box12112_5_gram409_run0 :=
  box12112_5_gram409_run0_eq

def box12112_5_gram409 : Tree 12 := .close 31 0x32b6b386b873b273b372b321b1a57283b563b263b372b172863272818621a194518291626532813292717283916353829362b16281526132513292712130
private theorem box12112_5_gram409_checked : box12112_5_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram409_run (by decide +kernel)

def box12112_5_gram407 : Tree 12 := .split 0 0x0 2 3 (66187508614070) box12112_5_gram408 box12112_5_gram409
private theorem box12112_5_gram407_checked : box12112_5_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram406_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram407_run box12112_5_gram407_left_eq box12112_5_gram407_right_eq box12112_5_gram408_checked box12112_5_gram409_checked

private def box12112_5_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram406_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_5_gram410_run0 : Option (Grid 12) := box12112_5_gram410_run0Rows.map Grid.ofRows
private theorem box12112_5_gram410_run0_eq : (box12112_5_gram406_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_5_gram410_run0 := by decide +kernel

private theorem box12112_5_gram410_run : box12112_5_gram406_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_5_gram410_run0 :=
  box12112_5_gram410_run0_eq

def box12112_5_gram410 : Tree 12 := .close 2 0x86328620
private theorem box12112_5_gram410_checked : box12112_5_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram410_run (by decide +kernel)

def box12112_5_gram406 : Tree 12 := .split 5 0xb2637263865265326032 2 8 (-87423892099757) box12112_5_gram407 box12112_5_gram410
private theorem box12112_5_gram406_checked : box12112_5_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram406_run box12112_5_gram406_left_eq box12112_5_gram406_right_eq box12112_5_gram407_checked box12112_5_gram410_checked

def box12112_5_gram400 : Tree 12 := .split 4 0x5162865261322130 3 6 (35635783033026) box12112_5_gram401 box12112_5_gram406
private theorem box12112_5_gram400_checked : box12112_5_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram400_run box12112_5_gram400_left_eq box12112_5_gram400_right_eq box12112_5_gram401_checked box12112_5_gram406_checked

def box12112_5_gram398 : Tree 12 := .split 0 0x0 2 3 (49555224108696) box12112_5_gram399 box12112_5_gram400
private theorem box12112_5_gram398_checked : box12112_5_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram398_run box12112_5_gram398_left_eq box12112_5_gram398_right_eq box12112_5_gram399_checked box12112_5_gram400_checked

private def box12112_5_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram397_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_5_gram411_run0 : Option (Grid 12) := box12112_5_gram411_run0Rows.map Grid.ofRows
private theorem box12112_5_gram411_run0_eq : (box12112_5_gram397_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_5_gram411_run0 := by decide +kernel

private theorem box12112_5_gram411_run : box12112_5_gram397_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_5_gram411_run0 :=
  box12112_5_gram411_run0_eq

def box12112_5_gram411 : Tree 12 := .close 2 0x86528632
private theorem box12112_5_gram411_checked : box12112_5_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram397_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram411_run (by decide +kernel)

def box12112_5_gram397 : Tree 12 := .split 3 0x613065326032 2 8 (-64254361220884) box12112_5_gram398 box12112_5_gram411
private theorem box12112_5_gram397_checked : box12112_5_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram397_run box12112_5_gram397_left_eq box12112_5_gram397_right_eq box12112_5_gram398_checked box12112_5_gram411_checked

private def box12112_5_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram396_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_5_gram412_run0 : Option (Grid 12) := box12112_5_gram412_run0Rows.map Grid.ofRows
private theorem box12112_5_gram412_run0_eq : (box12112_5_gram396_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_5_gram412_run0 := by decide +kernel

private theorem box12112_5_gram412_run : box12112_5_gram396_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_5_gram412_run0 :=
  box12112_5_gram412_run0_eq

private def box12112_5_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram412_run0 0 0 2 8 (-63442039038289) false).map Grid.toRows)
private def box12112_5_gram412_left : Option (Grid 12) := box12112_5_gram412_leftRows.map Grid.ofRows
private theorem box12112_5_gram412_left_eq : splitChild? row12112Orientation.signs box12112_5_gram412_run0 0 0 2 8 (-63442039038289) false = box12112_5_gram412_left := by decide +kernel

private def box12112_5_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram412_run0 0 0 2 8 (-63442039038289) true).map Grid.toRows)
private def box12112_5_gram412_right : Option (Grid 12) := box12112_5_gram412_rightRows.map Grid.ofRows
private theorem box12112_5_gram412_right_eq : splitChild? row12112Orientation.signs box12112_5_gram412_run0 0 0 2 8 (-63442039038289) true = box12112_5_gram412_right := by decide +kernel

private def box12112_5_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram412_left.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_5_gram413_run0 : Option (Grid 12) := box12112_5_gram413_run0Rows.map Grid.ofRows
private theorem box12112_5_gram413_run0_eq : (box12112_5_gram412_left.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_5_gram413_run0 := by decide +kernel

private theorem box12112_5_gram413_run : box12112_5_gram412_left.bind (run row12112Orientation.signs 2 0x72856582) = box12112_5_gram413_run0 :=
  box12112_5_gram413_run0_eq

private def box12112_5_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram413_run0 0 0 2 3 (49555224108696) false).map Grid.toRows)
private def box12112_5_gram413_left : Option (Grid 12) := box12112_5_gram413_leftRows.map Grid.ofRows
private theorem box12112_5_gram413_left_eq : splitChild? row12112Orientation.signs box12112_5_gram413_run0 0 0 2 3 (49555224108696) false = box12112_5_gram413_left := by decide +kernel

private def box12112_5_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram413_run0 0 0 2 3 (49555224108696) true).map Grid.toRows)
private def box12112_5_gram413_right : Option (Grid 12) := box12112_5_gram413_rightRows.map Grid.ofRows
private theorem box12112_5_gram413_right_eq : splitChild? row12112Orientation.signs box12112_5_gram413_run0 0 0 2 3 (49555224108696) true = box12112_5_gram413_right := by decide +kernel

private def box12112_5_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram413_left.bind (run row12112Orientation.signs 12 0x823032767685768372838263726380628652863265326032))).map Grid.toRows)
private def box12112_5_gram414_run0 : Option (Grid 12) := box12112_5_gram414_run0Rows.map Grid.ofRows
private theorem box12112_5_gram414_run0_eq : (box12112_5_gram413_left.bind (run row12112Orientation.signs 12 0x823032767685768372838263726380628652863265326032)) = box12112_5_gram414_run0 := by decide +kernel

private theorem box12112_5_gram414_run : box12112_5_gram413_left.bind (run row12112Orientation.signs 12 0x823032767685768372838263726380628652863265326032) = box12112_5_gram414_run0 :=
  box12112_5_gram414_run0_eq

def box12112_5_gram414 : Tree 12 := .close 12 0x823032767685768372838263726380628652863265326032
private theorem box12112_5_gram414_checked : box12112_5_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram414_run (by decide +kernel)

private def box12112_5_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram413_right.bind (run row12112Orientation.signs 5 0x51626532613260322130))).map Grid.toRows)
private def box12112_5_gram415_run0 : Option (Grid 12) := box12112_5_gram415_run0Rows.map Grid.ofRows
private theorem box12112_5_gram415_run0_eq : (box12112_5_gram413_right.bind (run row12112Orientation.signs 5 0x51626532613260322130)) = box12112_5_gram415_run0 := by decide +kernel

private theorem box12112_5_gram415_run : box12112_5_gram413_right.bind (run row12112Orientation.signs 5 0x51626532613260322130) = box12112_5_gram415_run0 :=
  box12112_5_gram415_run0_eq

private def box12112_5_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram415_run0 0 0 3 6 (83995899554822) false).map Grid.toRows)
private def box12112_5_gram415_left : Option (Grid 12) := box12112_5_gram415_leftRows.map Grid.ofRows
private theorem box12112_5_gram415_left_eq : splitChild? row12112Orientation.signs box12112_5_gram415_run0 0 0 3 6 (83995899554822) false = box12112_5_gram415_left := by decide +kernel

private def box12112_5_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram415_run0 0 0 3 6 (83995899554822) true).map Grid.toRows)
private def box12112_5_gram415_right : Option (Grid 12) := box12112_5_gram415_rightRows.map Grid.ofRows
private theorem box12112_5_gram415_right_eq : splitChild? row12112Orientation.signs box12112_5_gram415_run0 0 0 3 6 (83995899554822) true = box12112_5_gram415_right := by decide +kernel

private def box12112_5_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram415_left.bind (run row12112Orientation.signs 4 0x7563726376838652))).map Grid.toRows)
private def box12112_5_gram416_run0 : Option (Grid 12) := box12112_5_gram416_run0Rows.map Grid.ofRows
private theorem box12112_5_gram416_run0_eq : (box12112_5_gram415_left.bind (run row12112Orientation.signs 4 0x7563726376838652)) = box12112_5_gram416_run0 := by decide +kernel

private theorem box12112_5_gram416_run : box12112_5_gram415_left.bind (run row12112Orientation.signs 4 0x7563726376838652) = box12112_5_gram416_run0 :=
  box12112_5_gram416_run0_eq

private def box12112_5_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram416_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram416_left : Option (Grid 12) := box12112_5_gram416_leftRows.map Grid.ofRows
private theorem box12112_5_gram416_left_eq : splitChild? row12112Orientation.signs box12112_5_gram416_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram416_left := by decide +kernel

private def box12112_5_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram416_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram416_right : Option (Grid 12) := box12112_5_gram416_rightRows.map Grid.ofRows
private theorem box12112_5_gram416_right_eq : splitChild? row12112Orientation.signs box12112_5_gram416_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram416_right := by decide +kernel

private def box12112_5_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram416_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37286738173b263763271327283b1207285b063))).map Grid.toRows)
private def box12112_5_gram417_run0 : Option (Grid 12) := box12112_5_gram417_run0Rows.map Grid.ofRows
private theorem box12112_5_gram417_run0_eq : (box12112_5_gram416_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37286738173b263763271327283b1207285b063)) = box12112_5_gram417_run0 := by decide +kernel

private theorem box12112_5_gram417_run : box12112_5_gram416_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37286738173b263763271327283b1207285b063) = box12112_5_gram417_run0 :=
  box12112_5_gram417_run0_eq

private def box12112_5_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram417_run0 0 0 2 3 (66187508614070) false).map Grid.toRows)
private def box12112_5_gram417_left : Option (Grid 12) := box12112_5_gram417_leftRows.map Grid.ofRows
private theorem box12112_5_gram417_left_eq : splitChild? row12112Orientation.signs box12112_5_gram417_run0 0 0 2 3 (66187508614070) false = box12112_5_gram417_left := by decide +kernel

private def box12112_5_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram417_run0 0 0 2 3 (66187508614070) true).map Grid.toRows)
private def box12112_5_gram417_right : Option (Grid 12) := box12112_5_gram417_rightRows.map Grid.ofRows
private theorem box12112_5_gram417_right_eq : splitChild? row12112Orientation.signs box12112_5_gram417_run0 0 0 2 3 (66187508614070) true = box12112_5_gram417_right := by decide +kernel

private def box12112_5_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram417_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_5_gram418_run0 : Option (Grid 12) := box12112_5_gram418_run0Rows.map Grid.ofRows
private theorem box12112_5_gram418_run0_eq : (box12112_5_gram417_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_5_gram418_run0 := by decide +kernel

private theorem box12112_5_gram418_run : box12112_5_gram417_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_5_gram418_run0 :=
  box12112_5_gram418_run0_eq

def box12112_5_gram418 : Tree 12 := .close 1 0x8632
private theorem box12112_5_gram418_checked : box12112_5_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram418_run (by decide +kernel)

private def box12112_5_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram417_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_5_gram419_run0 : Option (Grid 12) := box12112_5_gram419_run0Rows.map Grid.ofRows
private theorem box12112_5_gram419_run0_eq : (box12112_5_gram417_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130)) = box12112_5_gram419_run0 := by decide +kernel

private theorem box12112_5_gram419_run : box12112_5_gram417_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130) = box12112_5_gram419_run0 :=
  box12112_5_gram419_run0_eq

def box12112_5_gram419 : Tree 12 := .close 13 0xb1a5a194b5635382518291626532b13281326132513292712130
private theorem box12112_5_gram419_checked : box12112_5_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram417_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram419_run (by decide +kernel)

def box12112_5_gram417 : Tree 12 := .split 13 0xb263b372b263b37286738173b263763271327283b1207285b063 2 3 (66187508614070) box12112_5_gram418 box12112_5_gram419
private theorem box12112_5_gram417_checked : box12112_5_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram417_run box12112_5_gram417_left_eq box12112_5_gram417_right_eq box12112_5_gram418_checked box12112_5_gram419_checked

private def box12112_5_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram416_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_5_gram420_run0 : Option (Grid 12) := box12112_5_gram420_run0Rows.map Grid.ofRows
private theorem box12112_5_gram420_run0_eq : (box12112_5_gram416_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_5_gram420_run0 := by decide +kernel

private theorem box12112_5_gram420_run : box12112_5_gram416_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_5_gram420_run0 :=
  box12112_5_gram420_run0_eq

def box12112_5_gram420 : Tree 12 := .close 2 0x86328620
private theorem box12112_5_gram420_checked : box12112_5_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram416_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram420_run (by decide +kernel)

def box12112_5_gram416 : Tree 12 := .split 4 0x7563726376838652 2 8 (-87017731008460) box12112_5_gram417 box12112_5_gram420
private theorem box12112_5_gram416_checked : box12112_5_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram415_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram416_run box12112_5_gram416_left_eq box12112_5_gram416_right_eq box12112_5_gram417_checked box12112_5_gram420_checked

private def box12112_5_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram415_right.bind (run row12112Orientation.signs 7 0x72857563b2637263768386526032))).map Grid.toRows)
private def box12112_5_gram421_run0 : Option (Grid 12) := box12112_5_gram421_run0Rows.map Grid.ofRows
private theorem box12112_5_gram421_run0_eq : (box12112_5_gram415_right.bind (run row12112Orientation.signs 7 0x72857563b2637263768386526032)) = box12112_5_gram421_run0 := by decide +kernel

private theorem box12112_5_gram421_run : box12112_5_gram415_right.bind (run row12112Orientation.signs 7 0x72857563b2637263768386526032) = box12112_5_gram421_run0 :=
  box12112_5_gram421_run0_eq

private def box12112_5_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram421_run0 0 0 2 8 (-87017731008460) false).map Grid.toRows)
private def box12112_5_gram421_left : Option (Grid 12) := box12112_5_gram421_leftRows.map Grid.ofRows
private theorem box12112_5_gram421_left_eq : splitChild? row12112Orientation.signs box12112_5_gram421_run0 0 0 2 8 (-87017731008460) false = box12112_5_gram421_left := by decide +kernel

private def box12112_5_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram421_run0 0 0 2 8 (-87017731008460) true).map Grid.toRows)
private def box12112_5_gram421_right : Option (Grid 12) := box12112_5_gram421_rightRows.map Grid.ofRows
private theorem box12112_5_gram421_right_eq : splitChild? row12112Orientation.signs box12112_5_gram421_run0 0 0 2 8 (-87017731008460) true = box12112_5_gram421_right := by decide +kernel

private def box12112_5_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram421_left.bind (run row12112Orientation.signs 7 0x32b6b273b372b3627283b263b372))).map Grid.toRows)
private def box12112_5_gram422_run0 : Option (Grid 12) := box12112_5_gram422_run0Rows.map Grid.ofRows
private theorem box12112_5_gram422_run0_eq : (box12112_5_gram421_left.bind (run row12112Orientation.signs 7 0x32b6b273b372b3627283b263b372)) = box12112_5_gram422_run0 := by decide +kernel

private theorem box12112_5_gram422_run : box12112_5_gram421_left.bind (run row12112Orientation.signs 7 0x32b6b273b372b3627283b263b372) = box12112_5_gram422_run0 :=
  box12112_5_gram422_run0_eq

def box12112_5_gram422 : Tree 12 := .close 7 0x32b6b273b372b3627283b263b372
private theorem box12112_5_gram422_checked : box12112_5_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram422_run (by decide +kernel)

private def box12112_5_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram421_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_5_gram423_run0 : Option (Grid 12) := box12112_5_gram423_run0Rows.map Grid.ofRows
private theorem box12112_5_gram423_run0_eq : (box12112_5_gram421_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_5_gram423_run0 := by decide +kernel

private theorem box12112_5_gram423_run : box12112_5_gram421_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_5_gram423_run0 :=
  box12112_5_gram423_run0_eq

def box12112_5_gram423 : Tree 12 := .close 2 0x86328620
private theorem box12112_5_gram423_checked : box12112_5_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram423_run (by decide +kernel)

def box12112_5_gram421 : Tree 12 := .split 7 0x72857563b2637263768386526032 2 8 (-87017731008460) box12112_5_gram422 box12112_5_gram423
private theorem box12112_5_gram421_checked : box12112_5_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram421_run box12112_5_gram421_left_eq box12112_5_gram421_right_eq box12112_5_gram422_checked box12112_5_gram423_checked

def box12112_5_gram415 : Tree 12 := .split 5 0x51626532613260322130 3 6 (83995899554822) box12112_5_gram416 box12112_5_gram421
private theorem box12112_5_gram415_checked : box12112_5_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram415_run box12112_5_gram415_left_eq box12112_5_gram415_right_eq box12112_5_gram416_checked box12112_5_gram421_checked

def box12112_5_gram413 : Tree 12 := .split 2 0x72856582 2 3 (49555224108696) box12112_5_gram414 box12112_5_gram415
private theorem box12112_5_gram413_checked : box12112_5_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram412_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram413_run box12112_5_gram413_left_eq box12112_5_gram413_right_eq box12112_5_gram414_checked box12112_5_gram415_checked

private def box12112_5_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram412_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_5_gram424_run0 : Option (Grid 12) := box12112_5_gram424_run0Rows.map Grid.ofRows
private theorem box12112_5_gram424_run0_eq : (box12112_5_gram412_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_5_gram424_run0 := by decide +kernel

private theorem box12112_5_gram424_run : box12112_5_gram412_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_5_gram424_run0 :=
  box12112_5_gram424_run0_eq

private def box12112_5_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram424_run0 0 0 2 3 (49555224108696) false).map Grid.toRows)
private def box12112_5_gram424_left : Option (Grid 12) := box12112_5_gram424_leftRows.map Grid.ofRows
private theorem box12112_5_gram424_left_eq : splitChild? row12112Orientation.signs box12112_5_gram424_run0 0 0 2 3 (49555224108696) false = box12112_5_gram424_left := by decide +kernel

private def box12112_5_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram424_run0 0 0 2 3 (49555224108696) true).map Grid.toRows)
private def box12112_5_gram424_right : Option (Grid 12) := box12112_5_gram424_rightRows.map Grid.ofRows
private theorem box12112_5_gram424_right_eq : splitChild? row12112Orientation.signs box12112_5_gram424_run0 0 0 2 3 (49555224108696) true = box12112_5_gram424_right := by decide +kernel

private def box12112_5_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram424_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_5_gram425_run0 : Option (Grid 12) := box12112_5_gram425_run0Rows.map Grid.ofRows
private theorem box12112_5_gram425_run0_eq : (box12112_5_gram424_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_5_gram425_run0 := by decide +kernel

private theorem box12112_5_gram425_run : box12112_5_gram424_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_5_gram425_run0 :=
  box12112_5_gram425_run0_eq

def box12112_5_gram425 : Tree 12 := .close 2 0x63526532
private theorem box12112_5_gram425_checked : box12112_5_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram425_run (by decide +kernel)

private def box12112_5_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram424_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_5_gram426_run0 : Option (Grid 12) := box12112_5_gram426_run0Rows.map Grid.ofRows
private theorem box12112_5_gram426_run0_eq : (box12112_5_gram424_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_5_gram426_run0 := by decide +kernel

private theorem box12112_5_gram426_run : box12112_5_gram424_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_5_gram426_run0 :=
  box12112_5_gram426_run0_eq

def box12112_5_gram426 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_5_gram426_checked : box12112_5_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram424_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram426_run (by decide +kernel)

def box12112_5_gram424 : Tree 12 := .split 1 0x6582 2 3 (49555224108696) box12112_5_gram425 box12112_5_gram426
private theorem box12112_5_gram424_checked : box12112_5_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram412_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram424_run box12112_5_gram424_left_eq box12112_5_gram424_right_eq box12112_5_gram425_checked box12112_5_gram426_checked

def box12112_5_gram412 : Tree 12 := .split 2 0x61308673 2 8 (-63442039038289) box12112_5_gram413 box12112_5_gram424
private theorem box12112_5_gram412_checked : box12112_5_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram396_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram412_run box12112_5_gram412_left_eq box12112_5_gram412_right_eq box12112_5_gram413_checked box12112_5_gram424_checked

def box12112_5_gram396 : Tree 12 := .split 0 0x0 3 6 (59815841293924) box12112_5_gram397 box12112_5_gram412
theorem box12112_5_gram396_checked : box12112_5_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram395_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram396_run box12112_5_gram396_left_eq box12112_5_gram396_right_eq box12112_5_gram397_checked box12112_5_gram412_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
