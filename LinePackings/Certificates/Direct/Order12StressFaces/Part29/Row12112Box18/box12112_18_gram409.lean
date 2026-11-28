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
private def box12112_18_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram375_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_18_gram409_run0 : Option (Grid 12) := box12112_18_gram409_run0Rows.map Grid.ofRows
private theorem box12112_18_gram409_run0_eq : (box12112_18_gram375_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_18_gram409_run0 := by decide +kernel

private theorem box12112_18_gram409_run : box12112_18_gram375_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_18_gram409_run0 :=
  box12112_18_gram409_run0_eq

private def box12112_18_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram409_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram409_left : Option (Grid 12) := box12112_18_gram409_leftRows.map Grid.ofRows
private theorem box12112_18_gram409_left_eq : splitChild? row12112Orientation.signs box12112_18_gram409_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram409_left := by decide +kernel

private def box12112_18_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram409_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram409_right : Option (Grid 12) := box12112_18_gram409_rightRows.map Grid.ofRows
private theorem box12112_18_gram409_right_eq : splitChild? row12112Orientation.signs box12112_18_gram409_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram409_right := by decide +kernel

private theorem box12112_18_gram410_run : box12112_18_gram409_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram409_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram409_left

private def box12112_18_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram409_left 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram410_left : Option (Grid 12) := box12112_18_gram410_leftRows.map Grid.ofRows
private theorem box12112_18_gram410_left_eq : splitChild? row12112Orientation.signs box12112_18_gram409_left 0 0 2 3 (71772893514652) false = box12112_18_gram410_left := by decide +kernel

private def box12112_18_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram409_left 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram410_right : Option (Grid 12) := box12112_18_gram410_rightRows.map Grid.ofRows
private theorem box12112_18_gram410_right_eq : splitChild? row12112Orientation.signs box12112_18_gram409_left 0 0 2 3 (71772893514652) true = box12112_18_gram410_right := by decide +kernel

private def box12112_18_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram410_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372863272837263865265327683b2635382b16286528152653251322130))).map Grid.toRows)
private def box12112_18_gram411_run0 : Option (Grid 12) := box12112_18_gram411_run0Rows.map Grid.ofRows
private theorem box12112_18_gram411_run0_eq : (box12112_18_gram410_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372863272837263865265327683b2635382b16286528152653251322130)) = box12112_18_gram411_run0 := by decide +kernel

private theorem box12112_18_gram411_run : box12112_18_gram410_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372863272837263865265327683b2635382b16286528152653251322130) = box12112_18_gram411_run0 :=
  box12112_18_gram411_run0_eq

private def box12112_18_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram411_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram411_left : Option (Grid 12) := box12112_18_gram411_leftRows.map Grid.ofRows
private theorem box12112_18_gram411_left_eq : splitChild? row12112Orientation.signs box12112_18_gram411_run0 0 0 3 6 (4846927394696) false = box12112_18_gram411_left := by decide +kernel

private def box12112_18_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram411_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram411_right : Option (Grid 12) := box12112_18_gram411_rightRows.map Grid.ofRows
private theorem box12112_18_gram411_right_eq : splitChild? row12112Orientation.signs box12112_18_gram411_run0 0 0 3 6 (4846927394696) true = box12112_18_gram411_right := by decide +kernel

private def box12112_18_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram411_left.bind (run row12112Orientation.signs 32 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263b372b2637263b37276b3b2637263b3726532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b3b2637263b37276b3b263b372))).map Grid.toRows)
private def box12112_18_gram412_run0 : Option (Grid 12) := box12112_18_gram412_run0Rows.map Grid.ofRows
private theorem box12112_18_gram412_run0_eq : (box12112_18_gram411_left.bind (run row12112Orientation.signs 32 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263b372b2637263b37276b3b2637263b3726532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b3b2637263b37276b3b263b372)) = box12112_18_gram412_run0 := by decide +kernel

private def box12112_18_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram412_run0.bind (run row12112Orientation.signs 32 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263))).map Grid.toRows)
private def box12112_18_gram412_run32 : Option (Grid 12) := box12112_18_gram412_run32Rows.map Grid.ofRows
private theorem box12112_18_gram412_run32_eq : (box12112_18_gram412_run0.bind (run row12112Orientation.signs 32 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263)) = box12112_18_gram412_run32 := by decide +kernel

private def box12112_18_gram412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram412_run32.bind (run row12112Orientation.signs 4 0x5386a2858673b263))).map Grid.toRows)
private def box12112_18_gram412_run64 : Option (Grid 12) := box12112_18_gram412_run64Rows.map Grid.ofRows
private theorem box12112_18_gram412_run64_eq : (box12112_18_gram412_run32.bind (run row12112Orientation.signs 4 0x5386a2858673b263)) = box12112_18_gram412_run64 := by decide +kernel

private theorem box12112_18_gram412_run : box12112_18_gram411_left.bind (run row12112Orientation.signs 68 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263b372b2637263b37276b3b2637263b3726532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b3b2637263b37276b3b263b372) = box12112_18_gram412_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263b372b2637263b37276b3b2637263b3726532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b3b2637263b37276b3b263b372 box12112_18_gram412_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263 box12112_18_gram412_run32_eq (box12112_18_gram412_run64_eq))

private def box12112_18_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram412_run64 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram412_left : Option (Grid 12) := box12112_18_gram412_leftRows.map Grid.ofRows
private theorem box12112_18_gram412_left_eq : splitChild? row12112Orientation.signs box12112_18_gram412_run64 0 0 2 8 (-103808708221116) false = box12112_18_gram412_left := by decide +kernel

private def box12112_18_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram412_run64 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram412_right : Option (Grid 12) := box12112_18_gram412_rightRows.map Grid.ofRows
private theorem box12112_18_gram412_right_eq : splitChild? row12112Orientation.signs box12112_18_gram412_run64 0 0 2 8 (-103808708221116) true = box12112_18_gram412_right := by decide +kernel

private def box12112_18_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram412_left.bind (run row12112Orientation.signs 15 0x825151bab1a5a194b5636582538291825182b372a152b13281325132a251))).map Grid.toRows)
private def box12112_18_gram413_run0 : Option (Grid 12) := box12112_18_gram413_run0Rows.map Grid.ofRows
private theorem box12112_18_gram413_run0_eq : (box12112_18_gram412_left.bind (run row12112Orientation.signs 15 0x825151bab1a5a194b5636582538291825182b372a152b13281325132a251)) = box12112_18_gram413_run0 := by decide +kernel

private theorem box12112_18_gram413_run : box12112_18_gram412_left.bind (run row12112Orientation.signs 15 0x825151bab1a5a194b5636582538291825182b372a152b13281325132a251) = box12112_18_gram413_run0 :=
  box12112_18_gram413_run0_eq

def box12112_18_gram413 : Tree 12 := .close 15 0x825151bab1a5a194b5636582538291825182b372a152b13281325132a251
private theorem box12112_18_gram413_checked : box12112_18_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram413_run (by decide +kernel)

private def box12112_18_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram412_right.bind (run row12112Orientation.signs 13 0xb231b387b1a5a194b863b56365825382918251828632b1328132))).map Grid.toRows)
private def box12112_18_gram414_run0 : Option (Grid 12) := box12112_18_gram414_run0Rows.map Grid.ofRows
private theorem box12112_18_gram414_run0_eq : (box12112_18_gram412_right.bind (run row12112Orientation.signs 13 0xb231b387b1a5a194b863b56365825382918251828632b1328132)) = box12112_18_gram414_run0 := by decide +kernel

private theorem box12112_18_gram414_run : box12112_18_gram412_right.bind (run row12112Orientation.signs 13 0xb231b387b1a5a194b863b56365825382918251828632b1328132) = box12112_18_gram414_run0 :=
  box12112_18_gram414_run0_eq

def box12112_18_gram414 : Tree 12 := .close 13 0xb231b387b1a5a194b863b56365825382918251828632b1328132
private theorem box12112_18_gram414_checked : box12112_18_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram414_run (by decide +kernel)

def box12112_18_gram412 : Tree 12 := .split 68 0x5386a2858673b2637263b372a152a8b5a28576b3b873b563b2637263b372b832653251325386a8b576b3b8738673b563b2637263b3726532538676b38673b2637263b37276b3b263b372b2637263b37276b3b2637263b3726532538676b38673b2637263b372653276b3b2637263b37276b3b2637263b372538676b3b2637263b37276b3b263b372 2 8 (-103808708221116) box12112_18_gram413 box12112_18_gram414
private theorem box12112_18_gram412_checked : box12112_18_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram412_run box12112_18_gram412_left_eq box12112_18_gram412_right_eq box12112_18_gram413_checked box12112_18_gram414_checked

private def box12112_18_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram411_right.bind (run row12112Orientation.signs 32 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b873b863b37286326132))).map Grid.toRows)
private def box12112_18_gram415_run0 : Option (Grid 12) := box12112_18_gram415_run0Rows.map Grid.ofRows
private theorem box12112_18_gram415_run0_eq : (box12112_18_gram411_right.bind (run row12112Orientation.signs 32 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b873b863b37286326132)) = box12112_18_gram415_run0 := by decide +kernel

private def box12112_18_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram415_run0.bind (run row12112Orientation.signs 22 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563))).map Grid.toRows)
private def box12112_18_gram415_run32 : Option (Grid 12) := box12112_18_gram415_run32Rows.map Grid.ofRows
private theorem box12112_18_gram415_run32_eq : (box12112_18_gram415_run0.bind (run row12112Orientation.signs 22 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563)) = box12112_18_gram415_run32 := by decide +kernel

private theorem box12112_18_gram415_run : box12112_18_gram411_right.bind (run row12112Orientation.signs 54 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b873b863b37286326132) = box12112_18_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b873b863b37286326132 box12112_18_gram415_run0_eq (box12112_18_gram415_run32_eq)

def box12112_18_gram415 : Tree 12 := .close 54 0x51a4a154a152a2b15461a25151baa1b5b1a5b563b263b372a1526532b132513254ba51baa2b85386b1a5b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b873b863b37286326132
private theorem box12112_18_gram415_checked : box12112_18_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram411_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram415_run (by decide +kernel)

def box12112_18_gram411 : Tree 12 := .split 20 0xb263b372b263b372b263b372863272837263865265327683b2635382b16286528152653251322130 3 6 (4846927394696) box12112_18_gram412 box12112_18_gram415
private theorem box12112_18_gram411_checked : box12112_18_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram411_run box12112_18_gram411_left_eq box12112_18_gram411_right_eq box12112_18_gram412_checked box12112_18_gram415_checked

private def box12112_18_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram410_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_18_gram416_run0 : Option (Grid 12) := box12112_18_gram416_run0Rows.map Grid.ofRows
private theorem box12112_18_gram416_run0_eq : (box12112_18_gram410_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_18_gram416_run0 := by decide +kernel

private theorem box12112_18_gram416_run : box12112_18_gram410_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_18_gram416_run0 :=
  box12112_18_gram416_run0_eq

private def box12112_18_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram416_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram416_left : Option (Grid 12) := box12112_18_gram416_leftRows.map Grid.ofRows
private theorem box12112_18_gram416_left_eq : splitChild? row12112Orientation.signs box12112_18_gram416_run0 0 0 3 6 (4846927394696) false = box12112_18_gram416_left := by decide +kernel

private def box12112_18_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram416_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram416_right : Option (Grid 12) := box12112_18_gram416_rightRows.map Grid.ofRows
private theorem box12112_18_gram416_right_eq : splitChild? row12112Orientation.signs box12112_18_gram416_run0 0 0 3 6 (4846927394696) true = box12112_18_gram416_right := by decide +kernel

private def box12112_18_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram416_left.bind (run row12112Orientation.signs 6 0x72639362b162906261326032))).map Grid.toRows)
private def box12112_18_gram417_run0 : Option (Grid 12) := box12112_18_gram417_run0Rows.map Grid.ofRows
private theorem box12112_18_gram417_run0_eq : (box12112_18_gram416_left.bind (run row12112Orientation.signs 6 0x72639362b162906261326032)) = box12112_18_gram417_run0 := by decide +kernel

private theorem box12112_18_gram417_run : box12112_18_gram416_left.bind (run row12112Orientation.signs 6 0x72639362b162906261326032) = box12112_18_gram417_run0 :=
  box12112_18_gram417_run0_eq

private def box12112_18_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram417_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram417_left : Option (Grid 12) := box12112_18_gram417_leftRows.map Grid.ofRows
private theorem box12112_18_gram417_left_eq : splitChild? row12112Orientation.signs box12112_18_gram417_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram417_left := by decide +kernel

private def box12112_18_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram417_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram417_right : Option (Grid 12) := box12112_18_gram417_rightRows.map Grid.ofRows
private theorem box12112_18_gram417_right_eq : splitChild? row12112Orientation.signs box12112_18_gram417_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram417_right := by decide +kernel

private def box12112_18_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram417_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_18_gram418_run0 : Option (Grid 12) := box12112_18_gram418_run0Rows.map Grid.ofRows
private theorem box12112_18_gram418_run0_eq : (box12112_18_gram417_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_18_gram418_run0 := by decide +kernel

private theorem box12112_18_gram418_run : box12112_18_gram417_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_18_gram418_run0 :=
  box12112_18_gram418_run0_eq

private def box12112_18_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram418_run0 0 0 2 3 (79848807956775) false).map Grid.toRows)
private def box12112_18_gram418_left : Option (Grid 12) := box12112_18_gram418_leftRows.map Grid.ofRows
private theorem box12112_18_gram418_left_eq : splitChild? row12112Orientation.signs box12112_18_gram418_run0 0 0 2 3 (79848807956775) false = box12112_18_gram418_left := by decide +kernel

private def box12112_18_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram418_run0 0 0 2 3 (79848807956775) true).map Grid.toRows)
private def box12112_18_gram418_right : Option (Grid 12) := box12112_18_gram418_rightRows.map Grid.ofRows
private theorem box12112_18_gram418_right_eq : splitChild? row12112Orientation.signs box12112_18_gram418_run0 0 0 2 3 (79848807956775) true = box12112_18_gram418_right := by decide +kernel

private def box12112_18_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram418_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563a98265829182b372b1729271a251a82186909286b26380635182b37286326532813271329071a2518690a194728391837183b26370635382936290628652815281325132603292712130))).map Grid.toRows)
private def box12112_18_gram419_run0 : Option (Grid 12) := box12112_18_gram419_run0Rows.map Grid.ofRows
private theorem box12112_18_gram419_run0_eq : (box12112_18_gram418_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563a98265829182b372b1729271a251a82186909286b26380635182b37286326532813271329071a2518690a194728391837183b26370635382936290628652815281325132603292712130)) = box12112_18_gram419_run0 := by decide +kernel

private def box12112_18_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram419_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b563a98265829182b372b172))).map Grid.toRows)
private def box12112_18_gram419_run32 : Option (Grid 12) := box12112_18_gram419_run32Rows.map Grid.ofRows
private theorem box12112_18_gram419_run32_eq : (box12112_18_gram419_run0.bind (run row12112Orientation.signs 8 0xb1a5a194b563a98265829182b372b172)) = box12112_18_gram419_run32 := by decide +kernel

private theorem box12112_18_gram419_run : box12112_18_gram418_left.bind (run row12112Orientation.signs 40 0xb1a5a194b563a98265829182b372b1729271a251a82186909286b26380635182b37286326532813271329071a2518690a194728391837183b26370635382936290628652815281325132603292712130) = box12112_18_gram419_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a5a194b563a98265829182b372b1729271a251a82186909286b26380635182b37286326532813271329071a2518690a194728391837183b26370635382936290628652815281325132603292712130 box12112_18_gram419_run0_eq (box12112_18_gram419_run32_eq)

def box12112_18_gram419 : Tree 12 := .close 40 0xb1a5a194b563a98265829182b372b1729271a251a82186909286b26380635182b37286326532813271329071a2518690a194728391837183b26370635382936290628652815281325132603292712130
private theorem box12112_18_gram419_checked : box12112_18_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram418_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram419_run (by decide +kernel)

private def box12112_18_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram418_right.bind (run row12112Orientation.signs 12 0x829692869271869072839183865286326532813260322130))).map Grid.toRows)
private def box12112_18_gram420_run0 : Option (Grid 12) := box12112_18_gram420_run0Rows.map Grid.ofRows
private theorem box12112_18_gram420_run0_eq : (box12112_18_gram418_right.bind (run row12112Orientation.signs 12 0x829692869271869072839183865286326532813260322130)) = box12112_18_gram420_run0 := by decide +kernel

private theorem box12112_18_gram420_run : box12112_18_gram418_right.bind (run row12112Orientation.signs 12 0x829692869271869072839183865286326532813260322130) = box12112_18_gram420_run0 :=
  box12112_18_gram420_run0_eq

def box12112_18_gram420 : Tree 12 := .close 12 0x829692869271869072839183865286326532813260322130
private theorem box12112_18_gram420_checked : box12112_18_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram420_run (by decide +kernel)

def box12112_18_gram418 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (79848807956775) box12112_18_gram419 box12112_18_gram420
private theorem box12112_18_gram418_checked : box12112_18_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram418_run box12112_18_gram418_left_eq box12112_18_gram418_right_eq box12112_18_gram419_checked box12112_18_gram420_checked

private def box12112_18_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram417_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b26372838652))).map Grid.toRows)
private def box12112_18_gram421_run0 : Option (Grid 12) := box12112_18_gram421_run0Rows.map Grid.ofRows
private theorem box12112_18_gram421_run0_eq : (box12112_18_gram417_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b26372838652)) = box12112_18_gram421_run0 := by decide +kernel

private theorem box12112_18_gram421_run : box12112_18_gram417_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b26372838652) = box12112_18_gram421_run0 :=
  box12112_18_gram421_run0_eq

private def box12112_18_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram421_run0 0 0 2 3 (79848807956775) false).map Grid.toRows)
private def box12112_18_gram421_left : Option (Grid 12) := box12112_18_gram421_leftRows.map Grid.ofRows
private theorem box12112_18_gram421_left_eq : splitChild? row12112Orientation.signs box12112_18_gram421_run0 0 0 2 3 (79848807956775) false = box12112_18_gram421_left := by decide +kernel

private def box12112_18_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram421_run0 0 0 2 3 (79848807956775) true).map Grid.toRows)
private def box12112_18_gram421_right : Option (Grid 12) := box12112_18_gram421_rightRows.map Grid.ofRows
private theorem box12112_18_gram421_right_eq : splitChild? row12112Orientation.signs box12112_18_gram421_run0 0 0 2 3 (79848807956775) true = box12112_18_gram421_right := by decide +kernel

private def box12112_18_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram421_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658291825182b372b1728632813271322130))).map Grid.toRows)
private def box12112_18_gram422_run0 : Option (Grid 12) := box12112_18_gram422_run0Rows.map Grid.ofRows
private theorem box12112_18_gram422_run0_eq : (box12112_18_gram421_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658291825182b372b1728632813271322130)) = box12112_18_gram422_run0 := by decide +kernel

private theorem box12112_18_gram422_run : box12112_18_gram421_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658291825182b372b1728632813271322130) = box12112_18_gram422_run0 :=
  box12112_18_gram422_run0_eq

def box12112_18_gram422 : Tree 12 := .close 12 0xb1a5a194b563658291825182b372b1728632813271322130
private theorem box12112_18_gram422_checked : box12112_18_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram422_run (by decide +kernel)

private def box12112_18_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram421_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563658253825182b372b17293628632653281327132513292712130))).map Grid.toRows)
private def box12112_18_gram423_run0 : Option (Grid 12) := box12112_18_gram423_run0Rows.map Grid.ofRows
private theorem box12112_18_gram423_run0_eq : (box12112_18_gram421_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563658253825182b372b17293628632653281327132513292712130)) = box12112_18_gram423_run0 := by decide +kernel

private theorem box12112_18_gram423_run : box12112_18_gram421_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563658253825182b372b17293628632653281327132513292712130) = box12112_18_gram423_run0 :=
  box12112_18_gram423_run0_eq

def box12112_18_gram423 : Tree 12 := .close 17 0xb1a5a1949183b563658253825182b372b17293628632653281327132513292712130
private theorem box12112_18_gram423_checked : box12112_18_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram423_run (by decide +kernel)

def box12112_18_gram421 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b372b26372838652 2 3 (79848807956775) box12112_18_gram422 box12112_18_gram423
private theorem box12112_18_gram421_checked : box12112_18_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram421_run box12112_18_gram421_left_eq box12112_18_gram421_right_eq box12112_18_gram422_checked box12112_18_gram423_checked

def box12112_18_gram417 : Tree 12 := .split 6 0x72639362b162906261326032 2 8 (-103808708221116) box12112_18_gram418 box12112_18_gram421
private theorem box12112_18_gram417_checked : box12112_18_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram417_run box12112_18_gram417_left_eq box12112_18_gram417_right_eq box12112_18_gram418_checked box12112_18_gram421_checked

private def box12112_18_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram416_right.bind (run row12112Orientation.signs 7 0x9362b16290628652653261326032))).map Grid.toRows)
private def box12112_18_gram424_run0 : Option (Grid 12) := box12112_18_gram424_run0Rows.map Grid.ofRows
private theorem box12112_18_gram424_run0_eq : (box12112_18_gram416_right.bind (run row12112Orientation.signs 7 0x9362b16290628652653261326032)) = box12112_18_gram424_run0 := by decide +kernel

private theorem box12112_18_gram424_run : box12112_18_gram416_right.bind (run row12112Orientation.signs 7 0x9362b16290628652653261326032) = box12112_18_gram424_run0 :=
  box12112_18_gram424_run0_eq

private def box12112_18_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram424_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram424_left : Option (Grid 12) := box12112_18_gram424_leftRows.map Grid.ofRows
private theorem box12112_18_gram424_left_eq : splitChild? row12112Orientation.signs box12112_18_gram424_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram424_left := by decide +kernel

private def box12112_18_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram424_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram424_right : Option (Grid 12) := box12112_18_gram424_rightRows.map Grid.ofRows
private theorem box12112_18_gram424_right_eq : splitChild? row12112Orientation.signs box12112_18_gram424_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram424_right := by decide +kernel

private def box12112_18_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram424_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132))).map Grid.toRows)
private def box12112_18_gram425_run0 : Option (Grid 12) := box12112_18_gram425_run0Rows.map Grid.ofRows
private theorem box12112_18_gram425_run0_eq : (box12112_18_gram424_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132)) = box12112_18_gram425_run0 := by decide +kernel

private theorem box12112_18_gram425_run : box12112_18_gram424_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132) = box12112_18_gram425_run0 :=
  box12112_18_gram425_run0_eq

private def box12112_18_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram425_run0 0 0 2 3 (79848807956775) false).map Grid.toRows)
private def box12112_18_gram425_left : Option (Grid 12) := box12112_18_gram425_leftRows.map Grid.ofRows
private theorem box12112_18_gram425_left_eq : splitChild? row12112Orientation.signs box12112_18_gram425_run0 0 0 2 3 (79848807956775) false = box12112_18_gram425_left := by decide +kernel

private def box12112_18_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram425_run0 0 0 2 3 (79848807956775) true).map Grid.toRows)
private def box12112_18_gram425_right : Option (Grid 12) := box12112_18_gram425_rightRows.map Grid.ofRows
private theorem box12112_18_gram425_right_eq : splitChild? row12112Orientation.signs box12112_18_gram425_run0 0 0 2 3 (79848807956775) true = box12112_18_gram425_right := by decide +kernel

private def box12112_18_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram425_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271325132b276a1947683728391836582538293628632))).map Grid.toRows)
private def box12112_18_gram426_run0 : Option (Grid 12) := box12112_18_gram426_run0Rows.map Grid.ofRows
private theorem box12112_18_gram426_run0_eq : (box12112_18_gram425_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271325132b276a1947683728391836582538293628632)) = box12112_18_gram426_run0 := by decide +kernel

private theorem box12112_18_gram426_run : box12112_18_gram425_left.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37271325132b276a1947683728391836582538293628632) = box12112_18_gram426_run0 :=
  box12112_18_gram426_run0_eq

def box12112_18_gram426 : Tree 12 := .close 16 0x21b7b1a5b563b263b37271325132b276a1947683728391836582538293628632
private theorem box12112_18_gram426_checked : box12112_18_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram425_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram426_run (by decide +kernel)

private def box12112_18_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram425_right.bind (run row12112Orientation.signs 25 0x6194648384914321869091838163806393629062439186904210928691834253938293629062863281326132603292712130))).map Grid.toRows)
private def box12112_18_gram427_run0 : Option (Grid 12) := box12112_18_gram427_run0Rows.map Grid.ofRows
private theorem box12112_18_gram427_run0_eq : (box12112_18_gram425_right.bind (run row12112Orientation.signs 25 0x6194648384914321869091838163806393629062439186904210928691834253938293629062863281326132603292712130)) = box12112_18_gram427_run0 := by decide +kernel

private theorem box12112_18_gram427_run : box12112_18_gram425_right.bind (run row12112Orientation.signs 25 0x6194648384914321869091838163806393629062439186904210928691834253938293629062863281326132603292712130) = box12112_18_gram427_run0 :=
  box12112_18_gram427_run0_eq

def box12112_18_gram427 : Tree 12 := .close 25 0x6194648384914321869091838163806393629062439186904210928691834253938293629062863281326132603292712130
private theorem box12112_18_gram427_checked : box12112_18_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram427_run (by decide +kernel)

def box12112_18_gram425 : Tree 12 := .split 10 0x8690907172857063752176837283918386328132 2 3 (79848807956775) box12112_18_gram426 box12112_18_gram427
private theorem box12112_18_gram425_checked : box12112_18_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram425_run box12112_18_gram425_left_eq box12112_18_gram425_right_eq box12112_18_gram426_checked box12112_18_gram427_checked

private def box12112_18_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram424_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183815251bab1a5b172a152a251a285a8b5b873b863b563b263b372b263b372b263b372b263b376a19476837283718372636582918251828632813281307683538286528032))).map Grid.toRows)
private def box12112_18_gram428_run0 : Option (Grid 12) := box12112_18_gram428_run0Rows.map Grid.ofRows
private theorem box12112_18_gram428_run0_eq : (box12112_18_gram424_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183815251bab1a5b172a152a251a285a8b5b873b863b563b263b372b263b372b263b372b263b376a19476837283718372636582918251828632813281307683538286528032)) = box12112_18_gram428_run0 := by decide +kernel

private def box12112_18_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram428_run0.bind (run row12112Orientation.signs 6 0x21b7b1a5a1949183815251ba))).map Grid.toRows)
private def box12112_18_gram428_run32 : Option (Grid 12) := box12112_18_gram428_run32Rows.map Grid.ofRows
private theorem box12112_18_gram428_run32_eq : (box12112_18_gram428_run0.bind (run row12112Orientation.signs 6 0x21b7b1a5a1949183815251ba)) = box12112_18_gram428_run32 := by decide +kernel

private theorem box12112_18_gram428_run : box12112_18_gram424_right.bind (run row12112Orientation.signs 38 0x21b7b1a5a1949183815251bab1a5b172a152a251a285a8b5b873b863b563b263b372b263b372b263b372b263b376a19476837283718372636582918251828632813281307683538286528032) = box12112_18_gram428_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21b7b1a5a1949183815251bab1a5b172a152a251a285a8b5b873b863b563b263b372b263b372b263b372b263b376a19476837283718372636582918251828632813281307683538286528032 box12112_18_gram428_run0_eq (box12112_18_gram428_run32_eq)

def box12112_18_gram428 : Tree 12 := .close 38 0x21b7b1a5a1949183815251bab1a5b172a152a251a285a8b5b873b863b563b263b372b263b372b263b372b263b376a19476837283718372636582918251828632813281307683538286528032
private theorem box12112_18_gram428_checked : box12112_18_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram424_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram428_run (by decide +kernel)

def box12112_18_gram424 : Tree 12 := .split 7 0x9362b16290628652653261326032 2 8 (-103808708221116) box12112_18_gram425 box12112_18_gram428
private theorem box12112_18_gram424_checked : box12112_18_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram424_run box12112_18_gram424_left_eq box12112_18_gram424_right_eq box12112_18_gram425_checked box12112_18_gram428_checked

def box12112_18_gram416 : Tree 12 := .split 4 0x9271728351322130 3 6 (4846927394696) box12112_18_gram417 box12112_18_gram424
private theorem box12112_18_gram416_checked : box12112_18_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram416_run box12112_18_gram416_left_eq box12112_18_gram416_right_eq box12112_18_gram417_checked box12112_18_gram424_checked

def box12112_18_gram410 : Tree 12 := .split 0 0x0 2 3 (71772893514652) box12112_18_gram411 box12112_18_gram416
private theorem box12112_18_gram410_checked : box12112_18_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram410_run box12112_18_gram410_left_eq box12112_18_gram410_right_eq box12112_18_gram411_checked box12112_18_gram416_checked

private def box12112_18_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram409_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_18_gram429_run0 : Option (Grid 12) := box12112_18_gram429_run0Rows.map Grid.ofRows
private theorem box12112_18_gram429_run0_eq : (box12112_18_gram409_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_18_gram429_run0 := by decide +kernel

private theorem box12112_18_gram429_run : box12112_18_gram409_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_18_gram429_run0 :=
  box12112_18_gram429_run0_eq

private def box12112_18_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram429_run0 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram429_left : Option (Grid 12) := box12112_18_gram429_leftRows.map Grid.ofRows
private theorem box12112_18_gram429_left_eq : splitChild? row12112Orientation.signs box12112_18_gram429_run0 0 0 2 3 (71772893514652) false = box12112_18_gram429_left := by decide +kernel

private def box12112_18_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram429_run0 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram429_right : Option (Grid 12) := box12112_18_gram429_rightRows.map Grid.ofRows
private theorem box12112_18_gram429_right_eq : splitChild? row12112Orientation.signs box12112_18_gram429_run0 0 0 2 3 (71772893514652) true = box12112_18_gram429_right := by decide +kernel

private def box12112_18_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram429_left.bind (run row12112Orientation.signs 10 0x8194918284619286826381638632813261322130))).map Grid.toRows)
private def box12112_18_gram430_run0 : Option (Grid 12) := box12112_18_gram430_run0Rows.map Grid.ofRows
private theorem box12112_18_gram430_run0_eq : (box12112_18_gram429_left.bind (run row12112Orientation.signs 10 0x8194918284619286826381638632813261322130)) = box12112_18_gram430_run0 := by decide +kernel

private theorem box12112_18_gram430_run : box12112_18_gram429_left.bind (run row12112Orientation.signs 10 0x8194918284619286826381638632813261322130) = box12112_18_gram430_run0 :=
  box12112_18_gram430_run0_eq

def box12112_18_gram430 : Tree 12 := .close 10 0x8194918284619286826381638632813261322130
private theorem box12112_18_gram430_checked : box12112_18_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram429_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram430_run (by decide +kernel)

private def box12112_18_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram429_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3724210b27676837283726353825182b1628632813251322130))).map Grid.toRows)
private def box12112_18_gram431_run0 : Option (Grid 12) := box12112_18_gram431_run0Rows.map Grid.ofRows
private theorem box12112_18_gram431_run0_eq : (box12112_18_gram429_right.bind (run row12112Orientation.signs 32 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3724210b27676837283726353825182b1628632813251322130)) = box12112_18_gram431_run0 := by decide +kernel

private def box12112_18_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram431_run0.bind (run row12112Orientation.signs 20 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_18_gram431_run32 : Option (Grid 12) := box12112_18_gram431_run32Rows.map Grid.ofRows
private theorem box12112_18_gram431_run32_eq : (box12112_18_gram431_run0.bind (run row12112Orientation.signs 20 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387)) = box12112_18_gram431_run32 := by decide +kernel

private theorem box12112_18_gram431_run : box12112_18_gram429_right.bind (run row12112Orientation.signs 52 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3724210b27676837283726353825182b1628632813251322130) = box12112_18_gram431_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3724210b27676837283726353825182b1628632813251322130 box12112_18_gram431_run0_eq (box12112_18_gram431_run32_eq)

private def box12112_18_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram431_run32 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram431_left : Option (Grid 12) := box12112_18_gram431_leftRows.map Grid.ofRows
private theorem box12112_18_gram431_left_eq : splitChild? row12112Orientation.signs box12112_18_gram431_run32 0 0 3 6 (4846927394696) false = box12112_18_gram431_left := by decide +kernel

private def box12112_18_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram431_run32 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram431_right : Option (Grid 12) := box12112_18_gram431_rightRows.map Grid.ofRows
private theorem box12112_18_gram431_right_eq : splitChild? row12112Orientation.signs box12112_18_gram431_run32 0 0 3 6 (4846927394696) true = box12112_18_gram431_right := by decide +kernel

private def box12112_18_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram431_left.bind (run row12112Orientation.signs 32 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251baa2b8b38753869286a8b576b3b8738673b863b563b2637263a1526532b132a2b8b3875386a8b576b3b8738673b863b563b2636532b387538676b3b873b8636532))).map Grid.toRows)
private def box12112_18_gram432_run0 : Option (Grid 12) := box12112_18_gram432_run0Rows.map Grid.ofRows
private theorem box12112_18_gram432_run0_eq : (box12112_18_gram431_left.bind (run row12112Orientation.signs 32 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251baa2b8b38753869286a8b576b3b8738673b863b563b2637263a1526532b132a2b8b3875386a8b576b3b8738673b863b563b2636532b387538676b3b873b8636532)) = box12112_18_gram432_run0 := by decide +kernel

private def box12112_18_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram432_run0.bind (run row12112Orientation.signs 32 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251ba))).map Grid.toRows)
private def box12112_18_gram432_run32 : Option (Grid 12) := box12112_18_gram432_run32Rows.map Grid.ofRows
private theorem box12112_18_gram432_run32_eq : (box12112_18_gram432_run0.bind (run row12112Orientation.signs 32 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251ba)) = box12112_18_gram432_run32 := by decide +kernel

private def box12112_18_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram432_run32.bind (run row12112Orientation.signs 21 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8))).map Grid.toRows)
private def box12112_18_gram432_run64 : Option (Grid 12) := box12112_18_gram432_run64Rows.map Grid.ofRows
private theorem box12112_18_gram432_run64_eq : (box12112_18_gram432_run32.bind (run row12112Orientation.signs 21 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8)) = box12112_18_gram432_run64 := by decide +kernel

private theorem box12112_18_gram432_run : box12112_18_gram431_left.bind (run row12112Orientation.signs 85 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251baa2b8b38753869286a8b576b3b8738673b863b563b2637263a1526532b132a2b8b3875386a8b576b3b8738673b863b563b2636532b387538676b3b873b8636532) = box12112_18_gram432_run64 :=
  run_from_eq row12112Orientation.signs 32 53 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251baa2b8b38753869286a8b576b3b8738673b863b563b2637263a1526532b132a2b8b3875386a8b576b3b8738673b863b563b2636532b387538676b3b873b8636532 box12112_18_gram432_run0_eq (run_from_eq row12112Orientation.signs 32 21 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251ba box12112_18_gram432_run32_eq (box12112_18_gram432_run64_eq))

def box12112_18_gram432 : Tree 12 := .close 85 0xb194b9839183b873b8638163b38293628632b13261329271324142a591a4b87343b2a152425151baa2b8b38754969286a8b542a5b873b563b263b8326532b13251329571752151baa2b8b3875386a8b591a4b8738673b563b2639182a152b8326532b1327132513251baa2b8b38753869286a8b576b3b8738673b863b563b2637263a1526532b132a2b8b3875386a8b576b3b8738673b863b563b2636532b387538676b3b873b8636532
private theorem box12112_18_gram432_checked : box12112_18_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram432_run (by decide +kernel)

private def box12112_18_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram431_right.bind (run row12112Orientation.signs 9 0x432143984285936292718461816386326132))).map Grid.toRows)
private def box12112_18_gram433_run0 : Option (Grid 12) := box12112_18_gram433_run0Rows.map Grid.ofRows
private theorem box12112_18_gram433_run0_eq : (box12112_18_gram431_right.bind (run row12112Orientation.signs 9 0x432143984285936292718461816386326132)) = box12112_18_gram433_run0 := by decide +kernel

private theorem box12112_18_gram433_run : box12112_18_gram431_right.bind (run row12112Orientation.signs 9 0x432143984285936292718461816386326132) = box12112_18_gram433_run0 :=
  box12112_18_gram433_run0_eq

def box12112_18_gram433 : Tree 12 := .close 9 0x432143984285936292718461816386326132
private theorem box12112_18_gram433_checked : box12112_18_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram433_run (by decide +kernel)

def box12112_18_gram431 : Tree 12 := .split 52 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b263b3724210b27676837283726353825182b1628632813251322130 3 6 (4846927394696) box12112_18_gram432 box12112_18_gram433
private theorem box12112_18_gram431_checked : box12112_18_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram429_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram431_run box12112_18_gram431_left_eq box12112_18_gram431_right_eq box12112_18_gram432_checked box12112_18_gram433_checked

def box12112_18_gram429 : Tree 12 := .split 1 0x8652 2 3 (71772893514652) box12112_18_gram430 box12112_18_gram431
private theorem box12112_18_gram429_checked : box12112_18_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram409_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram429_run box12112_18_gram429_left_eq box12112_18_gram429_right_eq box12112_18_gram430_checked box12112_18_gram431_checked

def box12112_18_gram409 : Tree 12 := .split 3 0x512050636532 2 8 (-92309950884087) box12112_18_gram410 box12112_18_gram429
theorem box12112_18_gram409_checked : box12112_18_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram409_run box12112_18_gram409_left_eq box12112_18_gram409_right_eq box12112_18_gram410_checked box12112_18_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
