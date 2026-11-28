module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_5_gram409_run : box27031_5_gram345_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram345_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram345_right

private def box27031_5_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram345_right 0 0 0 7 (86737045200005) false).map Grid.toRows)
private def box27031_5_gram409_left : Option (Grid 12) := box27031_5_gram409_leftRows.map Grid.ofRows
private theorem box27031_5_gram409_left_eq : splitChild? row27031Orientation.signs box27031_5_gram345_right 0 0 0 7 (86737045200005) false = box27031_5_gram409_left := by decide +kernel

private def box27031_5_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram345_right 0 0 0 7 (86737045200005) true).map Grid.toRows)
private def box27031_5_gram409_right : Option (Grid 12) := box27031_5_gram409_rightRows.map Grid.ofRows
private theorem box27031_5_gram409_right_eq : splitChild? row27031Orientation.signs box27031_5_gram345_right 0 0 0 7 (86737045200005) true = box27031_5_gram409_right := by decide +kernel

private def box27031_5_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram409_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_5_gram410_run0 : Option (Grid 12) := box27031_5_gram410_run0Rows.map Grid.ofRows
private theorem box27031_5_gram410_run0_eq : (box27031_5_gram409_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_5_gram410_run0 := by decide +kernel

private theorem box27031_5_gram410_run : box27031_5_gram409_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_5_gram410_run0 :=
  box27031_5_gram410_run0_eq

private def box27031_5_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram410_run0 0 0 0 10 (31001154100544) false).map Grid.toRows)
private def box27031_5_gram410_left : Option (Grid 12) := box27031_5_gram410_leftRows.map Grid.ofRows
private theorem box27031_5_gram410_left_eq : splitChild? row27031Orientation.signs box27031_5_gram410_run0 0 0 0 10 (31001154100544) false = box27031_5_gram410_left := by decide +kernel

private def box27031_5_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram410_run0 0 0 0 10 (31001154100544) true).map Grid.toRows)
private def box27031_5_gram410_right : Option (Grid 12) := box27031_5_gram410_rightRows.map Grid.ofRows
private theorem box27031_5_gram410_right_eq : splitChild? row27031Orientation.signs box27031_5_gram410_run0 0 0 0 10 (31001154100544) true = box27031_5_gram410_right := by decide +kernel

private def box27031_5_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram410_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310))).map Grid.toRows)
private def box27031_5_gram411_run0 : Option (Grid 12) := box27031_5_gram411_run0Rows.map Grid.ofRows
private theorem box27031_5_gram411_run0_eq : (box27031_5_gram410_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310)) = box27031_5_gram411_run0 := by decide +kernel

private theorem box27031_5_gram411_run : box27031_5_gram410_left.bind (run row27031Orientation.signs 5 0x87a080a3a430a410a310) = box27031_5_gram411_run0 :=
  box27031_5_gram411_run0_eq

private def box27031_5_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram411_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram411_left : Option (Grid 12) := box27031_5_gram411_leftRows.map Grid.ofRows
private theorem box27031_5_gram411_left_eq : splitChild? row27031Orientation.signs box27031_5_gram411_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram411_left := by decide +kernel

private def box27031_5_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram411_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram411_right : Option (Grid 12) := box27031_5_gram411_rightRows.map Grid.ofRows
private theorem box27031_5_gram411_right_eq : splitChild? row27031Orientation.signs box27031_5_gram411_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram411_right := by decide +kernel

private def box27031_5_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram411_left.bind (run row27031Orientation.signs 19 0x9072927090a470a4a974a07474a0a480804384a0a480804384a0847080a3a340a4979074a470))).map Grid.toRows)
private def box27031_5_gram412_run0 : Option (Grid 12) := box27031_5_gram412_run0Rows.map Grid.ofRows
private theorem box27031_5_gram412_run0_eq : (box27031_5_gram411_left.bind (run row27031Orientation.signs 19 0x9072927090a470a4a974a07474a0a480804384a0a480804384a0847080a3a340a4979074a470)) = box27031_5_gram412_run0 := by decide +kernel

private theorem box27031_5_gram412_run : box27031_5_gram411_left.bind (run row27031Orientation.signs 19 0x9072927090a470a4a974a07474a0a480804384a0a480804384a0847080a3a340a4979074a470) = box27031_5_gram412_run0 :=
  box27031_5_gram412_run0_eq

def box27031_5_gram412 : Tree 12 := .close 19 0x9072927090a470a4a974a07474a0a480804384a0a480804384a0847080a3a340a4979074a470
private theorem box27031_5_gram412_checked : box27031_5_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram411_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram412_run (by decide +kernel)

private def box27031_5_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram411_right.bind (run row27031Orientation.signs 14 0xa0848074804387a187a084a0a1407140713080437341a47084707140))).map Grid.toRows)
private def box27031_5_gram413_run0 : Option (Grid 12) := box27031_5_gram413_run0Rows.map Grid.ofRows
private theorem box27031_5_gram413_run0_eq : (box27031_5_gram411_right.bind (run row27031Orientation.signs 14 0xa0848074804387a187a084a0a1407140713080437341a47084707140)) = box27031_5_gram413_run0 := by decide +kernel

private theorem box27031_5_gram413_run : box27031_5_gram411_right.bind (run row27031Orientation.signs 14 0xa0848074804387a187a084a0a1407140713080437341a47084707140) = box27031_5_gram413_run0 :=
  box27031_5_gram413_run0_eq

def box27031_5_gram413 : Tree 12 := .close 14 0xa0848074804387a187a084a0a1407140713080437341a47084707140
private theorem box27031_5_gram413_checked : box27031_5_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram411_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram413_run (by decide +kernel)

def box27031_5_gram411 : Tree 12 := .split 5 0x87a080a3a430a410a310 4 7 (-65738790323292) box27031_5_gram412 box27031_5_gram413
private theorem box27031_5_gram411_checked : box27031_5_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram410_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram411_run box27031_5_gram411_left_eq box27031_5_gram411_right_eq box27031_5_gram412_checked box27031_5_gram413_checked

private def box27031_5_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram410_right.bind (run row27031Orientation.signs 3 0x713073a0a430))).map Grid.toRows)
private def box27031_5_gram414_run0 : Option (Grid 12) := box27031_5_gram414_run0Rows.map Grid.ofRows
private theorem box27031_5_gram414_run0_eq : (box27031_5_gram410_right.bind (run row27031Orientation.signs 3 0x713073a0a430)) = box27031_5_gram414_run0 := by decide +kernel

private theorem box27031_5_gram414_run : box27031_5_gram410_right.bind (run row27031Orientation.signs 3 0x713073a0a430) = box27031_5_gram414_run0 :=
  box27031_5_gram414_run0_eq

private def box27031_5_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram414_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram414_left : Option (Grid 12) := box27031_5_gram414_leftRows.map Grid.ofRows
private theorem box27031_5_gram414_left_eq : splitChild? row27031Orientation.signs box27031_5_gram414_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram414_left := by decide +kernel

private def box27031_5_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram414_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram414_right : Option (Grid 12) := box27031_5_gram414_rightRows.map Grid.ofRows
private theorem box27031_5_gram414_right_eq : splitChild? row27031Orientation.signs box27031_5_gram414_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram414_right := by decide +kernel

private def box27031_5_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram414_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_5_gram415_run0 : Option (Grid 12) := box27031_5_gram415_run0Rows.map Grid.ofRows
private theorem box27031_5_gram415_run0_eq : (box27031_5_gram414_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_5_gram415_run0 := by decide +kernel

private theorem box27031_5_gram415_run : box27031_5_gram414_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_5_gram415_run0 :=
  box27031_5_gram415_run0_eq

private def box27031_5_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram415_run0 0 0 0 7 (52860299718845) false).map Grid.toRows)
private def box27031_5_gram415_left : Option (Grid 12) := box27031_5_gram415_leftRows.map Grid.ofRows
private theorem box27031_5_gram415_left_eq : splitChild? row27031Orientation.signs box27031_5_gram415_run0 0 0 0 7 (52860299718845) false = box27031_5_gram415_left := by decide +kernel

private def box27031_5_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram415_run0 0 0 0 7 (52860299718845) true).map Grid.toRows)
private def box27031_5_gram415_right : Option (Grid 12) := box27031_5_gram415_rightRows.map Grid.ofRows
private theorem box27031_5_gram415_right_eq : splitChild? row27031Orientation.signs box27031_5_gram415_run0 0 0 0 7 (52860299718845) true = box27031_5_gram415_right := by decide +kernel

private def box27031_5_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram415_left.bind (run row27031Orientation.signs 15 0x324042979274743042307320321042979274423121303210213032707340))).map Grid.toRows)
private def box27031_5_gram416_run0 : Option (Grid 12) := box27031_5_gram416_run0Rows.map Grid.ofRows
private theorem box27031_5_gram416_run0_eq : (box27031_5_gram415_left.bind (run row27031Orientation.signs 15 0x324042979274743042307320321042979274423121303210213032707340)) = box27031_5_gram416_run0 := by decide +kernel

private theorem box27031_5_gram416_run : box27031_5_gram415_left.bind (run row27031Orientation.signs 15 0x324042979274743042307320321042979274423121303210213032707340) = box27031_5_gram416_run0 :=
  box27031_5_gram416_run0_eq

def box27031_5_gram416 : Tree 12 := .close 15 0x324042979274743042307320321042979274423121303210213032707340
private theorem box27031_5_gram416_checked : box27031_5_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram415_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram416_run (by decide +kernel)

private def box27031_5_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram415_right.bind (run row27031Orientation.signs 14 0x2130a12032104231213032102130321021309174a470327073407140))).map Grid.toRows)
private def box27031_5_gram417_run0 : Option (Grid 12) := box27031_5_gram417_run0Rows.map Grid.ofRows
private theorem box27031_5_gram417_run0_eq : (box27031_5_gram415_right.bind (run row27031Orientation.signs 14 0x2130a12032104231213032102130321021309174a470327073407140)) = box27031_5_gram417_run0 := by decide +kernel

private theorem box27031_5_gram417_run : box27031_5_gram415_right.bind (run row27031Orientation.signs 14 0x2130a12032104231213032102130321021309174a470327073407140) = box27031_5_gram417_run0 :=
  box27031_5_gram417_run0_eq

private def box27031_5_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram417_run0 0 0 0 10 (54701719368609) false).map Grid.toRows)
private def box27031_5_gram417_left : Option (Grid 12) := box27031_5_gram417_leftRows.map Grid.ofRows
private theorem box27031_5_gram417_left_eq : splitChild? row27031Orientation.signs box27031_5_gram417_run0 0 0 0 10 (54701719368609) false = box27031_5_gram417_left := by decide +kernel

private def box27031_5_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram417_run0 0 0 0 10 (54701719368609) true).map Grid.toRows)
private def box27031_5_gram417_right : Option (Grid 12) := box27031_5_gram417_rightRows.map Grid.ofRows
private theorem box27031_5_gram417_right_eq : splitChild? row27031Orientation.signs box27031_5_gram417_run0 0 0 0 10 (54701719368609) true = box27031_5_gram417_right := by decide +kernel

private def box27031_5_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram417_left.bind (run row27031Orientation.signs 32 0xa09490749072704292a14231a180a9402140742090a74297a9748043907284a0a48092a7a974804384a0a480804384a0804384a0847087a080a3a340a470a270a140a310))).map Grid.toRows)
private def box27031_5_gram418_run0 : Option (Grid 12) := box27031_5_gram418_run0Rows.map Grid.ofRows
private theorem box27031_5_gram418_run0_eq : (box27031_5_gram417_left.bind (run row27031Orientation.signs 32 0xa09490749072704292a14231a180a9402140742090a74297a9748043907284a0a48092a7a974804384a0a480804384a0804384a0847087a080a3a340a470a270a140a310)) = box27031_5_gram418_run0 := by decide +kernel

private def box27031_5_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram418_run0.bind (run row27031Orientation.signs 2 0xa0949074))).map Grid.toRows)
private def box27031_5_gram418_run32 : Option (Grid 12) := box27031_5_gram418_run32Rows.map Grid.ofRows
private theorem box27031_5_gram418_run32_eq : (box27031_5_gram418_run0.bind (run row27031Orientation.signs 2 0xa0949074)) = box27031_5_gram418_run32 := by decide +kernel

private theorem box27031_5_gram418_run : box27031_5_gram417_left.bind (run row27031Orientation.signs 34 0xa09490749072704292a14231a180a9402140742090a74297a9748043907284a0a48092a7a974804384a0a480804384a0804384a0847087a080a3a340a470a270a140a310) = box27031_5_gram418_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0xa09490749072704292a14231a180a9402140742090a74297a9748043907284a0a48092a7a974804384a0a480804384a0804384a0847087a080a3a340a470a270a140a310 box27031_5_gram418_run0_eq (box27031_5_gram418_run32_eq)

def box27031_5_gram418 : Tree 12 := .close 34 0xa09490749072704292a14231a180a9402140742090a74297a9748043907284a0a48092a7a974804384a0a480804384a0804384a0847087a080a3a340a470a270a140a310
private theorem box27031_5_gram418_checked : box27031_5_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram417_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram418_run (by decide +kernel)

private def box27031_5_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram417_right.bind (run row27031Orientation.signs 21 0x20a4a294a974a451423154a0a470a140214074204297a4515041a14092a7a97454a1a451a270a140a120))).map Grid.toRows)
private def box27031_5_gram419_run0 : Option (Grid 12) := box27031_5_gram419_run0Rows.map Grid.ofRows
private theorem box27031_5_gram419_run0_eq : (box27031_5_gram417_right.bind (run row27031Orientation.signs 21 0x20a4a294a974a451423154a0a470a140214074204297a4515041a14092a7a97454a1a451a270a140a120)) = box27031_5_gram419_run0 := by decide +kernel

private theorem box27031_5_gram419_run : box27031_5_gram417_right.bind (run row27031Orientation.signs 21 0x20a4a294a974a451423154a0a470a140214074204297a4515041a14092a7a97454a1a451a270a140a120) = box27031_5_gram419_run0 :=
  box27031_5_gram419_run0_eq

def box27031_5_gram419 : Tree 12 := .close 21 0x20a4a294a974a451423154a0a470a140214074204297a4515041a14092a7a97454a1a451a270a140a120
private theorem box27031_5_gram419_checked : box27031_5_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram417_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram419_run (by decide +kernel)

def box27031_5_gram417 : Tree 12 := .split 14 0x2130a12032104231213032102130321021309174a470327073407140 0 10 (54701719368609) box27031_5_gram418 box27031_5_gram419
private theorem box27031_5_gram417_checked : box27031_5_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram415_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram417_run box27031_5_gram417_left_eq box27031_5_gram417_right_eq box27031_5_gram418_checked box27031_5_gram419_checked

def box27031_5_gram415 : Tree 12 := .split 2 0x73417140 0 7 (52860299718845) box27031_5_gram416 box27031_5_gram417
private theorem box27031_5_gram415_checked : box27031_5_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram414_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram415_run box27031_5_gram415_left_eq box27031_5_gram415_right_eq box27031_5_gram416_checked box27031_5_gram417_checked

private def box27031_5_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram414_right.bind (run row27031Orientation.signs 20 0x91439341914393419143934190312130914393419143904393419143934132707340917473417140))).map Grid.toRows)
private def box27031_5_gram420_run0 : Option (Grid 12) := box27031_5_gram420_run0Rows.map Grid.ofRows
private theorem box27031_5_gram420_run0_eq : (box27031_5_gram414_right.bind (run row27031Orientation.signs 20 0x91439341914393419143934190312130914393419143904393419143934132707340917473417140)) = box27031_5_gram420_run0 := by decide +kernel

private theorem box27031_5_gram420_run : box27031_5_gram414_right.bind (run row27031Orientation.signs 20 0x91439341914393419143934190312130914393419143904393419143934132707340917473417140) = box27031_5_gram420_run0 :=
  box27031_5_gram420_run0_eq

private def box27031_5_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram420_run0 0 0 0 7 (52860299718845) false).map Grid.toRows)
private def box27031_5_gram420_left : Option (Grid 12) := box27031_5_gram420_leftRows.map Grid.ofRows
private theorem box27031_5_gram420_left_eq : splitChild? row27031Orientation.signs box27031_5_gram420_run0 0 0 0 7 (52860299718845) false = box27031_5_gram420_left := by decide +kernel

private def box27031_5_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram420_run0 0 0 0 7 (52860299718845) true).map Grid.toRows)
private def box27031_5_gram420_right : Option (Grid 12) := box27031_5_gram420_rightRows.map Grid.ofRows
private theorem box27031_5_gram420_right_eq : splitChild? row27031Orientation.signs box27031_5_gram420_run0 0 0 0 7 (52860299718845) true = box27031_5_gram420_right := by decide +kernel

private def box27031_5_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram420_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210))).map Grid.toRows)
private def box27031_5_gram421_run0 : Option (Grid 12) := box27031_5_gram421_run0Rows.map Grid.ofRows
private theorem box27031_5_gram421_run0_eq : (box27031_5_gram420_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210)) = box27031_5_gram421_run0 := by decide +kernel

private theorem box27031_5_gram421_run : box27031_5_gram420_left.bind (run row27031Orientation.signs 10 0x9043937290727032904192313270734073203210) = box27031_5_gram421_run0 :=
  box27031_5_gram421_run0_eq

def box27031_5_gram421 : Tree 12 := .close 10 0x9043937290727032904192313270734073203210
private theorem box27031_5_gram421_checked : box27031_5_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram421_run (by decide +kernel)

private def box27031_5_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram420_right.bind (run row27031Orientation.signs 6 0x913093109072904192313210))).map Grid.toRows)
private def box27031_5_gram422_run0 : Option (Grid 12) := box27031_5_gram422_run0Rows.map Grid.ofRows
private theorem box27031_5_gram422_run0_eq : (box27031_5_gram420_right.bind (run row27031Orientation.signs 6 0x913093109072904192313210)) = box27031_5_gram422_run0 := by decide +kernel

private theorem box27031_5_gram422_run : box27031_5_gram420_right.bind (run row27031Orientation.signs 6 0x913093109072904192313210) = box27031_5_gram422_run0 :=
  box27031_5_gram422_run0_eq

def box27031_5_gram422 : Tree 12 := .close 6 0x913093109072904192313210
private theorem box27031_5_gram422_checked : box27031_5_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram422_run (by decide +kernel)

def box27031_5_gram420 : Tree 12 := .split 20 0x91439341914393419143934190312130914393419143904393419143934132707340917473417140 0 7 (52860299718845) box27031_5_gram421 box27031_5_gram422
private theorem box27031_5_gram420_checked : box27031_5_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram414_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram420_run box27031_5_gram420_left_eq box27031_5_gram420_right_eq box27031_5_gram421_checked box27031_5_gram422_checked

def box27031_5_gram414 : Tree 12 := .split 3 0x713073a0a430 4 7 (-65738790323292) box27031_5_gram415 box27031_5_gram420
private theorem box27031_5_gram414_checked : box27031_5_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram410_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram414_run box27031_5_gram414_left_eq box27031_5_gram414_right_eq box27031_5_gram415_checked box27031_5_gram420_checked

def box27031_5_gram410 : Tree 12 := .split 2 0x73407120 0 10 (31001154100544) box27031_5_gram411 box27031_5_gram414
private theorem box27031_5_gram410_checked : box27031_5_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram409_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram410_run box27031_5_gram410_left_eq box27031_5_gram410_right_eq box27031_5_gram411_checked box27031_5_gram414_checked

private theorem box27031_5_gram423_run : box27031_5_gram409_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram409_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram409_right

private def box27031_5_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram409_right 0 0 0 10 (31001154100544) false).map Grid.toRows)
private def box27031_5_gram423_left : Option (Grid 12) := box27031_5_gram423_leftRows.map Grid.ofRows
private theorem box27031_5_gram423_left_eq : splitChild? row27031Orientation.signs box27031_5_gram409_right 0 0 0 10 (31001154100544) false = box27031_5_gram423_left := by decide +kernel

private def box27031_5_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram409_right 0 0 0 10 (31001154100544) true).map Grid.toRows)
private def box27031_5_gram423_right : Option (Grid 12) := box27031_5_gram423_rightRows.map Grid.ofRows
private theorem box27031_5_gram423_right_eq : splitChild? row27031Orientation.signs box27031_5_gram409_right 0 0 0 10 (31001154100544) true = box27031_5_gram423_right := by decide +kernel

private def box27031_5_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram423_left.bind (run row27031Orientation.signs 4 0x70a273a0a430a310))).map Grid.toRows)
private def box27031_5_gram424_run0 : Option (Grid 12) := box27031_5_gram424_run0Rows.map Grid.ofRows
private theorem box27031_5_gram424_run0_eq : (box27031_5_gram423_left.bind (run row27031Orientation.signs 4 0x70a273a0a430a310)) = box27031_5_gram424_run0 := by decide +kernel

private theorem box27031_5_gram424_run : box27031_5_gram423_left.bind (run row27031Orientation.signs 4 0x70a273a0a430a310) = box27031_5_gram424_run0 :=
  box27031_5_gram424_run0_eq

private def box27031_5_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram424_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram424_left : Option (Grid 12) := box27031_5_gram424_leftRows.map Grid.ofRows
private theorem box27031_5_gram424_left_eq : splitChild? row27031Orientation.signs box27031_5_gram424_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram424_left := by decide +kernel

private def box27031_5_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram424_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram424_right : Option (Grid 12) := box27031_5_gram424_rightRows.map Grid.ofRows
private theorem box27031_5_gram424_right_eq : splitChild? row27031Orientation.signs box27031_5_gram424_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram424_right := by decide +kernel

private def box27031_5_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram424_left.bind (run row27031Orientation.signs 3 0xa49742977340))).map Grid.toRows)
private def box27031_5_gram425_run0 : Option (Grid 12) := box27031_5_gram425_run0Rows.map Grid.ofRows
private theorem box27031_5_gram425_run0_eq : (box27031_5_gram424_left.bind (run row27031Orientation.signs 3 0xa49742977340)) = box27031_5_gram425_run0 := by decide +kernel

private theorem box27031_5_gram425_run : box27031_5_gram424_left.bind (run row27031Orientation.signs 3 0xa49742977340) = box27031_5_gram425_run0 :=
  box27031_5_gram425_run0_eq

private def box27031_5_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram425_run0 0 0 0 7 (119927407978056) false).map Grid.toRows)
private def box27031_5_gram425_left : Option (Grid 12) := box27031_5_gram425_leftRows.map Grid.ofRows
private theorem box27031_5_gram425_left_eq : splitChild? row27031Orientation.signs box27031_5_gram425_run0 0 0 0 7 (119927407978056) false = box27031_5_gram425_left := by decide +kernel

private def box27031_5_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram425_run0 0 0 0 7 (119927407978056) true).map Grid.toRows)
private def box27031_5_gram425_right : Option (Grid 12) := box27031_5_gram425_rightRows.map Grid.ofRows
private theorem box27031_5_gram425_right_eq : splitChild? row27031Orientation.signs box27031_5_gram425_run0 0 0 0 7 (119927407978056) true = box27031_5_gram425_right := by decide +kernel

private def box27031_5_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram425_left.bind (run row27031Orientation.signs 4 0x9174a47071407130))).map Grid.toRows)
private def box27031_5_gram426_run0 : Option (Grid 12) := box27031_5_gram426_run0Rows.map Grid.ofRows
private theorem box27031_5_gram426_run0_eq : (box27031_5_gram425_left.bind (run row27031Orientation.signs 4 0x9174a47071407130)) = box27031_5_gram426_run0 := by decide +kernel

private theorem box27031_5_gram426_run : box27031_5_gram425_left.bind (run row27031Orientation.signs 4 0x9174a47071407130) = box27031_5_gram426_run0 :=
  box27031_5_gram426_run0_eq

private def box27031_5_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram426_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram426_left : Option (Grid 12) := box27031_5_gram426_leftRows.map Grid.ofRows
private theorem box27031_5_gram426_left_eq : splitChild? row27031Orientation.signs box27031_5_gram426_run0 0 0 0 10 (7300588832478) false = box27031_5_gram426_left := by decide +kernel

private def box27031_5_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram426_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram426_right : Option (Grid 12) := box27031_5_gram426_rightRows.map Grid.ofRows
private theorem box27031_5_gram426_right_eq : splitChild? row27031Orientation.signs box27031_5_gram426_run0 0 0 0 10 (7300588832478) true = box27031_5_gram426_right := by decide +kernel

private def box27031_5_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram426_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140))).map Grid.toRows)
private def box27031_5_gram427_run0 : Option (Grid 12) := box27031_5_gram427_run0Rows.map Grid.ofRows
private theorem box27031_5_gram427_run0_eq : (box27031_5_gram426_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140)) = box27031_5_gram427_run0 := by decide +kernel

private theorem box27031_5_gram427_run : box27031_5_gram426_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140) = box27031_5_gram427_run0 :=
  box27031_5_gram427_run0_eq

def box27031_5_gram427 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a270a140
private theorem box27031_5_gram427_checked : box27031_5_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram426_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram427_run (by decide +kernel)

private def box27031_5_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram426_right.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140))).map Grid.toRows)
private def box27031_5_gram428_run0 : Option (Grid 12) := box27031_5_gram428_run0Rows.map Grid.ofRows
private theorem box27031_5_gram428_run0_eq : (box27031_5_gram426_right.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140)) = box27031_5_gram428_run0 := by decide +kernel

private theorem box27031_5_gram428_run : box27031_5_gram426_right.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140) = box27031_5_gram428_run0 :=
  box27031_5_gram428_run0_eq

def box27031_5_gram428 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a270a140
private theorem box27031_5_gram428_checked : box27031_5_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram426_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram428_run (by decide +kernel)

def box27031_5_gram426 : Tree 12 := .split 4 0x9174a47071407130 0 10 (7300588832478) box27031_5_gram427 box27031_5_gram428
private theorem box27031_5_gram426_checked : box27031_5_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram425_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram426_run box27031_5_gram426_left_eq box27031_5_gram426_right_eq box27031_5_gram427_checked box27031_5_gram428_checked

private def box27031_5_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram425_right.bind (run row27031Orientation.signs 12 0x917442314230213070a2a2703270734073417140713073a0))).map Grid.toRows)
private def box27031_5_gram429_run0 : Option (Grid 12) := box27031_5_gram429_run0Rows.map Grid.ofRows
private theorem box27031_5_gram429_run0_eq : (box27031_5_gram425_right.bind (run row27031Orientation.signs 12 0x917442314230213070a2a2703270734073417140713073a0)) = box27031_5_gram429_run0 := by decide +kernel

private theorem box27031_5_gram429_run : box27031_5_gram425_right.bind (run row27031Orientation.signs 12 0x917442314230213070a2a2703270734073417140713073a0) = box27031_5_gram429_run0 :=
  box27031_5_gram429_run0_eq

private def box27031_5_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram429_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram429_left : Option (Grid 12) := box27031_5_gram429_leftRows.map Grid.ofRows
private theorem box27031_5_gram429_left_eq : splitChild? row27031Orientation.signs box27031_5_gram429_run0 0 0 0 10 (7300588832478) false = box27031_5_gram429_left := by decide +kernel

private def box27031_5_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram429_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram429_right : Option (Grid 12) := box27031_5_gram429_rightRows.map Grid.ofRows
private theorem box27031_5_gram429_right_eq : splitChild? row27031Orientation.signs box27031_5_gram429_run0 0 0 0 10 (7300588832478) true = box27031_5_gram429_right := by decide +kernel

private def box27031_5_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram429_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140a4204297927442a0a470a270))).map Grid.toRows)
private def box27031_5_gram430_run0 : Option (Grid 12) := box27031_5_gram430_run0Rows.map Grid.ofRows
private theorem box27031_5_gram430_run0_eq : (box27031_5_gram429_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140a4204297927442a0a470a270)) = box27031_5_gram430_run0 := by decide +kernel

private theorem box27031_5_gram430_run : box27031_5_gram429_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140a4204297927442a0a470a270) = box27031_5_gram430_run0 :=
  box27031_5_gram430_run0_eq

def box27031_5_gram430 : Tree 12 := .close 11 0x429792a1a97121a0a140a4204297927442a0a470a270
private theorem box27031_5_gram430_checked : box27031_5_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram429_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram430_run (by decide +kernel)

private def box27031_5_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram429_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2))).map Grid.toRows)
private def box27031_5_gram431_run0 : Option (Grid 12) := box27031_5_gram431_run0Rows.map Grid.ofRows
private theorem box27031_5_gram431_run0_eq : (box27031_5_gram429_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2)) = box27031_5_gram431_run0 := by decide +kernel

private theorem box27031_5_gram431_run : box27031_5_gram429_right.bind (run row27031Orientation.signs 5 0x742042979274427070a2) = box27031_5_gram431_run0 :=
  box27031_5_gram431_run0_eq

def box27031_5_gram431 : Tree 12 := .close 5 0x742042979274427070a2
private theorem box27031_5_gram431_checked : box27031_5_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram429_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram431_run (by decide +kernel)

def box27031_5_gram429 : Tree 12 := .split 12 0x917442314230213070a2a2703270734073417140713073a0 0 10 (7300588832478) box27031_5_gram430 box27031_5_gram431
private theorem box27031_5_gram429_checked : box27031_5_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram425_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram429_run box27031_5_gram429_left_eq box27031_5_gram429_right_eq box27031_5_gram430_checked box27031_5_gram431_checked

def box27031_5_gram425 : Tree 12 := .split 3 0xa49742977340 0 7 (119927407978056) box27031_5_gram426 box27031_5_gram429
private theorem box27031_5_gram425_checked : box27031_5_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram424_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram425_run box27031_5_gram425_left_eq box27031_5_gram425_right_eq box27031_5_gram426_checked box27031_5_gram429_checked

private def box27031_5_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram424_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_5_gram432_run0 : Option (Grid 12) := box27031_5_gram432_run0Rows.map Grid.ofRows
private theorem box27031_5_gram432_run0_eq : (box27031_5_gram424_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_5_gram432_run0 := by decide +kernel

private theorem box27031_5_gram432_run : box27031_5_gram424_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_5_gram432_run0 :=
  box27031_5_gram432_run0_eq

private def box27031_5_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram432_run0 0 0 0 7 (119927407978056) false).map Grid.toRows)
private def box27031_5_gram432_left : Option (Grid 12) := box27031_5_gram432_leftRows.map Grid.ofRows
private theorem box27031_5_gram432_left_eq : splitChild? row27031Orientation.signs box27031_5_gram432_run0 0 0 0 7 (119927407978056) false = box27031_5_gram432_left := by decide +kernel

private def box27031_5_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram432_run0 0 0 0 7 (119927407978056) true).map Grid.toRows)
private def box27031_5_gram432_right : Option (Grid 12) := box27031_5_gram432_rightRows.map Grid.ofRows
private theorem box27031_5_gram432_right_eq : splitChild? row27031Orientation.signs box27031_5_gram432_run0 0 0 0 7 (119927407978056) true = box27031_5_gram432_right := by decide +kernel

private def box27031_5_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram432_left.bind (run row27031Orientation.signs 32 0x209792a490a470949084a9749074984380439072934184a074a0a4809274804384a04270a483807391438471934187a042a0a470a430807391439341a370734091747341a27071407130))).map Grid.toRows)
private def box27031_5_gram433_run0 : Option (Grid 12) := box27031_5_gram433_run0Rows.map Grid.ofRows
private theorem box27031_5_gram433_run0_eq : (box27031_5_gram432_left.bind (run row27031Orientation.signs 32 0x209792a490a470949084a9749074984380439072934184a074a0a4809274804384a04270a483807391438471934187a042a0a470a430807391439341a370734091747341a27071407130)) = box27031_5_gram433_run0 := by decide +kernel

private def box27031_5_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram433_run0.bind (run row27031Orientation.signs 5 0x209792a490a470949084))).map Grid.toRows)
private def box27031_5_gram433_run32 : Option (Grid 12) := box27031_5_gram433_run32Rows.map Grid.ofRows
private theorem box27031_5_gram433_run32_eq : (box27031_5_gram433_run0.bind (run row27031Orientation.signs 5 0x209792a490a470949084)) = box27031_5_gram433_run32 := by decide +kernel

private theorem box27031_5_gram433_run : box27031_5_gram432_left.bind (run row27031Orientation.signs 37 0x209792a490a470949084a9749074984380439072934184a074a0a4809274804384a04270a483807391438471934187a042a0a470a430807391439341a370734091747341a27071407130) = box27031_5_gram433_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x209792a490a470949084a9749074984380439072934184a074a0a4809274804384a04270a483807391438471934187a042a0a470a430807391439341a370734091747341a27071407130 box27031_5_gram433_run0_eq (box27031_5_gram433_run32_eq)

def box27031_5_gram433 : Tree 12 := .close 37 0x209792a490a470949084a9749074984380439072934184a074a0a4809274804384a04270a483807391438471934187a042a0a470a430807391439341a370734091747341a27071407130
private theorem box27031_5_gram433_checked : box27031_5_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram432_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram433_run (by decide +kernel)

private def box27031_5_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram432_right.bind (run row27031Orientation.signs 9 0x42303270734070a27341a270714071307320))).map Grid.toRows)
private def box27031_5_gram434_run0 : Option (Grid 12) := box27031_5_gram434_run0Rows.map Grid.ofRows
private theorem box27031_5_gram434_run0_eq : (box27031_5_gram432_right.bind (run row27031Orientation.signs 9 0x42303270734070a27341a270714071307320)) = box27031_5_gram434_run0 := by decide +kernel

private theorem box27031_5_gram434_run : box27031_5_gram432_right.bind (run row27031Orientation.signs 9 0x42303270734070a27341a270714071307320) = box27031_5_gram434_run0 :=
  box27031_5_gram434_run0_eq

private def box27031_5_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram434_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram434_left : Option (Grid 12) := box27031_5_gram434_leftRows.map Grid.ofRows
private theorem box27031_5_gram434_left_eq : splitChild? row27031Orientation.signs box27031_5_gram434_run0 0 0 0 10 (7300588832478) false = box27031_5_gram434_left := by decide +kernel

private def box27031_5_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram434_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram434_right : Option (Grid 12) := box27031_5_gram434_rightRows.map Grid.ofRows
private theorem box27031_5_gram434_right_eq : splitChild? row27031Orientation.signs box27031_5_gram434_run0 0 0 0 10 (7300588832478) true = box27031_5_gram434_right := by decide +kernel

private def box27031_5_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram434_left.bind (run row27031Orientation.signs 16 0x74204297927474a042a0a480a270804384a0a470a43080a38471a370a410a310))).map Grid.toRows)
private def box27031_5_gram435_run0 : Option (Grid 12) := box27031_5_gram435_run0Rows.map Grid.ofRows
private theorem box27031_5_gram435_run0_eq : (box27031_5_gram434_left.bind (run row27031Orientation.signs 16 0x74204297927474a042a0a480a270804384a0a470a43080a38471a370a410a310)) = box27031_5_gram435_run0 := by decide +kernel

private theorem box27031_5_gram435_run : box27031_5_gram434_left.bind (run row27031Orientation.signs 16 0x74204297927474a042a0a480a270804384a0a470a43080a38471a370a410a310) = box27031_5_gram435_run0 :=
  box27031_5_gram435_run0_eq

def box27031_5_gram435 : Tree 12 := .close 16 0x74204297927474a042a0a480a270804384a0a470a43080a38471a370a410a310
private theorem box27031_5_gram435_checked : box27031_5_gram435.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram434_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram435_run (by decide +kernel)

private def box27031_5_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram434_right.bind (run row27031Orientation.signs 22 0x3194917221a0a180a270a14071409274804384a0a4704270807370a28471a270734070a242a0a470a270a430))).map Grid.toRows)
private def box27031_5_gram436_run0 : Option (Grid 12) := box27031_5_gram436_run0Rows.map Grid.ofRows
private theorem box27031_5_gram436_run0_eq : (box27031_5_gram434_right.bind (run row27031Orientation.signs 22 0x3194917221a0a180a270a14071409274804384a0a4704270807370a28471a270734070a242a0a470a270a430)) = box27031_5_gram436_run0 := by decide +kernel

private theorem box27031_5_gram436_run : box27031_5_gram434_right.bind (run row27031Orientation.signs 22 0x3194917221a0a180a270a14071409274804384a0a4704270807370a28471a270734070a242a0a470a270a430) = box27031_5_gram436_run0 :=
  box27031_5_gram436_run0_eq

def box27031_5_gram436 : Tree 12 := .close 22 0x3194917221a0a180a270a14071409274804384a0a4704270807370a28471a270734070a242a0a470a270a430
private theorem box27031_5_gram436_checked : box27031_5_gram436.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram434_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram436_run (by decide +kernel)

def box27031_5_gram434 : Tree 12 := .split 9 0x42303270734070a27341a270714071307320 0 10 (7300588832478) box27031_5_gram435 box27031_5_gram436
private theorem box27031_5_gram434_checked : box27031_5_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram432_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram434_run box27031_5_gram434_left_eq box27031_5_gram434_right_eq box27031_5_gram435_checked box27031_5_gram436_checked

def box27031_5_gram432 : Tree 12 := .split 1 0x4297 0 7 (119927407978056) box27031_5_gram433 box27031_5_gram434
private theorem box27031_5_gram432_checked : box27031_5_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram424_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram432_run box27031_5_gram432_left_eq box27031_5_gram432_right_eq box27031_5_gram433_checked box27031_5_gram434_checked

def box27031_5_gram424 : Tree 12 := .split 4 0x70a273a0a430a310 4 7 (-65738790323292) box27031_5_gram425 box27031_5_gram432
private theorem box27031_5_gram424_checked : box27031_5_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram423_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram424_run box27031_5_gram424_left_eq box27031_5_gram424_right_eq box27031_5_gram425_checked box27031_5_gram432_checked

private def box27031_5_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram423_right.bind (run row27031Orientation.signs 16 0x42102130321070a2a2702130321070a2a2707130213070a2a27070a273a032a0))).map Grid.toRows)
private def box27031_5_gram437_run0 : Option (Grid 12) := box27031_5_gram437_run0Rows.map Grid.ofRows
private theorem box27031_5_gram437_run0_eq : (box27031_5_gram423_right.bind (run row27031Orientation.signs 16 0x42102130321070a2a2702130321070a2a2707130213070a2a27070a273a032a0)) = box27031_5_gram437_run0 := by decide +kernel

private theorem box27031_5_gram437_run : box27031_5_gram423_right.bind (run row27031Orientation.signs 16 0x42102130321070a2a2702130321070a2a2707130213070a2a27070a273a032a0) = box27031_5_gram437_run0 :=
  box27031_5_gram437_run0_eq

private def box27031_5_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram437_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram437_left : Option (Grid 12) := box27031_5_gram437_leftRows.map Grid.ofRows
private theorem box27031_5_gram437_left_eq : splitChild? row27031Orientation.signs box27031_5_gram437_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram437_left := by decide +kernel

private def box27031_5_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram437_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram437_right : Option (Grid 12) := box27031_5_gram437_rightRows.map Grid.ofRows
private theorem box27031_5_gram437_right_eq : splitChild? row27031Orientation.signs box27031_5_gram437_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram437_right := by decide +kernel

private def box27031_5_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram437_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_5_gram438_run0 : Option (Grid 12) := box27031_5_gram438_run0Rows.map Grid.ofRows
private theorem box27031_5_gram438_run0_eq : (box27031_5_gram437_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_5_gram438_run0 := by decide +kernel

private theorem box27031_5_gram438_run : box27031_5_gram437_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_5_gram438_run0 :=
  box27031_5_gram438_run0_eq

private def box27031_5_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram438_run0 0 0 0 10 (54701719368609) false).map Grid.toRows)
private def box27031_5_gram438_left : Option (Grid 12) := box27031_5_gram438_leftRows.map Grid.ofRows
private theorem box27031_5_gram438_left_eq : splitChild? row27031Orientation.signs box27031_5_gram438_run0 0 0 0 10 (54701719368609) false = box27031_5_gram438_left := by decide +kernel

private def box27031_5_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram438_run0 0 0 0 10 (54701719368609) true).map Grid.toRows)
private def box27031_5_gram438_right : Option (Grid 12) := box27031_5_gram438_rightRows.map Grid.ofRows
private theorem box27031_5_gram438_right_eq : splitChild? row27031Orientation.signs box27031_5_gram438_run0 0 0 0 10 (54701719368609) true = box27031_5_gram438_right := by decide +kernel

private def box27031_5_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram438_left.bind (run row27031Orientation.signs 5 0x70a242a0a470a270a430))).map Grid.toRows)
private def box27031_5_gram439_run0 : Option (Grid 12) := box27031_5_gram439_run0Rows.map Grid.ofRows
private theorem box27031_5_gram439_run0_eq : (box27031_5_gram438_left.bind (run row27031Orientation.signs 5 0x70a242a0a470a270a430)) = box27031_5_gram439_run0 := by decide +kernel

private theorem box27031_5_gram439_run : box27031_5_gram438_left.bind (run row27031Orientation.signs 5 0x70a242a0a470a270a430) = box27031_5_gram439_run0 :=
  box27031_5_gram439_run0_eq

private def box27031_5_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram439_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box27031_5_gram439_left : Option (Grid 12) := box27031_5_gram439_leftRows.map Grid.ofRows
private theorem box27031_5_gram439_left_eq : splitChild? row27031Orientation.signs box27031_5_gram439_run0 0 0 4 7 (-89116408366095) false = box27031_5_gram439_left := by decide +kernel

private def box27031_5_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram439_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box27031_5_gram439_right : Option (Grid 12) := box27031_5_gram439_rightRows.map Grid.ofRows
private theorem box27031_5_gram439_right_eq : splitChild? row27031Orientation.signs box27031_5_gram439_run0 0 0 4 7 (-89116408366095) true = box27031_5_gram439_right := by decide +kernel

private def box27031_5_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram439_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram440_run0 : Option (Grid 12) := box27031_5_gram440_run0Rows.map Grid.ofRows
private theorem box27031_5_gram440_run0_eq : (box27031_5_gram439_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram440_run0 := by decide +kernel

private theorem box27031_5_gram440_run : box27031_5_gram439_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram440_run0 :=
  box27031_5_gram440_run0_eq

def box27031_5_gram440 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram440_checked : box27031_5_gram440.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram439_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram440_run (by decide +kernel)

private def box27031_5_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram439_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram441_run0 : Option (Grid 12) := box27031_5_gram441_run0Rows.map Grid.ofRows
private theorem box27031_5_gram441_run0_eq : (box27031_5_gram439_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram441_run0 := by decide +kernel

private theorem box27031_5_gram441_run : box27031_5_gram439_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram441_run0 :=
  box27031_5_gram441_run0_eq

def box27031_5_gram441 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram441_checked : box27031_5_gram441.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram439_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram441_run (by decide +kernel)

def box27031_5_gram439 : Tree 12 := .split 5 0x70a242a0a470a270a430 4 7 (-89116408366095) box27031_5_gram440 box27031_5_gram441
private theorem box27031_5_gram439_checked : box27031_5_gram439.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram438_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram439_run box27031_5_gram439_left_eq box27031_5_gram439_right_eq box27031_5_gram440_checked box27031_5_gram441_checked

private def box27031_5_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram438_right.bind (run row27031Orientation.signs 32 0xa0515041502154a0a470214074204297502192a7a97452a354a1a451a2704270a340a1402130321070a2a451a270a140213070a2a451a270a14070a2423132a0a470a430))).map Grid.toRows)
private def box27031_5_gram442_run0 : Option (Grid 12) := box27031_5_gram442_run0Rows.map Grid.ofRows
private theorem box27031_5_gram442_run0_eq : (box27031_5_gram438_right.bind (run row27031Orientation.signs 32 0xa0515041502154a0a470214074204297502192a7a97452a354a1a451a2704270a340a1402130321070a2a451a270a140213070a2a451a270a14070a2423132a0a470a430)) = box27031_5_gram442_run0 := by decide +kernel

private def box27031_5_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram442_run0.bind (run row27031Orientation.signs 2 0xa0515041))).map Grid.toRows)
private def box27031_5_gram442_run32 : Option (Grid 12) := box27031_5_gram442_run32Rows.map Grid.ofRows
private theorem box27031_5_gram442_run32_eq : (box27031_5_gram442_run0.bind (run row27031Orientation.signs 2 0xa0515041)) = box27031_5_gram442_run32 := by decide +kernel

private theorem box27031_5_gram442_run : box27031_5_gram438_right.bind (run row27031Orientation.signs 34 0xa0515041502154a0a470214074204297502192a7a97452a354a1a451a2704270a340a1402130321070a2a451a270a140213070a2a451a270a14070a2423132a0a470a430) = box27031_5_gram442_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0xa0515041502154a0a470214074204297502192a7a97452a354a1a451a2704270a340a1402130321070a2a451a270a140213070a2a451a270a14070a2423132a0a470a430 box27031_5_gram442_run0_eq (box27031_5_gram442_run32_eq)

def box27031_5_gram442 : Tree 12 := .close 34 0xa0515041502154a0a470214074204297502192a7a97452a354a1a451a2704270a340a1402130321070a2a451a270a140213070a2a451a270a14070a2423132a0a470a430
private theorem box27031_5_gram442_checked : box27031_5_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram438_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram442_run (by decide +kernel)

def box27031_5_gram438 : Tree 12 := .split 1 0x4297 0 10 (54701719368609) box27031_5_gram439 box27031_5_gram442
private theorem box27031_5_gram438_checked : box27031_5_gram438.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram437_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram438_run box27031_5_gram438_left_eq box27031_5_gram438_right_eq box27031_5_gram439_checked box27031_5_gram442_checked

private theorem box27031_5_gram443_run : box27031_5_gram437_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram437_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram437_right

private def box27031_5_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram437_right 0 0 0 10 (54701719368609) false).map Grid.toRows)
private def box27031_5_gram443_left : Option (Grid 12) := box27031_5_gram443_leftRows.map Grid.ofRows
private theorem box27031_5_gram443_left_eq : splitChild? row27031Orientation.signs box27031_5_gram437_right 0 0 0 10 (54701719368609) false = box27031_5_gram443_left := by decide +kernel

private def box27031_5_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram437_right 0 0 0 10 (54701719368609) true).map Grid.toRows)
private def box27031_5_gram443_right : Option (Grid 12) := box27031_5_gram443_rightRows.map Grid.ofRows
private theorem box27031_5_gram443_right_eq : splitChild? row27031Orientation.signs box27031_5_gram437_right 0 0 0 10 (54701719368609) true = box27031_5_gram443_right := by decide +kernel

private def box27031_5_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram443_left.bind (run row27031Orientation.signs 7 0x70a242a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_5_gram444_run0 : Option (Grid 12) := box27031_5_gram444_run0Rows.map Grid.ofRows
private theorem box27031_5_gram444_run0_eq : (box27031_5_gram443_left.bind (run row27031Orientation.signs 7 0x70a242a0a470a27070a2a270a430)) = box27031_5_gram444_run0 := by decide +kernel

private theorem box27031_5_gram444_run : box27031_5_gram443_left.bind (run row27031Orientation.signs 7 0x70a242a0a470a27070a2a270a430) = box27031_5_gram444_run0 :=
  box27031_5_gram444_run0_eq

private def box27031_5_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram444_run0 0 0 4 7 (-42361172280489) false).map Grid.toRows)
private def box27031_5_gram444_left : Option (Grid 12) := box27031_5_gram444_leftRows.map Grid.ofRows
private theorem box27031_5_gram444_left_eq : splitChild? row27031Orientation.signs box27031_5_gram444_run0 0 0 4 7 (-42361172280489) false = box27031_5_gram444_left := by decide +kernel

private def box27031_5_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram444_run0 0 0 4 7 (-42361172280489) true).map Grid.toRows)
private def box27031_5_gram444_right : Option (Grid 12) := box27031_5_gram444_rightRows.map Grid.ofRows
private theorem box27031_5_gram444_right_eq : splitChild? row27031Orientation.signs box27031_5_gram444_run0 0 0 4 7 (-42361172280489) true = box27031_5_gram444_right := by decide +kernel

private def box27031_5_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram444_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram445_run0 : Option (Grid 12) := box27031_5_gram445_run0Rows.map Grid.ofRows
private theorem box27031_5_gram445_run0_eq : (box27031_5_gram444_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram445_run0 := by decide +kernel

private theorem box27031_5_gram445_run : box27031_5_gram444_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram445_run0 :=
  box27031_5_gram445_run0_eq

def box27031_5_gram445 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram445_checked : box27031_5_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram444_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram445_run (by decide +kernel)

private def box27031_5_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram444_right.bind (run row27031Orientation.signs 10 0x3194917221402130429792744270327073407140))).map Grid.toRows)
private def box27031_5_gram446_run0 : Option (Grid 12) := box27031_5_gram446_run0Rows.map Grid.ofRows
private theorem box27031_5_gram446_run0_eq : (box27031_5_gram444_right.bind (run row27031Orientation.signs 10 0x3194917221402130429792744270327073407140)) = box27031_5_gram446_run0 := by decide +kernel

private theorem box27031_5_gram446_run : box27031_5_gram444_right.bind (run row27031Orientation.signs 10 0x3194917221402130429792744270327073407140) = box27031_5_gram446_run0 :=
  box27031_5_gram446_run0_eq

def box27031_5_gram446 : Tree 12 := .close 10 0x3194917221402130429792744270327073407140
private theorem box27031_5_gram446_checked : box27031_5_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram444_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram446_run (by decide +kernel)

def box27031_5_gram444 : Tree 12 := .split 7 0x70a242a0a470a27070a2a270a430 4 7 (-42361172280489) box27031_5_gram445 box27031_5_gram446
private theorem box27031_5_gram444_checked : box27031_5_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram443_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram444_run box27031_5_gram444_left_eq box27031_5_gram444_right_eq box27031_5_gram445_checked box27031_5_gram446_checked

private def box27031_5_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram443_right.bind (run row27031Orientation.signs 32 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a14021303210a45132707340a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430))).map Grid.toRows)
private def box27031_5_gram447_run0 : Option (Grid 12) := box27031_5_gram447_run0Rows.map Grid.ofRows
private theorem box27031_5_gram447_run0_eq : (box27031_5_gram443_right.bind (run row27031Orientation.signs 32 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a14021303210a45132707340a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430)) = box27031_5_gram447_run0 := by decide +kernel

private def box27031_5_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram447_run0.bind (run row27031Orientation.signs 3 0x504154a050a4))).map Grid.toRows)
private def box27031_5_gram447_run32 : Option (Grid 12) := box27031_5_gram447_run32Rows.map Grid.ofRows
private theorem box27031_5_gram447_run32_eq : (box27031_5_gram447_run0.bind (run row27031Orientation.signs 3 0x504154a050a4)) = box27031_5_gram447_run32 := by decide +kernel

private theorem box27031_5_gram447_run : box27031_5_gram443_right.bind (run row27031Orientation.signs 35 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a14021303210a45132707340a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430) = box27031_5_gram447_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a14021303210a45132707340a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430 box27031_5_gram447_run0_eq (box27031_5_gram447_run32_eq)

def box27031_5_gram447 : Tree 12 := .close 35 0x504154a050a454a1a45154a0a470a14070a2a4515021a470a270a14021303210a45132707340a140213070a2a451a27032707340a120321070a2a270213070a232a0a270a430
private theorem box27031_5_gram447_checked : box27031_5_gram447.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram443_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram447_run (by decide +kernel)

def box27031_5_gram443 : Tree 12 := .split 0 0x0 0 10 (54701719368609) box27031_5_gram444 box27031_5_gram447
private theorem box27031_5_gram443_checked : box27031_5_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram437_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram443_run box27031_5_gram443_left_eq box27031_5_gram443_right_eq box27031_5_gram444_checked box27031_5_gram447_checked

def box27031_5_gram437 : Tree 12 := .split 16 0x42102130321070a2a2702130321070a2a2707130213070a2a27070a273a032a0 4 7 (-65738790323292) box27031_5_gram438 box27031_5_gram443
private theorem box27031_5_gram437_checked : box27031_5_gram437.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram423_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram437_run box27031_5_gram437_left_eq box27031_5_gram437_right_eq box27031_5_gram438_checked box27031_5_gram443_checked

def box27031_5_gram423 : Tree 12 := .split 0 0x0 0 10 (31001154100544) box27031_5_gram424 box27031_5_gram437
private theorem box27031_5_gram423_checked : box27031_5_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram409_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram423_run box27031_5_gram423_left_eq box27031_5_gram423_right_eq box27031_5_gram424_checked box27031_5_gram437_checked

def box27031_5_gram409 : Tree 12 := .split 0 0x0 0 7 (86737045200005) box27031_5_gram410 box27031_5_gram423
theorem box27031_5_gram409_checked : box27031_5_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram345_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram409_run box27031_5_gram409_left_eq box27031_5_gram409_right_eq box27031_5_gram410_checked box27031_5_gram423_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
