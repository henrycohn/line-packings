module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_6_gram399_run : box36653_6_gram398_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram398_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram398_left

private def box36653_6_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram398_left 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram399_left : Option (Grid 11) := box36653_6_gram399_leftRows.map Grid.ofRows
private theorem box36653_6_gram399_left_eq : splitChild? row36653Orientation.signs box36653_6_gram398_left 0 0 5 8 (-44590193718658) false = box36653_6_gram399_left := by decide +kernel

private def box36653_6_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram398_left 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram399_right : Option (Grid 11) := box36653_6_gram399_rightRows.map Grid.ofRows
private theorem box36653_6_gram399_right_eq : splitChild? row36653Orientation.signs box36653_6_gram398_left 0 0 5 8 (-44590193718658) true = box36653_6_gram399_right := by decide +kernel

private theorem box36653_6_gram400_run : box36653_6_gram399_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram399_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram399_left

private def box36653_6_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram399_left 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram400_left : Option (Grid 11) := box36653_6_gram400_leftRows.map Grid.ofRows
private theorem box36653_6_gram400_left_eq : splitChild? row36653Orientation.signs box36653_6_gram399_left 0 0 0 5 (171787356780042) false = box36653_6_gram400_left := by decide +kernel

private def box36653_6_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram399_left 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram400_right : Option (Grid 11) := box36653_6_gram400_rightRows.map Grid.ofRows
private theorem box36653_6_gram400_right_eq : splitChild? row36653Orientation.signs box36653_6_gram399_left 0 0 0 5 (171787356780042) true = box36653_6_gram400_right := by decide +kernel

private def box36653_6_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram400_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram401_run0 : Option (Grid 11) := box36653_6_gram401_run0Rows.map Grid.ofRows
private theorem box36653_6_gram401_run0_eq : (box36653_6_gram400_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram401_run0 := by decide +kernel

private theorem box36653_6_gram401_run : box36653_6_gram400_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram401_run0 :=
  box36653_6_gram401_run0_eq

private def box36653_6_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram401_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram401_left : Option (Grid 11) := box36653_6_gram401_leftRows.map Grid.ofRows
private theorem box36653_6_gram401_left_eq : splitChild? row36653Orientation.signs box36653_6_gram401_run0 0 0 0 8 (120908491555488) false = box36653_6_gram401_left := by decide +kernel

private def box36653_6_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram401_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram401_right : Option (Grid 11) := box36653_6_gram401_rightRows.map Grid.ofRows
private theorem box36653_6_gram401_right_eq : splitChild? row36653Orientation.signs box36653_6_gram401_run0 0 0 0 8 (120908491555488) true = box36653_6_gram401_right := by decide +kernel

private theorem box36653_6_gram402_run : box36653_6_gram401_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram401_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram401_left

private def box36653_6_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram401_left 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram402_left : Option (Grid 11) := box36653_6_gram402_leftRows.map Grid.ofRows
private theorem box36653_6_gram402_left_eq : splitChild? row36653Orientation.signs box36653_6_gram401_left 0 0 5 8 (-70029626330935) false = box36653_6_gram402_left := by decide +kernel

private def box36653_6_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram401_left 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram402_right : Option (Grid 11) := box36653_6_gram402_rightRows.map Grid.ofRows
private theorem box36653_6_gram402_right_eq : splitChild? row36653Orientation.signs box36653_6_gram401_left 0 0 5 8 (-70029626330935) true = box36653_6_gram402_right := by decide +kernel

private def box36653_6_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram402_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram403_run0 : Option (Grid 11) := box36653_6_gram403_run0Rows.map Grid.ofRows
private theorem box36653_6_gram403_run0_eq : (box36653_6_gram402_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram403_run0 := by decide +kernel

private theorem box36653_6_gram403_run : box36653_6_gram402_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram403_run0 :=
  box36653_6_gram403_run0_eq

private def box36653_6_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram403_run0 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram403_left : Option (Grid 11) := box36653_6_gram403_leftRows.map Grid.ofRows
private theorem box36653_6_gram403_left_eq : splitChild? row36653Orientation.signs box36653_6_gram403_run0 0 0 0 5 (159067640473903) false = box36653_6_gram403_left := by decide +kernel

private def box36653_6_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram403_run0 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram403_right : Option (Grid 11) := box36653_6_gram403_rightRows.map Grid.ofRows
private theorem box36653_6_gram403_right_eq : splitChild? row36653Orientation.signs box36653_6_gram403_run0 0 0 0 5 (159067640473903) true = box36653_6_gram403_right := by decide +kernel

private def box36653_6_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram403_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250))).map Grid.toRows)
private def box36653_6_gram404_run0 : Option (Grid 11) := box36653_6_gram404_run0Rows.map Grid.ofRows
private theorem box36653_6_gram404_run0_eq : (box36653_6_gram403_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250)) = box36653_6_gram404_run0 := by decide +kernel

private theorem box36653_6_gram404_run : box36653_6_gram403_left.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250) = box36653_6_gram404_run0 :=
  box36653_6_gram404_run0_eq

def box36653_6_gram404 : Tree 11 := .close 8 0xa083a340a085a0524380a28540518250
private theorem box36653_6_gram404_checked : box36653_6_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram403_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram404_run (by decide +kernel)

private def box36653_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram403_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405153104210318081502150))).map Grid.toRows)
private def box36653_6_gram405_run0 : Option (Grid 11) := box36653_6_gram405_run0Rows.map Grid.ofRows
private theorem box36653_6_gram405_run0_eq : (box36653_6_gram403_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405153104210318081502150)) = box36653_6_gram405_run0 := by decide +kernel

private def box36653_6_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram405_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram405_run8 : Option (Grid 11) := box36653_6_gram405_run8Rows.map Grid.ofRows
private theorem box36653_6_gram405_run8_eq : (box36653_6_gram405_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram405_run8 := by decide +kernel

private theorem box36653_6_gram405_run : box36653_6_gram403_right.bind (run row36653Orientation.signs 9 0x53a8a3844380405153104210318081502150) = box36653_6_gram405_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844380405153104210318081502150 box36653_6_gram405_run0_eq (box36653_6_gram405_run8_eq)

private def box36653_6_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram405_run8 0 0 0 8 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram405_left : Option (Grid 11) := box36653_6_gram405_leftRows.map Grid.ofRows
private theorem box36653_6_gram405_left_eq : splitChild? row36653Orientation.signs box36653_6_gram405_run8 0 0 0 8 (108188775249349) false = box36653_6_gram405_left := by decide +kernel

private def box36653_6_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram405_run8 0 0 0 8 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram405_right : Option (Grid 11) := box36653_6_gram405_rightRows.map Grid.ofRows
private theorem box36653_6_gram405_right_eq : splitChild? row36653Orientation.signs box36653_6_gram405_run8 0 0 0 8 (108188775249349) true = box36653_6_gram405_right := by decide +kernel

private def box36653_6_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram405_left.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380542032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_6_gram406_run0 : Option (Grid 11) := box36653_6_gram406_run0Rows.map Grid.ofRows
private theorem box36653_6_gram406_run0_eq : (box36653_6_gram405_left.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380542032104286645365824081423153804380318082508150)) = box36653_6_gram406_run0 := by decide +kernel

private def box36653_6_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram406_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432143805420321042866453))).map Grid.toRows)
private def box36653_6_gram406_run8 : Option (Grid 11) := box36653_6_gram406_run8Rows.map Grid.ofRows
private theorem box36653_6_gram406_run8_eq : (box36653_6_gram406_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432143805420321042866453)) = box36653_6_gram406_run8 := by decide +kernel

private def box36653_6_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram406_run8.bind (run row36653Orientation.signs 3 0x403242514051))).map Grid.toRows)
private def box36653_6_gram406_run16 : Option (Grid 11) := box36653_6_gram406_run16Rows.map Grid.ofRows
private theorem box36653_6_gram406_run16_eq : (box36653_6_gram406_run8.bind (run row36653Orientation.signs 3 0x403242514051)) = box36653_6_gram406_run16 := by decide +kernel

private theorem box36653_6_gram406_run : box36653_6_gram405_left.bind (run row36653Orientation.signs 19 0x4032425140513241543143214380542032104286645365824081423153804380318082508150) = box36653_6_gram406_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4032425140513241543143214380542032104286645365824081423153804380318082508150 box36653_6_gram406_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40324251405132415431432143805420321042866453 box36653_6_gram406_run8_eq (box36653_6_gram406_run16_eq))

def box36653_6_gram406 : Tree 11 := .close 19 0x4032425140513241543143214380542032104286645365824081423153804380318082508150
private theorem box36653_6_gram406_checked : box36653_6_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram405_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram406_run (by decide +kernel)

private def box36653_6_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram405_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315480538031808150))).map Grid.toRows)
private def box36653_6_gram407_run0 : Option (Grid 11) := box36653_6_gram407_run0Rows.map Grid.ofRows
private theorem box36653_6_gram407_run0_eq : (box36653_6_gram405_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315480538031808150)) = box36653_6_gram407_run0 := by decide +kernel

private theorem box36653_6_gram407_run : box36653_6_gram405_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315480538031808150) = box36653_6_gram407_run0 :=
  box36653_6_gram407_run0_eq

def box36653_6_gram407 : Tree 11 := .close 8 0x853053a8a35454315480538031808150
private theorem box36653_6_gram407_checked : box36653_6_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram405_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram407_run (by decide +kernel)

def box36653_6_gram405 : Tree 11 := .split 9 0x53a8a3844380405153104210318081502150 0 8 (108188775249349) box36653_6_gram406 box36653_6_gram407
private theorem box36653_6_gram405_checked : box36653_6_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram403_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram405_run box36653_6_gram405_left_eq box36653_6_gram405_right_eq box36653_6_gram406_checked box36653_6_gram407_checked

def box36653_6_gram403 : Tree 11 := .split 1 0xa083 0 5 (159067640473903) box36653_6_gram404 box36653_6_gram405
private theorem box36653_6_gram403_checked : box36653_6_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram402_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram403_run box36653_6_gram403_left_eq box36653_6_gram403_right_eq box36653_6_gram404_checked box36653_6_gram405_checked

private def box36653_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram402_right.bind (run row36653Orientation.signs 8 0x53a8a38443804210405154a15310a285a18531808150))).map Grid.toRows)
private def box36653_6_gram408_run0 : Option (Grid 11) := box36653_6_gram408_run0Rows.map Grid.ofRows
private theorem box36653_6_gram408_run0_eq : (box36653_6_gram402_right.bind (run row36653Orientation.signs 8 0x53a8a38443804210405154a15310a285a18531808150)) = box36653_6_gram408_run0 := by decide +kernel

private def box36653_6_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram408_run0.bind (run row36653Orientation.signs 3 0x53a8a3844380))).map Grid.toRows)
private def box36653_6_gram408_run8 : Option (Grid 11) := box36653_6_gram408_run8Rows.map Grid.ofRows
private theorem box36653_6_gram408_run8_eq : (box36653_6_gram408_run0.bind (run row36653Orientation.signs 3 0x53a8a3844380)) = box36653_6_gram408_run8 := by decide +kernel

private theorem box36653_6_gram408_run : box36653_6_gram402_right.bind (run row36653Orientation.signs 11 0x53a8a38443804210405154a15310a285a18531808150) = box36653_6_gram408_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a38443804210405154a15310a285a18531808150 box36653_6_gram408_run0_eq (box36653_6_gram408_run8_eq)

private def box36653_6_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram408_run8 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram408_left : Option (Grid 11) := box36653_6_gram408_leftRows.map Grid.ofRows
private theorem box36653_6_gram408_left_eq : splitChild? row36653Orientation.signs box36653_6_gram408_run8 0 0 0 5 (159067640473903) false = box36653_6_gram408_left := by decide +kernel

private def box36653_6_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram408_run8 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram408_right : Option (Grid 11) := box36653_6_gram408_rightRows.map Grid.ofRows
private theorem box36653_6_gram408_right_eq : splitChild? row36653Orientation.signs box36653_6_gram408_run8 0 0 0 5 (159067640473903) true = box36653_6_gram408_right := by decide +kernel

private def box36653_6_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram408_left.bind (run row36653Orientation.signs 8 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a185546364536582a052408153803180825081502150))).map Grid.toRows)
private def box36653_6_gram409_run0 : Option (Grid 11) := box36653_6_gram409_run0Rows.map Grid.ofRows
private theorem box36653_6_gram409_run0_eq : (box36653_6_gram408_left.bind (run row36653Orientation.signs 8 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a185546364536582a052408153803180825081502150)) = box36653_6_gram409_run0 := by decide +kernel

private def box36653_6_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram409_run0.bind (run row36653Orientation.signs 8 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a18554636453))).map Grid.toRows)
private def box36653_6_gram409_run8 : Option (Grid 11) := box36653_6_gram409_run8Rows.map Grid.ofRows
private theorem box36653_6_gram409_run8_eq : (box36653_6_gram409_run0.bind (run row36653Orientation.signs 8 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a18554636453)) = box36653_6_gram409_run8 := by decide +kernel

private def box36653_6_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram409_run8.bind (run row36653Orientation.signs 8 0x10a5a185a083a342a1428142a04242a14051))).map Grid.toRows)
private def box36653_6_gram409_run16 : Option (Grid 11) := box36653_6_gram409_run16Rows.map Grid.ofRows
private theorem box36653_6_gram409_run16_eq : (box36653_6_gram409_run8.bind (run row36653Orientation.signs 8 0x10a5a185a083a342a1428142a04242a14051)) = box36653_6_gram409_run16 := by decide +kernel

private def box36653_6_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram409_run16.bind (run row36653Orientation.signs 1 0x10a5))).map Grid.toRows)
private def box36653_6_gram409_run24 : Option (Grid 11) := box36653_6_gram409_run24Rows.map Grid.ofRows
private theorem box36653_6_gram409_run24_eq : (box36653_6_gram409_run16.bind (run row36653Orientation.signs 1 0x10a5)) = box36653_6_gram409_run24 := by decide +kernel

private theorem box36653_6_gram409_run : box36653_6_gram408_left.bind (run row36653Orientation.signs 25 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a185546364536582a052408153803180825081502150) = box36653_6_gram409_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a185546364536582a052408153803180825081502150 box36653_6_gram409_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a18554636453 box36653_6_gram409_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x10a5a185a083a342a1428142a04242a14051 box36653_6_gram409_run16_eq (box36653_6_gram409_run24_eq)))

def box36653_6_gram409 : Tree 11 := .close 25 0x10a5a185a083a342a1428142a04242a140514231438032104286a285a185546364536582a052408153803180825081502150
private theorem box36653_6_gram409_checked : box36653_6_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram408_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram409_run (by decide +kernel)

private def box36653_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram408_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_6_gram410_run0 : Option (Grid 11) := box36653_6_gram410_run0Rows.map Grid.ofRows
private theorem box36653_6_gram410_run0_eq : (box36653_6_gram408_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_6_gram410_run0 := by decide +kernel

private theorem box36653_6_gram410_run : box36653_6_gram408_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_6_gram410_run0 :=
  box36653_6_gram410_run0_eq

def box36653_6_gram410 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_6_gram410_checked : box36653_6_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram408_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram410_run (by decide +kernel)

def box36653_6_gram408 : Tree 11 := .split 11 0x53a8a38443804210405154a15310a285a18531808150 0 5 (159067640473903) box36653_6_gram409 box36653_6_gram410
private theorem box36653_6_gram408_checked : box36653_6_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram402_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram408_run box36653_6_gram408_left_eq box36653_6_gram408_right_eq box36653_6_gram409_checked box36653_6_gram410_checked

def box36653_6_gram402 : Tree 11 := .split 0 0x0 5 8 (-70029626330935) box36653_6_gram403 box36653_6_gram408
private theorem box36653_6_gram402_checked : box36653_6_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram401_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram402_run box36653_6_gram402_left_eq box36653_6_gram402_right_eq box36653_6_gram403_checked box36653_6_gram408_checked

private def box36653_6_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram401_right.bind (run row36653Orientation.signs 8 0xa384a6434380541040515320321040833180))).map Grid.toRows)
private def box36653_6_gram411_run0 : Option (Grid 11) := box36653_6_gram411_run0Rows.map Grid.ofRows
private theorem box36653_6_gram411_run0_eq : (box36653_6_gram401_right.bind (run row36653Orientation.signs 8 0xa384a6434380541040515320321040833180)) = box36653_6_gram411_run0 := by decide +kernel

private def box36653_6_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram411_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_6_gram411_run8 : Option (Grid 11) := box36653_6_gram411_run8Rows.map Grid.ofRows
private theorem box36653_6_gram411_run8_eq : (box36653_6_gram411_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_6_gram411_run8 := by decide +kernel

private theorem box36653_6_gram411_run : box36653_6_gram401_right.bind (run row36653Orientation.signs 9 0xa384a6434380541040515320321040833180) = box36653_6_gram411_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa384a6434380541040515320321040833180 box36653_6_gram411_run0_eq (box36653_6_gram411_run8_eq)

private def box36653_6_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram411_run8 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram411_left : Option (Grid 11) := box36653_6_gram411_leftRows.map Grid.ofRows
private theorem box36653_6_gram411_left_eq : splitChild? row36653Orientation.signs box36653_6_gram411_run8 0 0 5 8 (-70029626330935) false = box36653_6_gram411_left := by decide +kernel

private def box36653_6_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram411_run8 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram411_right : Option (Grid 11) := box36653_6_gram411_rightRows.map Grid.ofRows
private theorem box36653_6_gram411_right_eq : splitChild? row36653Orientation.signs box36653_6_gram411_run8 0 0 5 8 (-70029626330935) true = box36653_6_gram411_right := by decide +kernel

private def box36653_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram411_left.bind (run row36653Orientation.signs 8 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354406360524051543165a853a831808150))).map Grid.toRows)
private def box36653_6_gram412_run0 : Option (Grid 11) := box36653_6_gram412_run0Rows.map Grid.ofRows
private theorem box36653_6_gram412_run0_eq : (box36653_6_gram411_left.bind (run row36653Orientation.signs 8 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354406360524051543165a853a831808150)) = box36653_6_gram412_run0 := by decide +kernel

private def box36653_6_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram412_run0.bind (run row36653Orientation.signs 8 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354))).map Grid.toRows)
private def box36653_6_gram412_run8 : Option (Grid 11) := box36653_6_gram412_run8Rows.map Grid.ofRows
private theorem box36653_6_gram412_run8_eq : (box36653_6_gram412_run0.bind (run row36653Orientation.signs 8 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354)) = box36653_6_gram412_run8 := by decide +kernel

private def box36653_6_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram412_run8.bind (run row36653Orientation.signs 8 0x408664856584605254313150653053a8a354))).map Grid.toRows)
private def box36653_6_gram412_run16 : Option (Grid 11) := box36653_6_gram412_run16Rows.map Grid.ofRows
private theorem box36653_6_gram412_run16_eq : (box36653_6_gram412_run8.bind (run row36653Orientation.signs 8 0x408664856584605254313150653053a8a354)) = box36653_6_gram412_run16 := by decide +kernel

private def box36653_6_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram412_run16.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_6_gram412_run24 : Option (Grid 11) := box36653_6_gram412_run24Rows.map Grid.ofRows
private theorem box36653_6_gram412_run24_eq : (box36653_6_gram412_run16.bind (run row36653Orientation.signs 1 0x4086)) = box36653_6_gram412_run24 := by decide +kernel

private theorem box36653_6_gram412_run : box36653_6_gram411_left.bind (run row36653Orientation.signs 25 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354406360524051543165a853a831808150) = box36653_6_gram412_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354406360524051543165a853a831808150 box36653_6_gram412_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354 box36653_6_gram412_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x408664856584605254313150653053a8a354 box36653_6_gram412_run16_eq (box36653_6_gram412_run24_eq)))

def box36653_6_gram412 : Tree 11 := .close 25 0x408664856584605254313150653053a8a35465435431438053606430652053a8a354406360524051543165a853a831808150
private theorem box36653_6_gram412_checked : box36653_6_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram411_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram412_run (by decide +kernel)

private def box36653_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram411_right.bind (run row36653Orientation.signs 8 0x835085305083805353a8a354538053404051543153a8))).map Grid.toRows)
private def box36653_6_gram413_run0 : Option (Grid 11) := box36653_6_gram413_run0Rows.map Grid.ofRows
private theorem box36653_6_gram413_run0_eq : (box36653_6_gram411_right.bind (run row36653Orientation.signs 8 0x835085305083805353a8a354538053404051543153a8)) = box36653_6_gram413_run0 := by decide +kernel

private def box36653_6_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram413_run0.bind (run row36653Orientation.signs 3 0x835085305083))).map Grid.toRows)
private def box36653_6_gram413_run8 : Option (Grid 11) := box36653_6_gram413_run8Rows.map Grid.ofRows
private theorem box36653_6_gram413_run8_eq : (box36653_6_gram413_run0.bind (run row36653Orientation.signs 3 0x835085305083)) = box36653_6_gram413_run8 := by decide +kernel

private theorem box36653_6_gram413_run : box36653_6_gram411_right.bind (run row36653Orientation.signs 11 0x835085305083805353a8a354538053404051543153a8) = box36653_6_gram413_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x835085305083805353a8a354538053404051543153a8 box36653_6_gram413_run0_eq (box36653_6_gram413_run8_eq)

def box36653_6_gram413 : Tree 11 := .close 11 0x835085305083805353a8a354538053404051543153a8
private theorem box36653_6_gram413_checked : box36653_6_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram411_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram413_run (by decide +kernel)

def box36653_6_gram411 : Tree 11 := .split 9 0xa384a6434380541040515320321040833180 5 8 (-70029626330935) box36653_6_gram412 box36653_6_gram413
private theorem box36653_6_gram411_checked : box36653_6_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram401_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram411_run box36653_6_gram411_left_eq box36653_6_gram411_right_eq box36653_6_gram412_checked box36653_6_gram413_checked

def box36653_6_gram401 : Tree 11 := .split 1 0x2150 0 8 (120908491555488) box36653_6_gram402 box36653_6_gram411
private theorem box36653_6_gram401_checked : box36653_6_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram400_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram401_run box36653_6_gram401_left_eq box36653_6_gram401_right_eq box36653_6_gram402_checked box36653_6_gram411_checked

private def box36653_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram400_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram414_run0 : Option (Grid 11) := box36653_6_gram414_run0Rows.map Grid.ofRows
private theorem box36653_6_gram414_run0_eq : (box36653_6_gram400_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram414_run0 := by decide +kernel

private theorem box36653_6_gram414_run : box36653_6_gram400_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram414_run0 :=
  box36653_6_gram414_run0_eq

private def box36653_6_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram414_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram414_left : Option (Grid 11) := box36653_6_gram414_leftRows.map Grid.ofRows
private theorem box36653_6_gram414_left_eq : splitChild? row36653Orientation.signs box36653_6_gram414_run0 0 0 0 8 (120908491555488) false = box36653_6_gram414_left := by decide +kernel

private def box36653_6_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram414_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram414_right : Option (Grid 11) := box36653_6_gram414_rightRows.map Grid.ofRows
private theorem box36653_6_gram414_right_eq : splitChild? row36653Orientation.signs box36653_6_gram414_run0 0 0 0 8 (120908491555488) true = box36653_6_gram414_right := by decide +kernel

private theorem box36653_6_gram415_run : box36653_6_gram414_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram414_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram414_left

private def box36653_6_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram414_left 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram415_left : Option (Grid 11) := box36653_6_gram415_leftRows.map Grid.ofRows
private theorem box36653_6_gram415_left_eq : splitChild? row36653Orientation.signs box36653_6_gram414_left 0 0 5 8 (-70029626330935) false = box36653_6_gram415_left := by decide +kernel

private def box36653_6_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram414_left 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram415_right : Option (Grid 11) := box36653_6_gram415_rightRows.map Grid.ofRows
private theorem box36653_6_gram415_right_eq : splitChild? row36653Orientation.signs box36653_6_gram414_left 0 0 5 8 (-70029626330935) true = box36653_6_gram415_right := by decide +kernel

private theorem box36653_6_gram416_run : box36653_6_gram415_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram415_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram415_left

private def box36653_6_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram415_left 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram416_left : Option (Grid 11) := box36653_6_gram416_leftRows.map Grid.ofRows
private theorem box36653_6_gram416_left_eq : splitChild? row36653Orientation.signs box36653_6_gram415_left 0 0 0 5 (184507073086180) false = box36653_6_gram416_left := by decide +kernel

private def box36653_6_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram415_left 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram416_right : Option (Grid 11) := box36653_6_gram416_rightRows.map Grid.ofRows
private theorem box36653_6_gram416_right_eq : splitChild? row36653Orientation.signs box36653_6_gram415_left 0 0 0 5 (184507073086180) true = box36653_6_gram416_right := by decide +kernel

private def box36653_6_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram416_left.bind (run row36653Orientation.signs 8 0x6184648343803260532061206032405154a142103210a185318081502150))).map Grid.toRows)
private def box36653_6_gram417_run0 : Option (Grid 11) := box36653_6_gram417_run0Rows.map Grid.ofRows
private theorem box36653_6_gram417_run0_eq : (box36653_6_gram416_left.bind (run row36653Orientation.signs 8 0x6184648343803260532061206032405154a142103210a185318081502150)) = box36653_6_gram417_run0 := by decide +kernel

private def box36653_6_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram417_run0.bind (run row36653Orientation.signs 7 0x6184648343803260532061206032))).map Grid.toRows)
private def box36653_6_gram417_run8 : Option (Grid 11) := box36653_6_gram417_run8Rows.map Grid.ofRows
private theorem box36653_6_gram417_run8_eq : (box36653_6_gram417_run0.bind (run row36653Orientation.signs 7 0x6184648343803260532061206032)) = box36653_6_gram417_run8 := by decide +kernel

private theorem box36653_6_gram417_run : box36653_6_gram416_left.bind (run row36653Orientation.signs 15 0x6184648343803260532061206032405154a142103210a185318081502150) = box36653_6_gram417_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6184648343803260532061206032405154a142103210a185318081502150 box36653_6_gram417_run0_eq (box36653_6_gram417_run8_eq)

private def box36653_6_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram417_run8 0 0 0 8 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram417_left : Option (Grid 11) := box36653_6_gram417_leftRows.map Grid.ofRows
private theorem box36653_6_gram417_left_eq : splitChild? row36653Orientation.signs box36653_6_gram417_run8 0 0 0 8 (108188775249349) false = box36653_6_gram417_left := by decide +kernel

private def box36653_6_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram417_run8 0 0 0 8 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram417_right : Option (Grid 11) := box36653_6_gram417_rightRows.map Grid.ofRows
private theorem box36653_6_gram417_right_eq : splitChild? row36653Orientation.signs box36653_6_gram417_run8 0 0 0 8 (108188775249349) true = box36653_6_gram417_right := by decide +kernel

private def box36653_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram417_left.bind (run row36653Orientation.signs 8 0x81433182816261523142824132416531423143214380321053a84286a384618465824081643142314380318082508150))).map Grid.toRows)
private def box36653_6_gram418_run0 : Option (Grid 11) := box36653_6_gram418_run0Rows.map Grid.ofRows
private theorem box36653_6_gram418_run0_eq : (box36653_6_gram417_left.bind (run row36653Orientation.signs 8 0x81433182816261523142824132416531423143214380321053a84286a384618465824081643142314380318082508150)) = box36653_6_gram418_run0 := by decide +kernel

private def box36653_6_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram418_run0.bind (run row36653Orientation.signs 8 0x81433182816261523142824132416531423143214380321053a84286a3846184))).map Grid.toRows)
private def box36653_6_gram418_run8 : Option (Grid 11) := box36653_6_gram418_run8Rows.map Grid.ofRows
private theorem box36653_6_gram418_run8_eq : (box36653_6_gram418_run0.bind (run row36653Orientation.signs 8 0x81433182816261523142824132416531423143214380321053a84286a3846184)) = box36653_6_gram418_run8 := by decide +kernel

private def box36653_6_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram418_run8.bind (run row36653Orientation.signs 8 0x81433182816261523142824132416531))).map Grid.toRows)
private def box36653_6_gram418_run16 : Option (Grid 11) := box36653_6_gram418_run16Rows.map Grid.ofRows
private theorem box36653_6_gram418_run16_eq : (box36653_6_gram418_run8.bind (run row36653Orientation.signs 8 0x81433182816261523142824132416531)) = box36653_6_gram418_run16 := by decide +kernel

private theorem box36653_6_gram418_run : box36653_6_gram417_left.bind (run row36653Orientation.signs 24 0x81433182816261523142824132416531423143214380321053a84286a384618465824081643142314380318082508150) = box36653_6_gram418_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x81433182816261523142824132416531423143214380321053a84286a384618465824081643142314380318082508150 box36653_6_gram418_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x81433182816261523142824132416531423143214380321053a84286a3846184 box36653_6_gram418_run8_eq (box36653_6_gram418_run16_eq))

def box36653_6_gram418 : Tree 11 := .close 24 0x81433182816261523142824132416531423143214380321053a84286a384618465824081643142314380318082508150
private theorem box36653_6_gram418_checked : box36653_6_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram417_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram418_run (by decide +kernel)

private def box36653_6_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram417_right.bind (run row36653Orientation.signs 8 0x504242514051543153a84286a35464315431548053804380318082508150))).map Grid.toRows)
private def box36653_6_gram419_run0 : Option (Grid 11) := box36653_6_gram419_run0Rows.map Grid.ofRows
private theorem box36653_6_gram419_run0_eq : (box36653_6_gram417_right.bind (run row36653Orientation.signs 8 0x504242514051543153a84286a35464315431548053804380318082508150)) = box36653_6_gram419_run0 := by decide +kernel

private def box36653_6_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram419_run0.bind (run row36653Orientation.signs 7 0x504242514051543153a84286a354))).map Grid.toRows)
private def box36653_6_gram419_run8 : Option (Grid 11) := box36653_6_gram419_run8Rows.map Grid.ofRows
private theorem box36653_6_gram419_run8_eq : (box36653_6_gram419_run0.bind (run row36653Orientation.signs 7 0x504242514051543153a84286a354)) = box36653_6_gram419_run8 := by decide +kernel

private theorem box36653_6_gram419_run : box36653_6_gram417_right.bind (run row36653Orientation.signs 15 0x504242514051543153a84286a35464315431548053804380318082508150) = box36653_6_gram419_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x504242514051543153a84286a35464315431548053804380318082508150 box36653_6_gram419_run0_eq (box36653_6_gram419_run8_eq)

def box36653_6_gram419 : Tree 11 := .close 15 0x504242514051543153a84286a35464315431548053804380318082508150
private theorem box36653_6_gram419_checked : box36653_6_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram417_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram419_run (by decide +kernel)

def box36653_6_gram417 : Tree 11 := .split 15 0x6184648343803260532061206032405154a142103210a185318081502150 0 8 (108188775249349) box36653_6_gram418 box36653_6_gram419
private theorem box36653_6_gram417_checked : box36653_6_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram416_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram417_run box36653_6_gram417_left_eq box36653_6_gram417_right_eq box36653_6_gram418_checked box36653_6_gram419_checked

private def box36653_6_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram416_right.bind (run row36653Orientation.signs 8 0x4051548053206120312032104051318081502150))).map Grid.toRows)
private def box36653_6_gram420_run0 : Option (Grid 11) := box36653_6_gram420_run0Rows.map Grid.ofRows
private theorem box36653_6_gram420_run0_eq : (box36653_6_gram416_right.bind (run row36653Orientation.signs 8 0x4051548053206120312032104051318081502150)) = box36653_6_gram420_run0 := by decide +kernel

private def box36653_6_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram420_run0.bind (run row36653Orientation.signs 2 0x40515480))).map Grid.toRows)
private def box36653_6_gram420_run8 : Option (Grid 11) := box36653_6_gram420_run8Rows.map Grid.ofRows
private theorem box36653_6_gram420_run8_eq : (box36653_6_gram420_run0.bind (run row36653Orientation.signs 2 0x40515480)) = box36653_6_gram420_run8 := by decide +kernel

private theorem box36653_6_gram420_run : box36653_6_gram416_right.bind (run row36653Orientation.signs 10 0x4051548053206120312032104051318081502150) = box36653_6_gram420_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051548053206120312032104051318081502150 box36653_6_gram420_run0_eq (box36653_6_gram420_run8_eq)

private def box36653_6_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram420_run8 0 0 0 8 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram420_left : Option (Grid 11) := box36653_6_gram420_leftRows.map Grid.ofRows
private theorem box36653_6_gram420_left_eq : splitChild? row36653Orientation.signs box36653_6_gram420_run8 0 0 0 8 (108188775249349) false = box36653_6_gram420_left := by decide +kernel

private def box36653_6_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram420_run8 0 0 0 8 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram420_right : Option (Grid 11) := box36653_6_gram420_rightRows.map Grid.ofRows
private theorem box36653_6_gram420_right_eq : splitChild? row36653Orientation.signs box36653_6_gram420_run8 0 0 0 8 (108188775249349) true = box36653_6_gram420_right := by decide +kernel

private def box36653_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram420_left.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a86184a354645354315380438031808150))).map Grid.toRows)
private def box36653_6_gram421_run0 : Option (Grid 11) := box36653_6_gram421_run0Rows.map Grid.ofRows
private theorem box36653_6_gram421_run0_eq : (box36653_6_gram420_left.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a86184a354645354315380438031808150)) = box36653_6_gram421_run0 := by decide +kernel

private def box36653_6_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram421_run0.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a8))).map Grid.toRows)
private def box36653_6_gram421_run8 : Option (Grid 11) := box36653_6_gram421_run8Rows.map Grid.ofRows
private theorem box36653_6_gram421_run8_eq : (box36653_6_gram421_run0.bind (run row36653Orientation.signs 8 0x408640636453605240516531543153a8)) = box36653_6_gram421_run8 := by decide +kernel

private theorem box36653_6_gram421_run : box36653_6_gram420_left.bind (run row36653Orientation.signs 16 0x408640636453605240516531543153a86184a354645354315380438031808150) = box36653_6_gram421_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x408640636453605240516531543153a86184a354645354315380438031808150 box36653_6_gram421_run0_eq (box36653_6_gram421_run8_eq)

def box36653_6_gram421 : Tree 11 := .close 16 0x408640636453605240516531543153a86184a354645354315380438031808150
private theorem box36653_6_gram421_checked : box36653_6_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram420_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram421_run (by decide +kernel)

private def box36653_6_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram420_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a354654360524051543165805380438031808150))).map Grid.toRows)
private def box36653_6_gram422_run0 : Option (Grid 11) := box36653_6_gram422_run0Rows.map Grid.ofRows
private theorem box36653_6_gram422_run0_eq : (box36653_6_gram420_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a354654360524051543165805380438031808150)) = box36653_6_gram422_run0 := by decide +kernel

private def box36653_6_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram422_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a3546543))).map Grid.toRows)
private def box36653_6_gram422_run8 : Option (Grid 11) := box36653_6_gram422_run8Rows.map Grid.ofRows
private theorem box36653_6_gram422_run8_eq : (box36653_6_gram422_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438065205320321053a84085a3546543)) = box36653_6_gram422_run8 := by decide +kernel

private def box36653_6_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram422_run8.bind (run row36653Orientation.signs 7 0x4086608440636453605240515431))).map Grid.toRows)
private def box36653_6_gram422_run16 : Option (Grid 11) := box36653_6_gram422_run16Rows.map Grid.ofRows
private theorem box36653_6_gram422_run16_eq : (box36653_6_gram422_run8.bind (run row36653Orientation.signs 7 0x4086608440636453605240515431)) = box36653_6_gram422_run16 := by decide +kernel

private theorem box36653_6_gram422_run : box36653_6_gram420_right.bind (run row36653Orientation.signs 23 0x4086608440636453605240515431438065205320321053a84085a354654360524051543165805380438031808150) = box36653_6_gram422_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x4086608440636453605240515431438065205320321053a84085a354654360524051543165805380438031808150 box36653_6_gram422_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x4086608440636453605240515431438065205320321053a84085a3546543 box36653_6_gram422_run8_eq (box36653_6_gram422_run16_eq))

def box36653_6_gram422 : Tree 11 := .close 23 0x4086608440636453605240515431438065205320321053a84085a354654360524051543165805380438031808150
private theorem box36653_6_gram422_checked : box36653_6_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram420_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram422_run (by decide +kernel)

def box36653_6_gram420 : Tree 11 := .split 10 0x4051548053206120312032104051318081502150 0 8 (108188775249349) box36653_6_gram421 box36653_6_gram422
private theorem box36653_6_gram420_checked : box36653_6_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram416_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram420_run box36653_6_gram420_left_eq box36653_6_gram420_right_eq box36653_6_gram421_checked box36653_6_gram422_checked

def box36653_6_gram416 : Tree 11 := .split 0 0x0 0 5 (184507073086180) box36653_6_gram417 box36653_6_gram420
private theorem box36653_6_gram416_checked : box36653_6_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram415_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram416_run box36653_6_gram416_left_eq box36653_6_gram416_right_eq box36653_6_gram417_checked box36653_6_gram420_checked

private def box36653_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram415_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_6_gram423_run0 : Option (Grid 11) := box36653_6_gram423_run0Rows.map Grid.ofRows
private theorem box36653_6_gram423_run0_eq : (box36653_6_gram415_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_6_gram423_run0 := by decide +kernel

private theorem box36653_6_gram423_run : box36653_6_gram415_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_6_gram423_run0 :=
  box36653_6_gram423_run0_eq

private def box36653_6_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram423_run0 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram423_left : Option (Grid 11) := box36653_6_gram423_leftRows.map Grid.ofRows
private theorem box36653_6_gram423_left_eq : splitChild? row36653Orientation.signs box36653_6_gram423_run0 0 0 0 5 (184507073086180) false = box36653_6_gram423_left := by decide +kernel

private def box36653_6_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram423_run0 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram423_right : Option (Grid 11) := box36653_6_gram423_rightRows.map Grid.ofRows
private theorem box36653_6_gram423_right_eq : splitChild? row36653Orientation.signs box36653_6_gram423_run0 0 0 0 5 (184507073086180) true = box36653_6_gram423_right := by decide +kernel

private def box36653_6_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram423_left.bind (run row36653Orientation.signs 8 0x53a8a38454a14380a18542514051815021505310))).map Grid.toRows)
private def box36653_6_gram424_run0 : Option (Grid 11) := box36653_6_gram424_run0Rows.map Grid.ofRows
private theorem box36653_6_gram424_run0_eq : (box36653_6_gram423_left.bind (run row36653Orientation.signs 8 0x53a8a38454a14380a18542514051815021505310)) = box36653_6_gram424_run0 := by decide +kernel

private def box36653_6_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram424_run0.bind (run row36653Orientation.signs 2 0x53a8a384))).map Grid.toRows)
private def box36653_6_gram424_run8 : Option (Grid 11) := box36653_6_gram424_run8Rows.map Grid.ofRows
private theorem box36653_6_gram424_run8_eq : (box36653_6_gram424_run0.bind (run row36653Orientation.signs 2 0x53a8a384)) = box36653_6_gram424_run8 := by decide +kernel

private theorem box36653_6_gram424_run : box36653_6_gram423_left.bind (run row36653Orientation.signs 10 0x53a8a38454a14380a18542514051815021505310) = box36653_6_gram424_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a38454a14380a18542514051815021505310 box36653_6_gram424_run0_eq (box36653_6_gram424_run8_eq)

private def box36653_6_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram424_run8 0 0 0 8 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram424_left : Option (Grid 11) := box36653_6_gram424_leftRows.map Grid.ofRows
private theorem box36653_6_gram424_left_eq : splitChild? row36653Orientation.signs box36653_6_gram424_run8 0 0 0 8 (108188775249349) false = box36653_6_gram424_left := by decide +kernel

private def box36653_6_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram424_run8 0 0 0 8 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram424_right : Option (Grid 11) := box36653_6_gram424_rightRows.map Grid.ofRows
private theorem box36653_6_gram424_right_eq : splitChild? row36653Orientation.signs box36653_6_gram424_run8 0 0 0 8 (108188775249349) true = box36653_6_gram424_right := by decide +kernel

private def box36653_6_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram424_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram425_run0 : Option (Grid 11) := box36653_6_gram425_run0Rows.map Grid.ofRows
private theorem box36653_6_gram425_run0_eq : (box36653_6_gram424_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150)) = box36653_6_gram425_run0 := by decide +kernel

private def box36653_6_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram425_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286))).map Grid.toRows)
private def box36653_6_gram425_run8 : Option (Grid 11) := box36653_6_gram425_run8Rows.map Grid.ofRows
private theorem box36653_6_gram425_run8_eq : (box36653_6_gram425_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286)) = box36653_6_gram425_run8 := by decide +kernel

private theorem box36653_6_gram425_run : box36653_6_gram424_left.bind (run row36653Orientation.signs 13 0x4321438032403210428664536582408153804380318082508150) = box36653_6_gram425_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321438032403210428664536582408153804380318082508150 box36653_6_gram425_run0_eq (box36653_6_gram425_run8_eq)

def box36653_6_gram425 : Tree 11 := .close 13 0x4321438032403210428664536582408153804380318082508150
private theorem box36653_6_gram425_checked : box36653_6_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram424_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram425_run (by decide +kernel)

private def box36653_6_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram424_right.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380326042864083546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram426_run0 : Option (Grid 11) := box36653_6_gram426_run0Rows.map Grid.ofRows
private theorem box36653_6_gram426_run0_eq : (box36653_6_gram424_right.bind (run row36653Orientation.signs 8 0x4032425140513241543143214380326042864083546364536582408153804380318082508150)) = box36653_6_gram426_run0 := by decide +kernel

private def box36653_6_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram426_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432143803260428640835463))).map Grid.toRows)
private def box36653_6_gram426_run8 : Option (Grid 11) := box36653_6_gram426_run8Rows.map Grid.ofRows
private theorem box36653_6_gram426_run8_eq : (box36653_6_gram426_run0.bind (run row36653Orientation.signs 8 0x40324251405132415431432143803260428640835463)) = box36653_6_gram426_run8 := by decide +kernel

private def box36653_6_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram426_run8.bind (run row36653Orientation.signs 3 0x403242514051))).map Grid.toRows)
private def box36653_6_gram426_run16 : Option (Grid 11) := box36653_6_gram426_run16Rows.map Grid.ofRows
private theorem box36653_6_gram426_run16_eq : (box36653_6_gram426_run8.bind (run row36653Orientation.signs 3 0x403242514051)) = box36653_6_gram426_run16 := by decide +kernel

private theorem box36653_6_gram426_run : box36653_6_gram424_right.bind (run row36653Orientation.signs 19 0x4032425140513241543143214380326042864083546364536582408153804380318082508150) = box36653_6_gram426_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4032425140513241543143214380326042864083546364536582408153804380318082508150 box36653_6_gram426_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40324251405132415431432143803260428640835463 box36653_6_gram426_run8_eq (box36653_6_gram426_run16_eq))

def box36653_6_gram426 : Tree 11 := .close 19 0x4032425140513241543143214380326042864083546364536582408153804380318082508150
private theorem box36653_6_gram426_checked : box36653_6_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram424_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram426_run (by decide +kernel)

def box36653_6_gram424 : Tree 11 := .split 10 0x53a8a38454a14380a18542514051815021505310 0 8 (108188775249349) box36653_6_gram425 box36653_6_gram426
private theorem box36653_6_gram424_checked : box36653_6_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram423_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram424_run box36653_6_gram424_left_eq box36653_6_gram424_right_eq box36653_6_gram425_checked box36653_6_gram426_checked

private def box36653_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram423_right.bind (run row36653Orientation.signs 8 0x61204210405154a15310a185318081502150))).map Grid.toRows)
private def box36653_6_gram427_run0 : Option (Grid 11) := box36653_6_gram427_run0Rows.map Grid.ofRows
private theorem box36653_6_gram427_run0_eq : (box36653_6_gram423_right.bind (run row36653Orientation.signs 8 0x61204210405154a15310a185318081502150)) = box36653_6_gram427_run0 := by decide +kernel

private def box36653_6_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram427_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_6_gram427_run8 : Option (Grid 11) := box36653_6_gram427_run8Rows.map Grid.ofRows
private theorem box36653_6_gram427_run8_eq : (box36653_6_gram427_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_6_gram427_run8 := by decide +kernel

private theorem box36653_6_gram427_run : box36653_6_gram423_right.bind (run row36653Orientation.signs 9 0x61204210405154a15310a185318081502150) = box36653_6_gram427_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x61204210405154a15310a185318081502150 box36653_6_gram427_run0_eq (box36653_6_gram427_run8_eq)

private def box36653_6_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram427_run8 0 0 0 8 (108188775249349) false).map Grid.toRows)
private def box36653_6_gram427_left : Option (Grid 11) := box36653_6_gram427_leftRows.map Grid.ofRows
private theorem box36653_6_gram427_left_eq : splitChild? row36653Orientation.signs box36653_6_gram427_run8 0 0 0 8 (108188775249349) false = box36653_6_gram427_left := by decide +kernel

private def box36653_6_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram427_run8 0 0 0 8 (108188775249349) true).map Grid.toRows)
private def box36653_6_gram427_right : Option (Grid 11) := box36653_6_gram427_rightRows.map Grid.ofRows
private theorem box36653_6_gram427_right_eq : splitChild? row36653Orientation.signs box36653_6_gram427_run8 0 0 0 8 (108188775249349) true = box36653_6_gram427_right := by decide +kernel

private def box36653_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram427_left.bind (run row36653Orientation.signs 8 0x61a5a68561846453a6436582a142824143804286a285a185645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_6_gram428_run0 : Option (Grid 11) := box36653_6_gram428_run0Rows.map Grid.ofRows
private theorem box36653_6_gram428_run0_eq : (box36653_6_gram427_left.bind (run row36653Orientation.signs 8 0x61a5a68561846453a6436582a142824143804286a285a185645365824081423153804380318082508150)) = box36653_6_gram428_run0 := by decide +kernel

private def box36653_6_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram428_run0.bind (run row36653Orientation.signs 8 0x61a5a68561846453a6436582a142824143804286a285a1856453))).map Grid.toRows)
private def box36653_6_gram428_run8 : Option (Grid 11) := box36653_6_gram428_run8Rows.map Grid.ofRows
private theorem box36653_6_gram428_run8_eq : (box36653_6_gram428_run0.bind (run row36653Orientation.signs 8 0x61a5a68561846453a6436582a142824143804286a285a1856453)) = box36653_6_gram428_run8 := by decide +kernel

private def box36653_6_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram428_run8.bind (run row36653Orientation.signs 5 0x61a5a68561846453a643))).map Grid.toRows)
private def box36653_6_gram428_run16 : Option (Grid 11) := box36653_6_gram428_run16Rows.map Grid.ofRows
private theorem box36653_6_gram428_run16_eq : (box36653_6_gram428_run8.bind (run row36653Orientation.signs 5 0x61a5a68561846453a643)) = box36653_6_gram428_run16 := by decide +kernel

private theorem box36653_6_gram428_run : box36653_6_gram427_left.bind (run row36653Orientation.signs 21 0x61a5a68561846453a6436582a142824143804286a285a185645365824081423153804380318082508150) = box36653_6_gram428_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x61a5a68561846453a6436582a142824143804286a285a185645365824081423153804380318082508150 box36653_6_gram428_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x61a5a68561846453a6436582a142824143804286a285a1856453 box36653_6_gram428_run8_eq (box36653_6_gram428_run16_eq))

def box36653_6_gram428 : Tree 11 := .close 21 0x61a5a68561846453a6436582a142824143804286a285a185645365824081423153804380318082508150
private theorem box36653_6_gram428_checked : box36653_6_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram427_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram428_run (by decide +kernel)

private def box36653_6_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram427_right.bind (run row36653Orientation.signs 8 0x108481648154408354636453615365824051824154314321321053a84286a38461846483423153804380318082508150))).map Grid.toRows)
private def box36653_6_gram429_run0 : Option (Grid 11) := box36653_6_gram429_run0Rows.map Grid.ofRows
private theorem box36653_6_gram429_run0_eq : (box36653_6_gram427_right.bind (run row36653Orientation.signs 8 0x108481648154408354636453615365824051824154314321321053a84286a38461846483423153804380318082508150)) = box36653_6_gram429_run0 := by decide +kernel

private def box36653_6_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram429_run0.bind (run row36653Orientation.signs 8 0x108481648154408354636453615365824051824154314321321053a84286a384))).map Grid.toRows)
private def box36653_6_gram429_run8 : Option (Grid 11) := box36653_6_gram429_run8Rows.map Grid.ofRows
private theorem box36653_6_gram429_run8_eq : (box36653_6_gram429_run0.bind (run row36653Orientation.signs 8 0x108481648154408354636453615365824051824154314321321053a84286a384)) = box36653_6_gram429_run8 := by decide +kernel

private def box36653_6_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram429_run8.bind (run row36653Orientation.signs 8 0x10848164815440835463645361536582))).map Grid.toRows)
private def box36653_6_gram429_run16 : Option (Grid 11) := box36653_6_gram429_run16Rows.map Grid.ofRows
private theorem box36653_6_gram429_run16_eq : (box36653_6_gram429_run8.bind (run row36653Orientation.signs 8 0x10848164815440835463645361536582)) = box36653_6_gram429_run16 := by decide +kernel

private theorem box36653_6_gram429_run : box36653_6_gram427_right.bind (run row36653Orientation.signs 24 0x108481648154408354636453615365824051824154314321321053a84286a38461846483423153804380318082508150) = box36653_6_gram429_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x108481648154408354636453615365824051824154314321321053a84286a38461846483423153804380318082508150 box36653_6_gram429_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x108481648154408354636453615365824051824154314321321053a84286a384 box36653_6_gram429_run8_eq (box36653_6_gram429_run16_eq))

def box36653_6_gram429 : Tree 11 := .close 24 0x108481648154408354636453615365824051824154314321321053a84286a38461846483423153804380318082508150
private theorem box36653_6_gram429_checked : box36653_6_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram427_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram429_run (by decide +kernel)

def box36653_6_gram427 : Tree 11 := .split 9 0x61204210405154a15310a185318081502150 0 8 (108188775249349) box36653_6_gram428 box36653_6_gram429
private theorem box36653_6_gram427_checked : box36653_6_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram423_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram427_run box36653_6_gram427_left_eq box36653_6_gram427_right_eq box36653_6_gram428_checked box36653_6_gram429_checked

def box36653_6_gram423 : Tree 11 := .split 2 0x31808150 0 5 (184507073086180) box36653_6_gram424 box36653_6_gram427
private theorem box36653_6_gram423_checked : box36653_6_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram415_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram423_run box36653_6_gram423_left_eq box36653_6_gram423_right_eq box36653_6_gram424_checked box36653_6_gram427_checked

def box36653_6_gram415 : Tree 11 := .split 0 0x0 5 8 (-70029626330935) box36653_6_gram416 box36653_6_gram423
private theorem box36653_6_gram415_checked : box36653_6_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram414_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram415_run box36653_6_gram415_left_eq box36653_6_gram415_right_eq box36653_6_gram416_checked box36653_6_gram423_checked

private def box36653_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram414_right.bind (run row36653Orientation.signs 8 0xa384a64343804051541040515410405154105320405132603210608340833180))).map Grid.toRows)
private def box36653_6_gram430_run0 : Option (Grid 11) := box36653_6_gram430_run0Rows.map Grid.ofRows
private theorem box36653_6_gram430_run0_eq : (box36653_6_gram414_right.bind (run row36653Orientation.signs 8 0xa384a64343804051541040515410405154105320405132603210608340833180)) = box36653_6_gram430_run0 := by decide +kernel

private def box36653_6_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram430_run0.bind (run row36653Orientation.signs 8 0xa384a643438040515410405154104051))).map Grid.toRows)
private def box36653_6_gram430_run8 : Option (Grid 11) := box36653_6_gram430_run8Rows.map Grid.ofRows
private theorem box36653_6_gram430_run8_eq : (box36653_6_gram430_run0.bind (run row36653Orientation.signs 8 0xa384a643438040515410405154104051)) = box36653_6_gram430_run8 := by decide +kernel

private theorem box36653_6_gram430_run : box36653_6_gram414_right.bind (run row36653Orientation.signs 16 0xa384a64343804051541040515410405154105320405132603210608340833180) = box36653_6_gram430_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa384a64343804051541040515410405154105320405132603210608340833180 box36653_6_gram430_run0_eq (box36653_6_gram430_run8_eq)

private def box36653_6_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram430_run8 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram430_left : Option (Grid 11) := box36653_6_gram430_leftRows.map Grid.ofRows
private theorem box36653_6_gram430_left_eq : splitChild? row36653Orientation.signs box36653_6_gram430_run8 0 0 5 8 (-70029626330935) false = box36653_6_gram430_left := by decide +kernel

private def box36653_6_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram430_run8 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram430_right : Option (Grid 11) := box36653_6_gram430_rightRows.map Grid.ofRows
private theorem box36653_6_gram430_right_eq : splitChild? row36653Orientation.signs box36653_6_gram430_run8 0 0 5 8 (-70029626330935) true = box36653_6_gram430_right := by decide +kernel

private def box36653_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram430_left.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320321065a853a840856052658031808150))).map Grid.toRows)
private def box36653_6_gram431_run0 : Option (Grid 11) := box36653_6_gram431_run0Rows.map Grid.ofRows
private theorem box36653_6_gram431_run0_eq : (box36653_6_gram430_left.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320321065a853a840856052658031808150)) = box36653_6_gram431_run0 := by decide +kernel

private def box36653_6_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram431_run0.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320))).map Grid.toRows)
private def box36653_6_gram431_run8 : Option (Grid 11) := box36653_6_gram431_run8Rows.map Grid.ofRows
private theorem box36653_6_gram431_run8_eq : (box36653_6_gram431_run0.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320)) = box36653_6_gram431_run8 := by decide +kernel

private def box36653_6_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram431_run8.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a354))).map Grid.toRows)
private def box36653_6_gram431_run16 : Option (Grid 11) := box36653_6_gram431_run16Rows.map Grid.ofRows
private theorem box36653_6_gram431_run16_eq : (box36653_6_gram431_run8.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a354)) = box36653_6_gram431_run16 := by decide +kernel

private def box36653_6_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram431_run16.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a08354636543))).map Grid.toRows)
private def box36653_6_gram431_run24 : Option (Grid 11) := box36653_6_gram431_run24Rows.map Grid.ofRows
private theorem box36653_6_gram431_run24_eq : (box36653_6_gram431_run16.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a08354636543)) = box36653_6_gram431_run24 := by decide +kernel

private def box36653_6_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram431_run24.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360))).map Grid.toRows)
private def box36653_6_gram431_run32 : Option (Grid 11) := box36653_6_gram431_run32Rows.map Grid.ofRows
private theorem box36653_6_gram431_run32_eq : (box36653_6_gram431_run24.bind (run row36653Orientation.signs 8 0xa064a054a08360524051543164a0a360)) = box36653_6_gram431_run32 := by decide +kernel

private theorem box36653_6_gram431_run : box36653_6_gram430_left.bind (run row36653Orientation.signs 40 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320321065a853a840856052658031808150) = box36653_6_gram431_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320321065a853a840856052658031808150 box36653_6_gram431_run0_eq (run_from_eq row36653Orientation.signs 8 24 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320 box36653_6_gram431_run8_eq (run_from_eq row36653Orientation.signs 8 16 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a354 box36653_6_gram431_run16_eq (run_from_eq row36653Orientation.signs 8 8 0xa064a054a08360524051543164a0a360536053a8a685a354a054a08354636543 box36653_6_gram431_run24_eq (box36653_6_gram431_run32_eq))))

def box36653_6_gram431 : Tree 11 := .close 40 0xa064a054a08360524051543164a0a360536053a8a685a354a054a0835463654360524051543143805360652053a8a35440636543605240515431438065205320321065a853a840856052658031808150
private theorem box36653_6_gram431_checked : box36653_6_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram430_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram431_run (by decide +kernel)

private def box36653_6_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram430_right.bind (run row36653Orientation.signs 8 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a35465434051543153a8))).map Grid.toRows)
private def box36653_6_gram432_run0 : Option (Grid 11) := box36653_6_gram432_run0Rows.map Grid.ofRows
private theorem box36653_6_gram432_run0_eq : (box36653_6_gram430_right.bind (run row36653Orientation.signs 8 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a35465434051543153a8)) = box36653_6_gram432_run0 := by decide +kernel

private def box36653_6_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram432_run0.bind (run row36653Orientation.signs 8 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a354654360524051))).map Grid.toRows)
private def box36653_6_gram432_run8 : Option (Grid 11) := box36653_6_gram432_run8Rows.map Grid.ofRows
private theorem box36653_6_gram432_run8_eq : (box36653_6_gram432_run0.bind (run row36653Orientation.signs 8 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a354654360524051)) = box36653_6_gram432_run8 := by decide +kernel

private def box36653_6_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram432_run8.bind (run row36653Orientation.signs 8 0x6043605240515041438065205410548664856584406364536052405143805360652054104063654360524051))).map Grid.toRows)
private def box36653_6_gram432_run16 : Option (Grid 11) := box36653_6_gram432_run16Rows.map Grid.ofRows
private theorem box36653_6_gram432_run16_eq : (box36653_6_gram432_run8.bind (run row36653Orientation.signs 8 0x6043605240515041438065205410548664856584406364536052405143805360652054104063654360524051)) = box36653_6_gram432_run16 := by decide +kernel

private def box36653_6_gram432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram432_run16.bind (run row36653Orientation.signs 8 0x60436052405150414380652054105486648565844063645360524051))).map Grid.toRows)
private def box36653_6_gram432_run24 : Option (Grid 11) := box36653_6_gram432_run24Rows.map Grid.ofRows
private theorem box36653_6_gram432_run24_eq : (box36653_6_gram432_run16.bind (run row36653Orientation.signs 8 0x60436052405150414380652054105486648565844063645360524051)) = box36653_6_gram432_run24 := by decide +kernel

private def box36653_6_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram432_run24.bind (run row36653Orientation.signs 6 0x604360524051504143806520))).map Grid.toRows)
private def box36653_6_gram432_run32 : Option (Grid 11) := box36653_6_gram432_run32Rows.map Grid.ofRows
private theorem box36653_6_gram432_run32_eq : (box36653_6_gram432_run24.bind (run row36653Orientation.signs 6 0x604360524051504143806520)) = box36653_6_gram432_run32 := by decide +kernel

private theorem box36653_6_gram432_run : box36653_6_gram430_right.bind (run row36653Orientation.signs 38 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a35465434051543153a8) = box36653_6_gram432_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a35465434051543153a8 box36653_6_gram432_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a354654360524051 box36653_6_gram432_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x6043605240515041438065205410548664856584406364536052405143805360652054104063654360524051 box36653_6_gram432_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x60436052405150414380652054105486648565844063645360524051 box36653_6_gram432_run24_eq (box36653_6_gram432_run32_eq))))

def box36653_6_gram432 : Tree 11 := .close 38 0x604360524051504143806520541054866485658440636453605240514380536065205410406365436052405154314380652053a8a3546543605240515431438053a8a35465434051543153a8
private theorem box36653_6_gram432_checked : box36653_6_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram430_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram432_run (by decide +kernel)

def box36653_6_gram430 : Tree 11 := .split 16 0xa384a64343804051541040515410405154105320405132603210608340833180 5 8 (-70029626330935) box36653_6_gram431 box36653_6_gram432
private theorem box36653_6_gram430_checked : box36653_6_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram414_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram430_run box36653_6_gram430_left_eq box36653_6_gram430_right_eq box36653_6_gram431_checked box36653_6_gram432_checked

def box36653_6_gram414 : Tree 11 := .split 1 0x2150 0 8 (120908491555488) box36653_6_gram415 box36653_6_gram430
private theorem box36653_6_gram414_checked : box36653_6_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram400_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram414_run box36653_6_gram414_left_eq box36653_6_gram414_right_eq box36653_6_gram415_checked box36653_6_gram430_checked

def box36653_6_gram400 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram401 box36653_6_gram414
private theorem box36653_6_gram400_checked : box36653_6_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram399_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram400_run box36653_6_gram400_left_eq box36653_6_gram400_right_eq box36653_6_gram401_checked box36653_6_gram414_checked

private theorem box36653_6_gram433_run : box36653_6_gram399_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram399_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram399_right

private def box36653_6_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram399_right 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram433_left : Option (Grid 11) := box36653_6_gram433_leftRows.map Grid.ofRows
private theorem box36653_6_gram433_left_eq : splitChild? row36653Orientation.signs box36653_6_gram399_right 0 0 0 5 (171787356780042) false = box36653_6_gram433_left := by decide +kernel

private def box36653_6_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram399_right 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram433_right : Option (Grid 11) := box36653_6_gram433_rightRows.map Grid.ofRows
private theorem box36653_6_gram433_right_eq : splitChild? row36653Orientation.signs box36653_6_gram399_right 0 0 0 5 (171787356780042) true = box36653_6_gram433_right := by decide +kernel

private def box36653_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram433_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_6_gram434_run0 : Option (Grid 11) := box36653_6_gram434_run0Rows.map Grid.ofRows
private theorem box36653_6_gram434_run0_eq : (box36653_6_gram433_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_6_gram434_run0 := by decide +kernel

private theorem box36653_6_gram434_run : box36653_6_gram433_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_6_gram434_run0 :=
  box36653_6_gram434_run0_eq

private def box36653_6_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram434_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram434_left : Option (Grid 11) := box36653_6_gram434_leftRows.map Grid.ofRows
private theorem box36653_6_gram434_left_eq : splitChild? row36653Orientation.signs box36653_6_gram434_run0 0 0 0 8 (120908491555488) false = box36653_6_gram434_left := by decide +kernel

private def box36653_6_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram434_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram434_right : Option (Grid 11) := box36653_6_gram434_rightRows.map Grid.ofRows
private theorem box36653_6_gram434_right_eq : splitChild? row36653Orientation.signs box36653_6_gram434_run0 0 0 0 8 (120908491555488) true = box36653_6_gram434_right := by decide +kernel

private def box36653_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram434_left.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285a1836582425140515480318082508150))).map Grid.toRows)
private def box36653_6_gram435_run0 : Option (Grid 11) := box36653_6_gram435_run0Rows.map Grid.ofRows
private theorem box36653_6_gram435_run0_eq : (box36653_6_gram434_left.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285a1836582425140515480318082508150)) = box36653_6_gram435_run0 := by decide +kernel

private def box36653_6_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram435_run0.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285))).map Grid.toRows)
private def box36653_6_gram435_run8 : Option (Grid 11) := box36653_6_gram435_run8Rows.map Grid.ofRows
private theorem box36653_6_gram435_run8_eq : (box36653_6_gram435_run0.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285)) = box36653_6_gram435_run8 := by decide +kernel

private def box36653_6_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram435_run8.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120))).map Grid.toRows)
private def box36653_6_gram435_run16 : Option (Grid 11) := box36653_6_gram435_run16Rows.map Grid.ofRows
private theorem box36653_6_gram435_run16_eq : (box36653_6_gram435_run8.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120)) = box36653_6_gram435_run16 := by decide +kernel

private def box36653_6_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram435_run16.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051))).map Grid.toRows)
private def box36653_6_gram435_run24 : Option (Grid 11) := box36653_6_gram435_run24Rows.map Grid.ofRows
private theorem box36653_6_gram435_run24_eq : (box36653_6_gram435_run16.bind (run row36653Orientation.signs 8 0x432132403264426321636143643242314380324042864051)) = box36653_6_gram435_run24 := by decide +kernel

private def box36653_6_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram435_run24.bind (run row36653Orientation.signs 4 0x4321324032644263))).map Grid.toRows)
private def box36653_6_gram435_run32 : Option (Grid 11) := box36653_6_gram435_run32Rows.map Grid.ofRows
private theorem box36653_6_gram435_run32_eq : (box36653_6_gram435_run24.bind (run row36653Orientation.signs 4 0x4321324032644263)) = box36653_6_gram435_run32 := by decide +kernel

private theorem box36653_6_gram435_run : box36653_6_gram434_left.bind (run row36653Orientation.signs 36 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285a1836582425140515480318082508150) = box36653_6_gram435_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285a1836582425140515480318082508150 box36653_6_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285 box36653_6_gram435_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120 box36653_6_gram435_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x432132403264426321636143643242314380324042864051 box36653_6_gram435_run24_eq (box36653_6_gram435_run32_eq))))

def box36653_6_gram435 : Tree 11 := .close 36 0x432132403264426321636143643242314380324042864051643154a06184a08340516431a3406120618464836043a052605254a14380a285a1836582425140515480318082508150
private theorem box36653_6_gram435_checked : box36653_6_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram434_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram435_run (by decide +kernel)

private def box36653_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram434_right.bind (run row36653Orientation.signs 8 0xa38464834380541040515410531040833180))).map Grid.toRows)
private def box36653_6_gram436_run0 : Option (Grid 11) := box36653_6_gram436_run0Rows.map Grid.ofRows
private theorem box36653_6_gram436_run0_eq : (box36653_6_gram434_right.bind (run row36653Orientation.signs 8 0xa38464834380541040515410531040833180)) = box36653_6_gram436_run0 := by decide +kernel

private def box36653_6_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram436_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_6_gram436_run8 : Option (Grid 11) := box36653_6_gram436_run8Rows.map Grid.ofRows
private theorem box36653_6_gram436_run8_eq : (box36653_6_gram436_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_6_gram436_run8 := by decide +kernel

private theorem box36653_6_gram436_run : box36653_6_gram434_right.bind (run row36653Orientation.signs 9 0xa38464834380541040515410531040833180) = box36653_6_gram436_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa38464834380541040515410531040833180 box36653_6_gram436_run0_eq (box36653_6_gram436_run8_eq)

private def box36653_6_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram436_run8 0 0 5 8 (-19150761106381) false).map Grid.toRows)
private def box36653_6_gram436_left : Option (Grid 11) := box36653_6_gram436_leftRows.map Grid.ofRows
private theorem box36653_6_gram436_left_eq : splitChild? row36653Orientation.signs box36653_6_gram436_run8 0 0 5 8 (-19150761106381) false = box36653_6_gram436_left := by decide +kernel

private def box36653_6_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram436_run8 0 0 5 8 (-19150761106381) true).map Grid.toRows)
private def box36653_6_gram436_right : Option (Grid 11) := box36653_6_gram436_rightRows.map Grid.ofRows
private theorem box36653_6_gram436_right_eq : splitChild? row36653Orientation.signs box36653_6_gram436_run8 0 0 5 8 (-19150761106381) true = box36653_6_gram436_right := by decide +kernel

private def box36653_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram436_left.bind (run row36653Orientation.signs 8 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543543153a8438565825380318082508150))).map Grid.toRows)
private def box36653_6_gram437_run0 : Option (Grid 11) := box36653_6_gram437_run0Rows.map Grid.ofRows
private theorem box36653_6_gram437_run0_eq : (box36653_6_gram436_left.bind (run row36653Orientation.signs 8 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543543153a8438565825380318082508150)) = box36653_6_gram437_run0 := by decide +kernel

private def box36653_6_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram437_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543))).map Grid.toRows)
private def box36653_6_gram437_run8 : Option (Grid 11) := box36653_6_gram437_run8Rows.map Grid.ofRows
private theorem box36653_6_gram437_run8_eq : (box36653_6_gram437_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543)) = box36653_6_gram437_run8 := by decide +kernel

private def box36653_6_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram437_run8.bind (run row36653Orientation.signs 8 0x5420541042104286408582655083406364538053654360525431))).map Grid.toRows)
private def box36653_6_gram437_run16 : Option (Grid 11) := box36653_6_gram437_run16Rows.map Grid.ofRows
private theorem box36653_6_gram437_run16_eq : (box36653_6_gram437_run8.bind (run row36653Orientation.signs 8 0x5420541042104286408582655083406364538053654360525431)) = box36653_6_gram437_run16 := by decide +kernel

private def box36653_6_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram437_run16.bind (run row36653Orientation.signs 5 0x54205410421042864085))).map Grid.toRows)
private def box36653_6_gram437_run24 : Option (Grid 11) := box36653_6_gram437_run24Rows.map Grid.ofRows
private theorem box36653_6_gram437_run24_eq : (box36653_6_gram437_run16.bind (run row36653Orientation.signs 5 0x54205410421042864085)) = box36653_6_gram437_run24 := by decide +kernel

private theorem box36653_6_gram437_run : box36653_6_gram436_left.bind (run row36653Orientation.signs 29 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543543153a8438565825380318082508150) = box36653_6_gram437_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543543153a8438565825380318082508150 box36653_6_gram437_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543 box36653_6_gram437_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5420541042104286408582655083406364538053654360525431 box36653_6_gram437_run16_eq (box36653_6_gram437_run24_eq)))

def box36653_6_gram437 : Tree 11 := .close 29 0x5420541042104286408582655083406364538053654360525431538053a843856584a354508364536543543153a8438565825380318082508150
private theorem box36653_6_gram437_checked : box36653_6_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram436_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram437_run (by decide +kernel)

private def box36653_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram436_right.bind (run row36653Orientation.signs 8 0x6143436264326132438032406120421042864385318440515480538082508150))).map Grid.toRows)
private def box36653_6_gram438_run0 : Option (Grid 11) := box36653_6_gram438_run0Rows.map Grid.ofRows
private theorem box36653_6_gram438_run0_eq : (box36653_6_gram436_right.bind (run row36653Orientation.signs 8 0x6143436264326132438032406120421042864385318440515480538082508150)) = box36653_6_gram438_run0 := by decide +kernel

private def box36653_6_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram438_run0.bind (run row36653Orientation.signs 8 0x61434362643261324380324061204210))).map Grid.toRows)
private def box36653_6_gram438_run8 : Option (Grid 11) := box36653_6_gram438_run8Rows.map Grid.ofRows
private theorem box36653_6_gram438_run8_eq : (box36653_6_gram438_run0.bind (run row36653Orientation.signs 8 0x61434362643261324380324061204210)) = box36653_6_gram438_run8 := by decide +kernel

private theorem box36653_6_gram438_run : box36653_6_gram436_right.bind (run row36653Orientation.signs 16 0x6143436264326132438032406120421042864385318440515480538082508150) = box36653_6_gram438_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6143436264326132438032406120421042864385318440515480538082508150 box36653_6_gram438_run0_eq (box36653_6_gram438_run8_eq)

def box36653_6_gram438 : Tree 11 := .close 16 0x6143436264326132438032406120421042864385318440515480538082508150
private theorem box36653_6_gram438_checked : box36653_6_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram436_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram438_run (by decide +kernel)

def box36653_6_gram436 : Tree 11 := .split 9 0xa38464834380541040515410531040833180 5 8 (-19150761106381) box36653_6_gram437 box36653_6_gram438
private theorem box36653_6_gram436_checked : box36653_6_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram434_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram436_run box36653_6_gram436_left_eq box36653_6_gram436_right_eq box36653_6_gram437_checked box36653_6_gram438_checked

def box36653_6_gram434 : Tree 11 := .split 2 0x40512150 0 8 (120908491555488) box36653_6_gram435 box36653_6_gram436
private theorem box36653_6_gram434_checked : box36653_6_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram433_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram434_run box36653_6_gram434_left_eq box36653_6_gram434_right_eq box36653_6_gram435_checked box36653_6_gram436_checked

private def box36653_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram433_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram439_run0 : Option (Grid 11) := box36653_6_gram439_run0Rows.map Grid.ofRows
private theorem box36653_6_gram439_run0_eq : (box36653_6_gram433_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram439_run0 := by decide +kernel

private theorem box36653_6_gram439_run : box36653_6_gram433_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram439_run0 :=
  box36653_6_gram439_run0_eq

private def box36653_6_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram439_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram439_left : Option (Grid 11) := box36653_6_gram439_leftRows.map Grid.ofRows
private theorem box36653_6_gram439_left_eq : splitChild? row36653Orientation.signs box36653_6_gram439_run0 0 0 0 8 (120908491555488) false = box36653_6_gram439_left := by decide +kernel

private def box36653_6_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram439_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram439_right : Option (Grid 11) := box36653_6_gram439_rightRows.map Grid.ofRows
private theorem box36653_6_gram439_right_eq : splitChild? row36653Orientation.signs box36653_6_gram439_run0 0 0 0 8 (120908491555488) true = box36653_6_gram439_right := by decide +kernel

private def box36653_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram439_left.bind (run row36653Orientation.signs 8 0xa38454a14380531042103210a185408131808150))).map Grid.toRows)
private def box36653_6_gram440_run0 : Option (Grid 11) := box36653_6_gram440_run0Rows.map Grid.ofRows
private theorem box36653_6_gram440_run0_eq : (box36653_6_gram439_left.bind (run row36653Orientation.signs 8 0xa38454a14380531042103210a185408131808150)) = box36653_6_gram440_run0 := by decide +kernel

private def box36653_6_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram440_run0.bind (run row36653Orientation.signs 2 0xa38454a1))).map Grid.toRows)
private def box36653_6_gram440_run8 : Option (Grid 11) := box36653_6_gram440_run8Rows.map Grid.ofRows
private theorem box36653_6_gram440_run8_eq : (box36653_6_gram440_run0.bind (run row36653Orientation.signs 2 0xa38454a1)) = box36653_6_gram440_run8 := by decide +kernel

private theorem box36653_6_gram440_run : box36653_6_gram439_left.bind (run row36653Orientation.signs 10 0xa38454a14380531042103210a185408131808150) = box36653_6_gram440_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa38454a14380531042103210a185408131808150 box36653_6_gram440_run0_eq (box36653_6_gram440_run8_eq)

private def box36653_6_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram440_run8 0 0 5 8 (-19150761106381) false).map Grid.toRows)
private def box36653_6_gram440_left : Option (Grid 11) := box36653_6_gram440_leftRows.map Grid.ofRows
private theorem box36653_6_gram440_left_eq : splitChild? row36653Orientation.signs box36653_6_gram440_run8 0 0 5 8 (-19150761106381) false = box36653_6_gram440_left := by decide +kernel

private def box36653_6_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram440_run8 0 0 5 8 (-19150761106381) true).map Grid.toRows)
private def box36653_6_gram440_right : Option (Grid 11) := box36653_6_gram440_rightRows.map Grid.ofRows
private theorem box36653_6_gram440_right_eq : splitChild? row36653Orientation.signs box36653_6_gram440_run8 0 0 5 8 (-19150761106381) true = box36653_6_gram440_right := by decide +kernel

private def box36653_6_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram440_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram441_run0 : Option (Grid 11) := box36653_6_gram441_run0Rows.map Grid.ofRows
private theorem box36653_6_gram441_run0_eq : (box36653_6_gram440_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram441_run0 := by decide +kernel

private theorem box36653_6_gram441_run : box36653_6_gram440_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram441_run0 :=
  box36653_6_gram441_run0_eq

private def box36653_6_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram441_run0 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram441_left : Option (Grid 11) := box36653_6_gram441_leftRows.map Grid.ofRows
private theorem box36653_6_gram441_left_eq : splitChild? row36653Orientation.signs box36653_6_gram441_run0 0 0 0 5 (184507073086180) false = box36653_6_gram441_left := by decide +kernel

private def box36653_6_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram441_run0 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram441_right : Option (Grid 11) := box36653_6_gram441_rightRows.map Grid.ofRows
private theorem box36653_6_gram441_right_eq : splitChild? row36653Orientation.signs box36653_6_gram441_run0 0 0 0 5 (184507073086180) true = box36653_6_gram441_right := by decide +kernel

private def box36653_6_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram441_left.bind (run row36653Orientation.signs 8 0x421042864063603240518241324142314380542032104286546364536582408153803180825081502150))).map Grid.toRows)
private def box36653_6_gram442_run0 : Option (Grid 11) := box36653_6_gram442_run0Rows.map Grid.ofRows
private theorem box36653_6_gram442_run0_eq : (box36653_6_gram441_left.bind (run row36653Orientation.signs 8 0x421042864063603240518241324142314380542032104286546364536582408153803180825081502150)) = box36653_6_gram442_run0 := by decide +kernel

private def box36653_6_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram442_run0.bind (run row36653Orientation.signs 8 0x4210428640636032405182413241423143805420321042865463))).map Grid.toRows)
private def box36653_6_gram442_run8 : Option (Grid 11) := box36653_6_gram442_run8Rows.map Grid.ofRows
private theorem box36653_6_gram442_run8_eq : (box36653_6_gram442_run0.bind (run row36653Orientation.signs 8 0x4210428640636032405182413241423143805420321042865463)) = box36653_6_gram442_run8 := by decide +kernel

private def box36653_6_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram442_run8.bind (run row36653Orientation.signs 5 0x42104286406360324051))).map Grid.toRows)
private def box36653_6_gram442_run16 : Option (Grid 11) := box36653_6_gram442_run16Rows.map Grid.ofRows
private theorem box36653_6_gram442_run16_eq : (box36653_6_gram442_run8.bind (run row36653Orientation.signs 5 0x42104286406360324051)) = box36653_6_gram442_run16 := by decide +kernel

private theorem box36653_6_gram442_run : box36653_6_gram441_left.bind (run row36653Orientation.signs 21 0x421042864063603240518241324142314380542032104286546364536582408153803180825081502150) = box36653_6_gram442_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x421042864063603240518241324142314380542032104286546364536582408153803180825081502150 box36653_6_gram442_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4210428640636032405182413241423143805420321042865463 box36653_6_gram442_run8_eq (box36653_6_gram442_run16_eq))

def box36653_6_gram442 : Tree 11 := .close 21 0x421042864063603240518241324142314380542032104286546364536582408153803180825081502150
private theorem box36653_6_gram442_checked : box36653_6_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram441_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram442_run (by decide +kernel)

private def box36653_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram441_right.bind (run row36653Orientation.signs 8 0x3241432132404286328564536582824142314380428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_6_gram443_run0 : Option (Grid 11) := box36653_6_gram443_run0Rows.map Grid.ofRows
private theorem box36653_6_gram443_run0_eq : (box36653_6_gram441_right.bind (run row36653Orientation.signs 8 0x3241432132404286328564536582824142314380428664536582408153803180825081502150)) = box36653_6_gram443_run0 := by decide +kernel

private def box36653_6_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram443_run0.bind (run row36653Orientation.signs 8 0x32414321324042863285645365828241423143804286))).map Grid.toRows)
private def box36653_6_gram443_run8 : Option (Grid 11) := box36653_6_gram443_run8Rows.map Grid.ofRows
private theorem box36653_6_gram443_run8_eq : (box36653_6_gram443_run0.bind (run row36653Orientation.signs 8 0x32414321324042863285645365828241423143804286)) = box36653_6_gram443_run8 := by decide +kernel

private def box36653_6_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram443_run8.bind (run row36653Orientation.signs 3 0x324143213240))).map Grid.toRows)
private def box36653_6_gram443_run16 : Option (Grid 11) := box36653_6_gram443_run16Rows.map Grid.ofRows
private theorem box36653_6_gram443_run16_eq : (box36653_6_gram443_run8.bind (run row36653Orientation.signs 3 0x324143213240)) = box36653_6_gram443_run16 := by decide +kernel

private theorem box36653_6_gram443_run : box36653_6_gram441_right.bind (run row36653Orientation.signs 19 0x3241432132404286328564536582824142314380428664536582408153803180825081502150) = box36653_6_gram443_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x3241432132404286328564536582824142314380428664536582408153803180825081502150 box36653_6_gram443_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x32414321324042863285645365828241423143804286 box36653_6_gram443_run8_eq (box36653_6_gram443_run16_eq))

def box36653_6_gram443 : Tree 11 := .close 19 0x3241432132404286328564536582824142314380428664536582408153803180825081502150
private theorem box36653_6_gram443_checked : box36653_6_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram441_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram443_run (by decide +kernel)

def box36653_6_gram441 : Tree 11 := .split 1 0x53a8 0 5 (184507073086180) box36653_6_gram442 box36653_6_gram443
private theorem box36653_6_gram441_checked : box36653_6_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram440_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram441_run box36653_6_gram441_left_eq box36653_6_gram441_right_eq box36653_6_gram442_checked box36653_6_gram443_checked

private def box36653_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram440_right.bind (run row36653Orientation.signs 8 0x40323261405132414231432143803240542061204286618464536043658254a1405154a882a54385a1855380318082508150))).map Grid.toRows)
private def box36653_6_gram444_run0 : Option (Grid 11) := box36653_6_gram444_run0Rows.map Grid.ofRows
private theorem box36653_6_gram444_run0_eq : (box36653_6_gram440_right.bind (run row36653Orientation.signs 8 0x40323261405132414231432143803240542061204286618464536043658254a1405154a882a54385a1855380318082508150)) = box36653_6_gram444_run0 := by decide +kernel

private def box36653_6_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram444_run0.bind (run row36653Orientation.signs 8 0x40323261405132414231432143803240542061204286618464536043658254a14051))).map Grid.toRows)
private def box36653_6_gram444_run8 : Option (Grid 11) := box36653_6_gram444_run8Rows.map Grid.ofRows
private theorem box36653_6_gram444_run8_eq : (box36653_6_gram444_run0.bind (run row36653Orientation.signs 8 0x40323261405132414231432143803240542061204286618464536043658254a14051)) = box36653_6_gram444_run8 := by decide +kernel

private def box36653_6_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram444_run8.bind (run row36653Orientation.signs 8 0x403232614051324142314321438032405420))).map Grid.toRows)
private def box36653_6_gram444_run16 : Option (Grid 11) := box36653_6_gram444_run16Rows.map Grid.ofRows
private theorem box36653_6_gram444_run16_eq : (box36653_6_gram444_run8.bind (run row36653Orientation.signs 8 0x403232614051324142314321438032405420)) = box36653_6_gram444_run16 := by decide +kernel

private def box36653_6_gram444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram444_run16.bind (run row36653Orientation.signs 1 0x4032))).map Grid.toRows)
private def box36653_6_gram444_run24 : Option (Grid 11) := box36653_6_gram444_run24Rows.map Grid.ofRows
private theorem box36653_6_gram444_run24_eq : (box36653_6_gram444_run16.bind (run row36653Orientation.signs 1 0x4032)) = box36653_6_gram444_run24 := by decide +kernel

private theorem box36653_6_gram444_run : box36653_6_gram440_right.bind (run row36653Orientation.signs 25 0x40323261405132414231432143803240542061204286618464536043658254a1405154a882a54385a1855380318082508150) = box36653_6_gram444_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x40323261405132414231432143803240542061204286618464536043658254a1405154a882a54385a1855380318082508150 box36653_6_gram444_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x40323261405132414231432143803240542061204286618464536043658254a14051 box36653_6_gram444_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x403232614051324142314321438032405420 box36653_6_gram444_run16_eq (box36653_6_gram444_run24_eq)))

def box36653_6_gram444 : Tree 11 := .close 25 0x40323261405132414231432143803240542061204286618464536043658254a1405154a882a54385a1855380318082508150
private theorem box36653_6_gram444_checked : box36653_6_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram440_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram444_run (by decide +kernel)

def box36653_6_gram440 : Tree 11 := .split 10 0xa38454a14380531042103210a185408131808150 5 8 (-19150761106381) box36653_6_gram441 box36653_6_gram444
private theorem box36653_6_gram440_checked : box36653_6_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram439_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram440_run box36653_6_gram440_left_eq box36653_6_gram440_right_eq box36653_6_gram441_checked box36653_6_gram444_checked

private def box36653_6_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram439_right.bind (run row36653Orientation.signs 8 0xa38443804051541040515320321040833180))).map Grid.toRows)
private def box36653_6_gram445_run0 : Option (Grid 11) := box36653_6_gram445_run0Rows.map Grid.ofRows
private theorem box36653_6_gram445_run0_eq : (box36653_6_gram439_right.bind (run row36653Orientation.signs 8 0xa38443804051541040515320321040833180)) = box36653_6_gram445_run0 := by decide +kernel

private def box36653_6_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram445_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_6_gram445_run8 : Option (Grid 11) := box36653_6_gram445_run8Rows.map Grid.ofRows
private theorem box36653_6_gram445_run8_eq : (box36653_6_gram445_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_6_gram445_run8 := by decide +kernel

private theorem box36653_6_gram445_run : box36653_6_gram439_right.bind (run row36653Orientation.signs 9 0xa38443804051541040515320321040833180) = box36653_6_gram445_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa38443804051541040515320321040833180 box36653_6_gram445_run0_eq (box36653_6_gram445_run8_eq)

private def box36653_6_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram445_run8 0 0 5 8 (-19150761106381) false).map Grid.toRows)
private def box36653_6_gram445_left : Option (Grid 11) := box36653_6_gram445_leftRows.map Grid.ofRows
private theorem box36653_6_gram445_left_eq : splitChild? row36653Orientation.signs box36653_6_gram445_run8 0 0 5 8 (-19150761106381) false = box36653_6_gram445_left := by decide +kernel

private def box36653_6_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram445_run8 0 0 5 8 (-19150761106381) true).map Grid.toRows)
private def box36653_6_gram445_right : Option (Grid 11) := box36653_6_gram445_rightRows.map Grid.ofRows
private theorem box36653_6_gram445_right_eq : splitChild? row36653Orientation.signs box36653_6_gram445_run8 0 0 5 8 (-19150761106381) true = box36653_6_gram445_right := by decide +kernel

private def box36653_6_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram445_left.bind (run row36653Orientation.signs 8 0x408664856052405165205410658440636453605240515431652053a84385a35465436052543153a84385a3546543543153a85380))).map Grid.toRows)
private def box36653_6_gram446_run0 : Option (Grid 11) := box36653_6_gram446_run0Rows.map Grid.ofRows
private theorem box36653_6_gram446_run0_eq : (box36653_6_gram445_left.bind (run row36653Orientation.signs 8 0x408664856052405165205410658440636453605240515431652053a84385a35465436052543153a84385a3546543543153a85380)) = box36653_6_gram446_run0 := by decide +kernel

private def box36653_6_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram446_run0.bind (run row36653Orientation.signs 8 0x408664856052405165205410658440636453605240515431652053a84385a35465436052))).map Grid.toRows)
private def box36653_6_gram446_run8 : Option (Grid 11) := box36653_6_gram446_run8Rows.map Grid.ofRows
private theorem box36653_6_gram446_run8_eq : (box36653_6_gram446_run0.bind (run row36653Orientation.signs 8 0x408664856052405165205410658440636453605240515431652053a84385a35465436052)) = box36653_6_gram446_run8 := by decide +kernel

private def box36653_6_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram446_run8.bind (run row36653Orientation.signs 8 0x4086648560524051652054106584406364536052))).map Grid.toRows)
private def box36653_6_gram446_run16 : Option (Grid 11) := box36653_6_gram446_run16Rows.map Grid.ofRows
private theorem box36653_6_gram446_run16_eq : (box36653_6_gram446_run8.bind (run row36653Orientation.signs 8 0x4086648560524051652054106584406364536052)) = box36653_6_gram446_run16 := by decide +kernel

private def box36653_6_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram446_run16.bind (run row36653Orientation.signs 2 0x40866485))).map Grid.toRows)
private def box36653_6_gram446_run24 : Option (Grid 11) := box36653_6_gram446_run24Rows.map Grid.ofRows
private theorem box36653_6_gram446_run24_eq : (box36653_6_gram446_run16.bind (run row36653Orientation.signs 2 0x40866485)) = box36653_6_gram446_run24 := by decide +kernel

private theorem box36653_6_gram446_run : box36653_6_gram445_left.bind (run row36653Orientation.signs 26 0x408664856052405165205410658440636453605240515431652053a84385a35465436052543153a84385a3546543543153a85380) = box36653_6_gram446_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x408664856052405165205410658440636453605240515431652053a84385a35465436052543153a84385a3546543543153a85380 box36653_6_gram446_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x408664856052405165205410658440636453605240515431652053a84385a35465436052 box36653_6_gram446_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4086648560524051652054106584406364536052 box36653_6_gram446_run16_eq (box36653_6_gram446_run24_eq)))

def box36653_6_gram446 : Tree 11 := .close 26 0x408664856052405165205410658440636453605240515431652053a84385a35465436052543153a84385a3546543543153a85380
private theorem box36653_6_gram446_checked : box36653_6_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram445_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram446_run (by decide +kernel)

private def box36653_6_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram445_right.bind (run row36653Orientation.signs 2 0x504154a8))).map Grid.toRows)
private def box36653_6_gram447_run0 : Option (Grid 11) := box36653_6_gram447_run0Rows.map Grid.ofRows
private theorem box36653_6_gram447_run0_eq : (box36653_6_gram445_right.bind (run row36653Orientation.signs 2 0x504154a8)) = box36653_6_gram447_run0 := by decide +kernel

private theorem box36653_6_gram447_run : box36653_6_gram445_right.bind (run row36653Orientation.signs 2 0x504154a8) = box36653_6_gram447_run0 :=
  box36653_6_gram447_run0_eq

def box36653_6_gram447 : Tree 11 := .close 2 0x504154a8
private theorem box36653_6_gram447_checked : box36653_6_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram445_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram447_run (by decide +kernel)

def box36653_6_gram445 : Tree 11 := .split 9 0xa38443804051541040515320321040833180 5 8 (-19150761106381) box36653_6_gram446 box36653_6_gram447
private theorem box36653_6_gram445_checked : box36653_6_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram439_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram445_run box36653_6_gram445_left_eq box36653_6_gram445_right_eq box36653_6_gram446_checked box36653_6_gram447_checked

def box36653_6_gram439 : Tree 11 := .split 1 0x2150 0 8 (120908491555488) box36653_6_gram440 box36653_6_gram445
private theorem box36653_6_gram439_checked : box36653_6_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram433_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram439_run box36653_6_gram439_left_eq box36653_6_gram439_right_eq box36653_6_gram440_checked box36653_6_gram445_checked

def box36653_6_gram433 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram434 box36653_6_gram439
private theorem box36653_6_gram433_checked : box36653_6_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram399_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram433_run box36653_6_gram433_left_eq box36653_6_gram433_right_eq box36653_6_gram434_checked box36653_6_gram439_checked

def box36653_6_gram399 : Tree 11 := .split 0 0x0 5 8 (-44590193718658) box36653_6_gram400 box36653_6_gram433
theorem box36653_6_gram399_checked : box36653_6_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram398_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram399_run box36653_6_gram399_left_eq box36653_6_gram399_right_eq box36653_6_gram400_checked box36653_6_gram433_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
