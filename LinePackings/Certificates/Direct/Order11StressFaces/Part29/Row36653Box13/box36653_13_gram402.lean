module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram402_run : box36653_13_gram384_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram384_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram384_right

private def box36653_13_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram384_right 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram402_left : Option (Grid 11) := box36653_13_gram402_leftRows.map Grid.ofRows
private theorem box36653_13_gram402_left_eq : splitChild? row36653Orientation.signs box36653_13_gram384_right 0 0 0 8 (76457783358413) false = box36653_13_gram402_left := by decide +kernel

private def box36653_13_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram384_right 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram402_right : Option (Grid 11) := box36653_13_gram402_rightRows.map Grid.ofRows
private theorem box36653_13_gram402_right_eq : splitChild? row36653Orientation.signs box36653_13_gram384_right 0 0 0 8 (76457783358413) true = box36653_13_gram402_right := by decide +kernel

private theorem box36653_13_gram403_run : box36653_13_gram402_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram402_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram402_left

private def box36653_13_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram402_left 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram403_left : Option (Grid 11) := box36653_13_gram403_leftRows.map Grid.ofRows
private theorem box36653_13_gram403_left_eq : splitChild? row36653Orientation.signs box36653_13_gram402_left 0 0 5 8 (-76457783358415) false = box36653_13_gram403_left := by decide +kernel

private def box36653_13_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram402_left 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram403_right : Option (Grid 11) := box36653_13_gram403_rightRows.map Grid.ofRows
private theorem box36653_13_gram403_right_eq : splitChild? row36653Orientation.signs box36653_13_gram402_left 0 0 5 8 (-76457783358415) true = box36653_13_gram403_right := by decide +kernel

private theorem box36653_13_gram404_run : box36653_13_gram403_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram403_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram403_left

private def box36653_13_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram403_left 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram404_left : Option (Grid 11) := box36653_13_gram404_leftRows.map Grid.ofRows
private theorem box36653_13_gram404_left_eq : splitChild? row36653Orientation.signs box36653_13_gram403_left 0 0 0 5 (187858038704699) false = box36653_13_gram404_left := by decide +kernel

private def box36653_13_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram403_left 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram404_right : Option (Grid 11) := box36653_13_gram404_rightRows.map Grid.ofRows
private theorem box36653_13_gram404_right_eq : splitChild? row36653Orientation.signs box36653_13_gram403_left 0 0 0 5 (187858038704699) true = box36653_13_gram404_right := by decide +kernel

private def box36653_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram404_left.bind (run row36653Orientation.signs 8 0x6120a085a0525310a2853180825081502150))).map Grid.toRows)
private def box36653_13_gram405_run0 : Option (Grid 11) := box36653_13_gram405_run0Rows.map Grid.ofRows
private theorem box36653_13_gram405_run0_eq : (box36653_13_gram404_left.bind (run row36653Orientation.signs 8 0x6120a085a0525310a2853180825081502150)) = box36653_13_gram405_run0 := by decide +kernel

private def box36653_13_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram405_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_13_gram405_run8 : Option (Grid 11) := box36653_13_gram405_run8Rows.map Grid.ofRows
private theorem box36653_13_gram405_run8_eq : (box36653_13_gram405_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_13_gram405_run8 := by decide +kernel

private theorem box36653_13_gram405_run : box36653_13_gram404_left.bind (run row36653Orientation.signs 9 0x6120a085a0525310a2853180825081502150) = box36653_13_gram405_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x6120a085a0525310a2853180825081502150 box36653_13_gram405_run0_eq (box36653_13_gram405_run8_eq)

private def box36653_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram405_run8 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram405_left : Option (Grid 11) := box36653_13_gram405_leftRows.map Grid.ofRows
private theorem box36653_13_gram405_left_eq : splitChild? row36653Orientation.signs box36653_13_gram405_run8 0 0 0 8 (64079977208826) false = box36653_13_gram405_left := by decide +kernel

private def box36653_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram405_run8 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram405_right : Option (Grid 11) := box36653_13_gram405_rightRows.map Grid.ofRows
private theorem box36653_13_gram405_right_eq : splitChild? row36653Orientation.signs box36653_13_gram405_run8 0 0 0 8 (64079977208826) true = box36653_13_gram405_right := by decide +kernel

private def box36653_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram405_left.bind (run row36653Orientation.signs 8 0x43214380316021303210428661842163316261526032326164a03210a685a08561846453658254a1408153804380a180318082508150))).map Grid.toRows)
private def box36653_13_gram406_run0 : Option (Grid 11) := box36653_13_gram406_run0Rows.map Grid.ofRows
private theorem box36653_13_gram406_run0_eq : (box36653_13_gram405_left.bind (run row36653Orientation.signs 8 0x43214380316021303210428661842163316261526032326164a03210a685a08561846453658254a1408153804380a180318082508150)) = box36653_13_gram406_run0 := by decide +kernel

private def box36653_13_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram406_run0.bind (run row36653Orientation.signs 8 0x43214380316021303210428661842163316261526032326164a03210a685a085618464536582))).map Grid.toRows)
private def box36653_13_gram406_run8 : Option (Grid 11) := box36653_13_gram406_run8Rows.map Grid.ofRows
private theorem box36653_13_gram406_run8_eq : (box36653_13_gram406_run0.bind (run row36653Orientation.signs 8 0x43214380316021303210428661842163316261526032326164a03210a685a085618464536582)) = box36653_13_gram406_run8 := by decide +kernel

private def box36653_13_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram406_run8.bind (run row36653Orientation.signs 8 0x43214380316021303210428661842163316261526032))).map Grid.toRows)
private def box36653_13_gram406_run16 : Option (Grid 11) := box36653_13_gram406_run16Rows.map Grid.ofRows
private theorem box36653_13_gram406_run16_eq : (box36653_13_gram406_run8.bind (run row36653Orientation.signs 8 0x43214380316021303210428661842163316261526032)) = box36653_13_gram406_run16 := by decide +kernel

private def box36653_13_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram406_run16.bind (run row36653Orientation.signs 3 0x432143803160))).map Grid.toRows)
private def box36653_13_gram406_run24 : Option (Grid 11) := box36653_13_gram406_run24Rows.map Grid.ofRows
private theorem box36653_13_gram406_run24_eq : (box36653_13_gram406_run16.bind (run row36653Orientation.signs 3 0x432143803160)) = box36653_13_gram406_run24 := by decide +kernel

private theorem box36653_13_gram406_run : box36653_13_gram405_left.bind (run row36653Orientation.signs 27 0x43214380316021303210428661842163316261526032326164a03210a685a08561846453658254a1408153804380a180318082508150) = box36653_13_gram406_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x43214380316021303210428661842163316261526032326164a03210a685a08561846453658254a1408153804380a180318082508150 box36653_13_gram406_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x43214380316021303210428661842163316261526032326164a03210a685a085618464536582 box36653_13_gram406_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x43214380316021303210428661842163316261526032 box36653_13_gram406_run16_eq (box36653_13_gram406_run24_eq)))

def box36653_13_gram406 : Tree 11 := .close 27 0x43214380316021303210428661842163316261526032326164a03210a685a08561846453658254a1408153804380a180318082508150
private theorem box36653_13_gram406_checked : box36653_13_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram405_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram406_run (by decide +kernel)

private def box36653_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram405_right.bind (run row36653Orientation.signs 8 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a08561846453658254a1408153804380a180318082508150))).map Grid.toRows)
private def box36653_13_gram407_run0 : Option (Grid 11) := box36653_13_gram407_run0Rows.map Grid.ofRows
private theorem box36653_13_gram407_run0_eq : (box36653_13_gram405_right.bind (run row36653Orientation.signs 8 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a08561846453658254a1408153804380a180318082508150)) = box36653_13_gram407_run0 := by decide +kernel

private def box36653_13_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram407_run0.bind (run row36653Orientation.signs 8 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a085618464536582))).map Grid.toRows)
private def box36653_13_gram407_run8 : Option (Grid 11) := box36653_13_gram407_run8Rows.map Grid.ofRows
private theorem box36653_13_gram407_run8_eq : (box36653_13_gram407_run0.bind (run row36653Orientation.signs 8 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a085618464536582)) = box36653_13_gram407_run8 := by decide +kernel

private def box36653_13_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram407_run8.bind (run row36653Orientation.signs 8 0x603232616051632165206120651060a46184a0836453603232615480))).map Grid.toRows)
private def box36653_13_gram407_run16 : Option (Grid 11) := box36653_13_gram407_run16Rows.map Grid.ofRows
private theorem box36653_13_gram407_run16_eq : (box36653_13_gram407_run8.bind (run row36653Orientation.signs 8 0x603232616051632165206120651060a46184a0836453603232615480)) = box36653_13_gram407_run16 := by decide +kernel

private def box36653_13_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram407_run16.bind (run row36653Orientation.signs 6 0x603232616051632165206120))).map Grid.toRows)
private def box36653_13_gram407_run24 : Option (Grid 11) := box36653_13_gram407_run24Rows.map Grid.ofRows
private theorem box36653_13_gram407_run24_eq : (box36653_13_gram407_run16.bind (run row36653Orientation.signs 6 0x603232616051632165206120)) = box36653_13_gram407_run24 := by decide +kernel

private theorem box36653_13_gram407_run : box36653_13_gram405_right.bind (run row36653Orientation.signs 30 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a08561846453658254a1408153804380a180318082508150) = box36653_13_gram407_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a08561846453658254a1408153804380a180318082508150 box36653_13_gram407_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a085618464536582 box36653_13_gram407_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x603232616051632165206120651060a46184a0836453603232615480 box36653_13_gram407_run16_eq (box36653_13_gram407_run24_eq)))

def box36653_13_gram407 : Tree 11 := .close 30 0x603232616051632165206120651060a46184a08364536032326154804380a3403210a685a08561846453658254a1408153804380a180318082508150
private theorem box36653_13_gram407_checked : box36653_13_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram405_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram407_run (by decide +kernel)

def box36653_13_gram405 : Tree 11 := .split 9 0x6120a085a0525310a2853180825081502150 0 8 (64079977208826) box36653_13_gram406 box36653_13_gram407
private theorem box36653_13_gram405_checked : box36653_13_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram404_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram405_run box36653_13_gram405_left_eq box36653_13_gram405_right_eq box36653_13_gram406_checked box36653_13_gram407_checked

private def box36653_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram404_right.bind (run row36653Orientation.signs 5 0x42515310318081502150))).map Grid.toRows)
private def box36653_13_gram408_run0 : Option (Grid 11) := box36653_13_gram408_run0Rows.map Grid.ofRows
private theorem box36653_13_gram408_run0_eq : (box36653_13_gram404_right.bind (run row36653Orientation.signs 5 0x42515310318081502150)) = box36653_13_gram408_run0 := by decide +kernel

private theorem box36653_13_gram408_run : box36653_13_gram404_right.bind (run row36653Orientation.signs 5 0x42515310318081502150) = box36653_13_gram408_run0 :=
  box36653_13_gram408_run0_eq

private def box36653_13_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram408_run0 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram408_left : Option (Grid 11) := box36653_13_gram408_leftRows.map Grid.ofRows
private theorem box36653_13_gram408_left_eq : splitChild? row36653Orientation.signs box36653_13_gram408_run0 0 0 0 8 (64079977208826) false = box36653_13_gram408_left := by decide +kernel

private def box36653_13_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram408_run0 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram408_right : Option (Grid 11) := box36653_13_gram408_rightRows.map Grid.ofRows
private theorem box36653_13_gram408_right_eq : splitChild? row36653Orientation.signs box36653_13_gram408_run0 0 0 0 8 (64079977208826) true = box36653_13_gram408_right := by decide +kernel

private def box36653_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram408_left.bind (run row36653Orientation.signs 8 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685a285a185658240815380318082508150))).map Grid.toRows)
private def box36653_13_gram409_run0 : Option (Grid 11) := box36653_13_gram409_run0Rows.map Grid.ofRows
private theorem box36653_13_gram409_run0_eq : (box36653_13_gram408_left.bind (run row36653Orientation.signs 8 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685a285a185658240815380318082508150)) = box36653_13_gram409_run0 := by decide +kernel

private def box36653_13_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram409_run0.bind (run row36653Orientation.signs 8 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685))).map Grid.toRows)
private def box36653_13_gram409_run8 : Option (Grid 11) := box36653_13_gram409_run8Rows.map Grid.ofRows
private theorem box36653_13_gram409_run8_eq : (box36653_13_gram409_run0.bind (run row36653Orientation.signs 8 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685)) = box36653_13_gram409_run8 := by decide +kernel

private def box36653_13_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram409_run8.bind (run row36653Orientation.signs 8 0x321021633162326161203210618431626032326164a06120a085))).map Grid.toRows)
private def box36653_13_gram409_run16 : Option (Grid 11) := box36653_13_gram409_run16Rows.map Grid.ofRows
private theorem box36653_13_gram409_run16_eq : (box36653_13_gram409_run8.bind (run row36653Orientation.signs 8 0x321021633162326161203210618431626032326164a06120a085)) = box36653_13_gram409_run16 := by decide +kernel

private def box36653_13_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram409_run16.bind (run row36653Orientation.signs 5 0x32102163316232616120))).map Grid.toRows)
private def box36653_13_gram409_run24 : Option (Grid 11) := box36653_13_gram409_run24Rows.map Grid.ofRows
private theorem box36653_13_gram409_run24_eq : (box36653_13_gram409_run16.bind (run row36653Orientation.signs 5 0x32102163316232616120)) = box36653_13_gram409_run24 := by decide +kernel

private theorem box36653_13_gram409_run : box36653_13_gram408_left.bind (run row36653Orientation.signs 29 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685a285a185658240815380318082508150) = box36653_13_gram409_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685a285a185658240815380318082508150 box36653_13_gram409_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685 box36653_13_gram409_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x321021633162326161203210618431626032326164a06120a085 box36653_13_gram409_run16_eq (box36653_13_gram409_run24_eq)))

def box36653_13_gram409 : Tree 11 := .close 29 0x321021633162326161203210618431626032326164a06120a08561846453a052603254a143803210a685a285a185658240815380318082508150
private theorem box36653_13_gram409_checked : box36653_13_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram408_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram409_run (by decide +kernel)

private def box36653_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram408_right.bind (run row36653Orientation.signs 6 0x612054a14380a18540818150))).map Grid.toRows)
private def box36653_13_gram410_run0 : Option (Grid 11) := box36653_13_gram410_run0Rows.map Grid.ofRows
private theorem box36653_13_gram410_run0_eq : (box36653_13_gram408_right.bind (run row36653Orientation.signs 6 0x612054a14380a18540818150)) = box36653_13_gram410_run0 := by decide +kernel

private theorem box36653_13_gram410_run : box36653_13_gram408_right.bind (run row36653Orientation.signs 6 0x612054a14380a18540818150) = box36653_13_gram410_run0 :=
  box36653_13_gram410_run0_eq

private def box36653_13_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram410_run0 0 0 5 8 (-88835589508002) false).map Grid.toRows)
private def box36653_13_gram410_left : Option (Grid 11) := box36653_13_gram410_leftRows.map Grid.ofRows
private theorem box36653_13_gram410_left_eq : splitChild? row36653Orientation.signs box36653_13_gram410_run0 0 0 5 8 (-88835589508002) false = box36653_13_gram410_left := by decide +kernel

private def box36653_13_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram410_run0 0 0 5 8 (-88835589508002) true).map Grid.toRows)
private def box36653_13_gram410_right : Option (Grid 11) := box36653_13_gram410_rightRows.map Grid.ofRows
private theorem box36653_13_gram410_right_eq : splitChild? row36653Orientation.signs box36653_13_gram410_run0 0 0 5 8 (-88835589508002) true = box36653_13_gram410_right := by decide +kernel

private def box36653_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram410_left.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431423143214380321043a64286a685618464536582408154805380318082508150))).map Grid.toRows)
private def box36653_13_gram411_run0 : Option (Grid 11) := box36653_13_gram411_run0Rows.map Grid.ofRows
private theorem box36653_13_gram411_run0_eq : (box36653_13_gram410_left.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431423143214380321043a64286a685618464536582408154805380318082508150)) = box36653_13_gram411_run0 := by decide +kernel

private def box36653_13_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram411_run0.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431423143214380321043a64286a6856184))).map Grid.toRows)
private def box36653_13_gram411_run8 : Option (Grid 11) := box36653_13_gram411_run8Rows.map Grid.ofRows
private theorem box36653_13_gram411_run8_eq : (box36653_13_gram411_run0.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431423143214380321043a64286a6856184)) = box36653_13_gram411_run8 := by decide +kernel

private def box36653_13_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram411_run8.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431))).map Grid.toRows)
private def box36653_13_gram411_run16 : Option (Grid 11) := box36653_13_gram411_run16Rows.map Grid.ofRows
private theorem box36653_13_gram411_run16_eq : (box36653_13_gram411_run8.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431)) = box36653_13_gram411_run16 := by decide +kernel

private theorem box36653_13_gram411_run : box36653_13_gram410_left.bind (run row36653Orientation.signs 24 0x10844063816261526052405265315431423143214380321043a64286a685618464536582408154805380318082508150) = box36653_13_gram411_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x10844063816261526052405265315431423143214380321043a64286a685618464536582408154805380318082508150 box36653_13_gram411_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x10844063816261526052405265315431423143214380321043a64286a6856184 box36653_13_gram411_run8_eq (box36653_13_gram411_run16_eq))

def box36653_13_gram411 : Tree 11 := .close 24 0x10844063816261526052405265315431423143214380321043a64286a685618464536582408154805380318082508150
private theorem box36653_13_gram411_checked : box36653_13_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram410_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram411_run (by decide +kernel)

private def box36653_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram410_right.bind (run row36653Orientation.signs 8 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a18561846453658240815380318082508150))).map Grid.toRows)
private def box36653_13_gram412_run0 : Option (Grid 11) := box36653_13_gram412_run0Rows.map Grid.ofRows
private theorem box36653_13_gram412_run0_eq : (box36653_13_gram410_right.bind (run row36653Orientation.signs 8 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a18561846453658240815380318082508150)) = box36653_13_gram412_run0 := by decide +kernel

private def box36653_13_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram412_run0.bind (run row36653Orientation.signs 8 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a185))).map Grid.toRows)
private def box36653_13_gram412_run8 : Option (Grid 11) := box36653_13_gram412_run8Rows.map Grid.ofRows
private theorem box36653_13_gram412_run8_eq : (box36653_13_gram412_run0.bind (run row36653Orientation.signs 8 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a185)) = box36653_13_gram412_run8 := by decide +kernel

private def box36653_13_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram412_run8.bind (run row36653Orientation.signs 8 0xa16561846453a64365436582a162a2618241))).map Grid.toRows)
private def box36653_13_gram412_run16 : Option (Grid 11) := box36653_13_gram412_run16Rows.map Grid.ofRows
private theorem box36653_13_gram412_run16_eq : (box36653_13_gram412_run8.bind (run row36653Orientation.signs 8 0xa16561846453a64365436582a162a2618241)) = box36653_13_gram412_run16 := by decide +kernel

private def box36653_13_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram412_run16.bind (run row36653Orientation.signs 1 0xa165))).map Grid.toRows)
private def box36653_13_gram412_run24 : Option (Grid 11) := box36653_13_gram412_run24Rows.map Grid.ofRows
private theorem box36653_13_gram412_run24_eq : (box36653_13_gram412_run16.bind (run row36653Orientation.signs 1 0xa165)) = box36653_13_gram412_run24 := by decide +kernel

private theorem box36653_13_gram412_run : box36653_13_gram410_right.bind (run row36653Orientation.signs 25 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a18561846453658240815380318082508150) = box36653_13_gram412_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a18561846453658240815380318082508150 box36653_13_gram412_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a185 box36653_13_gram412_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa16561846453a64365436582a162a2618241 box36653_13_gram412_run16_eq (box36653_13_gram412_run24_eq)))

def box36653_13_gram412 : Tree 11 := .close 25 0xa16561846453a64365436582a162a261824142315480438043a64286a685a285a18561846453658240815380318082508150
private theorem box36653_13_gram412_checked : box36653_13_gram412.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram410_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram412_run (by decide +kernel)

def box36653_13_gram410 : Tree 11 := .split 6 0x612054a14380a18540818150 5 8 (-88835589508002) box36653_13_gram411 box36653_13_gram412
private theorem box36653_13_gram410_checked : box36653_13_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram408_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram410_run box36653_13_gram410_left_eq box36653_13_gram410_right_eq box36653_13_gram411_checked box36653_13_gram412_checked

def box36653_13_gram408 : Tree 11 := .split 5 0x42515310318081502150 0 8 (64079977208826) box36653_13_gram409 box36653_13_gram410
private theorem box36653_13_gram408_checked : box36653_13_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram404_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram408_run box36653_13_gram408_left_eq box36653_13_gram408_right_eq box36653_13_gram409_checked box36653_13_gram410_checked

def box36653_13_gram404 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram405 box36653_13_gram408
private theorem box36653_13_gram404_checked : box36653_13_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram403_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram404_run box36653_13_gram404_left_eq box36653_13_gram404_right_eq box36653_13_gram405_checked box36653_13_gram408_checked

private def box36653_13_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram403_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_13_gram413_run0 : Option (Grid 11) := box36653_13_gram413_run0Rows.map Grid.ofRows
private theorem box36653_13_gram413_run0_eq : (box36653_13_gram403_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_13_gram413_run0 := by decide +kernel

private theorem box36653_13_gram413_run : box36653_13_gram403_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_13_gram413_run0 :=
  box36653_13_gram413_run0_eq

private def box36653_13_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram413_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram413_left : Option (Grid 11) := box36653_13_gram413_leftRows.map Grid.ofRows
private theorem box36653_13_gram413_left_eq : splitChild? row36653Orientation.signs box36653_13_gram413_run0 0 0 0 5 (187858038704699) false = box36653_13_gram413_left := by decide +kernel

private def box36653_13_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram413_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram413_right : Option (Grid 11) := box36653_13_gram413_rightRows.map Grid.ofRows
private theorem box36653_13_gram413_right_eq : splitChild? row36653Orientation.signs box36653_13_gram413_run0 0 0 0 5 (187858038704699) true = box36653_13_gram413_right := by decide +kernel

private def box36653_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram413_left.bind (run row36653Orientation.signs 8 0x438053103210a0524081318081502150))).map Grid.toRows)
private def box36653_13_gram414_run0 : Option (Grid 11) := box36653_13_gram414_run0Rows.map Grid.ofRows
private theorem box36653_13_gram414_run0_eq : (box36653_13_gram413_left.bind (run row36653Orientation.signs 8 0x438053103210a0524081318081502150)) = box36653_13_gram414_run0 := by decide +kernel

private theorem box36653_13_gram414_run : box36653_13_gram413_left.bind (run row36653Orientation.signs 8 0x438053103210a0524081318081502150) = box36653_13_gram414_run0 :=
  box36653_13_gram414_run0_eq

private def box36653_13_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram414_run0 0 0 5 8 (-64079977208828) false).map Grid.toRows)
private def box36653_13_gram414_left : Option (Grid 11) := box36653_13_gram414_leftRows.map Grid.ofRows
private theorem box36653_13_gram414_left_eq : splitChild? row36653Orientation.signs box36653_13_gram414_run0 0 0 5 8 (-64079977208828) false = box36653_13_gram414_left := by decide +kernel

private def box36653_13_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram414_run0 0 0 5 8 (-64079977208828) true).map Grid.toRows)
private def box36653_13_gram414_right : Option (Grid 11) := box36653_13_gram414_rightRows.map Grid.ofRows
private theorem box36653_13_gram414_right_eq : splitChild? row36653Orientation.signs box36653_13_gram414_run0 0 0 5 8 (-64079977208828) true = box36653_13_gram414_right := by decide +kernel

private def box36653_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram414_left.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a08561846453658240815380318082508150))).map Grid.toRows)
private def box36653_13_gram415_run0 : Option (Grid 11) := box36653_13_gram415_run0Rows.map Grid.ofRows
private theorem box36653_13_gram415_run0_eq : (box36653_13_gram414_left.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a08561846453658240815380318082508150)) = box36653_13_gram415_run0 := by decide +kernel

private def box36653_13_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram415_run0.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a085))).map Grid.toRows)
private def box36653_13_gram415_run8 : Option (Grid 11) := box36653_13_gram415_run8Rows.map Grid.ofRows
private theorem box36653_13_gram415_run8_eq : (box36653_13_gram415_run0.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a085)) = box36653_13_gram415_run8 := by decide +kernel

private def box36653_13_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram415_run8.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184))).map Grid.toRows)
private def box36653_13_gram415_run16 : Option (Grid 11) := box36653_13_gram415_run16Rows.map Grid.ofRows
private theorem box36653_13_gram415_run16_eq : (box36653_13_gram415_run8.bind (run row36653Orientation.signs 8 0x603232616051632165206120321060a46184)) = box36653_13_gram415_run16 := by decide +kernel

private def box36653_13_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram415_run16.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_13_gram415_run24 : Option (Grid 11) := box36653_13_gram415_run24Rows.map Grid.ofRows
private theorem box36653_13_gram415_run24_eq : (box36653_13_gram415_run16.bind (run row36653Orientation.signs 1 0x6032)) = box36653_13_gram415_run24 := by decide +kernel

private theorem box36653_13_gram415_run : box36653_13_gram414_left.bind (run row36653Orientation.signs 25 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a08561846453658240815380318082508150) = box36653_13_gram415_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a08561846453658240815380318082508150 box36653_13_gram415_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a085 box36653_13_gram415_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x603232616051632165206120321060a46184 box36653_13_gram415_run16_eq (box36653_13_gram415_run24_eq)))

def box36653_13_gram415 : Tree 11 := .close 25 0x603232616051632165206120321060a46184a0833162605264a0a3406120a685a08561846453658240815380318082508150
private theorem box36653_13_gram415_checked : box36653_13_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram414_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram415_run (by decide +kernel)

private def box36653_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram414_right.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a0856085618464536582405154805380318082508150))).map Grid.toRows)
private def box36653_13_gram416_run0 : Option (Grid 11) := box36653_13_gram416_run0Rows.map Grid.ofRows
private theorem box36653_13_gram416_run0_eq : (box36653_13_gram414_right.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a0856085618464536582405154805380318082508150)) = box36653_13_gram416_run0 := by decide +kernel

private def box36653_13_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram416_run0.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a08560856184))).map Grid.toRows)
private def box36653_13_gram416_run8 : Option (Grid 11) := box36653_13_gram416_run8Rows.map Grid.ofRows
private theorem box36653_13_gram416_run8_eq : (box36653_13_gram416_run0.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a08560856184)) = box36653_13_gram416_run8 := by decide +kernel

private def box36653_13_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram416_run8.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a4805480))).map Grid.toRows)
private def box36653_13_gram416_run16 : Option (Grid 11) := box36653_13_gram416_run16Rows.map Grid.ofRows
private theorem box36653_13_gram416_run16_eq : (box36653_13_gram416_run8.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a4805480)) = box36653_13_gram416_run16 := by decide +kernel

private def box36653_13_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram416_run16.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184))).map Grid.toRows)
private def box36653_13_gram416_run24 : Option (Grid 11) := box36653_13_gram416_run24Rows.map Grid.ofRows
private theorem box36653_13_gram416_run24_eq : (box36653_13_gram416_run16.bind (run row36653Orientation.signs 8 0x64323261425163214321542061203210428660a46184)) = box36653_13_gram416_run24 := by decide +kernel

private def box36653_13_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram416_run24.bind (run row36653Orientation.signs 3 0x643232614251))).map Grid.toRows)
private def box36653_13_gram416_run32 : Option (Grid 11) := box36653_13_gram416_run32Rows.map Grid.ofRows
private theorem box36653_13_gram416_run32_eq : (box36653_13_gram416_run24.bind (run row36653Orientation.signs 3 0x643232614251)) = box36653_13_gram416_run32 := by decide +kernel

private theorem box36653_13_gram416_run : box36653_13_gram414_right.bind (run row36653Orientation.signs 35 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a0856085618464536582405154805380318082508150) = box36653_13_gram416_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a0856085618464536582405154805380318082508150 box36653_13_gram416_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a08560856184 box36653_13_gram416_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a4805480 box36653_13_gram416_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x64323261425163214321542061203210428660a46184 box36653_13_gram416_run24_eq (box36653_13_gram416_run32_eq))))

def box36653_13_gram416 : Tree 11 := .close 35 0x64323261425163214321542061203210428660a46184a083316260526132405164a0a48054804380a34061203210a685a0856085618464536582405154805380318082508150
private theorem box36653_13_gram416_checked : box36653_13_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram414_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram416_run (by decide +kernel)

def box36653_13_gram414 : Tree 11 := .split 8 0x438053103210a0524081318081502150 5 8 (-64079977208828) box36653_13_gram415 box36653_13_gram416
private theorem box36653_13_gram414_checked : box36653_13_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram413_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram414_run box36653_13_gram414_left_eq box36653_13_gram414_right_eq box36653_13_gram415_checked box36653_13_gram416_checked

private def box36653_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram413_right.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150))).map Grid.toRows)
private def box36653_13_gram417_run0 : Option (Grid 11) := box36653_13_gram417_run0Rows.map Grid.ofRows
private theorem box36653_13_gram417_run0_eq : (box36653_13_gram413_right.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150)) = box36653_13_gram417_run0 := by decide +kernel

private theorem box36653_13_gram417_run : box36653_13_gram413_right.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150) = box36653_13_gram417_run0 :=
  box36653_13_gram417_run0_eq

private def box36653_13_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram417_run0 0 0 5 8 (-64079977208828) false).map Grid.toRows)
private def box36653_13_gram417_left : Option (Grid 11) := box36653_13_gram417_leftRows.map Grid.ofRows
private theorem box36653_13_gram417_left_eq : splitChild? row36653Orientation.signs box36653_13_gram417_run0 0 0 5 8 (-64079977208828) false = box36653_13_gram417_left := by decide +kernel

private def box36653_13_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram417_run0 0 0 5 8 (-64079977208828) true).map Grid.toRows)
private def box36653_13_gram417_right : Option (Grid 11) := box36653_13_gram417_rightRows.map Grid.ofRows
private theorem box36653_13_gram417_right_eq : splitChild? row36653Orientation.signs box36653_13_gram417_run0 0 0 5 8 (-64079977208828) true = box36653_13_gram417_right := by decide +kernel

private def box36653_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram417_left.bind (run row36653Orientation.signs 8 0x6120618464a0a685a0856582408182508150))).map Grid.toRows)
private def box36653_13_gram418_run0 : Option (Grid 11) := box36653_13_gram418_run0Rows.map Grid.ofRows
private theorem box36653_13_gram418_run0_eq : (box36653_13_gram417_left.bind (run row36653Orientation.signs 8 0x6120618464a0a685a0856582408182508150)) = box36653_13_gram418_run0 := by decide +kernel

private def box36653_13_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram418_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_13_gram418_run8 : Option (Grid 11) := box36653_13_gram418_run8Rows.map Grid.ofRows
private theorem box36653_13_gram418_run8_eq : (box36653_13_gram418_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_13_gram418_run8 := by decide +kernel

private theorem box36653_13_gram418_run : box36653_13_gram417_left.bind (run row36653Orientation.signs 9 0x6120618464a0a685a0856582408182508150) = box36653_13_gram418_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x6120618464a0a685a0856582408182508150 box36653_13_gram418_run0_eq (box36653_13_gram418_run8_eq)

private def box36653_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram418_run8 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram418_left : Option (Grid 11) := box36653_13_gram418_leftRows.map Grid.ofRows
private theorem box36653_13_gram418_left_eq : splitChild? row36653Orientation.signs box36653_13_gram418_run8 0 0 0 8 (64079977208826) false = box36653_13_gram418_left := by decide +kernel

private def box36653_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram418_run8 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram418_right : Option (Grid 11) := box36653_13_gram418_rightRows.map Grid.ofRows
private theorem box36653_13_gram418_right_eq : splitChild? row36653Orientation.signs box36653_13_gram418_run8 0 0 0 8 (64079977208826) true = box36653_13_gram418_right := by decide +kernel

private def box36653_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram418_left.bind (run row36653Orientation.signs 8 0x43214380316061504210321043a64286a68561846084645382536582603240813261538043803280318082508150))).map Grid.toRows)
private def box36653_13_gram419_run0 : Option (Grid 11) := box36653_13_gram419_run0Rows.map Grid.ofRows
private theorem box36653_13_gram419_run0_eq : (box36653_13_gram418_left.bind (run row36653Orientation.signs 8 0x43214380316061504210321043a64286a68561846084645382536582603240813261538043803280318082508150)) = box36653_13_gram419_run0 := by decide +kernel

private def box36653_13_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram419_run0.bind (run row36653Orientation.signs 8 0x43214380316061504210321043a64286a685618460846453825365826032))).map Grid.toRows)
private def box36653_13_gram419_run8 : Option (Grid 11) := box36653_13_gram419_run8Rows.map Grid.ofRows
private theorem box36653_13_gram419_run8_eq : (box36653_13_gram419_run0.bind (run row36653Orientation.signs 8 0x43214380316061504210321043a64286a685618460846453825365826032)) = box36653_13_gram419_run8 := by decide +kernel

private def box36653_13_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram419_run8.bind (run row36653Orientation.signs 7 0x43214380316061504210321043a6))).map Grid.toRows)
private def box36653_13_gram419_run16 : Option (Grid 11) := box36653_13_gram419_run16Rows.map Grid.ofRows
private theorem box36653_13_gram419_run16_eq : (box36653_13_gram419_run8.bind (run row36653Orientation.signs 7 0x43214380316061504210321043a6)) = box36653_13_gram419_run16 := by decide +kernel

private theorem box36653_13_gram419_run : box36653_13_gram418_left.bind (run row36653Orientation.signs 23 0x43214380316061504210321043a64286a68561846084645382536582603240813261538043803280318082508150) = box36653_13_gram419_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x43214380316061504210321043a64286a68561846084645382536582603240813261538043803280318082508150 box36653_13_gram419_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x43214380316061504210321043a64286a685618460846453825365826032 box36653_13_gram419_run8_eq (box36653_13_gram419_run16_eq))

def box36653_13_gram419 : Tree 11 := .close 23 0x43214380316061504210321043a64286a68561846084645382536582603240813261538043803280318082508150
private theorem box36653_13_gram419_checked : box36653_13_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram418_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram419_run (by decide +kernel)

private def box36653_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram418_right.bind (run row36653Orientation.signs 8 0x4321438032404210321043a64286a6856453825365824081326153804380318082508150))).map Grid.toRows)
private def box36653_13_gram420_run0 : Option (Grid 11) := box36653_13_gram420_run0Rows.map Grid.ofRows
private theorem box36653_13_gram420_run0_eq : (box36653_13_gram418_right.bind (run row36653Orientation.signs 8 0x4321438032404210321043a64286a6856453825365824081326153804380318082508150)) = box36653_13_gram420_run0 := by decide +kernel

private def box36653_13_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram420_run0.bind (run row36653Orientation.signs 8 0x4321438032404210321043a64286a68564538253))).map Grid.toRows)
private def box36653_13_gram420_run8 : Option (Grid 11) := box36653_13_gram420_run8Rows.map Grid.ofRows
private theorem box36653_13_gram420_run8_eq : (box36653_13_gram420_run0.bind (run row36653Orientation.signs 8 0x4321438032404210321043a64286a68564538253)) = box36653_13_gram420_run8 := by decide +kernel

private def box36653_13_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram420_run8.bind (run row36653Orientation.signs 2 0x43214380))).map Grid.toRows)
private def box36653_13_gram420_run16 : Option (Grid 11) := box36653_13_gram420_run16Rows.map Grid.ofRows
private theorem box36653_13_gram420_run16_eq : (box36653_13_gram420_run8.bind (run row36653Orientation.signs 2 0x43214380)) = box36653_13_gram420_run16 := by decide +kernel

private theorem box36653_13_gram420_run : box36653_13_gram418_right.bind (run row36653Orientation.signs 18 0x4321438032404210321043a64286a6856453825365824081326153804380318082508150) = box36653_13_gram420_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x4321438032404210321043a64286a6856453825365824081326153804380318082508150 box36653_13_gram420_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4321438032404210321043a64286a68564538253 box36653_13_gram420_run8_eq (box36653_13_gram420_run16_eq))

def box36653_13_gram420 : Tree 11 := .close 18 0x4321438032404210321043a64286a6856453825365824081326153804380318082508150
private theorem box36653_13_gram420_checked : box36653_13_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram418_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram420_run (by decide +kernel)

def box36653_13_gram418 : Tree 11 := .split 9 0x6120618464a0a685a0856582408182508150 0 8 (64079977208826) box36653_13_gram419 box36653_13_gram420
private theorem box36653_13_gram418_checked : box36653_13_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram417_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram418_run box36653_13_gram418_left_eq box36653_13_gram418_right_eq box36653_13_gram419_checked box36653_13_gram420_checked

private def box36653_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram417_right.bind (run row36653Orientation.signs 8 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210a685a085658240815380318082508150))).map Grid.toRows)
private def box36653_13_gram421_run0 : Option (Grid 11) := box36653_13_gram421_run0Rows.map Grid.ofRows
private theorem box36653_13_gram421_run0_eq : (box36653_13_gram417_right.bind (run row36653Orientation.signs 8 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210a685a085658240815380318082508150)) = box36653_13_gram421_run0 := by decide +kernel

private def box36653_13_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram421_run0.bind (run row36653Orientation.signs 8 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210))).map Grid.toRows)
private def box36653_13_gram421_run8 : Option (Grid 11) := box36653_13_gram421_run8Rows.map Grid.ofRows
private theorem box36653_13_gram421_run8_eq : (box36653_13_gram421_run0.bind (run row36653Orientation.signs 8 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210)) = box36653_13_gram421_run8 := by decide +kernel

private def box36653_13_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram421_run8.bind (run row36653Orientation.signs 8 0x5032326132106184645331626532613243805310321031624051))).map Grid.toRows)
private def box36653_13_gram421_run16 : Option (Grid 11) := box36653_13_gram421_run16Rows.map Grid.ofRows
private theorem box36653_13_gram421_run16_eq : (box36653_13_gram421_run8.bind (run row36653Orientation.signs 8 0x5032326132106184645331626532613243805310321031624051)) = box36653_13_gram421_run16 := by decide +kernel

private def box36653_13_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram421_run16.bind (run row36653Orientation.signs 5 0x50323261321061846453))).map Grid.toRows)
private def box36653_13_gram421_run24 : Option (Grid 11) := box36653_13_gram421_run24Rows.map Grid.ofRows
private theorem box36653_13_gram421_run24_eq : (box36653_13_gram421_run16.bind (run row36653Orientation.signs 5 0x50323261321061846453)) = box36653_13_gram421_run24 := by decide +kernel

private theorem box36653_13_gram421_run : box36653_13_gram417_right.bind (run row36653Orientation.signs 29 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210a685a085658240815380318082508150) = box36653_13_gram421_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210a685a085658240815380318082508150 box36653_13_gram421_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210 box36653_13_gram421_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5032326132106184645331626532613243805310321031624051 box36653_13_gram421_run16_eq (box36653_13_gram421_run24_eq)))

def box36653_13_gram421 : Tree 11 := .close 29 0x50323261321061846453316265326132438053103210316240515480612060a46184405164a054803210a685a085658240815380318082508150
private theorem box36653_13_gram421_checked : box36653_13_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram417_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram421_run (by decide +kernel)

def box36653_13_gram417 : Tree 11 := .split 7 0xa0525310a2853180825081502150 5 8 (-64079977208828) box36653_13_gram418 box36653_13_gram421
private theorem box36653_13_gram417_checked : box36653_13_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram413_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram417_run box36653_13_gram417_left_eq box36653_13_gram417_right_eq box36653_13_gram418_checked box36653_13_gram421_checked

def box36653_13_gram413 : Tree 11 := .split 2 0xa2858250 0 5 (187858038704699) box36653_13_gram414 box36653_13_gram417
private theorem box36653_13_gram413_checked : box36653_13_gram413.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram403_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram413_run box36653_13_gram413_left_eq box36653_13_gram413_right_eq box36653_13_gram414_checked box36653_13_gram417_checked

def box36653_13_gram403 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram404 box36653_13_gram413
private theorem box36653_13_gram403_checked : box36653_13_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram402_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram403_run box36653_13_gram403_left_eq box36653_13_gram403_right_eq box36653_13_gram404_checked box36653_13_gram413_checked

private theorem box36653_13_gram422_run : box36653_13_gram402_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram402_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram402_right

private def box36653_13_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram402_right 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram422_left : Option (Grid 11) := box36653_13_gram422_leftRows.map Grid.ofRows
private theorem box36653_13_gram422_left_eq : splitChild? row36653Orientation.signs box36653_13_gram402_right 0 0 5 8 (-76457783358415) false = box36653_13_gram422_left := by decide +kernel

private def box36653_13_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram402_right 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram422_right : Option (Grid 11) := box36653_13_gram422_rightRows.map Grid.ofRows
private theorem box36653_13_gram422_right_eq : splitChild? row36653Orientation.signs box36653_13_gram402_right 0 0 5 8 (-76457783358415) true = box36653_13_gram422_right := by decide +kernel

private theorem box36653_13_gram423_run : box36653_13_gram422_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram422_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram422_left

private def box36653_13_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram422_left 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram423_left : Option (Grid 11) := box36653_13_gram423_leftRows.map Grid.ofRows
private theorem box36653_13_gram423_left_eq : splitChild? row36653Orientation.signs box36653_13_gram422_left 0 0 0 5 (187858038704699) false = box36653_13_gram423_left := by decide +kernel

private def box36653_13_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram422_left 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram423_right : Option (Grid 11) := box36653_13_gram423_rightRows.map Grid.ofRows
private theorem box36653_13_gram423_right_eq : splitChild? row36653Orientation.signs box36653_13_gram422_left 0 0 0 5 (187858038704699) true = box36653_13_gram423_right := by decide +kernel

private def box36653_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram423_left.bind (run row36653Orientation.signs 8 0x61206032425153103210318081502150))).map Grid.toRows)
private def box36653_13_gram424_run0 : Option (Grid 11) := box36653_13_gram424_run0Rows.map Grid.ofRows
private theorem box36653_13_gram424_run0_eq : (box36653_13_gram423_left.bind (run row36653Orientation.signs 8 0x61206032425153103210318081502150)) = box36653_13_gram424_run0 := by decide +kernel

private theorem box36653_13_gram424_run : box36653_13_gram423_left.bind (run row36653Orientation.signs 8 0x61206032425153103210318081502150) = box36653_13_gram424_run0 :=
  box36653_13_gram424_run0_eq

private def box36653_13_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram424_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram424_left : Option (Grid 11) := box36653_13_gram424_leftRows.map Grid.ofRows
private theorem box36653_13_gram424_left_eq : splitChild? row36653Orientation.signs box36653_13_gram424_run0 0 0 0 8 (88835589508000) false = box36653_13_gram424_left := by decide +kernel

private def box36653_13_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram424_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram424_right : Option (Grid 11) := box36653_13_gram424_rightRows.map Grid.ofRows
private theorem box36653_13_gram424_right_eq : splitChild? row36653Orientation.signs box36653_13_gram424_run0 0 0 0 8 (88835589508000) true = box36653_13_gram424_right := by decide +kernel

private def box36653_13_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram424_left.bind (run row36653Orientation.signs 8 0x1084408381626132326182414231432161203120428661846032326164313260823061206184603232616431612061846032326164314380618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram425_run0 : Option (Grid 11) := box36653_13_gram425_run0Rows.map Grid.ofRows
private theorem box36653_13_gram425_run0_eq : (box36653_13_gram424_left.bind (run row36653Orientation.signs 8 0x1084408381626132326182414231432161203120428661846032326164313260823061206184603232616431612061846032326164314380618464536582408153804380318082508150)) = box36653_13_gram425_run0 := by decide +kernel

private def box36653_13_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram425_run0.bind (run row36653Orientation.signs 8 0x10844083816261323261824142314321612031204286618460323261643132608230612061846032326164316120618460323261643143806184))).map Grid.toRows)
private def box36653_13_gram425_run8 : Option (Grid 11) := box36653_13_gram425_run8Rows.map Grid.ofRows
private theorem box36653_13_gram425_run8_eq : (box36653_13_gram425_run0.bind (run row36653Orientation.signs 8 0x10844083816261323261824142314321612031204286618460323261643132608230612061846032326164316120618460323261643143806184)) = box36653_13_gram425_run8 := by decide +kernel

private def box36653_13_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram425_run8.bind (run row36653Orientation.signs 8 0x108440838162613232618241423143216120312042866184603232616431326082306120618460323261))).map Grid.toRows)
private def box36653_13_gram425_run16 : Option (Grid 11) := box36653_13_gram425_run16Rows.map Grid.ofRows
private theorem box36653_13_gram425_run16_eq : (box36653_13_gram425_run8.bind (run row36653Orientation.signs 8 0x108440838162613232618241423143216120312042866184603232616431326082306120618460323261)) = box36653_13_gram425_run16 := by decide +kernel

private def box36653_13_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram425_run16.bind (run row36653Orientation.signs 8 0x1084408381626132326182414231432161203120428661846032))).map Grid.toRows)
private def box36653_13_gram425_run24 : Option (Grid 11) := box36653_13_gram425_run24Rows.map Grid.ofRows
private theorem box36653_13_gram425_run24_eq : (box36653_13_gram425_run16.bind (run row36653Orientation.signs 8 0x1084408381626132326182414231432161203120428661846032)) = box36653_13_gram425_run24 := by decide +kernel

private def box36653_13_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram425_run24.bind (run row36653Orientation.signs 5 0x10844083816261323261))).map Grid.toRows)
private def box36653_13_gram425_run32 : Option (Grid 11) := box36653_13_gram425_run32Rows.map Grid.ofRows
private theorem box36653_13_gram425_run32_eq : (box36653_13_gram425_run24.bind (run row36653Orientation.signs 5 0x10844083816261323261)) = box36653_13_gram425_run32 := by decide +kernel

private theorem box36653_13_gram425_run : box36653_13_gram424_left.bind (run row36653Orientation.signs 37 0x1084408381626132326182414231432161203120428661846032326164313260823061206184603232616431612061846032326164314380618464536582408153804380318082508150) = box36653_13_gram425_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x1084408381626132326182414231432161203120428661846032326164313260823061206184603232616431612061846032326164314380618464536582408153804380318082508150 box36653_13_gram425_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x10844083816261323261824142314321612031204286618460323261643132608230612061846032326164316120618460323261643143806184 box36653_13_gram425_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x108440838162613232618241423143216120312042866184603232616431326082306120618460323261 box36653_13_gram425_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x1084408381626132326182414231432161203120428661846032 box36653_13_gram425_run24_eq (box36653_13_gram425_run32_eq))))

def box36653_13_gram425 : Tree 11 := .close 37 0x1084408381626132326182414231432161203120428661846032326164313260823061206184603232616431612061846032326164314380618464536582408153804380318082508150
private theorem box36653_13_gram425_checked : box36653_13_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram424_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram425_run (by decide +kernel)

private def box36653_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram424_right.bind (run row36653Orientation.signs 8 0x218661846453615381436582816231426132326182414321438032606120541042104286618440836052653164314321438032606120428661846032405164314231548032106184648353804380318082508150))).map Grid.toRows)
private def box36653_13_gram426_run0 : Option (Grid 11) := box36653_13_gram426_run0Rows.map Grid.ofRows
private theorem box36653_13_gram426_run0_eq : (box36653_13_gram424_right.bind (run row36653Orientation.signs 8 0x218661846453615381436582816231426132326182414321438032606120541042104286618440836052653164314321438032606120428661846032405164314231548032106184648353804380318082508150)) = box36653_13_gram426_run0 := by decide +kernel

private def box36653_13_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram426_run0.bind (run row36653Orientation.signs 8 0x2186618464536153814365828162314261323261824143214380326061205410421042866184408360526531643143214380326061204286618460324051643142315480))).map Grid.toRows)
private def box36653_13_gram426_run8 : Option (Grid 11) := box36653_13_gram426_run8Rows.map Grid.ofRows
private theorem box36653_13_gram426_run8_eq : (box36653_13_gram426_run0.bind (run row36653Orientation.signs 8 0x2186618464536153814365828162314261323261824143214380326061205410421042866184408360526531643143214380326061204286618460324051643142315480)) = box36653_13_gram426_run8 := by decide +kernel

private def box36653_13_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram426_run8.bind (run row36653Orientation.signs 8 0x21866184645361538143658281623142613232618241432143803260612054104210428661844083605265316431432143803260))).map Grid.toRows)
private def box36653_13_gram426_run16 : Option (Grid 11) := box36653_13_gram426_run16Rows.map Grid.ofRows
private theorem box36653_13_gram426_run16_eq : (box36653_13_gram426_run8.bind (run row36653Orientation.signs 8 0x21866184645361538143658281623142613232618241432143803260612054104210428661844083605265316431432143803260)) = box36653_13_gram426_run16 := by decide +kernel

private def box36653_13_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram426_run16.bind (run row36653Orientation.signs 8 0x218661846453615381436582816231426132326182414321438032606120541042104286))).map Grid.toRows)
private def box36653_13_gram426_run24 : Option (Grid 11) := box36653_13_gram426_run24Rows.map Grid.ofRows
private theorem box36653_13_gram426_run24_eq : (box36653_13_gram426_run16.bind (run row36653Orientation.signs 8 0x218661846453615381436582816231426132326182414321438032606120541042104286)) = box36653_13_gram426_run24 := by decide +kernel

private def box36653_13_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram426_run24.bind (run row36653Orientation.signs 8 0x2186618464536153814365828162314261323261))).map Grid.toRows)
private def box36653_13_gram426_run32 : Option (Grid 11) := box36653_13_gram426_run32Rows.map Grid.ofRows
private theorem box36653_13_gram426_run32_eq : (box36653_13_gram426_run24.bind (run row36653Orientation.signs 8 0x2186618464536153814365828162314261323261)) = box36653_13_gram426_run32 := by decide +kernel

private def box36653_13_gram426_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram426_run32.bind (run row36653Orientation.signs 2 0x21866184))).map Grid.toRows)
private def box36653_13_gram426_run40 : Option (Grid 11) := box36653_13_gram426_run40Rows.map Grid.ofRows
private theorem box36653_13_gram426_run40_eq : (box36653_13_gram426_run32.bind (run row36653Orientation.signs 2 0x21866184)) = box36653_13_gram426_run40 := by decide +kernel

private theorem box36653_13_gram426_run : box36653_13_gram424_right.bind (run row36653Orientation.signs 42 0x218661846453615381436582816231426132326182414321438032606120541042104286618440836052653164314321438032606120428661846032405164314231548032106184648353804380318082508150) = box36653_13_gram426_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x218661846453615381436582816231426132326182414321438032606120541042104286618440836052653164314321438032606120428661846032405164314231548032106184648353804380318082508150 box36653_13_gram426_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x2186618464536153814365828162314261323261824143214380326061205410421042866184408360526531643143214380326061204286618460324051643142315480 box36653_13_gram426_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x21866184645361538143658281623142613232618241432143803260612054104210428661844083605265316431432143803260 box36653_13_gram426_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x218661846453615381436582816231426132326182414321438032606120541042104286 box36653_13_gram426_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x2186618464536153814365828162314261323261 box36653_13_gram426_run32_eq (box36653_13_gram426_run40_eq)))))

def box36653_13_gram426 : Tree 11 := .close 42 0x218661846453615381436582816231426132326182414321438032606120541042104286618440836052653164314321438032606120428661846032405164314231548032106184648353804380318082508150
private theorem box36653_13_gram426_checked : box36653_13_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram424_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram426_run (by decide +kernel)

def box36653_13_gram424 : Tree 11 := .split 8 0x61206032425153103210318081502150 0 8 (88835589508000) box36653_13_gram425 box36653_13_gram426
private theorem box36653_13_gram424_checked : box36653_13_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram423_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram424_run box36653_13_gram424_left_eq box36653_13_gram424_right_eq box36653_13_gram425_checked box36653_13_gram426_checked

private def box36653_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram423_right.bind (run row36653Orientation.signs 5 0x53103120425121506520))).map Grid.toRows)
private def box36653_13_gram427_run0 : Option (Grid 11) := box36653_13_gram427_run0Rows.map Grid.ofRows
private theorem box36653_13_gram427_run0_eq : (box36653_13_gram423_right.bind (run row36653Orientation.signs 5 0x53103120425121506520)) = box36653_13_gram427_run0 := by decide +kernel

private theorem box36653_13_gram427_run : box36653_13_gram423_right.bind (run row36653Orientation.signs 5 0x53103120425121506520) = box36653_13_gram427_run0 :=
  box36653_13_gram427_run0_eq

private def box36653_13_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram427_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram427_left : Option (Grid 11) := box36653_13_gram427_leftRows.map Grid.ofRows
private theorem box36653_13_gram427_left_eq : splitChild? row36653Orientation.signs box36653_13_gram427_run0 0 0 0 8 (88835589508000) false = box36653_13_gram427_left := by decide +kernel

private def box36653_13_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram427_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram427_right : Option (Grid 11) := box36653_13_gram427_rightRows.map Grid.ofRows
private theorem box36653_13_gram427_right_eq : splitChild? row36653Orientation.signs box36653_13_gram427_run0 0 0 0 8 (88835589508000) true = box36653_13_gram427_right := by decide +kernel

private def box36653_13_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram427_left.bind (run row36653Orientation.signs 8 0x438053103210a38440515480438031808150))).map Grid.toRows)
private def box36653_13_gram428_run0 : Option (Grid 11) := box36653_13_gram428_run0Rows.map Grid.ofRows
private theorem box36653_13_gram428_run0_eq : (box36653_13_gram427_left.bind (run row36653Orientation.signs 8 0x438053103210a38440515480438031808150)) = box36653_13_gram428_run0 := by decide +kernel

private def box36653_13_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram428_run0.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_13_gram428_run8 : Option (Grid 11) := box36653_13_gram428_run8Rows.map Grid.ofRows
private theorem box36653_13_gram428_run8_eq : (box36653_13_gram428_run0.bind (run row36653Orientation.signs 1 0x4380)) = box36653_13_gram428_run8 := by decide +kernel

private theorem box36653_13_gram428_run : box36653_13_gram427_left.bind (run row36653Orientation.signs 9 0x438053103210a38440515480438031808150) = box36653_13_gram428_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x438053103210a38440515480438031808150 box36653_13_gram428_run0_eq (box36653_13_gram428_run8_eq)

private def box36653_13_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram428_run8 0 0 5 8 (-88835589508002) false).map Grid.toRows)
private def box36653_13_gram428_left : Option (Grid 11) := box36653_13_gram428_leftRows.map Grid.ofRows
private theorem box36653_13_gram428_left_eq : splitChild? row36653Orientation.signs box36653_13_gram428_run8 0 0 5 8 (-88835589508002) false = box36653_13_gram428_left := by decide +kernel

private def box36653_13_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram428_run8 0 0 5 8 (-88835589508002) true).map Grid.toRows)
private def box36653_13_gram428_right : Option (Grid 11) := box36653_13_gram428_rightRows.map Grid.ofRows
private theorem box36653_13_gram428_right_eq : splitChild? row36653Orientation.signs box36653_13_gram428_run8 0 0 5 8 (-88835589508002) true = box36653_13_gram428_right := by decide +kernel

private def box36653_13_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram428_left.bind (run row36653Orientation.signs 8 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a35464536582405154315380318082508150))).map Grid.toRows)
private def box36653_13_gram429_run0 : Option (Grid 11) := box36653_13_gram429_run0Rows.map Grid.ofRows
private theorem box36653_13_gram429_run0_eq : (box36653_13_gram428_left.bind (run row36653Orientation.signs 8 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a35464536582405154315380318082508150)) = box36653_13_gram429_run0 := by decide +kernel

private def box36653_13_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram429_run0.bind (run row36653Orientation.signs 8 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a354))).map Grid.toRows)
private def box36653_13_gram429_run8 : Option (Grid 11) := box36653_13_gram429_run8Rows.map Grid.ofRows
private theorem box36653_13_gram429_run8_eq : (box36653_13_gram429_run0.bind (run row36653Orientation.signs 8 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a354)) = box36653_13_gram429_run8 := by decide +kernel

private def box36653_13_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram429_run8.bind (run row36653Orientation.signs 8 0x8164645361536582816261523142425182413241653154314231))).map Grid.toRows)
private def box36653_13_gram429_run16 : Option (Grid 11) := box36653_13_gram429_run16Rows.map Grid.ofRows
private theorem box36653_13_gram429_run16_eq : (box36653_13_gram429_run8.bind (run row36653Orientation.signs 8 0x8164645361536582816261523142425182413241653154314231)) = box36653_13_gram429_run16 := by decide +kernel

private def box36653_13_gram429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram429_run16.bind (run row36653Orientation.signs 5 0x81646453615365828162))).map Grid.toRows)
private def box36653_13_gram429_run24 : Option (Grid 11) := box36653_13_gram429_run24Rows.map Grid.ofRows
private theorem box36653_13_gram429_run24_eq : (box36653_13_gram429_run16.bind (run row36653Orientation.signs 5 0x81646453615365828162)) = box36653_13_gram429_run24 := by decide +kernel

private theorem box36653_13_gram429_run : box36653_13_gram428_left.bind (run row36653Orientation.signs 29 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a35464536582405154315380318082508150) = box36653_13_gram429_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a35464536582405154315380318082508150 box36653_13_gram429_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a354 box36653_13_gram429_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8164645361536582816261523142425182413241653154314231 box36653_13_gram429_run16_eq (box36653_13_gram429_run24_eq)))

def box36653_13_gram429 : Tree 11 := .close 29 0x816464536153658281626152314242518241324165315431423143214380612053a84286a3856184a35464536582405154315380318082508150
private theorem box36653_13_gram429_checked : box36653_13_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram428_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram429_run (by decide +kernel)

private def box36653_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram428_right.bind (run row36653Orientation.signs 8 0x8532824132414231432143803260428664536582408154315380318082508150))).map Grid.toRows)
private def box36653_13_gram430_run0 : Option (Grid 11) := box36653_13_gram430_run0Rows.map Grid.ofRows
private theorem box36653_13_gram430_run0_eq : (box36653_13_gram428_right.bind (run row36653Orientation.signs 8 0x8532824132414231432143803260428664536582408154315380318082508150)) = box36653_13_gram430_run0 := by decide +kernel

private def box36653_13_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram430_run0.bind (run row36653Orientation.signs 8 0x85328241324142314321438032604286))).map Grid.toRows)
private def box36653_13_gram430_run8 : Option (Grid 11) := box36653_13_gram430_run8Rows.map Grid.ofRows
private theorem box36653_13_gram430_run8_eq : (box36653_13_gram430_run0.bind (run row36653Orientation.signs 8 0x85328241324142314321438032604286)) = box36653_13_gram430_run8 := by decide +kernel

private theorem box36653_13_gram430_run : box36653_13_gram428_right.bind (run row36653Orientation.signs 16 0x8532824132414231432143803260428664536582408154315380318082508150) = box36653_13_gram430_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8532824132414231432143803260428664536582408154315380318082508150 box36653_13_gram430_run0_eq (box36653_13_gram430_run8_eq)

def box36653_13_gram430 : Tree 11 := .close 16 0x8532824132414231432143803260428664536582408154315380318082508150
private theorem box36653_13_gram430_checked : box36653_13_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram428_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram430_run (by decide +kernel)

def box36653_13_gram428 : Tree 11 := .split 9 0x438053103210a38440515480438031808150 5 8 (-88835589508002) box36653_13_gram429 box36653_13_gram430
private theorem box36653_13_gram428_checked : box36653_13_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram427_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram428_run box36653_13_gram428_left_eq box36653_13_gram428_right_eq box36653_13_gram429_checked box36653_13_gram430_checked

private def box36653_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram427_right.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354605240516431543142315380438032606520532061203210408561846483605240515431658053804380318082508150))).map Grid.toRows)
private def box36653_13_gram431_run0 : Option (Grid 11) := box36653_13_gram431_run0Rows.map Grid.ofRows
private theorem box36653_13_gram431_run0_eq : (box36653_13_gram427_right.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354605240516431543142315380438032606520532061203210408561846483605240515431658053804380318082508150)) = box36653_13_gram431_run0 := by decide +kernel

private def box36653_13_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram431_run0.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a3546052405164315431423153804380326065205320612032104085618464836052))).map Grid.toRows)
private def box36653_13_gram431_run8 : Option (Grid 11) := box36653_13_gram431_run8Rows.map Grid.ofRows
private theorem box36653_13_gram431_run8_eq : (box36653_13_gram431_run0.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a3546052405164315431423153804380326065205320612032104085618464836052)) = box36653_13_gram431_run8 := by decide +kernel

private def box36653_13_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram431_run8.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a35460524051643154314231538043803260))).map Grid.toRows)
private def box36653_13_gram431_run16 : Option (Grid 11) := box36653_13_gram431_run16Rows.map Grid.ofRows
private theorem box36653_13_gram431_run16_eq : (box36653_13_gram431_run8.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a35460524051643154314231538043803260)) = box36653_13_gram431_run16 := by decide +kernel

private def box36653_13_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram431_run16.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354))).map Grid.toRows)
private def box36653_13_gram431_run24 : Option (Grid 11) := box36653_13_gram431_run24Rows.map Grid.ofRows
private theorem box36653_13_gram431_run24_eq : (box36653_13_gram431_run16.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354)) = box36653_13_gram431_run24 := by decide +kernel

private def box36653_13_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram431_run24.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431))).map Grid.toRows)
private def box36653_13_gram431_run32 : Option (Grid 11) := box36653_13_gram431_run32Rows.map Grid.ofRows
private theorem box36653_13_gram431_run32_eq : (box36653_13_gram431_run24.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431)) = box36653_13_gram431_run32 := by decide +kernel

private def box36653_13_gram431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram431_run32.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a84286))).map Grid.toRows)
private def box36653_13_gram431_run40 : Option (Grid 11) := box36653_13_gram431_run40Rows.map Grid.ofRows
private theorem box36653_13_gram431_run40_eq : (box36653_13_gram431_run32.bind (run row36653Orientation.signs 8 0x40866084406364536052405165315431432143803260652053a84286)) = box36653_13_gram431_run40 := by decide +kernel

private def box36653_13_gram431_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram431_run40.bind (run row36653Orientation.signs 6 0x408660844063645360524051))).map Grid.toRows)
private def box36653_13_gram431_run48 : Option (Grid 11) := box36653_13_gram431_run48Rows.map Grid.ofRows
private theorem box36653_13_gram431_run48_eq : (box36653_13_gram431_run40.bind (run row36653Orientation.signs 6 0x408660844063645360524051)) = box36653_13_gram431_run48 := by decide +kernel

private theorem box36653_13_gram431_run : box36653_13_gram427_right.bind (run row36653Orientation.signs 54 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354605240516431543142315380438032606520532061203210408561846483605240515431658053804380318082508150) = box36653_13_gram431_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354605240516431543142315380438032606520532061203210408561846483605240515431658053804380318082508150 box36653_13_gram431_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a3546052405164315431423153804380326065205320612032104085618464836052 box36653_13_gram431_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a35460524051643154314231538043803260 box36653_13_gram431_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354 box36653_13_gram431_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431 box36653_13_gram431_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084406364536052405165315431432143803260652053a84286 box36653_13_gram431_run40_eq (box36653_13_gram431_run48_eq))))))

def box36653_13_gram431 : Tree 11 := .close 54 0x40866084406364536052405165315431432143803260652053a842866184a354406360524051653164315431432143806120312053a842866184a354605240516431543142315380438032606520532061203210408561846483605240515431658053804380318082508150
private theorem box36653_13_gram431_checked : box36653_13_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram427_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram431_run (by decide +kernel)

def box36653_13_gram427 : Tree 11 := .split 5 0x53103120425121506520 0 8 (88835589508000) box36653_13_gram428 box36653_13_gram431
private theorem box36653_13_gram427_checked : box36653_13_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram423_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram427_run box36653_13_gram427_left_eq box36653_13_gram427_right_eq box36653_13_gram428_checked box36653_13_gram431_checked

def box36653_13_gram423 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram424 box36653_13_gram427
private theorem box36653_13_gram423_checked : box36653_13_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram422_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram423_run box36653_13_gram423_left_eq box36653_13_gram423_right_eq box36653_13_gram424_checked box36653_13_gram427_checked

private theorem box36653_13_gram432_run : box36653_13_gram422_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram422_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram422_right

private def box36653_13_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram422_right 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram432_left : Option (Grid 11) := box36653_13_gram432_leftRows.map Grid.ofRows
private theorem box36653_13_gram432_left_eq : splitChild? row36653Orientation.signs box36653_13_gram422_right 0 0 0 5 (187858038704699) false = box36653_13_gram432_left := by decide +kernel

private def box36653_13_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram422_right 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram432_right : Option (Grid 11) := box36653_13_gram432_rightRows.map Grid.ofRows
private theorem box36653_13_gram432_right_eq : splitChild? row36653Orientation.signs box36653_13_gram422_right 0 0 0 5 (187858038704699) true = box36653_13_gram432_right := by decide +kernel

private def box36653_13_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram432_left.bind (run row36653Orientation.signs 5 0x42515310318081502150))).map Grid.toRows)
private def box36653_13_gram433_run0 : Option (Grid 11) := box36653_13_gram433_run0Rows.map Grid.ofRows
private theorem box36653_13_gram433_run0_eq : (box36653_13_gram432_left.bind (run row36653Orientation.signs 5 0x42515310318081502150)) = box36653_13_gram433_run0 := by decide +kernel

private theorem box36653_13_gram433_run : box36653_13_gram432_left.bind (run row36653Orientation.signs 5 0x42515310318081502150) = box36653_13_gram433_run0 :=
  box36653_13_gram433_run0_eq

private def box36653_13_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram433_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram433_left : Option (Grid 11) := box36653_13_gram433_leftRows.map Grid.ofRows
private theorem box36653_13_gram433_left_eq : splitChild? row36653Orientation.signs box36653_13_gram433_run0 0 0 0 8 (88835589508000) false = box36653_13_gram433_left := by decide +kernel

private def box36653_13_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram433_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram433_right : Option (Grid 11) := box36653_13_gram433_rightRows.map Grid.ofRows
private theorem box36653_13_gram433_right_eq : splitChild? row36653Orientation.signs box36653_13_gram433_run0 0 0 0 8 (88835589508000) true = box36653_13_gram433_right := by decide +kernel

private def box36653_13_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram433_left.bind (run row36653Orientation.signs 8 0x432131203210428631423261824142314380612032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram434_run0 : Option (Grid 11) := box36653_13_gram434_run0Rows.map Grid.ofRows
private theorem box36653_13_gram434_run0_eq : (box36653_13_gram433_left.bind (run row36653Orientation.signs 8 0x432131203210428631423261824142314380612032104286618464536582408153804380318082508150)) = box36653_13_gram434_run0 := by decide +kernel

private def box36653_13_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram434_run0.bind (run row36653Orientation.signs 8 0x4321312032104286314232618241423143806120321042866184))).map Grid.toRows)
private def box36653_13_gram434_run8 : Option (Grid 11) := box36653_13_gram434_run8Rows.map Grid.ofRows
private theorem box36653_13_gram434_run8_eq : (box36653_13_gram434_run0.bind (run row36653Orientation.signs 8 0x4321312032104286314232618241423143806120321042866184)) = box36653_13_gram434_run8 := by decide +kernel

private def box36653_13_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram434_run8.bind (run row36653Orientation.signs 5 0x43213120321042863142))).map Grid.toRows)
private def box36653_13_gram434_run16 : Option (Grid 11) := box36653_13_gram434_run16Rows.map Grid.ofRows
private theorem box36653_13_gram434_run16_eq : (box36653_13_gram434_run8.bind (run row36653Orientation.signs 5 0x43213120321042863142)) = box36653_13_gram434_run16 := by decide +kernel

private theorem box36653_13_gram434_run : box36653_13_gram433_left.bind (run row36653Orientation.signs 21 0x432131203210428631423261824142314380612032104286618464536582408153804380318082508150) = box36653_13_gram434_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x432131203210428631423261824142314380612032104286618464536582408153804380318082508150 box36653_13_gram434_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4321312032104286314232618241423143806120321042866184 box36653_13_gram434_run8_eq (box36653_13_gram434_run16_eq))

def box36653_13_gram434 : Tree 11 := .close 21 0x432131203210428631423261824142314380612032104286618464536582408153804380318082508150
private theorem box36653_13_gram434_checked : box36653_13_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram433_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram434_run (by decide +kernel)

private def box36653_13_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram433_right.bind (run row36653Orientation.signs 8 0x43213240312042866453825382413241423143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram435_run0 : Option (Grid 11) := box36653_13_gram435_run0Rows.map Grid.ofRows
private theorem box36653_13_gram435_run0_eq : (box36653_13_gram433_right.bind (run row36653Orientation.signs 8 0x43213240312042866453825382413241423143803210428664536582408153804380318082508150)) = box36653_13_gram435_run0 := by decide +kernel

private def box36653_13_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram435_run0.bind (run row36653Orientation.signs 8 0x432132403120428664538253824132414231438032104286))).map Grid.toRows)
private def box36653_13_gram435_run8 : Option (Grid 11) := box36653_13_gram435_run8Rows.map Grid.ofRows
private theorem box36653_13_gram435_run8_eq : (box36653_13_gram435_run0.bind (run row36653Orientation.signs 8 0x432132403120428664538253824132414231438032104286)) = box36653_13_gram435_run8 := by decide +kernel

private def box36653_13_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram435_run8.bind (run row36653Orientation.signs 4 0x4321324031204286))).map Grid.toRows)
private def box36653_13_gram435_run16 : Option (Grid 11) := box36653_13_gram435_run16Rows.map Grid.ofRows
private theorem box36653_13_gram435_run16_eq : (box36653_13_gram435_run8.bind (run row36653Orientation.signs 4 0x4321324031204286)) = box36653_13_gram435_run16 := by decide +kernel

private theorem box36653_13_gram435_run : box36653_13_gram433_right.bind (run row36653Orientation.signs 20 0x43213240312042866453825382413241423143803210428664536582408153804380318082508150) = box36653_13_gram435_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x43213240312042866453825382413241423143803210428664536582408153804380318082508150 box36653_13_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x432132403120428664538253824132414231438032104286 box36653_13_gram435_run8_eq (box36653_13_gram435_run16_eq))

def box36653_13_gram435 : Tree 11 := .close 20 0x43213240312042866453825382413241423143803210428664536582408153804380318082508150
private theorem box36653_13_gram435_checked : box36653_13_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram433_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram435_run (by decide +kernel)

def box36653_13_gram433 : Tree 11 := .split 5 0x42515310318081502150 0 8 (88835589508000) box36653_13_gram434 box36653_13_gram435
private theorem box36653_13_gram433_checked : box36653_13_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram432_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram433_run box36653_13_gram433_left_eq box36653_13_gram433_right_eq box36653_13_gram434_checked box36653_13_gram435_checked

private def box36653_13_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram432_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150))).map Grid.toRows)
private def box36653_13_gram436_run0 : Option (Grid 11) := box36653_13_gram436_run0Rows.map Grid.ofRows
private theorem box36653_13_gram436_run0_eq : (box36653_13_gram432_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150)) = box36653_13_gram436_run0 := by decide +kernel

private theorem box36653_13_gram436_run : box36653_13_gram432_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150) = box36653_13_gram436_run0 :=
  box36653_13_gram436_run0_eq

private def box36653_13_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram436_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram436_left : Option (Grid 11) := box36653_13_gram436_leftRows.map Grid.ofRows
private theorem box36653_13_gram436_left_eq : splitChild? row36653Orientation.signs box36653_13_gram436_run0 0 0 0 8 (88835589508000) false = box36653_13_gram436_left := by decide +kernel

private def box36653_13_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram436_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram436_right : Option (Grid 11) := box36653_13_gram436_rightRows.map Grid.ofRows
private theorem box36653_13_gram436_right_eq : splitChild? row36653Orientation.signs box36653_13_gram436_run0 0 0 0 8 (88835589508000) true = box36653_13_gram436_right := by decide +kernel

private def box36653_13_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram436_left.bind (run row36653Orientation.signs 8 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a185618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram437_run0 : Option (Grid 11) := box36653_13_gram437_run0Rows.map Grid.ofRows
private theorem box36653_13_gram437_run0_eq : (box36653_13_gram436_left.bind (run row36653Orientation.signs 8 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a185618464536582408153804380318082508150)) = box36653_13_gram437_run0 := by decide +kernel

private def box36653_13_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram437_run0.bind (run row36653Orientation.signs 8 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a1856184))).map Grid.toRows)
private def box36653_13_gram437_run8 : Option (Grid 11) := box36653_13_gram437_run8Rows.map Grid.ofRows
private theorem box36653_13_gram437_run8_eq : (box36653_13_gram437_run0.bind (run row36653Orientation.signs 8 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a1856184)) = box36653_13_gram437_run8 := by decide +kernel

private def box36653_13_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram437_run8.bind (run row36653Orientation.signs 8 0x40324051324154314321438054203120428640518241324142865463645365828241))).map Grid.toRows)
private def box36653_13_gram437_run16 : Option (Grid 11) := box36653_13_gram437_run16Rows.map Grid.ofRows
private theorem box36653_13_gram437_run16_eq : (box36653_13_gram437_run8.bind (run row36653Orientation.signs 8 0x40324051324154314321438054203120428640518241324142865463645365828241)) = box36653_13_gram437_run16 := by decide +kernel

private def box36653_13_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram437_run16.bind (run row36653Orientation.signs 8 0x403240513241543143214380542031204286))).map Grid.toRows)
private def box36653_13_gram437_run24 : Option (Grid 11) := box36653_13_gram437_run24Rows.map Grid.ofRows
private theorem box36653_13_gram437_run24_eq : (box36653_13_gram437_run16.bind (run row36653Orientation.signs 8 0x403240513241543143214380542031204286)) = box36653_13_gram437_run24 := by decide +kernel

private def box36653_13_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram437_run24.bind (run row36653Orientation.signs 1 0x4032))).map Grid.toRows)
private def box36653_13_gram437_run32 : Option (Grid 11) := box36653_13_gram437_run32Rows.map Grid.ofRows
private theorem box36653_13_gram437_run32_eq : (box36653_13_gram437_run24.bind (run row36653Orientation.signs 1 0x4032)) = box36653_13_gram437_run32 := by decide +kernel

private theorem box36653_13_gram437_run : box36653_13_gram436_left.bind (run row36653Orientation.signs 33 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a185618464536582408153804380318082508150) = box36653_13_gram437_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a185618464536582408153804380318082508150 box36653_13_gram437_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a1856184 box36653_13_gram437_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x40324051324154314321438054203120428640518241324142865463645365828241 box36653_13_gram437_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x403240513241543143214380542031204286 box36653_13_gram437_run24_eq (box36653_13_gram437_run32_eq))))

def box36653_13_gram437 : Tree 11 := .close 33 0x4032405132415431432143805420312042864051824132414286546364536582824142314286645354a132614380a185618464536582408153804380318082508150
private theorem box36653_13_gram437_checked : box36653_13_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram436_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram437_run (by decide +kernel)

private def box36653_13_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram436_right.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a14282414286a285645365828241423142866431612061846032643143803210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram438_run0 : Option (Grid 11) := box36653_13_gram438_run0Rows.map Grid.ofRows
private theorem box36653_13_gram438_run0_eq : (box36653_13_gram436_right.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a14282414286a285645365828241423142866431612061846032643143803210618464536582408153804380318082508150)) = box36653_13_gram438_run0 := by decide +kernel

private def box36653_13_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram438_run0.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a14282414286a2856453658282414231428664316120618460326431438032106184))).map Grid.toRows)
private def box36653_13_gram438_run8 : Option (Grid 11) := box36653_13_gram438_run8Rows.map Grid.ofRows
private theorem box36653_13_gram438_run8_eq : (box36653_13_gram438_run0.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a14282414286a2856453658282414231428664316120618460326431438032106184)) = box36653_13_gram438_run8 := by decide +kernel

private def box36653_13_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram438_run8.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a14282414286a28564536582824142314286))).map Grid.toRows)
private def box36653_13_gram438_run16 : Option (Grid 11) := box36653_13_gram438_run16Rows.map Grid.ofRows
private theorem box36653_13_gram438_run16_eq : (box36653_13_gram438_run8.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a14282414286a28564536582824142314286)) = box36653_13_gram438_run16 := by decide +kernel

private def box36653_13_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram438_run16.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a142))).map Grid.toRows)
private def box36653_13_gram438_run24 : Option (Grid 11) := box36653_13_gram438_run24Rows.map Grid.ofRows
private theorem box36653_13_gram438_run24_eq : (box36653_13_gram438_run16.bind (run row36653Orientation.signs 8 0x403240513241543143213180428681a4546364536582a142)) = box36653_13_gram438_run24 := by decide +kernel

private def box36653_13_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram438_run24.bind (run row36653Orientation.signs 4 0x4032405132415431))).map Grid.toRows)
private def box36653_13_gram438_run32 : Option (Grid 11) := box36653_13_gram438_run32Rows.map Grid.ofRows
private theorem box36653_13_gram438_run32_eq : (box36653_13_gram438_run24.bind (run row36653Orientation.signs 4 0x4032405132415431)) = box36653_13_gram438_run32 := by decide +kernel

private theorem box36653_13_gram438_run : box36653_13_gram436_right.bind (run row36653Orientation.signs 36 0x403240513241543143213180428681a4546364536582a14282414286a285645365828241423142866431612061846032643143803210618464536582408153804380318082508150) = box36653_13_gram438_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x403240513241543143213180428681a4546364536582a14282414286a285645365828241423142866431612061846032643143803210618464536582408153804380318082508150 box36653_13_gram438_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x403240513241543143213180428681a4546364536582a14282414286a2856453658282414231428664316120618460326431438032106184 box36653_13_gram438_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x403240513241543143213180428681a4546364536582a14282414286a28564536582824142314286 box36653_13_gram438_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x403240513241543143213180428681a4546364536582a142 box36653_13_gram438_run24_eq (box36653_13_gram438_run32_eq))))

def box36653_13_gram438 : Tree 11 := .close 36 0x403240513241543143213180428681a4546364536582a14282414286a285645365828241423142866431612061846032643143803210618464536582408153804380318082508150
private theorem box36653_13_gram438_checked : box36653_13_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram436_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram438_run (by decide +kernel)

def box36653_13_gram436 : Tree 11 := .split 6 0x425161205310318081502150 0 8 (88835589508000) box36653_13_gram437 box36653_13_gram438
private theorem box36653_13_gram436_checked : box36653_13_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram432_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram436_run box36653_13_gram436_left_eq box36653_13_gram436_right_eq box36653_13_gram437_checked box36653_13_gram438_checked

def box36653_13_gram432 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram433 box36653_13_gram436
private theorem box36653_13_gram432_checked : box36653_13_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram422_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram432_run box36653_13_gram432_left_eq box36653_13_gram432_right_eq box36653_13_gram433_checked box36653_13_gram436_checked

def box36653_13_gram422 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram423 box36653_13_gram432
private theorem box36653_13_gram422_checked : box36653_13_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram402_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram422_run box36653_13_gram422_left_eq box36653_13_gram422_right_eq box36653_13_gram423_checked box36653_13_gram432_checked

def box36653_13_gram402 : Tree 11 := .split 0 0x0 0 8 (76457783358413) box36653_13_gram403 box36653_13_gram422
theorem box36653_13_gram402_checked : box36653_13_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram384_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram402_run box36653_13_gram402_left_eq box36653_13_gram402_right_eq box36653_13_gram403_checked box36653_13_gram422_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
